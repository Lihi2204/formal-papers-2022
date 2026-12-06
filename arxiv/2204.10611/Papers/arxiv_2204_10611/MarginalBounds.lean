module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleixo Sanchez, Alistair Stewart, Fatemeh
   Shirazi, "Bridging Sapling: Private Cross-Chain Transfers", arXiv:2204.10611,
   https://arxiv.org/abs/2204.10611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_10611.SplittingProtocol

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_10611.BinaryRandomSplit

/-!
# Marginal Piece-Count Lower Bounds (Lemma 5.3)

Formalizes Lemma 5.3 (`lem:marginal-lbs`, `main.tex:927-935`) of Aleixo Sanchez, Alistair
Stewart, and Fatemeh Shirazi, *Bridging Sapling: Private Cross-Chain Transfers*
(`arXiv:2204.10611`).

## Main definitions

- `Papers.arxiv_2204_10611.marginalExpX`: marginal expected piece count `E[X_j]` under the
  scale-independent prior `priorPMF h hh`.
- `Papers.arxiv_2204_10611.shellExpX`: dyadic-shell conditional expectation `E[X_j | N = n]`.

## Main results

- `Papers.arxiv_2204_10611.marginalExpX_eq_avg_shells`: law of total expectation across dyadic
  shells `E[X_j] = (1 / h) * ∑_{n < h} E[X_j | N = n]`.
- `Papers.arxiv_2204_10611.marginal_lb_small`: Lemma 5.3(i), `E[X_j] ≥ k / (4h)` for
  `1 ≤ j ≤ m - k/2`.
- `Papers.arxiv_2204_10611.marginal_lb_mid`: Lemma 5.3(ii),
  `E[X_j] ≥ max(m + 1 - j, log₂ k) / (2h)` for `m - k/2 < j < m + 1`.
- `Papers.arxiv_2204_10611.marginal_lb_max`: Lemma 5.3(iii),
  `E[X_{m+1}] ≥ 3 * (k - 2 * log₂ k) / (4h)`.
- `Papers.arxiv_2204_10611.marginal_lb_zero`: Lemma 5.3(iv), `E[X_0] ≥ k / 8`.
- `Papers.arxiv_2204_10611.marginal_lbs`: combined statement of Lemma 5.3.
-/

public section

namespace Papers.arxiv_2204_10611

open scoped ENNReal

/-! ### Marginal and Dyadic-Shell Expectations -/

/-- Marginal expectation `E[X_j]` over the scale-independent prior `T ~ priorPMF h hh`. -/
@[nolint defsWithUnderscore]
noncomputable def marginalExpX (r h : ℕ) (hh : 0 < h) (j : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 (2 ^ h), (priorPMF h hh t).toReal * condExpX r h t j

/-- Conditional expectation `E[X_j | N = n]` on the `n`-th dyadic shell `[2^n, 2^(n+1) - 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def shellExpX (r h n j : ℕ) : ℝ :=
  ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j

/-- `shellExpX` is nonnegative. -/
theorem shellExpX_nonneg (r h n j : ℕ) : 0 ≤ shellExpX r h n j := by
  unfold shellExpX
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun a _ ↦ condExpX_nonneg r h (2 ^ n + a) j

/-- `marginalExpX` is nonnegative. -/
theorem marginalExpX_nonneg (r h : ℕ) (hh : 0 < h) (j : ℕ) : 0 ≤ marginalExpX r h hh j := by
  unfold marginalExpX
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (condExpX_nonneg r h t j)

/-- Sum representation of `marginalExpX` over `[1, 2^h - 1]`. -/
theorem marginalExpX_eq_sum (r h : ℕ) (hh : 0 < h) (j : ℕ) :
    marginalExpX r h hh j =
      ∑ t ∈ Finset.Ico 1 (2 ^ h), (priorPMF h hh t).toReal * condExpX r h t j := by
  rfl

/-- Law of total expectation decomposed by dyadic shell `N ∈ {0, …, h - 1}`:
`E[X_j] = (1 / h) * ∑_{n < h} E[X_j | N = n]`. -/
theorem marginalExpX_eq_avg_shells (r h : ℕ) (hh : 0 < h) (j : ℕ) :
    marginalExpX r h hh j = (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n j := by
  unfold marginalExpX shellExpX
  rw [sum_Ico_one_two_pow_eq_sum_shells, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnlt : n < h := Finset.mem_range.mp hn
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have halt : a < 2 ^ n := Finset.mem_range.mp ha
  have h1 : 1 ≤ 2 ^ n + a := by have := Nat.one_le_two_pow (n := n); omega
  have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hlt : 2 ^ n + a < 2 ^ (n + 1) := by omega
  have hth : 2 ^ n + a < 2 ^ h :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hnlt)
  have hlog : Nat.log 2 (2 ^ n + a) = n := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt))
    ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (Nat.le_add_right _ _))
  rw [priorPMF_toReal_of_mem hh h1 hth, hlog, mul_inv]

/-- Explicit average formula for `shellExpX r h n j`. -/
theorem shellExpX_eq_avg (r h n j : ℕ) :
    shellExpX r h n j =
      ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j := by
  rfl

/-! ### Sum Decomposition Helpers for Dyadic Shells -/

/-- Reindexing a sum over `Finset.range (2^(p + q))` into quotient `x ∈ range (2^p)` and
remainder `y ∈ range (2^q)`. -/
private theorem sum_range_two_pow_add (p q : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (2 ^ (p + q)), f a =
      ∑ x ∈ Finset.range (2 ^ p), ∑ y ∈ Finset.range (2 ^ q), f (x * 2 ^ q + y) := by
  rw [pow_add]
  induction p generalizing f with
  | zero =>
    simp
  | succ p ih =>
    have h2 : 2 ^ (p + 1) * 2 ^ q = 2 ^ p * 2 ^ q + 2 ^ p * 2 ^ q := by ring
    rw [h2, Finset.sum_range_add, ih]
    have hshift : ∑ a ∈ Finset.range (2 ^ p * 2 ^ q), f (2 ^ p * 2 ^ q + a) =
        ∑ x ∈ Finset.range (2 ^ p),
          ∑ y ∈ Finset.range (2 ^ q), f ((2 ^ p + x) * 2 ^ q + y) := by
      rw [ih (fun a ↦ f (2 ^ p * 2 ^ q + a))]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      ring
    rw [hshift]
    have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
    rw [h2p, Finset.sum_range_add]

/-! ### Per-Shell Lower Bounds -/

/-- Case-1 shell lower bound: whenever `n ≤ m` (`n < h`) and bit `j - 1` lies in the active
window `[(n + 1) - k/2, n]`, we have `E[X_j | N = n] ≥ 1/2`. -/
private theorem shellExpX_case1_ge_half {r h n j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hn : n < h) (hnm : n ≤ maxExp r h) (hj1 : 1 ≤ j)
    (hs_le : (n + 1) - 2 ^ (r - 1) ≤ j - 1) (hj_le : j - 1 ≤ n) :
    (1 : ℝ) / 2 ≤ shellExpX r h n j := by
  set s := (n + 1) - 2 ^ (r - 1)
  set c := min n (2 ^ (r - 1) - 1)
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have hsc : s + c = n := by omega
  have hcase1_term : ∀ a < 2 ^ n,
      condExpX r h (2 ^ n + a) j = 2 * bitOneProb ((2 ^ n + a) / 2 ^ s) (j - 1 - s) := by
    intro a ha
    have ht1 : 1 ≤ 2 ^ n + a := by have := Nat.one_le_two_pow (n := n); omega
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hlt_n1 : 2 ^ n + a < 2 ^ (n + 1) := by omega
    have hth : 2 ^ n + a < 2 ^ h :=
      lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) hn)
    have hlt_m1 : 2 ^ n + a < 2 ^ (maxExp r h + 1) :=
      lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hnm 1))
    have hlog : Nat.log 2 (2 ^ n + a) = n := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt_n1))
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (Nat.le_add_right _ _))
    rw [condExpX_pos_eq hr hh hm ht1 hth hj1]
    rcases split_case1_eq hlt_m1 with ⟨hd, _, hs_eq, hb_eq⟩
    rw [hd, hs_eq, hb_eq, hlog, Nat.cast_zero, ite_self, zero_add]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs_le)
  rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
  · -- Subcase A: bit `j - 1` is strictly below top bit `n`, so pointwise `≥ 1/2`.
    unfold shellExpX
    have hpt : ∀ a ∈ Finset.range (2 ^ n), (1 : ℝ) / 2 ≤ condExpX r h (2 ^ n + a) j := by
      intro a ha
      have halt : a < 2 ^ n := Finset.mem_range.mp ha
      rw [hcase1_term a halt]
      have hpow_n : 2 ^ n = 2 ^ c * 2 ^ s := by rw [← pow_add, add_comm, hsc]
      have hlo : 2 ^ c ≤ (2 ^ n + a) / 2 ^ s := by
        rw [Nat.le_div_iff_mul_le (by positivity), ← hpow_n]
        omega
      have hhi : (2 ^ n + a) / 2 ^ s < 2 ^ (c + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hpow_hi : 2 ^ (c + 1) * 2 ^ s = 2 ^ n + 2 ^ n := by
          calc 2 ^ (c + 1) * 2 ^ s = 2 * (2 ^ c * 2 ^ s) := by ring
            _ = 2 * 2 ^ n := by rw [← hpow_n]
            _ = 2 ^ n + 2 ^ n := by ring
        omega
      set q := (2 ^ n + a) / 2 ^ s - 2 ^ c
      have hq : q < 2 ^ c := by
        have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
        omega
      have hdiv_eq : (2 ^ n + a) / 2 ^ s = 2 ^ c + q := (Nat.add_sub_of_le hlo).symm
      rw [hdiv_eq]
      have hbit := (binary_random_split_lower_bit hq (by omega : j - 1 - s < c)).1
      linarith
    have hsum : ∑ a ∈ Finset.range (2 ^ n), ((1 : ℝ) / 2) ≤
        ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (1 : ℝ) / 2
        = ((2 ^ n : ℝ))⁻¹ * ((2 ^ n : ℝ) * (1 / 2)) := by field_simp
      _ ≤ ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j :=
          mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr h2n_pos.le)
  · -- Subcase B: `j - 1 = n` (top bit `c`), average over `q ∈ range (2^c)`.
    unfold shellExpX
    have hsub : j - 1 - s = c := by omega
    have hcs : c + s = n := by omega
    have hsum_eq : ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j =
        (2 ^ s : ℝ) * ∑ q ∈ Finset.range (2 ^ c), 2 * bitOneProb (2 ^ c + q) c := by
      rw [← hcs, sum_range_two_pow_add c s (fun a ↦ condExpX r h (2 ^ (c + s) + a) j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqlt : q < 2 ^ c := Finset.mem_range.mp hq
      have hinner : ∀ rem ∈ Finset.range (2 ^ s),
          condExpX r h (2 ^ (c + s) + (q * 2 ^ s + rem)) j =
            2 * bitOneProb (2 ^ c + q) c := by
        intro rem hrem
        have hremlt : rem < 2 ^ s := Finset.mem_range.mp hrem
        have halt : q * 2 ^ s + rem < 2 ^ n := by
          rw [← hcs, pow_add]
          have h1 : (q + 1) * 2 ^ s ≤ 2 ^ c * 2 ^ s :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hqlt)
          linarith
        rw [hcs, hcase1_term (q * 2 ^ s + rem) halt, hsub]
        have hdiv : (2 ^ n + (q * 2 ^ s + rem)) / 2 ^ s = 2 ^ c + q := by
          have hnum : 2 ^ n + (q * 2 ^ s + rem) = rem + (2 ^ c + q) * 2 ^ s := by
            rw [← hcs, pow_add]; ring
          rw [hnum, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hremlt, zero_add]
        rw [hdiv]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    rw [hsum_eq]
    have havg := avg_top_bit_prob_ge_quarter c
    have h2n_eq : (2 ^ n : ℝ) = (2 ^ c : ℝ) * (2 ^ s : ℝ) := by
      rw [← hcs, pow_add]
    have h2s_ne : (2 ^ s : ℝ) ≠ 0 := by positivity
    have h2c_ne : (2 ^ c : ℝ) ≠ 0 := by positivity
    calc (1 : ℝ) / 2
        ≤ 2 * (((2 ^ c : ℝ))⁻¹ * ∑ q ∈ Finset.range (2 ^ c), bitOneProb (2 ^ c + q) c) := by
          linarith
      _ = ((2 ^ n : ℝ))⁻¹ *
            ((2 ^ s : ℝ) * ∑ q ∈ Finset.range (2 ^ c), 2 * bitOneProb (2 ^ c + q) c) := by
          rw [← Finset.mul_sum, h2n_eq]
          field_simp

/-- Case-2 shell lower bound: whenever `m < n < h`, `1 ≤ j ≤ m`, and
`m + 1 - j ≤ 2^(r - 2) + 1`, we have `E[X_j | N = n] ≥ 1/2`. -/
private theorem shellExpX_case2_ge_half {r h n j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hmn : maxExp r h < n) (hn : n < h) (hj1 : 1 ≤ j) (hjm : j ≤ maxExp r h)
    (hgap : maxExp r h + 1 - j ≤ 2 ^ (r - 2) + 1) :
    (1 : ℝ) / 2 ≤ shellExpX r h n j := by
  unfold shellExpX
  have hpt : ∀ a ∈ Finset.range (2 ^ n), (1 : ℝ) / 2 ≤ condExpX r h (2 ^ n + a) j := by
    intro a ha
    have halt : a < 2 ^ n := Finset.mem_range.mp ha
    set t := 2 ^ n + a
    have ht1 : 1 ≤ t := by have := Nat.one_le_two_pow (n := n); omega
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hlt_n1 : t < 2 ^ (n + 1) := by omega
    have hth : t < 2 ^ h := lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) hn)
    have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := by
      have : 2 ^ (maxExp r h + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
      omega
    have hb := split_case2_bounds hr hh hm ht_lo hth
    have hsw := splitShift_add_splitWindow_case2 hr hh hm ht_lo hth
    have hM := splitBound_mem_dyadic hr hh hm ht1 hth
    set c := splitWindow r h t
    set q := splitBound r h t - 2 ^ c
    have hq : q < 2 ^ c := by
      have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
      omega
    have hMeq : splitBound r h t = 2 ^ c + q := (Nat.add_sub_of_le hM.1).symm
    have hsle : splitShift r h t ≤ j - 1 := by omega
    have hjlt : j - 1 - splitShift r h t < c := by omega
    rw [condExpX_pos_eq hr hh hm ht1 hth hj1]
    have hne : j ≠ maxExp r h + 1 := by omega
    simp only [hne, ↓reduceIte, zero_add, hsle, hMeq]
    have hbit := (binary_random_split_lower_bit hq hjlt).1
    linarith
  have hsum : ∑ a ∈ Finset.range (2 ^ n), ((1 : ℝ) / 2) ≤
      ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j := Finset.sum_le_sum hpt
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  calc (1 : ℝ) / 2
      = ((2 ^ n : ℝ))⁻¹ * ((2 ^ n : ℝ) * (1 / 2)) := by field_simp
    _ ≤ ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) j :=
        mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr h2n_pos.le)

/-- Case-2 shell lower bound for `X_{m+1}`: for `u ≥ 1` with `m + u < h`, the fixed pieces alone
give `E[X_{m+1} | N = m + u] ≥ (3 * 2^u - 3) / 2`. -/
private theorem shellExpX_case2_max_ge {r h u : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (hu : 1 ≤ u) (hmu : maxExp r h + u < h) :
    (3 * (2 ^ u : ℝ) - 3) / 2 ≤ shellExpX r h (maxExp r h + u) (maxExp r h + 1) := by
  set m := maxExp r h
  unfold shellExpX
  have hfixed_le : ∀ a ∈ Finset.range (2 ^ (m + u)),
      (((2 ^ (m + u) + a) / 2 ^ m : ℕ) : ℝ) - 1 ≤ condExpX r h (2 ^ (m + u) + a) (m + 1) := by
    intro a ha
    have halt : a < 2 ^ (m + u) := Finset.mem_range.mp ha
    set t := 2 ^ (m + u) + a
    have ht1 : 1 ≤ t := by have := Nat.one_le_two_pow (n := m + u); omega
    have hpow2 : 2 ^ (m + u + 1) = 2 ^ (m + u) + 2 ^ (m + u) := by ring
    have hlt1 : t < 2 ^ (m + u + 1) := by omega
    have hth : t < 2 ^ h := lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num) hmu)
    have ht_lo : 2 ^ (m + 1) ≤ t := by
      have : 2 ^ (m + 1) ≤ 2 ^ (m + u) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [condExpX_pos_eq hr hh hm ht1 hth (by omega : 1 ≤ m + 1)]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    have hnonneg : 0 ≤ if splitShift r h t ≤ m + 1 - 1 then
        2 * bitOneProb (splitBound r h t) (m + 1 - 1 - splitShift r h t) else 0 := by
      split_ifs
      · exact mul_nonneg (by norm_num) (bitOneProb_nonneg _ _)
      · rfl
    have hge1 : 1 ≤ t / 2 ^ m := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : 2 ^ m ≤ 2 ^ (m + u) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd : (splitFixed r h t : ℝ) = ((t / 2 ^ m : ℕ) : ℝ) - 1 := by
      rw [(split_case2_eq ht_lo).1, Nat.cast_sub hge1, Nat.cast_one]
    linarith
  have hsum_le := Finset.sum_le_sum hfixed_le
  have hsum_eval : ∑ a ∈ Finset.range (2 ^ (m + u)),
      ((((2 ^ (m + u) + a) / 2 ^ m : ℕ) : ℝ) - 1) =
      (2 ^ m : ℝ) * (2 ^ u : ℝ) * ((3 * (2 ^ u : ℝ) - 3) / 2) := by
    have hcomm : m + u = u + m := add_comm m u
    rw [hcomm, sum_range_two_pow_add u m
      (fun a ↦ (((2 ^ (u + m) + a) / 2 ^ m : ℕ) : ℝ) - 1)]
    have hinner : ∀ q ∈ Finset.range (2 ^ u),
        ∑ rem ∈ Finset.range (2 ^ m), ((((2 ^ (u + m) + (q * 2 ^ m + rem)) / 2 ^ m : ℕ) : ℝ) - 1) =
          (2 ^ m : ℝ) * ((2 ^ u : ℝ) + (q : ℝ) - 1) := by
      intro q _
      have hconst : ∀ rem ∈ Finset.range (2 ^ m),
          ((((2 ^ (u + m) + (q * 2 ^ m + rem)) / 2 ^ m : ℕ) : ℝ) - 1) =
            (2 ^ u : ℝ) + (q : ℝ) - 1 := by
        intro rem hrem
        have hremlt : rem < 2 ^ m := Finset.mem_range.mp hrem
        have hdiv : (2 ^ (u + m) + (q * 2 ^ m + rem)) / 2 ^ m = 2 ^ u + q := by
          have hnum : 2 ^ (u + m) + (q * 2 ^ m + rem) = rem + (2 ^ u + q) * 2 ^ m := by
            rw [pow_add]; ring
          rw [hnum, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hremlt, zero_add]
        rw [hdiv]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hgauss_nat : 2 * ∑ q ∈ Finset.range (2 ^ u), q = 2 ^ u * (2 ^ u - 1) := by
      have := Finset.sum_range_id_mul_two (2 ^ u)
      linarith
    have hgauss : ∑ q ∈ Finset.range (2 ^ u), (q : ℝ) =
        (2 ^ u : ℝ) * ((2 ^ u : ℝ) - 1) / 2 := by
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have hreal : (2 : ℝ) * ∑ q ∈ Finset.range (2 ^ u), (q : ℝ) =
          (2 ^ u : ℝ) * ((2 ^ u : ℝ) - 1) := by
        have hnat : (2 * ∑ q ∈ Finset.range (2 ^ u), q : ℕ) = 2 ^ u * (2 ^ u - 1) := hgauss_nat
        have hcast : ((2 * ∑ q ∈ Finset.range (2 ^ u), q : ℕ) : ℝ) =
            ((2 ^ u * (2 ^ u - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub h1] at hcast
        simpa using hcast
      linarith
    have hsum_q : ∑ q ∈ Finset.range (2 ^ u), ((2 ^ u : ℝ) + (q : ℝ) - 1) =
        (2 ^ u : ℝ) * ((3 * (2 ^ u : ℝ) - 3) / 2) := by
      have hsplit : ∑ q ∈ Finset.range (2 ^ u), ((2 ^ u : ℝ) + (q : ℝ) - 1) =
          (∑ _q ∈ Finset.range (2 ^ u), ((2 ^ u : ℝ) - 1)) +
            ∑ q ∈ Finset.range (2 ^ u), (q : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hgauss]
      push_cast
      ring
    rw [hsum_q]
    ring
  have h2mu : (2 ^ (m + u) : ℝ) = (2 ^ m : ℝ) * (2 ^ u : ℝ) := by rw [pow_add]
  have hpos : (0 : ℝ) < (2 ^ (m + u) : ℝ) := by positivity
  calc (3 * (2 ^ u : ℝ) - 3) / 2
      = ((2 ^ (m + u) : ℝ))⁻¹ * ((2 ^ m : ℝ) * (2 ^ u : ℝ) * ((3 * (2 ^ u : ℝ) - 3) / 2)) := by
        rw [h2mu]
        have hmne : (2 ^ m : ℝ) ≠ 0 := by positivity
        have hune : (2 ^ u : ℝ) ≠ 0 := by positivity
        field_simp
    _ = ((2 ^ (m + u) : ℝ))⁻¹ *
          ∑ a ∈ Finset.range (2 ^ (m + u)), ((((2 ^ (m + u) + a) / 2 ^ m : ℕ) : ℝ) - 1) := by
        rw [hsum_eval]
    _ ≤ ((2 ^ (m + u) : ℝ))⁻¹ *
          ∑ a ∈ Finset.range (2 ^ (m + u)), condExpX r h (2 ^ (m + u) + a) (m + 1) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)

/-- Pointwise zero-piece lower bound in Case 1 (`t < 2^(m+1)`):
`E[X_0 | T = t] ≥ k / 4 + 1 / 2`. -/
theorem condExpX_zero_case1_ge {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (ht_small : t < 2 ^ (maxExp r h + 1)) :
    (2 ^ r : ℝ) / 4 + 1 / 2 ≤ condExpX r h t 0 := by
  rw [condExpX_zero_eq hr hh hm ht1 hth, (split_case1_eq ht_small).1, Nat.cast_zero, sub_zero]
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  set c := splitWindow r h t
  set a := splitBound r h t - 2 ^ c
  have ha : a < 2 ^ c := by
    have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega
  have hMeq : splitBound r h t = 2 ^ c + a := (Nat.add_sub_of_le hM.1).symm
  rw [hMeq]
  have hexp := (binary_random_split_expected_ones ha).2
  have hc_le : c ≤ 2 ^ (r - 1) - 1 := by
    change splitWindow r h t ≤ 2 ^ (r - 1) - 1
    rw [(split_case1_eq ht_small).2.1]
    exact Nat.min_le_right _ _
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp [pow_succ, mul_comm]
  have hc_real : 2 * (c : ℝ) ≤ (2 ^ r : ℝ) - 2 := by
    have hnat : 2 * c + 2 ≤ 2 ^ r := by omega
    have hr' : 2 * (c : ℝ) + 2 ≤ (2 ^ r : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-- Pointwise zero-piece lower bound in Case 2 (`2^(m+1) ≤ t < 2^h`):
`E[X_0 | T = t] ≥ k / 8 - 1 / 2`. -/
private theorem condExpX_zero_case2_ge {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht_lo : 2 ^ (maxExp r h + 1) ≤ t) (hth : t < 2 ^ h) :
    (2 ^ r : ℝ) / 8 - 1 / 2 ≤ condExpX r h t 0 := by
  have ht1 : 1 ≤ t := by have := Nat.one_le_two_pow (n := maxExp r h + 1); omega
  rw [condExpX_zero_eq hr hh hm ht1 hth]
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  have hb := split_case2_bounds hr hh hm ht_lo hth
  set c := splitWindow r h t
  set d := splitFixed r h t
  set a := splitBound r h t - 2 ^ c
  have ha : a < 2 ^ c := by
    have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega
  have hMeq : splitBound r h t = 2 ^ c + a := (Nat.add_sub_of_le hM.1).symm
  rw [hMeq]
  have hexp := (binary_random_split_expected_ones ha).2
  have hc_def : c = (2 ^ r - d) / 2 := by
    have hc2 := split_case2_eq ht_lo
    change splitWindow r h t = (2 ^ r - splitFixed r h t) / 2
    rw [hc2.1, hc2.2.1]
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp [pow_succ, mul_comm]
  have h2c_le : 2 * (c : ℝ) ≤ (2 ^ r : ℝ) - (d : ℝ) := by
    have hnat : 2 * c + d ≤ 2 ^ r := by omega
    have hcast : 2 * (c : ℝ) + (d : ℝ) ≤ (2 ^ r : ℝ) := by exact_mod_cast hnat
    linarith
  have hd_le : 2 * (d : ℝ) ≤ (2 ^ r : ℝ) - 4 := by
    have h1 : 4 ≤ 2 ^ (r - 1) := by
      have hr3 := hb.1
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : 2 * d + 4 ≤ 2 ^ r := by omega
    have hcast : 2 * (d : ℝ) + 4 ≤ (2 ^ r : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-! ### Lemma 5.3 (`lem:marginal-lbs`, `main.tex:927-935`) -/

/-- Lemma 5.3(i) (`lem:marginal-lbs`, `main.tex:930`): for `1 ≤ j ≤ m - k/2`,
`E[X_j] ≥ k / (4h)`. -/
theorem marginal_lb_small {r h j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hj1 : 1 ≤ j) (hj_le : j ≤ maxExp r h - 2 ^ (r - 1)) :
    (2 ^ r : ℝ) / (4 * (h : ℝ)) ≤ marginalExpX r h (by omega) j := by
  have hhpos : 0 < h := by omega
  have hmr := maxExp_add_r hr hh hm
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  rw [marginalExpX_eq_avg_shells]
  set S := Finset.Ico (j - 1) (j - 1 + 2 ^ (r - 1))
  have hsub : S ⊆ Finset.range h := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨_, hn_hi⟩
    rw [Finset.mem_range]
    omega
  have hterm : ∀ n ∈ S, (1 : ℝ) / 2 ≤ shellExpX r h n j := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
    exact shellExpX_case1_ge_half hr hh hm (by omega) (by omega) hj1 (by omega) hn_lo
  have hsum : ∑ n ∈ S, ((1 : ℝ) / 2) ≤ ∑ n ∈ Finset.range h, shellExpX r h n j :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ shellExpX_nonneg r h n j)
  have hcard : S.card = 2 ^ (r - 1) := by
    rw [Nat.card_Ico]
    omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have h2r : (2 ^ r : ℝ) = 2 * (2 ^ (r - 1) : ℝ) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp [pow_succ, mul_comm]
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  calc (2 ^ r : ℝ) / (4 * (h : ℝ))
      = (h : ℝ)⁻¹ * ((2 ^ (r - 1) : ℝ) * (1 / 2)) := by
        rw [h2r]
        field_simp
        ring
    _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n j :=
        mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr hh_pos.le)

/-- Lemma 5.3(ii) (`lem:marginal-lbs`, `main.tex:931`): for `m - k/2 < j < m + 1` (and `1 ≤ j`),
`E[X_j] ≥ max(m + 1 - j, log₂ k) / (2h)`. -/
theorem marginal_lb_mid {r h j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hj1 : 1 ≤ j) (hj_lo : maxExp r h - 2 ^ (r - 1) < j) (hj_hi : j < maxExp r h + 1) :
    ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / (2 * (h : ℝ)) ≤
      marginalExpX r h (by omega) j := by
  have hhpos : 0 < h := by omega
  have hmr := maxExp_add_r hr hh hm
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  -- Part A: `E[X_j] ≥ (m + 1 - j) / (2h)` from Case-1 shells `n ∈ [j - 1, m - 1]`.
  have hterm1 : ((maxExp r h + 1 - j : ℕ) : ℝ) / (2 * (h : ℝ)) ≤
      marginalExpX r h hhpos j := by
    rw [marginalExpX_eq_avg_shells]
    set S := Finset.Ico (j - 1) (maxExp r h)
    have hsub : S ⊆ Finset.range h := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨_, hn_hi⟩
      rw [Finset.mem_range]
      omega
    have hpt : ∀ n ∈ S, (1 : ℝ) / 2 ≤ shellExpX r h n j := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
      exact shellExpX_case1_ge_half hr hh hm (by omega) (by omega) hj1 (by omega) hn_lo
    have hsum : ∑ n ∈ S, ((1 : ℝ) / 2) ≤ ∑ n ∈ Finset.range h, shellExpX r h n j :=
      (Finset.sum_le_sum hpt).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ shellExpX_nonneg r h n j)
    have hcard : S.card = maxExp r h + 1 - j := by
      rw [Nat.card_Ico]
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    calc ((maxExp r h + 1 - j : ℕ) : ℝ) / (2 * (h : ℝ))
        = (h : ℝ)⁻¹ * (((maxExp r h + 1 - j : ℕ) : ℝ) * (1 / 2)) := by field_simp
      _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n j :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh_pos.le)
  by_cases hcmp : r ≤ maxExp r h + 1 - j
  · rwa [Nat.max_eq_left hcmp]
  · -- Part B: `m + 1 - j < r`, so Case-1 shells `[j-1, m]` + Case-2 shells `[m+1, h-1]` give `≥ r`.
    have hlt_r : maxExp r h + 1 - j < r := not_le.mp hcmp
    rw [Nat.max_eq_right hlt_r.le]
    have hr2 : 2 ≤ r := by omega
    have hr_le_half : r ≤ 2 ^ (r - 1) := by
      have : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht =>
          have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
      simpa [Nat.sub_add_cancel hr] using this (r - 1)
    have hgap_c2 : maxExp r h + 1 - j ≤ 2 ^ (r - 2) + 1 := by
      have : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht =>
          have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
      have h2 := this (r - 2)
      omega
    rw [marginalExpX_eq_avg_shells]
    set S := Finset.Ico (j - 1) h
    have hsub : S ⊆ Finset.range h := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hpt : ∀ n ∈ S, (1 : ℝ) / 2 ≤ shellExpX r h n j := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
      by_cases hnm : n ≤ maxExp r h
      · exact shellExpX_case1_ge_half hr hh hm hn_hi hnm hj1 (by omega) hn_lo
      · exact shellExpX_case2_ge_half hr hh hm (not_le.mp hnm) hn_hi hj1 (by omega) hgap_c2
    have hsum : ∑ n ∈ S, ((1 : ℝ) / 2) ≤ ∑ n ∈ Finset.range h, shellExpX r h n j :=
      (Finset.sum_le_sum hpt).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ shellExpX_nonneg r h n j)
    have hcard_ge : r ≤ S.card := by
      rw [Nat.card_Ico]
      omega
    have hcard_r : (r : ℝ) * (1 / 2) ≤ (S.card : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge) (by norm_num)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc (r : ℝ) / (2 * (h : ℝ))
        = (h : ℝ)⁻¹ * ((r : ℝ) * (1 / 2)) := by field_simp
      _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n j :=
          mul_le_mul_of_nonneg_left (hcard_r.trans hsum) (inv_nonneg.mpr hh_pos.le)

/-- Lemma 5.3(iii) (`lem:marginal-lbs`, `main.tex:932`):
`E[X_{m+1}] ≥ 3 * (k - 2 * log₂ k) / (4h)`. -/
theorem marginal_lb_max {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) :
    3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ)) ≤
      marginalExpX r h (by omega) (maxExp r h + 1) := by
  have hhpos : 0 < h := by omega
  by_cases hr3 : 3 ≤ r
  · have hmr := maxExp_add_r hr hh hm
    rw [marginalExpX_eq_avg_shells]
    set m := maxExp r h
    set S := Finset.Ico (m + 1) h
    have hsub : S ⊆ Finset.range h := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hsum_ge : ∑ n ∈ S, shellExpX r h n (m + 1) ≤
        ∑ n ∈ Finset.range h, shellExpX r h n (m + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ shellExpX_nonneg r h n (m + 1)
    have hreindex : ∑ n ∈ S, shellExpX r h n (m + 1) =
        ∑ u ∈ Finset.Ico 1 (r - 1), shellExpX r h (m + u) (m + 1) := by
      have hcard : h - (m + 1) = r - 2 := by omega
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, hcard]
      have hcard2 : r - 1 - 1 = r - 2 := by omega
      rw [hcard2]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1
      omega
    have hpt : ∀ u ∈ Finset.Ico 1 (r - 1),
        (3 * (2 ^ u : ℝ) - 3) / 2 ≤ shellExpX r h (m + u) (m + 1) := by
      intro u hu
      rcases Finset.mem_Ico.mp hu with ⟨hu1, hur⟩
      exact shellExpX_case2_max_ge hr hh hm hu1 (by omega)
    have hgeom : ∑ u ∈ Finset.Ico 1 (r - 1), ((3 * (2 ^ u : ℝ) - 3) / 2) =
        3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / 4 := by
      have hpow_sum : ∀ d : ℕ, ∑ i ∈ Finset.range d, (2 ^ (i + 1) : ℝ) =
          (2 ^ (d + 1) : ℝ) - 2 := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      rw [Finset.sum_Ico_eq_sum_range]
      have hlen : r - 1 - 1 = r - 2 := by omega
      rw [hlen]
      have hsplit : ∑ i ∈ Finset.range (r - 2), ((3 * (2 ^ (1 + i) : ℝ) - 3) / 2) =
          (3 / 2) * (∑ i ∈ Finset.range (r - 2), (2 ^ (i + 1) : ℝ)) -
            (3 / 2) * ((r - 2 : ℕ) : ℝ) := by
        have hconst : ∑ _i ∈ Finset.range (r - 2), ((3 : ℝ) / 2) =
            (3 / 2) * ((r - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        rw [← hconst, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_comm 1 i]
        ring
      rw [hsplit, hpow_sum (r - 2)]
      have hpow_eq : 2 * (2 ^ (r - 2 + 1) : ℝ) = (2 ^ r : ℝ) := by
        have : r - 2 + 1 + 1 = r := by omega
        calc 2 * (2 ^ (r - 2 + 1) : ℝ) = (2 ^ (r - 2 + 1 + 1) : ℝ) := by ring
          _ = (2 ^ r : ℝ) := by rw [this]
      have hr2_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r)]
        norm_num
      rw [hr2_cast]
      linarith
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
    have hsum_all : 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / 4 ≤
        ∑ n ∈ Finset.range h, shellExpX r h n (m + 1) := by
      calc 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / 4
          = ∑ u ∈ Finset.Ico 1 (r - 1), ((3 * (2 ^ u : ℝ) - 3) / 2) := hgeom.symm
        _ ≤ ∑ u ∈ Finset.Ico 1 (r - 1), shellExpX r h (m + u) (m + 1) := Finset.sum_le_sum hpt
        _ = ∑ n ∈ S, shellExpX r h n (m + 1) := hreindex.symm
        _ ≤ ∑ n ∈ Finset.range h, shellExpX r h n (m + 1) := hsum_ge
    calc 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ))
        = (h : ℝ)⁻¹ * (3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / 4) := by field_simp
      _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n (m + 1) :=
          mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hh_pos.le)
  · -- For `r ∈ {1, 2}`, `2^r - 2r = 0`, so the lower bound is `0 ≤ E[X_{m+1}]`.
    have hzero : (2 ^ r : ℝ) - 2 * (r : ℝ) = 0 := by
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with rfl | rfl <;> norm_num
    rw [hzero, mul_zero, zero_div]
    exact marginalExpX_nonneg r h hhpos _

/-- Sharp positive lower bound on `E[X_{m+1}]` for `r = 2` (`k = 4`): `E[X_{m+1}] ≥ 2 / (3h)`.
Used in Theorem 5.4 for `V = 2^m`, `t < 2^(m+1)` when `k = 4`. -/
theorem marginal_lb_max_r2 {h : ℕ} (hh : 1 ≤ h) :
    (2 : ℝ) / (3 * (h : ℝ)) ≤ marginalExpX 2 h (by omega) (maxExp 2 h + 1) := by
  have hhpos : 0 < h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  rw [marginalExpX_eq_avg_shells]
  set m := maxExp 2 h
  have hm_eq : m = h - 1 := by
    change maxExp 2 h = h - 1
    rw [maxExp_eq]
    omega
  have hm_mem : m ∈ Finset.range h := Finset.mem_range.mpr (by omega)
  have hsingle : shellExpX 2 h m (m + 1) ≤ ∑ n ∈ Finset.range h, shellExpX 2 h n (m + 1) :=
    Finset.single_le_sum (fun n _ ↦ shellExpX_nonneg 2 h n (m + 1)) hm_mem
  have hshell : (2 : ℝ) / 3 ≤ shellExpX 2 h m (m + 1) := by
    unfold shellExpX
    have hpt : ∀ a ∈ Finset.range (2 ^ m), (2 : ℝ) / 3 ≤ condExpX 2 h (2 ^ m + a) (m + 1) := by
      intro a ha
      have halt : a < 2 ^ m := Finset.mem_range.mp ha
      set t := 2 ^ m + a
      have ht1 : 1 ≤ t := by have := Nat.one_le_two_pow (n := m); omega
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hlt_m1 : t < 2 ^ (m + 1) := by omega
      have hth : t < 2 ^ h := by
        have : m + 1 = h := by omega
        rwa [this] at hlt_m1
      have hlog : Nat.log 2 t = m := le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt_m1))
        ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (Nat.le_add_right _ _))
      rw [condExpX_pos_eq (by omega) hh (by omega) ht1 hth (by omega : 1 ≤ m + 1)]
      rcases split_case1_eq hlt_m1 with ⟨hd, _, hs, hb⟩
      rw [hd, hs, hb, hlog, Nat.cast_zero, ite_self, zero_add, Nat.add_sub_cancel]
      by_cases hm0 : m = 0
      · have ha0 : a = 0 := by rw [hm0] at halt; simpa using halt
        have ht_eq : t = 1 := by change 2 ^ m + a = 1; rw [hm0, ha0]; norm_num
        rw [hm0, ht_eq]
        have hs0 : (0 + 1) - 2 ^ (2 - 1) = 0 := by norm_num
        rw [hs0]
        simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte, pow_zero, Nat.div_one]
        have hb1 := binary_random_split_top_bit_eq (c := 0) (a := 0) (by norm_num)
        norm_num at hb1
        rw [hb1]
        norm_num
      · have hs_eq : m + 1 - 2 ^ (2 - 1) = m - 1 := by omega
        have hs_le : m - 1 ≤ m := Nat.sub_le m 1
        have hsub : m - (m - 1) = 1 := by omega
        rw [hs_eq]
        simp only [hs_le, ↓reduceIte, hsub]
        have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [hm', Nat.succ_sub_one, pow_succ, mul_comm]
        have hdiv_ge : 2 ≤ t / 2 ^ (m - 1) := by
          rw [Nat.le_div_iff_mul_le (by positivity), ← hpow_m]
          omega
        have hdiv_lt : t / 2 ^ (m - 1) < 4 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have : 4 * 2 ^ (m - 1) = 2 ^ m + 2 ^ m := by omega
          omega
        have hcases : t / 2 ^ (m - 1) = 2 ∨ t / 2 ^ (m - 1) = 3 := by omega
        rcases hcases with h2 | h3
        · rw [h2]
          have hb2 := binary_random_split_top_bit_eq (c := 1) (a := 0) (by norm_num)
          norm_num at hb2
          rw [hb2]
          norm_num
        · rw [h3]
          have hb3 := binary_random_split_top_bit_eq (c := 1) (a := 1) (by norm_num)
          norm_num at hb3
          rw [hb3]
          norm_num
    have hsum : ∑ a ∈ Finset.range (2 ^ m), ((2 : ℝ) / 3) ≤
        ∑ a ∈ Finset.range (2 ^ m), condExpX 2 h (2 ^ m + a) (m + 1) := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    calc (2 : ℝ) / 3
        = ((2 ^ m : ℝ))⁻¹ * ((2 ^ m : ℝ) * (2 / 3)) := by field_simp
      _ ≤ ((2 ^ m : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ m), condExpX 2 h (2 ^ m + a) (m + 1) :=
          mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr h2m_pos.le)
  calc (2 : ℝ) / (3 * (h : ℝ))
      = (h : ℝ)⁻¹ * (2 / 3) := by field_simp
    _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX 2 h n (m + 1) :=
        mul_le_mul_of_nonneg_left (hshell.trans hsingle) (inv_nonneg.mpr hh_pos.le)

/-- Lemma 5.3(iv) (`lem:marginal-lbs`, `main.tex:933`): `E[X_0] ≥ k / 8`. -/
theorem marginal_lb_zero {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) :
    (2 ^ r : ℝ) / 8 ≤ marginalExpX r h (by omega) 0 := by
  have hhpos : 0 < h := by omega
  have hmr := maxExp_add_r hr hh hm
  rw [marginalExpX_eq_avg_shells]
  set m := maxExp r h
  have hshell_c1 : ∀ n < h, n ≤ m → (2 ^ r : ℝ) / 4 + 1 / 2 ≤ shellExpX r h n 0 := by
    intro n hn hnm
    unfold shellExpX
    have hpt : ∀ a ∈ Finset.range (2 ^ n),
        (2 ^ r : ℝ) / 4 + 1 / 2 ≤ condExpX r h (2 ^ n + a) 0 := by
      intro a ha
      have halt : a < 2 ^ n := Finset.mem_range.mp ha
      have ht1 : 1 ≤ 2 ^ n + a := by have := Nat.one_le_two_pow (n := n); omega
      have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hlt_n1 : 2 ^ n + a < 2 ^ (n + 1) := by omega
      have hth : 2 ^ n + a < 2 ^ h :=
        lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) hn)
      have hlt_m1 : 2 ^ n + a < 2 ^ (m + 1) :=
        lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hnm 1))
      exact condExpX_zero_case1_ge hr hh hm ht1 hth hlt_m1
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (2 ^ r : ℝ) / 4 + 1 / 2
        = ((2 ^ n : ℝ))⁻¹ * ((2 ^ n : ℝ) * ((2 ^ r : ℝ) / 4 + 1 / 2)) := by field_simp
      _ ≤ ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) 0 :=
          mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr h2n_pos.le)
  have hshell_c2 : ∀ n < h, m < n → (2 ^ r : ℝ) / 8 - 1 / 2 ≤ shellExpX r h n 0 := by
    intro n hn hmn
    unfold shellExpX
    have hpt : ∀ a ∈ Finset.range (2 ^ n),
        (2 ^ r : ℝ) / 8 - 1 / 2 ≤ condExpX r h (2 ^ n + a) 0 := by
      intro a ha
      have halt : a < 2 ^ n := Finset.mem_range.mp ha
      have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hlt_n1 : 2 ^ n + a < 2 ^ (n + 1) := by omega
      have hth : 2 ^ n + a < 2 ^ h :=
        lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) hn)
      have ht_lo : 2 ^ (m + 1) ≤ 2 ^ n + a := by
        have : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
        omega
      exact condExpX_zero_case2_ge hr hh hm ht_lo hth
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (2 ^ r : ℝ) / 8 - 1 / 2
        = ((2 ^ n : ℝ))⁻¹ * ((2 ^ n : ℝ) * ((2 ^ r : ℝ) / 8 - 1 / 2)) := by field_simp
      _ ≤ ((2 ^ n : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ n), condExpX r h (2 ^ n + a) 0 :=
          mul_le_mul_of_nonneg_left (by simpa using hsum) (inv_nonneg.mpr h2n_pos.le)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  by_cases hr3 : 3 ≤ r
  · have hm_lt : m + 1 < h := by omega
    have hsplit : ∑ n ∈ Finset.range h, shellExpX r h n 0 =
        (∑ n ∈ Finset.range (m + 1), shellExpX r h n 0) +
          ∑ n ∈ Finset.Ico (m + 1) h, shellExpX r h n 0 := by
      have := Finset.sum_Ico_consecutive (fun n ↦ shellExpX r h n 0) (Nat.zero_le (m + 1)) hm_lt.le
      simpa [Nat.Ico_zero_eq_range] using this.symm
    have hsum1 : ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 4 + 1 / 2) ≤
        ∑ n ∈ Finset.range (m + 1), shellExpX r h n 0 := by
      have h1 : ∑ _n ∈ Finset.range (m + 1), ((2 ^ r : ℝ) / 4 + 1 / 2) ≤
          ∑ n ∈ Finset.range (m + 1), shellExpX r h n 0 :=
        Finset.sum_le_sum fun n hn ↦
          hshell_c1 n (lt_trans (Finset.mem_range.mp hn) hm_lt)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hsum2 : ((h - (m + 1) : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8 - 1 / 2) ≤
        ∑ n ∈ Finset.Ico (m + 1) h, shellExpX r h n 0 := by
      have h2 : ∑ _n ∈ Finset.Ico (m + 1) h, ((2 ^ r : ℝ) / 8 - 1 / 2) ≤
          ∑ n ∈ Finset.Ico (m + 1) h, shellExpX r h n 0 :=
        Finset.sum_le_sum fun n hn ↦
          hshell_c2 n (Finset.mem_Ico.mp hn).2 (Finset.mem_Ico.mp hn).1
      rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    have hpow_ge : 4 * r ≤ 2 ^ r + 12 := by
      have : ∀ t : ℕ, 4 * t ≤ 2 ^ t + 12 := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht =>
          by_cases ht : t < 3
          · interval_cases t <;> norm_num
          · have h2t : 8 ≤ 2 ^ t := by
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)
            have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
            omega
      exact this r
    have hpow_ge_r : 4 * (r : ℝ) ≤ (2 ^ r : ℝ) + 12 := by exact_mod_cast hpow_ge
    have hdiff_eq : ((h - (m + 1) : ℕ) : ℝ) = (r : ℝ) - 2 := by
      have hnat : h - (m + 1) = r - 2 := by omega
      rw [hnat, Nat.cast_sub (by omega : 2 ≤ r)]
      norm_num
    have hsum_h : ((m + 1 : ℕ) : ℝ) + ((h - (m + 1) : ℕ) : ℝ) = (h : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hm_lt.le
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hcomb : (h : ℝ) * ((2 ^ r : ℝ) / 8) ≤ ∑ n ∈ Finset.range h, shellExpX r h n 0 := by
      rw [hsplit]
      have hpos_coef : (0 : ℝ) ≤ (2 ^ r : ℝ) / 8 + 1 / 2 := by positivity
      have hmul : (2 ^ r : ℝ) / 8 + 1 / 2 ≤ ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8 + 1 / 2) := by
        nlinarith
      have heq1 : ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 4 + 1 / 2) =
          ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8) +
            ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8 + 1 / 2) := by ring
      have heq2 : ((h - (m + 1) : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8 - 1 / 2) =
          ((h - (m + 1) : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8) - ((r : ℝ) - 2) / 2 := by
        rw [hdiff_eq]
        ring
      have heq3 : ((m + 1 : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8) +
          ((h - (m + 1) : ℕ) : ℝ) * ((2 ^ r : ℝ) / 8) = (h : ℝ) * ((2 ^ r : ℝ) / 8) := by
        rw [← add_mul, hsum_h]
      linarith
    calc (2 ^ r : ℝ) / 8
        = (h : ℝ)⁻¹ * ((h : ℝ) * ((2 ^ r : ℝ) / 8)) := by field_simp
      _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n 0 :=
          mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hh_pos.le)
  · -- For `r ∈ {1, 2}`, every `n < h` satisfies `n ≤ m`, so Case 1 applies to all shells.
    have hall : ∀ n ∈ Finset.range h, (2 ^ r : ℝ) / 8 ≤ shellExpX r h n 0 := by
      intro n hn
      have hnlt : n < h := Finset.mem_range.mp hn
      have hnm : n ≤ m := by omega
      have h1 := hshell_c1 n hnlt hnm
      have hpos : (0 : ℝ) ≤ (2 ^ r : ℝ) := by positivity
      linarith
    have hsum := Finset.sum_le_sum hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc (2 ^ r : ℝ) / 8
        = (h : ℝ)⁻¹ * ((h : ℝ) * ((2 ^ r : ℝ) / 8)) := by field_simp
      _ ≤ (h : ℝ)⁻¹ * ∑ n ∈ Finset.range h, shellExpX r h n 0 :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh_pos.le)

/-- **Lemma 5.3** (`lem:marginal-lbs`, `main.tex:927-935`): combined marginal lower bounds on
`E[X_j]` for all four regimes (i)–(iv). -/
theorem marginal_lbs {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) :
    (∀ j, 1 ≤ j → j ≤ maxExp r h - 2 ^ (r - 1) →
        (2 ^ r : ℝ) / (4 * (h : ℝ)) ≤ marginalExpX r h (by omega) j) ∧
      (∀ j, 1 ≤ j → maxExp r h - 2 ^ (r - 1) < j → j < maxExp r h + 1 →
        ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / (2 * (h : ℝ)) ≤
          marginalExpX r h (by omega) j) ∧
      3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ)) ≤
        marginalExpX r h (by omega) (maxExp r h + 1) ∧
      (2 ^ r : ℝ) / 8 ≤ marginalExpX r h (by omega) 0 :=
  ⟨fun _ hj1 hj2 ↦ marginal_lb_small hr hh hm hj1 hj2,
    fun _ hj1 hj2 hj3 ↦ marginal_lb_mid hr hh hm hj1 hj2 hj3,
    marginal_lb_max hr hh hm,
    marginal_lb_zero hr hh hm⟩

end Papers.arxiv_2204_10611

end
