module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks and Dean C. Wills,
   "Sums of k-bonacci Numbers", arXiv:2208.01224 (2022-08-02),
   https://arxiv.org/abs/2208.01224 (DOI: https://doi.org/10.1080/00150517.2023.12427409).
   Original paper copyright (c) 2022 Harold R. Parks and Dean C. Wills, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2208_01224.LongTileShift

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Partial Sums and Closed Forms for k-Bonacci Numbers

This module formalizes the alternating binomial-coefficient closed form for partial sums of
$k$-bonacci numbers $\sum_{i=0}^n f_i^{(k)}$ via inclusion-exclusion on ruler hash marks, its
extended upper-limit variant up to $\lfloor n/k \rfloor$, the resulting closed form for individual
$k$-bonacci numbers $f_n^{(k)}$, and concrete numerical witnesses.

## Main declarations

- `Papers.arxiv_2208_01224.sum_kbonacci_eq_two_pow_of_le`: for $k \ge 1$ and $n \le k$,
  $\sum_{i=0}^n f_i^{(k)} = 2^n$.
- `Papers.arxiv_2208_01224.sum_kbonacci_eq`: for all $k \ge 1$ and $n \in \mathbb{N}$,
  $\sum_{i=0}^n f_i^{(k)} = \sum_{j=0}^{\lfloor n/(k+1) \rfloor} (-1)^j \binom{n-jk}{j}
  2^{n-j(k+1)}$.
- `Papers.arxiv_2208_01224.sum_kbonacci_eq_of_le_div`: extended upper-limit form over
  $\mathbb{Q}$ for $k \ge 1$ and $\lfloor n/(k+1) \rfloor \le m \le \lfloor n/k \rfloor$.
- `Papers.arxiv_2208_01224.kbonacci_eq_sum_ratio`: closed form for individual $k$-bonacci
  numbers $f_n^{(k)}$ for $k \ge 1$ and $n \ge 0$.
- `Papers.arxiv_2208_01224.sum_kbonacci_sub_Icc_one_ne`,
  `Papers.arxiv_2208_01224.kbonacci_eq_sum_sub_sum`: witness for the proof-step lower-limit
  misprint ($i = 1$ vs. $i = 0$) and its repaired partial-sum difference identity.
- `Papers.arxiv_2208_01224.sum_kbonacci_three_eleven`,
  `Papers.arxiv_2208_01224.kbonacci_three_eleven`,
  `Papers.arxiv_2208_01224.sum_kbonacci_one_two_extended`: concrete numerical witnesses for
  $k = 3, n = 11$ and the extended sum at $k = 1, n = 2, m = 2$.

## Source correspondence

- `K-Nacci-2021-FQR3b-preprint.tex`:
  -  (Section 1, lines 156–159) and  (Section 2,
    Theorem, lines 343–533): `Papers.arxiv_2208_01224.sum_kbonacci_eq_two_pow_of_le`,
    `Papers.arxiv_2208_01224.sum_kbonacci_eq`.
  -  (Section 3, Corollary, lines 537–560):
    `Papers.arxiv_2208_01224.sum_kbonacci_eq_of_le_div`.
  -  and  (Section 3, Corollary, lines 566–644):
    `Papers.arxiv_2208_01224.kbonacci_eq_sum_ratio`.
  - Section 3, Corollary proof (line 595):
    `Papers.arxiv_2208_01224.sum_kbonacci_sub_Icc_one_ne`,
    `Papers.arxiv_2208_01224.kbonacci_eq_sum_sub_sum`.

## Formalization Notes

- In `K-Nacci-2021-FQR3b-preprint.tex` (Section 3, line 595,
  in the proof of Corollary ), the second sum is written as
  $\sum_{i=1}^{n-1} f_i^{(k)}$ with lower limit $i = 1$ instead of $i = 0$; this leaves the
  difference off by $f_0^{(k)} = 1$ (`Papers.arxiv_2208_01224.sum_kbonacci_sub_Icc_one_ne`).
  The proof immediately applies  with $i = 0$
  (`Papers.arxiv_2208_01224.kbonacci_eq_sum_sub_sum`), and all theorem and corollary statements
  hold verbatim.
-/

public section

namespace Papers.arxiv_2208_01224

open scoped Finset

/-! ### Partial sums of k-bonacci numbers -/

/-- When $k \ge 1$ and $n \le k$, the partial sum $\sum_{i=0}^n f_i^{(k)}$ equals $2^n$. -/
theorem sum_kbonacci_eq_two_pow_of_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (h : n ≤ k) :
    ∑ i ∈ Finset.range (n + 1), kbonacci k (i : ℤ) = 2 ^ n := by
  rw [← card_boundedTilingsLe hk, boundedTilingsLe_eq_univ_of_le h, Finset.card_univ,
    card_rulerTiling]

/-- For all $k \ge 1$ and $n \in \mathbb{N}$, the partial sum $\sum_{i=0}^n f_i^{(k)}$ equals
$\sum_{j=0}^{\lfloor n/(k+1) \rfloor} (-1)^j \binom{n - jk}{j} 2^{n - j(k+1)}$. -/
theorem sum_kbonacci_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), kbonacci k (i : ℤ) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (n / (k + 1) + 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose i : ℤ) * (2 : ℤ) ^ (n - i * (k + 1)) := by
  rw [← card_boundedTilingsLe hk, boundedTilingsLe_eq_inf_compl,
    Finset.inclusion_exclusion_card_inf_compl]
  have hsplit :
      ∑ t ∈ (Finset.Icc 1 n).powerset, (-1 : ℤ) ^ #t * #(t.inf (longTileSet k n)) =
        ∑ i ∈ Finset.range (n + 1),
          ∑ J ∈ (Finset.Icc 1 n).powersetCard i,
            (-1 : ℤ) ^ #J * #(J.inf (longTileSet k n)) := by
    have hcard_Icc : #(Finset.Icc 1 n) = n := by
      rw [Nat.card_Icc]
      exact Nat.add_sub_cancel n 1
    rw [Finset.powerset_card_disjiUnion, hcard_Icc]
    exact Finset.sum_disjiUnion _ _ _
  rw [hsplit]
  have hinner :
      ∑ i ∈ Finset.range (n + 1),
          ∑ J ∈ (Finset.Icc 1 n).powersetCard i,
            (-1 : ℤ) ^ #J * #(J.inf (longTileSet k n)) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ i * ((n - i * k).choose i : ℤ) * (2 : ℤ) ^ (n - i * (k + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard_eq :
        ∑ J ∈ (Finset.Icc 1 n).powersetCard i, (-1 : ℤ) ^ #J * #(J.inf (longTileSet k n)) =
          ∑ J ∈ (Finset.Icc 1 n).powersetCard i,
            (-1 : ℤ) ^ i * #(J.inf (longTileSet k n)) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [(Finset.mem_powersetCard.mp hJ).2]
    rw [hcard_eq, ← Finset.mul_sum, ← Nat.cast_sum, sum_powersetCard_inf_longTileSet]
    push_cast
    ring
  rw [hinner]
  have hsub : Finset.range (n / (k + 1) + 1) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.succ_le_succ (Nat.div_le_self n (k + 1)))
  rw [← Finset.sum_subset hsub]
  intro i _ hni
  simp only [Finset.mem_range, not_lt] at hni
  have hmul : n < i * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hni
  have hlt : n - i * k < i := by
    have hi_pos : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hni
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-! ### Corollaries: extended summation limits and closed form for $f_n^{(k)}$ -/

/-- Extended alternating-sum formula over $\mathbb{Q}$ for $k \ge 1$ and any upper summation
limit $m$ satisfying $\lfloor n/(k+1) \rfloor \le m \le \lfloor n/k \rfloor$. -/
theorem sum_kbonacci_eq_of_le_div {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (hm_lo : n / (k + 1) ≤ m) (hm_hi : m ≤ n / k) :
    ((∑ i ∈ Finset.range (n + 1), kbonacci k (i : ℤ) : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ j * ((n - j * k).choose j : ℚ) *
          (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1)) := by
  have hmain :
      ((∑ i ∈ Finset.range (n + 1), kbonacci k (i : ℤ) : ℕ) : ℚ) =
        ∑ i ∈ Finset.range (n / (k + 1) + 1),
          (-1 : ℚ) ^ i * ((n - i * k).choose i : ℚ) * (2 : ℚ) ^ (n - i * (k + 1)) := by
    exact_mod_cast sum_kbonacci_eq hk n
  rw [hmain]
  have htrunc :
      ∑ j ∈ Finset.range (n / (k + 1) + 1),
          (-1 : ℚ) ^ j * ((n - j * k).choose j : ℚ) * (2 : ℚ) ^ (n - j * (k + 1)) =
        ∑ j ∈ Finset.range (n / (k + 1) + 1),
          (-1 : ℚ) ^ j * ((n - j * k).choose j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n / (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_mul : j * (k + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hj_le
    have hexp :
        ((n - j * (k + 1) : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) := by
      rw [Int.ofNat_sub hj_mul]
      push_cast
      rfl
    rw [← hexp, zpow_natCast]
  rw [htrunc]
  have hsub : Finset.range (n / (k + 1) + 1) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    exact lt_of_lt_of_le hj (Nat.succ_le_succ hm_lo)
  refine Finset.sum_subset hsub fun j hj hnj ↦ ?_
  simp only [Finset.mem_range, not_lt] at hj hnj
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
  have hj_div : j ≤ n / k := le_trans hj_le hm_hi
  have hjk : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hj_div
  have hlt_mul : n < j * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hnj
  have hmul_comm : j * (k + 1) = j + j * k := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hlt : n - j * k < j :=
    Nat.lt_of_add_lt_add_right (hmul_comm ▸ (Nat.sub_add_cancel hjk).symm ▸ hlt_mul)
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Closed-form expression for the $k$-bonacci number $f_n^{(k)}$ ($k \ge 1$, $n \ge 0$) in
terms of binomial coefficients and powers of $2$. -/
theorem kbonacci_eq_sum_ratio {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((kbonacci k (n : ℤ) : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (n / (k + 1) + 1),
        (-1 : ℚ) ^ j *
          ((((n - j * k : ℕ) : ℚ) + (j : ℚ) + if n = 0 then 1 else 0) /
            (2 * ((n - j * k : ℕ) : ℚ) + if n = 0 then 1 else 0)) *
          ((n - j * k).choose j : ℚ) * (2 : ℚ) ^ (n - j * (k + 1)) := by
  rcases n with _ | m
  · simp [Nat.zero_div, kbonacci_zero hk]
  · set q := (m + 1) / (k + 1)
    have hdiff :
        ((kbonacci k ((m + 1 : ℕ) : ℤ) : ℕ) : ℚ) =
          ((∑ i ∈ Finset.range (m + 2), kbonacci k (i : ℤ) : ℕ) : ℚ) -
            ((∑ i ∈ Finset.range (m + 1), kbonacci k (i : ℤ) : ℕ) : ℚ) := by
      have hsum :
          ∑ i ∈ Finset.range (m + 2), kbonacci k (i : ℤ) =
            ∑ i ∈ Finset.range (m + 1), kbonacci k (i : ℤ) + kbonacci k ((m + 1 : ℕ) : ℤ) :=
        Finset.sum_range_succ (fun i ↦ kbonacci k (i : ℤ)) (m + 1)
      have hsum_q :
          ((∑ i ∈ Finset.range (m + 2), kbonacci k (i : ℤ) : ℕ) : ℚ) =
            ((∑ i ∈ Finset.range (m + 1), kbonacci k (i : ℤ) : ℕ) : ℚ) +
              ((kbonacci k ((m + 1 : ℕ) : ℤ) : ℕ) : ℚ) := by
        exact_mod_cast hsum
      exact eq_sub_iff_add_eq'.mpr hsum_q.symm
    have hq_lo : m / (k + 1) ≤ q := Nat.div_le_div_right (Nat.le_succ m)
    have hq_hi : q ≤ m / k := by
      by_cases hq0 : q = 0
      · rw [hq0]
        exact Nat.zero_le _
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hq_mul : q * (k + 1) ≤ m + 1 := Nat.div_mul_le_self (m + 1) (k + 1)
        have hq_add : q * k + q ≤ m + 1 := by
          simpa [Nat.mul_add, Nat.mul_one] using hq_mul
        have hqm : q * k ≤ m := by omega
        exact (Nat.le_div_iff_mul_le hk).mpr hqm
    have h1 :
        ((∑ i ∈ Finset.range (m + 2), kbonacci k (i : ℤ) : ℕ) : ℚ) =
          ∑ j ∈ Finset.range (q + 1),
            (-1 : ℚ) ^ j * ((m + 1 - j * k).choose j : ℚ) *
              (2 : ℚ) ^ (m + 1 - j * (k + 1)) := by
      exact_mod_cast sum_kbonacci_eq hk (m + 1)
    have h2 := sum_kbonacci_eq_of_le_div hk hq_lo hq_hi
    rw [hdiff, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_mul : j * (k + 1) ≤ m + 1 :=
      le_trans (Nat.mul_le_mul_right (k + 1) hj_le) (Nat.div_mul_le_self (m + 1) (k + 1))
    have hj_add : j * k + j ≤ m + 1 := by
      simpa [Nat.mul_add, Nat.mul_one] using hj_mul
    set a := m + 1 - j * k
    have ha_pos : 1 ≤ a := by
      by_cases hj0 : j = 0
      · simp [a, hj0]
      · omega
    have hj_le_a : j ≤ a := by omega
    have hjk_le_m : j * k ≤ m := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · omega
    have hm_sub : m - j * k = a - 1 := by omega
    have hchoose_nat : (a - 1).choose j * a = a.choose j * (a - j) := by
      have hc := Nat.choose_mul_succ_eq (a - 1) j
      have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha_pos
      simpa [ha_eq] using hc
    have hchoose_q := congrArg (Nat.cast (R := ℚ)) hchoose_nat
    push_cast [hj_le_a] at hchoose_q
    have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose_div :
        ((m - j * k).choose j : ℚ) =
          (a.choose j : ℚ) * ((a : ℚ) - (j : ℚ)) / (a : ℚ) := by
      rw [hm_sub]
      field_simp [ha_ne]
      exact hchoose_q
    have hexp :
        (m : ℤ) - (j : ℤ) * ((k : ℤ) + 1) = ((m + 1 - j * (k + 1) : ℕ) : ℤ) - 1 := by
      rw [Int.ofNat_sub hj_mul]
      push_cast
      ring
    have hzpow :
        (2 : ℚ) ^ ((m : ℤ) - (j : ℤ) * ((k : ℤ) + 1)) =
          (2 : ℚ) ^ (m + 1 - j * (k + 1)) * (2 : ℚ)⁻¹ := by
      rw [hexp, zpow_sub_one₀ (by norm_num), zpow_natCast]
    rw [hchoose_div, hzpow]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    change (-1 : ℚ) ^ j * (a.choose j : ℚ) * (2 : ℚ) ^ (m + 1 - j * (k + 1)) -
        (-1 : ℚ) ^ j * ((a.choose j : ℚ) * ((a : ℚ) - (j : ℚ)) / (a : ℚ)) *
          ((2 : ℚ) ^ (m + 1 - j * (k + 1)) * (2 : ℚ)⁻¹) =
      (-1 : ℚ) ^ j * (((a : ℚ) + (j : ℚ)) / (2 * (a : ℚ))) * (a.choose j : ℚ) *
        (2 : ℚ) ^ (m + 1 - j * (k + 1))
    field_simp [ha_ne]
    ring

/-! ### Proof-step lower-limit witness and repair -/

private lemma sum_kbonacci_Icc_zero_succ (k m : ℕ) :
    ∑ i ∈ Finset.Icc 0 ((m + 1 : ℕ) : ℤ), kbonacci k i =
      ∑ i ∈ Finset.Icc 0 (m : ℤ), kbonacci k i + kbonacci k ((m + 1 : ℕ) : ℤ) := by
  have hIcc :
      Finset.Icc 0 ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc 0 (m : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc 0 (m : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, add_comm]

/-- Repaired partial-sum difference identity for $n \ge 1$: $f_n^{(k)}$ equals
$\sum_{i=0}^n f_i^{(k)} - \sum_{i=0}^{n-1} f_i^{(k)}$. -/
theorem kbonacci_eq_sum_sub_sum {k n : ℕ} (hn : 1 ≤ n) :
    (kbonacci k (n : ℤ) : ℤ) =
      (∑ i ∈ Finset.Icc 0 (n : ℤ), kbonacci k i : ℕ) -
        (∑ i ∈ Finset.Icc 0 ((n : ℤ) - 1), kbonacci k i : ℕ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  subst hm
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by
    push_cast
    ring
  rw [hsub, sum_kbonacci_Icc_zero_succ]
  push_cast
  ring

/-- Witness for the lower-limit misprint in the source proof of the closed form for $f_n^{(k)}$:
subtracting the partial sum starting at $i = 1$ from $\sum_{i=0}^n f_i^{(k)}$ yields
$f_n^{(k)} + 1$ rather than $f_n^{(k)}$ for every $k \ge 1$ and $n \ge 1$. -/
theorem sum_kbonacci_sub_Icc_one_ne {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i ∈ Finset.Icc 0 (n : ℤ), kbonacci k i : ℕ) : ℤ) -
      (∑ i ∈ Finset.Icc 1 ((n : ℤ) - 1), kbonacci k i : ℕ) ≠
    kbonacci k (n : ℤ) := by
  have hIcc :
      Finset.Icc 0 ((n : ℤ) - 1) = insert 0 (Finset.Icc 1 ((n : ℤ) - 1)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℤ) ∉ Finset.Icc 1 ((n : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsplit :
      ∑ i ∈ Finset.Icc 0 ((n : ℤ) - 1), kbonacci k i =
        1 + ∑ i ∈ Finset.Icc 1 ((n : ℤ) - 1), kbonacci k i := by
    rw [hIcc, Finset.sum_insert hnot, kbonacci_zero hk]
  have hrep := kbonacci_eq_sum_sub_sum (k := k) hn
  omega

/-! ### Concrete numerical witnesses -/

/-- Concrete partial sum for $k = 3$ and $n = 11$: $\sum_{i=0}^{11} f_i^{(3)} = 1104$. -/
theorem sum_kbonacci_three_eleven :
    ∑ i ∈ Finset.range 12, kbonacci 3 (i : ℤ) = 1104 := by
  have h := sum_kbonacci_eq (by decide : 1 ≤ 3) 11
  have hchoose : Nat.choose 5 2 = 10 := by decide
  have hrhs :
      ∑ i ∈ Finset.range (11 / (3 + 1) + 1),
        (-1 : ℤ) ^ i * ((11 - i * 3).choose i : ℤ) * (2 : ℤ) ^ (11 - i * (3 + 1)) = 1104 := by
    norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, hchoose]
  exact Int.ofNat.inj (h.trans hrhs)

/-- Concrete $k$-bonacci value for $k = 3$ and $n = 11$: $f_{11}^{(3)} = 504$. -/
theorem kbonacci_three_eleven : kbonacci 3 11 = 504 := by
  have h := kbonacci_eq_sum_ratio (by decide : 1 ≤ 3) 11
  have hchoose : Nat.choose 5 2 = 10 := by decide
  have hrhs :
      ∑ j ∈ Finset.range (11 / (3 + 1) + 1),
        (-1 : ℚ) ^ j *
          ((((11 - j * 3 : ℕ) : ℚ) + (j : ℚ) + if 11 = 0 then 1 else 0) /
            (2 * ((11 - j * 3 : ℕ) : ℚ) + if 11 = 0 then 1 else 0)) *
          ((11 - j * 3).choose j : ℚ) * (2 : ℚ) ^ (11 - j * (3 + 1)) = 504 := by
    norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, hchoose]
  exact Nat.cast_injective (h.trans hrhs)

/-- Concrete instantiation of the extended partial-sum formula at $k = 1$, $n = 2$, $m = 2$,
displaying the vanishing $j = 2$ summand with negative exponent $2 - 2 \cdot 2 = -2$ and
$\binom{0}{2} = 0$, alongside the total sum $3$. -/
theorem sum_kbonacci_one_two_extended :
    ((∑ i ∈ Finset.range 3, kbonacci 1 (i : ℤ) : ℕ) : ℚ) =
        ∑ j ∈ Finset.range 3,
          (-1 : ℚ) ^ j * ((2 - j * 1).choose j : ℚ) *
            (2 : ℚ) ^ ((2 : ℤ) - (j : ℤ) * ((1 : ℤ) + 1)) ∧
      (-1 : ℚ) ^ 2 * ((2 - 2 * 1).choose 2 : ℚ) *
        (2 : ℚ) ^ ((2 : ℤ) - (2 : ℤ) * ((1 : ℤ) + 1)) = 0 ∧
      ∑ i ∈ Finset.range 3, kbonacci 1 (i : ℤ) = 3 := by
  refine ⟨sum_kbonacci_eq_of_le_div le_rfl (by decide) (by decide), ?_, ?_⟩
  · norm_num
  · simp

end Papers.arxiv_2208_01224
