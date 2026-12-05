module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00066.PartitionCombinatorics

/-!
# Combinatorial Degree and Valuation Statistics for Triangular Jordan Types

This module formalizes the partition statistics `degPStat`, `eStat`, `dStat`, and `degRStat`,
their corner-erasure recurrences, and the repaired Eq. `(7)` transition identities used across
Sections 3–5 of `main.tex` (`arXiv:2204.00066v1`).

## Main declarations

- `degPStat`, `degPStat_def`, `degPStat_add_sum_choose`, `degPStat_eq_choose_sub`,
  `degPStat_erasePartition`.
- `eStat`, `eStat_def`, `eStat_erasePartition_of_zero`, `eStat_erasePartition_of_pos`.
- `dStat`, `dStat_def`, `card_parts_choose_add_sum_colLen_mul_le`,
  `colLen_pred_add_colLen_succ_le`, `card_parts_pred_add_colLen_one_le`,
  `dStat_erasePartition_of_pos`, `dStat_erasePartition_of_zero`,
  `intCast_dStat_erasePartition_of_pos`, `intCast_dStat_erasePartition_of_zero`,
  `dStat_erasePartition_eq_sub_of_pos`, `dStat_erasePartition_eq_sub_of_zero`.
- `degRStat`, `degRStat_def`, `sum_colLen_succ_choose_le`,
  `degPStat_eq_dStat_add_eStat_add_degRStat`, `degRStat_erasePartition_of_pos`,
  `degRStat_erasePartition_of_zero`.
- `erratum_eq7_printed_three_one`, `erratum_eq7_case1_guard`.

## Source correspondence

Source file: `main.tex` (`arXiv:2204.00066v1`):

- Section 3: Eq. `(5)` degree statistic (`degPStat`, `degPStat_erasePartition`)
  and valuation statistic (`eStat`, `eStat_erasePartition_of_zero`, `eStat_erasePartition_of_pos`).
- Section 4: Eqs. `(6)`–`(7)` (repaired, `dStat`,
  `dStat_erasePartition_of_pos`, `dStat_erasePartition_of_zero`).
- Section 5: Eq. `(8)` (`degRStat`,
  `degPStat_eq_dStat_add_eStat_add_degRStat`, `degRStat_erasePartition_of_pos`,
  `degRStat_erasePartition_of_zero`).

## Formalization Notes

One statement discrepancy in Section 4 of `main.tex` is
documented and witnessed here:

- **Eq. (7), line 386**: the third case ($i'_s = 1$) prints $(N' - 1)$ instead of $(N - 1)$,
  and the first case ($j = 1$) omits the guard $i'_1 > 1$ needed when $\lambda = 1^n$.
  Witnessed by `erratum_eq7_printed_three_one` and `erratum_eq7_case1_guard`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

private theorem isCorner_of_list {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hl : (↑l : Multiset ℕ).sum = n) (i j : ℕ)
    (hcheck : i + 1 = (l.filter (j < ·)).length ∧ (l.filter (j + 1 < ·)).length ≤ i) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums n ↑l hl)).IsCorner (i, j) := by
  have hparts : (Nat.Partition.ofSums n ↑l hl).parts = ↑l := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')
  have hcol : ∀ k, colLen (Nat.Partition.ofSums n ↑l hl) k = (l.filter (k < ·)).length := by
    intro k; rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts]; simp
  rw [isCorner_iff_colLen, hcol, hcol]; dsimp only; omega

/-! ### Section 5: Combinatorial Statistics for Sections 3–5 -/

section Stats

private theorem choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem choose_two_eq_pred {k : ℕ} (hk : 0 < k) :
    k.choose 2 = (k - 1).choose 2 + (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using choose_two_succ k

private theorem two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [choose_two_succ]; linarith

/-- Combinatorial degree formula $\sum_{i < j} \lambda'_i \lambda'_j$ (Eq. (5)). -/
def degPStat {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ i ∈ Finset.range lam.largestPart,
    ∑ j ∈ Finset.range lam.largestPart, if i < j then colLen lam i * colLen lam j else 0

/-- Definitional unfolding of `degPStat`. -/
theorem degPStat_def {n : ℕ} (lam : n.Partition) :
    degPStat lam =
      ∑ i ∈ Finset.range lam.largestPart,
        ∑ j ∈ Finset.range lam.largestPart,
          if i < j then colLen lam i * colLen lam j else 0 := rfl

private theorem degPStat_eq_range {n : ℕ} (lam : n.Partition) {M : ℕ} (hM : lam.largestPart ≤ M) :
    degPStat lam = ∑ i ∈ Finset.range M,
      ∑ j ∈ Finset.range M, if i < j then colLen lam i * colLen lam j else 0 := by
  rw [degPStat_def, ← Finset.sum_subset (Finset.range_subset_range.mpr hM) fun i _ hi ↦ by
    rw [Finset.mem_range, not_lt] at hi; simp [colLen_eq_zero_of_le lam hi]]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset (Finset.range_subset_range.mpr hM) ?_
  intro j _ hj; rw [Finset.mem_range, not_lt] at hj; simp [colLen_eq_zero_of_le lam hj]

private theorem degPStat_add_sum_choose_of_le {n : ℕ} (lam : n.Partition) {M : ℕ}
    (hM : lam.largestPart ≤ M) :
    degPStat lam + ∑ i ∈ Finset.range M, (colLen lam i).choose 2 = n.choose 2 := by
  have hsum : ∑ i ∈ Finset.range M, colLen lam i = n := sum_colLen_of_le lam hM
  have hsq : n * n = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, colLen lam i * colLen lam j := by
    calc n * n = (∑ i ∈ Finset.range M, colLen lam i) * (∑ j ∈ Finset.range M, colLen lam j) :=
          by rw [hsum]
      _ = _ := Finset.sum_mul_sum _ _ _ _
  have hdiag : (∑ i ∈ Finset.range M, colLen lam i * colLen lam i) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if i = j then colLen lam i * colLen lam j else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hsplit :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, colLen lam i * colLen lam j) =
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          if i < j then colLen lam i * colLen lam j else 0) +
        (∑ i ∈ Finset.range M, colLen lam i * colLen lam i) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          if j < i then colLen lam i * colLen lam j else 0) := by
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hupper : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if j < i then colLen lam i * colLen lam j else 0) = degPStat lam := by
    rw [degPStat_eq_range lam hM, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hdiag2 : (∑ i ∈ Finset.range M, colLen lam i * colLen lam i) =
      2 * ∑ i ∈ Finset.range M, (colLen lam i).choose 2 + n := by
    simp_rw [← two_mul_choose_two_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have h2 := hsq.trans hsplit
  rw [← degPStat_eq_range lam hM, hupper, hdiag2, ← two_mul_choose_two_add n] at h2; omega

/-- Subtraction-free binomial identity for `degPStat`:
$\sum_{i < j} \lambda'_i \lambda'_j + \sum_i \binom{\lambda'_i}{2} = \binom{n}{2}$. -/
theorem degPStat_add_sum_choose {n : ℕ} (lam : n.Partition) :
    degPStat lam + ∑ i ∈ Finset.range lam.largestPart, (colLen lam i).choose 2 = n.choose 2 :=
  degPStat_add_sum_choose_of_le lam le_rfl

/-- Binomial-difference formula $\deg P_\lambda = \binom{n}{2} - \sum_i \binom{\lambda'_i}{2}$. -/
theorem degPStat_eq_choose_sub {n : ℕ} (lam : n.Partition) :
    degPStat lam = n.choose 2 - ∑ i ∈ Finset.range lam.largestPart, (colLen lam i).choose 2 := by
  have := degPStat_add_sum_choose lam; omega

private theorem largestPart_erasePartition_le {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    hc.erasePartition.largestPart ≤ lam.largestPart := by
  by_contra! hgt
  have hpos := (colLen_pos_iff _ lam.largestPart).mpr hgt; rw [colLen_erasePartition hc] at hpos
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hzero := colLen_eq_zero_of_le lam (le_refl lam.largestPart); split_ifs at hpos <;> omega

/-- Corner recurrence for `degPStat`:
$\deg P_\lambda = \deg P_{\lambda \downarrow_c} + (n + 1 - \lambda'_{c.2+1})$. -/
theorem degPStat_erasePartition {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    degPStat hc.erasePartition + (n + 1 - colLen lam c.2) = degPStat lam := by
  have hcol_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hc2_lt : c.2 < lam.largestPart := (colLen_pos_iff lam c.2).mp hcol_pos
  have hlam := degPStat_add_sum_choose_of_le lam (le_refl lam.largestPart)
  have hmu := degPStat_add_sum_choose_of_le hc.erasePartition (largestPart_erasePartition_le hc)
  have hcol_le : colLen lam c.2 ≤ n + 1 := colLen_le_n lam c.2
  have hdiff : ∑ i ∈ Finset.range lam.largestPart, (colLen lam i).choose 2 =
      (∑ i ∈ Finset.range lam.largestPart, (colLen hc.erasePartition i).choose 2) +
        (colLen lam c.2 - 1) := by
    rw [← Finset.add_sum_erase (Finset.range lam.largestPart) (fun i ↦ (colLen lam i).choose 2)
        (Finset.mem_range.mpr hc2_lt),
      ← Finset.add_sum_erase (Finset.range lam.largestPart)
        (fun i ↦ (colLen hc.erasePartition i).choose 2) (Finset.mem_range.mpr hc2_lt)]
    have hrest : ∑ i ∈ (Finset.range lam.largestPart).erase c.2,
          (colLen hc.erasePartition i).choose 2 =
        ∑ i ∈ (Finset.range lam.largestPart).erase c.2, (colLen lam i).choose 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [colLen_erasePartition hc, ite_eq_right (Ne.symm (Finset.mem_erase.mp hi).1)]
    rw [hrest, colLen_erasePartition hc, ite_eq_left rfl, choose_two_eq_pred hcol_pos]; omega
  rw [choose_two_succ] at hlam; omega

/-- The $(q - 1)$-exponent $e(\lambda) = n(\lambda) - N(\lambda)$. -/
def eStat {n : ℕ} (lam : n.Partition) : ℕ := n - lam.parts.card

/-- Definitional unfolding of `eStat`. -/
theorem eStat_def {n : ℕ} (lam : n.Partition) : eStat lam = n - lam.parts.card := rfl

/-- Corner erasure when `c.2 = 0` preserves `eStat`. -/
theorem eStat_erasePartition_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    eStat hc.erasePartition = eStat lam := by
  rw [eStat_def, eStat_def, ← colLen_zero, ← colLen_zero, colLen_erasePartition hc, hc2,
    ite_eq_left rfl, colLen_zero]
  have hpos : 0 < lam.parts.card := by
    rw [← colLen_zero]; have := ((isCorner_iff_colLen lam c).mp hc).1; simpa [hc2] using this
  have hle := lam.card_parts_le; omega

/-- Corner erasure when `0 < c.2` decreases `eStat` by `1`. -/
theorem eStat_erasePartition_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    eStat hc.erasePartition + 1 = eStat lam := by
  rw [eStat_def, eStat_def, ← colLen_zero, ← colLen_zero, colLen_erasePartition hc,
    ite_eq_right hc2.ne', colLen_zero]
  have hcpos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hc2_lt : c.2 < lam.largestPart := (colLen_pos_iff lam c.2).mp hcpos
  have hge : colLen lam 0 + colLen lam c.2 ≤ n + 1 := by
    calc colLen lam 0 + colLen lam c.2
        = ∑ x ∈ ({0, c.2} : Finset ℕ), colLen lam x := (Finset.sum_pair (ne_of_lt hc2)).symm
      _ ≤ ∑ j ∈ Finset.range lam.largestPart, colLen lam j :=
          Finset.sum_le_sum_of_subset fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      _ = n + 1 := sum_colLen lam
  have hN_le := lam.card_parts_le; rw [colLen_zero] at hge; omega

/-- Combinatorial formula for the $q$-valuation exponent $d(\lambda)$ (Eq. (6)):
$\binom{n}{2} - \binom{N}{2} - \sum_{i=1}^{N'-1} \lambda'_i \lambda'_{i+1}$. -/
def dStat {n : ℕ} (lam : n.Partition) : ℕ :=
  n.choose 2 - lam.parts.card.choose 2 -
    ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1)

/-- Definitional unfolding of `dStat`. -/
theorem dStat_def {n : ℕ} (lam : n.Partition) :
    dStat lam = n.choose 2 - lam.parts.card.choose 2 -
      ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) := rfl

private theorem sum_colLen_adj_eq_of_le {n : ℕ} (lam : n.Partition) {K : ℕ}
    (hK : lam.largestPart - 1 ≤ K) :
    ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) =
      ∑ i ∈ Finset.range K, colLen lam i * colLen lam (i + 1) := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr hK) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [colLen_eq_zero_of_le lam (j := i + 1) (by omega), mul_zero]

/-- Subtraction-free nonnegativity bound for `dStat`:
$\binom{N}{2} + \sum_{i=1}^{N'-1} \lambda'_i \lambda'_{i+1} \le \binom{n}{2}$. -/
theorem card_parts_choose_add_sum_colLen_mul_le {n : ℕ} (lam : n.Partition) :
    lam.parts.card.choose 2 +
      ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) ≤ n.choose 2 := by
  rcases Nat.eq_zero_or_pos lam.largestPart with h0 | hpos
  · have hn0 : n = 0 := by simpa [h0] using (sum_colLen lam).symm
    subst hn0; simp
  · have hdeg := degPStat_add_sum_choose lam
    have hch : lam.parts.card.choose 2 ≤
        ∑ i ∈ Finset.range lam.largestPart, (colLen lam i).choose 2 := by
      rw [← colLen_zero]; exact Finset.single_le_sum (f := fun i ↦ (colLen lam i).choose 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hpos)
    have hadj : ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) ≤
        degPStat lam := by
      rw [degPStat_def]
      calc ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1)
          ≤ ∑ i ∈ Finset.range (lam.largestPart - 1), ∑ j ∈ Finset.range lam.largestPart,
              if i < j then colLen lam i * colLen lam j else 0 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.mp hi
            have hmem : i + 1 ∈ Finset.range lam.largestPart := Finset.mem_range.mpr (by omega)
            have hsing : (if i < i + 1 then colLen lam i * colLen lam (i + 1) else 0) ≤
                ∑ j ∈ Finset.range lam.largestPart,
                  if i < j then colLen lam i * colLen lam j else 0 :=
              Finset.single_le_sum (f := fun j ↦ if i < j then colLen lam i * colLen lam j else 0)
                (fun _ _ ↦ Nat.zero_le _) hmem
            rwa [ite_eq_left (Nat.lt_succ_self i)] at hsing
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.sub_le _ _))
    omega

/-- When `0 < c.2`, $\lambda'_{c.2} + \lambda'_{c.2+2} \le n$. -/
theorem colLen_pred_add_colLen_succ_le {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    colLen lam (c.2 - 1) + colLen lam (c.2 + 1) ≤ n := by
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hsum := sum_colLen_of_le lam (le_max_left lam.largestPart (c.2 + 2))
  have hsub : ({c.2 - 1, c.2, c.2 + 1} : Finset ℕ) ⊆
      Finset.range (max lam.largestPart (c.2 + 2)) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at hle
  omega

/-- When `c.2 = 0`, $(N - 1) + \lambda'_2 \le n$. -/
theorem card_parts_pred_add_colLen_one_le {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    (lam.parts.card - 1) + colLen lam 1 ≤ n := by
  have hc_pos : 0 < lam.parts.card := by
    rw [← colLen_zero]; have := ((isCorner_iff_colLen lam c).mp hc).1; simpa [hc2] using this
  have hsum := sum_colLen_of_le lam (le_max_left lam.largestPart 2)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (max lam.largestPart 2) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
  rw [Finset.sum_pair (by omega), colLen_zero] at hle; omega

private theorem pred_mul_add {a b : ℕ} (ha : 0 < a) : (a - 1) * b + b = a * b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'; simp [Nat.succ_mul]

private theorem mul_pred_add {a b : ℕ} (hb : 0 < b) : a * (b - 1) + a = a * b := by
  rw [mul_comm, pred_mul_add hb, mul_comm]

private theorem sum_colLen_adj_erase_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) =
      (∑ i ∈ Finset.range (hc.erasePartition.largestPart - 1),
        colLen hc.erasePartition i * colLen hc.erasePartition (i + 1)) +
        colLen lam (c.2 - 1) + colLen lam (c.2 + 1) := by
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hc_lt : c.2 < lam.largestPart := (colLen_pos_iff lam c.2).mp hc_pos
  have hM' := largestPart_erasePartition_le hc
  rw [sum_colLen_adj_eq_of_le lam (K := lam.largestPart) (Nat.sub_le _ _),
    sum_colLen_adj_eq_of_le hc.erasePartition (K := lam.largestPart) (by omega)]
  have hmem1 : c.2 - 1 ∈ Finset.range lam.largestPart := Finset.mem_range.mpr (by omega)
  have hmem2 : c.2 ∈ (Finset.range lam.largestPart).erase (c.2 - 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hc_lt⟩
  rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
    ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
  have hrest : ∑ i ∈ ((Finset.range lam.largestPart).erase (c.2 - 1)).erase c.2,
        colLen hc.erasePartition i * colLen hc.erasePartition (i + 1) =
      ∑ i ∈ ((Finset.range lam.largestPart).erase (c.2 - 1)).erase c.2,
        colLen lam i * colLen lam (i + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hne2, hi'⟩ := Finset.mem_erase.mp hi; obtain ⟨hne1, _⟩ := Finset.mem_erase.mp hi'
    rw [colLen_erasePartition hc, colLen_erasePartition hc,
      ite_eq_right (Ne.symm hne2), ite_eq_right (by omega)]
  have ht1 : colLen hc.erasePartition (c.2 - 1) * colLen hc.erasePartition (c.2 - 1 + 1) =
      colLen lam (c.2 - 1) * (colLen lam c.2 - 1) := by
    rw [colLen_erasePartition hc, colLen_erasePartition hc, ite_eq_right (by omega),
      Nat.sub_add_cancel hc2, ite_eq_left rfl]
  have ht2 : colLen hc.erasePartition c.2 * colLen hc.erasePartition (c.2 + 1) =
      (colLen lam c.2 - 1) * colLen lam (c.2 + 1) := by
    rw [colLen_erasePartition hc, colLen_erasePartition hc, ite_eq_left rfl,
      ite_eq_right (by omega)]
  rw [hrest, ht1, ht2, Nat.sub_add_cancel hc2, ← mul_pred_add hc_pos, ← pred_mul_add hc_pos]; omega

private theorem sum_colLen_adj_erase_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) =
      (∑ i ∈ Finset.range (hc.erasePartition.largestPart - 1),
        colLen hc.erasePartition i * colLen hc.erasePartition (i + 1)) + colLen lam 1 := by
  have hpos_card : 0 < lam.parts.card := by
    rw [← colLen_zero]; have := ((isCorner_iff_colLen lam c).mp hc).1; simpa [hc2] using this
  have hpos_M : 0 < lam.largestPart := lam.largestPart_pos (Nat.succ_pos n)
  have hM' := largestPart_erasePartition_le hc
  rw [sum_colLen_adj_eq_of_le lam (K := lam.largestPart) (Nat.sub_le _ _),
    sum_colLen_adj_eq_of_le hc.erasePartition (K := lam.largestPart) (by omega)]
  have hmem0 : 0 ∈ Finset.range lam.largestPart := Finset.mem_range.mpr hpos_M
  rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem0]
  have hrest : ∑ i ∈ (Finset.range lam.largestPart).erase 0,
        colLen hc.erasePartition i * colLen hc.erasePartition (i + 1) =
      ∑ i ∈ (Finset.range lam.largestPart).erase 0, colLen lam i * colLen lam (i + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne := (Finset.mem_erase.mp hi).1
    rw [colLen_erasePartition hc, colLen_erasePartition hc, hc2,
      ite_eq_right (Ne.symm hne), ite_eq_right (by omega)]
  have ht0 : colLen hc.erasePartition 0 * colLen hc.erasePartition (0 + 1) =
      (lam.parts.card - 1) * colLen lam 1 := by
    rw [colLen_erasePartition hc, colLen_erasePartition hc, hc2, ite_eq_left rfl,
      ite_eq_right (by omega), colLen_zero, zero_add]
  rw [hrest, ht0, zero_add, colLen_zero, ← pred_mul_add hpos_card]; omega

/-- Repaired Eq. (7) (`0 < c.2` case):
$d(\lambda \downarrow_c) + n = d(\lambda) + \lambda'_{c.2} + \lambda'_{c.2+2}$. -/
theorem dStat_erasePartition_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    dStat hc.erasePartition + n = dStat lam + colLen lam (c.2 - 1) + colLen lam (c.2 + 1) := by
  have hb1 := card_parts_choose_add_sum_colLen_mul_le lam
  have hb2 := card_parts_choose_add_sum_colLen_mul_le hc.erasePartition
  have hadj := sum_colLen_adj_erase_pos hc hc2
  have hN : hc.erasePartition.parts.card = lam.parts.card := by
    rw [← colLen_zero, ← colLen_zero, colLen_erasePartition hc, ite_eq_right hc2.ne']
  rw [hN] at hb2; rw [choose_two_succ] at hb1; rw [dStat_def, dStat_def, hN, choose_two_succ]; omega

/-- Repaired Eq. (7) (`c.2 = 0` case, replacing printed $N' - 1$ with $N - 1$):
$d(\lambda \downarrow_c) + n = d(\lambda) + (N - 1) + \lambda'_2$. -/
theorem dStat_erasePartition_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    dStat hc.erasePartition + n = dStat lam + (lam.parts.card - 1) + colLen lam 1 := by
  have hb1 := card_parts_choose_add_sum_colLen_mul_le lam
  have hb2 := card_parts_choose_add_sum_colLen_mul_le hc.erasePartition
  have hadj := sum_colLen_adj_erase_zero hc hc2
  have hpos : 0 < lam.parts.card := by
    rw [← colLen_zero]; have := ((isCorner_iff_colLen lam c).mp hc).1; simpa [hc2] using this
  have hN : hc.erasePartition.parts.card = lam.parts.card - 1 := by
    rw [← colLen_zero, ← colLen_zero, colLen_erasePartition hc, hc2, ite_eq_left rfl]
  have hchN := choose_two_eq_pred hpos
  rw [hN] at hb2; rw [choose_two_succ] at hb1; rw [dStat_def, dStat_def, hN, choose_two_succ]; omega

/-- Integer difference form of repaired Eq. (7) for `0 < c.2`. -/
theorem intCast_dStat_erasePartition_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    (dStat hc.erasePartition : ℤ) =
      (dStat lam : ℤ) - n + colLen lam (c.2 - 1) + colLen lam (c.2 + 1) := by
  have := dStat_erasePartition_of_pos hc hc2; omega

/-- Integer difference form of repaired Eq. (7) for `c.2 = 0`. -/
theorem intCast_dStat_erasePartition_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    (dStat hc.erasePartition : ℤ) =
      (dStat lam : ℤ) - n + (lam.parts.card - 1 : ℕ) + colLen lam 1 := by
  have := dStat_erasePartition_of_zero hc hc2; omega

/-- Natural-number subtraction form of repaired Eq. (7) for `0 < c.2`. -/
theorem dStat_erasePartition_eq_sub_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    dStat hc.erasePartition = dStat lam - (n - colLen lam (c.2 - 1) - colLen lam (c.2 + 1)) := by
  have := dStat_erasePartition_of_pos hc hc2; have := colLen_pred_add_colLen_succ_le hc hc2; omega

/-- Natural-number subtraction form of repaired Eq. (7) for `c.2 = 0`. -/
theorem dStat_erasePartition_eq_sub_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    dStat hc.erasePartition = dStat lam - (n - (lam.parts.card - 1) - colLen lam 1) := by
  have := dStat_erasePartition_of_zero hc hc2
  have := card_parts_pred_add_colLen_one_le hc hc2; omega

/-- Combinatorial formula for $\deg R_\lambda$ (Eq. (8)):
$\sum_{i=1}^{N'-1} \lambda'_i \lambda'_{i+1} - \sum_{i=2}^{N'} \binom{\lambda'_i + 1}{2}$. -/
def degRStat {n : ℕ} (lam : n.Partition) : ℕ :=
  (∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1)) -
    ∑ i ∈ Finset.Ico 1 lam.largestPart, (colLen lam i + 1).choose 2

/-- Definitional unfolding of `degRStat`. -/
theorem degRStat_def {n : ℕ} (lam : n.Partition) :
    degRStat lam =
      (∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1)) -
        ∑ i ∈ Finset.Ico 1 lam.largestPart, (colLen lam i + 1).choose 2 := rfl

private theorem choose_succ_two_le_mul {a b : ℕ} (hb : b ≤ a) : (b + 1).choose 2 ≤ a * b := by
  have h1 : 2 * (b + 1).choose 2 = b * (b + 1) := by
    have := two_mul_choose_two_add (b + 1)
    have hmul : (b + 1) * (b + 1) = b * (b + 1) + (b + 1) := by ring
    omega
  have h23 : b * (b + 1) ≤ 2 * (a * b) := by
    calc b * (b + 1) ≤ b * (2 * a) := by
          rcases Nat.eq_zero_or_pos b with rfl | hbpos
          · simp
          · exact Nat.mul_le_mul_left b (by omega)
      _ = 2 * (a * b) := by ring
  omega

/-- Subtraction-free nonnegativity bound for `degRStat`:
$\sum_{i=2}^{N'} \binom{\lambda'_i + 1}{2} \le \sum_{i=1}^{N'-1} \lambda'_i \lambda'_{i+1}$. -/
theorem sum_colLen_succ_choose_le {n : ℕ} (lam : n.Partition) :
    ∑ i ∈ Finset.Ico 1 lam.largestPart, (colLen lam i + 1).choose 2 ≤
      ∑ i ∈ Finset.range (lam.largestPart - 1), colLen lam i * colLen lam (i + 1) := by
  rcases Nat.eq_zero_or_pos lam.largestPart with h0 | hpos
  · simp [h0]
  · rw [Finset.sum_Ico_eq_sum_range]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [add_comm 1 i]; exact choose_succ_two_le_mul (colLen_anti lam (Nat.le_succ i))

/-- Degree additivity identity (Eq. (8) proof):
$\deg P_\lambda = d(\lambda) + e(\lambda) + \deg R_\lambda$. -/
theorem degPStat_eq_dStat_add_eStat_add_degRStat {n : ℕ} (lam : n.Partition) :
    degPStat lam = dStat lam + eStat lam + degRStat lam := by
  rcases Nat.eq_zero_or_pos lam.largestPart with h0 | hpos
  · have hn0 : n = 0 := by simpa [h0] using (sum_colLen lam).symm
    subst hn0; simp [degPStat_def, dStat_def, eStat_def, degRStat_def]
  · have hdeg := degPStat_add_sum_choose lam; have hsum := sum_colLen lam
    have hN_le := lam.card_parts_le
    have hchoose_add : ∑ i ∈ Finset.range lam.largestPart, (colLen lam i + 1).choose 2 =
        (∑ i ∈ Finset.range lam.largestPart, (colLen lam i).choose 2) + n := by
      simp_rw [choose_two_succ, Finset.sum_add_distrib, hsum]
    have hsplit : ∑ i ∈ Finset.range lam.largestPart, (colLen lam i + 1).choose 2 =
        (lam.parts.card.choose 2 + lam.parts.card) +
          ∑ i ∈ Finset.Ico 1 lam.largestPart, (colLen lam i + 1).choose 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ hpos, Finset.range_one, Finset.sum_singleton,
        colLen_zero, choose_two_succ]
    have hb1 := card_parts_choose_add_sum_colLen_mul_le lam
    have hb2 := sum_colLen_succ_choose_le lam
    rw [dStat_def, eStat_def, degRStat_def]; omega

/-- Corner recurrence for `degRStat` (`0 < c.2`):
$\deg R_{\lambda \downarrow_c} + \alpha_{c.2} + \lambda'_{c.2+2} = \deg R_\lambda$. -/
theorem degRStat_erasePartition_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    degRStat hc.erasePartition + lam.parts.count c.2 + colLen lam (c.2 + 1) = degRStat lam := by
  have hP := degPStat_erasePartition hc; have hE := eStat_erasePartition_of_pos hc hc2
  have hD := dStat_erasePartition_of_pos hc hc2
  have hadd1 := degPStat_eq_dStat_add_eStat_add_degRStat lam
  have hadd2 := degPStat_eq_dStat_add_eStat_add_degRStat hc.erasePartition
  have hcol := colLen_eq_colLen_succ_add_count lam (c.2 - 1); rw [Nat.sub_add_cancel hc2] at hcol
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hc_le := colLen_le_n lam c.2; omega

/-- Corner recurrence for `degRStat` (`c.2 = 0`):
$\deg R_{\lambda \downarrow_c} + \lambda'_2 = \deg R_\lambda$. -/
theorem degRStat_erasePartition_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    degRStat hc.erasePartition + colLen lam 1 = degRStat lam := by
  have hP := degPStat_erasePartition hc; have hE := eStat_erasePartition_of_zero hc hc2
  have hD := dStat_erasePartition_of_zero hc hc2
  have hadd1 := degPStat_eq_dStat_add_eStat_add_degRStat lam
  have hadd2 := degPStat_eq_dStat_add_eStat_add_degRStat hc.erasePartition
  rw [hc2, colLen_zero] at hP; have hN_le := lam.card_parts_le
  have hN_pos : 0 < lam.parts.card := by
    rw [← colLen_zero]; have := ((isCorner_iff_colLen lam c).mp hc).1; simpa [hc2] using this
  omega

/-- **Erratum 5a**: On $\lambda = (3, 1) \vdash 4$ with corner $c = (1, 0)$ ($j = 2$, $i'_2 = 1$),
printed Eq. (7) uses $N' - 1 = 2$ and gives $2 \ne 1$, whereas the repaired formula uses
$N - 1 = 1$ and gives $d(\lambda \downarrow_c) = 1$. -/
theorem erratum_eq7_printed_three_one :
    let lam : (4 : ℕ).Partition := Nat.Partition.ofSums 4 (↑[3, 1]) (by decide)
    (YoungDiagram.ofPartition lam).IsCorner (1, 0) ∧
      (∀ hc : (YoungDiagram.ofPartition lam).IsCorner (1, 0),
        dStat lam = 2 ∧ dStat hc.erasePartition = 1 ∧ lam.parts.card = 2 ∧
        lam.largestPart = 3 ∧ colLen lam 1 = 1 ∧
        (dStat lam : ℤ) - 3 + (lam.largestPart - 1 : ℕ) + colLen lam 1 ≠
          (dStat hc.erasePartition : ℤ)) := by
  intro lam
  have hc : (YoungDiagram.ofPartition lam).IsCorner (1, 0) :=
    isCorner_of_list (by decide) _ 1 0 (by decide)
  refine ⟨hc, fun hc' ↦ ?_⟩
  have hparts : lam.parts = (↑[3, 1] : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts]; exact Multiset.filter_eq_self.mpr (by decide)
  have hcard : lam.parts.card = 2 := by rw [hparts]; decide
  have hmax : lam.largestPart = 3 := by
    rw [Nat.Partition.largestPart_eq_iff (by decide), hparts]; decide
  have hcol : ∀ k, colLen lam k = ([3, 1].filter (k < ·)).length := fun k ↦ by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts]; simp
  have hcol1 : colLen lam 1 = 1 := by rw [hcol 1]; decide
  have hcol2 : colLen lam 2 = 1 := by rw [hcol 2]; decide
  have hd_lam : dStat lam = 2 := by
    rw [dStat_def, hcard, hmax, Finset.sum_range_succ, Finset.sum_range_one, colLen_zero,
      hcard, hcol1, hcol2]; decide
  have hd_mu : dStat hc'.erasePartition = 1 := by
    have := dStat_erasePartition_of_zero hc' rfl; omega
  exact ⟨hd_lam, hd_mu, hcard, hmax, hcol1, by omega⟩

/-- **Erratum 5b**: On $\lambda = (1, 1) \vdash 2$, the $j = 1$ corner $c = (1, 0)$ has $c.2 = 0$,
showing that Eq. (7) case (1) requires the guard $0 < c.2$ ($i'_1 > 1$). -/
theorem erratum_eq7_case1_guard :
    let lam : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    (YoungDiagram.ofPartition lam).IsCorner (1, 0) ∧
      (∀ hc : (YoungDiagram.ofPartition lam).IsCorner (1, 0),
        sortedCorners lam = [(1, 0)] ∧ dStat lam = 0 ∧ dStat hc.erasePartition = 0 ∧
        (dStat lam : ℤ) - 1 + colLen lam 0 ≠ (dStat hc.erasePartition : ℤ)) := by
  intro lam
  have hlam : lam = Nat.Partition.ofSums 2 (↑[1, 1]) (by decide) := by
    apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts, Nat.Partition.ofSums_parts,
      Multiset.filter_eq_self.mpr (by decide)]; rfl
  have hc : (YoungDiagram.ofPartition lam).IsCorner (1, 0) := by
    rw [hlam]; exact isCorner_of_list (by decide) _ 1 0 (by decide)
  refine ⟨hc, fun hc' ↦ ?_⟩
  have hsc : sortedCorners lam = [(1, 0)] := by
    refine eq_sortedCorners_of_pairwise_mem (by decide)
      (fun c hc1 ↦ by simp only [List.mem_singleton] at hc1; exact hc1 ▸ hc)
      (by rw [Nat.Partition.numDistinctParts_ones (by decide)]; rfl)
  have hcard : lam.parts.card = 2 := by simp [lam]
  have hmax : lam.largestPart = 1 := Nat.Partition.largestPart_ones (by decide)
  have hc0 : colLen lam 0 = 2 := by rw [colLen_zero, hcard]
  have hd_lam : dStat lam = 0 := by rw [dStat_def, hcard, hmax]; decide
  have hd_mu : dStat hc'.erasePartition = 0 := by
    have heq : hc'.erasePartition = TauCeti.Nat.Partition.ones 1 := Subsingleton.elim _ _
    have hc1 : (TauCeti.Nat.Partition.ones 1).parts.card = 1 := by simp
    have hm1 : (TauCeti.Nat.Partition.ones 1).largestPart = 1 :=
      Nat.Partition.largestPart_ones (by decide)
    rw [heq, dStat_def, hc1, hm1]; decide
  exact ⟨hsc, hd_lam, hd_mu, by omega⟩

end Stats

end Papers.arxiv_2204_00066
