/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.CirculantBlocks

import Papers.arxiv_2204_08942.LowerBounds
import Papers.arxiv_2204_08942.TwoRegularStructure
import Papers.arxiv_2204_08942.UpperBounds

/-!
# Binary Rank of Two-Regular Zero-One Matrices and Their Complements

This module determines the binary rank of `2`-regular `{0, 1}`-matrices and of their all-ones
complements. Combining Breuer's circulant block diagonal decomposition with the linear-rank formula,
rectangle-family upper bounds, and residue-balance / block-weight lower bounds, we establish:
1. For every `2`-regular `{0, 1}`-matrix `M` of order `d × d` (`d > 0`) other than the `2 × 2`
   all-ones matrix, `M.binaryRank = d - m₂` and
   `M.zoComplement.binaryRank ∈ {d - m_even, d - m_even + 1}`.
2. Exact attainment `d - m_even + 1` for all-even block sizes containing a block of size `> 2`, and
   for odd total order `d` satisfying `2 * m_even + n_odd * (n_odd - 2) < d`.
3. The sharp universal lower bound `⌈3r / 4⌉₊ + 1 ≤ M.zoComplement.binaryRank` for every finite
   `2`-regular `{0, 1}`-matrix `M` of binary rank `r ≥ 4`, together with the `IsLeast`
   characterization of the minimum possible complement binary rank at every `r ≥ 4`.

## Main declarations

- `Papers.arxiv_2204_08942.binaryRank_and_zoComplement_circulantBlockDiag_two`: binary rank of a
  `(2 ; n₁, ..., nₘ)` circulant block diagonal matrix and `{d - m_even, d - m_even + 1}` two-value
  bound for its all-ones complement when not the `2 × 2` all-ones matrix.
- `Papers.arxiv_2204_08942.exists_circulantBlockDiag_two_and_binaryRank`: structural block
  decomposition and binary rank / complement binary rank formulas for square `2`-regular
  `{0, 1}`-matrices.
- `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_two_of_even`: exact
  complement binary rank `(∑ i, n i) - m + 1` when all blocks have even size `≥ 2` and at least one
  exceeds `2`.
- `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_two_of_odd`: exact
  complement binary rank `(∑ i, n i) - m_even + 1` when `∑ i, n i` is odd and exceeds
  `2 * m_even + n_odd * (n_odd - 2)`.
- `Papers.arxiv_2204_08942.ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement`: sharp
  lower bound `⌈(3 * (r : ℝ)) / 4⌉₊ + 1 ≤ M.zoComplement.binaryRank` for `2`-regular `M` with
  `M.binaryRank = r ≥ 4`.
- `Papers.arxiv_2204_08942.isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two`:
  `⌈(3 * (r : ℝ)) / 4⌉₊ + 1` is the least binary rank of the complement of a square `2`-regular
  `{0, 1}`-matrix of binary rank `r ≥ 4`.
- `Papers.arxiv_2204_08942.twoRegular_extremal_real_witness`: joint non-vacuity witness over `ℝ`.

## Source correspondence

- `circulant_block.tex` (Section 5, `circulant_block.tex:930-1010`, `arXiv:2204.08942v2`):
  - Theorem 1.4 (`circulant_block.tex:253-258, 612-631`):
    `Papers.arxiv_2204_08942.binaryRank_and_zoComplement_circulantBlockDiag_two`,
    `Papers.arxiv_2204_08942.exists_circulantBlockDiag_two_and_binaryRank`.
  - Theorem 5.1 (`circulant_block.tex:935-943`):
    `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_two_of_even`.
  - Theorem 5.2 (`circulant_block.tex:946-966`):
    `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_two_of_odd`.
  - Theorem 1.5 (`circulant_block.tex:263-266, 970-1004`):
    `Papers.arxiv_2204_08942.ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement`.
  - Corollary 5.3 (`circulant_block.tex:1007-1010`):
    `Papers.arxiv_2204_08942.isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators

/-! ### Scalar transfer and block-parameter binary rank helpers -/

section Helpers

private lemma binaryRank_le_of_eq_one_iff {α β R₁ R₂ : Type*}
    [Fintype α] [Fintype β] [One R₁] [One R₂]
    {M₁ : Matrix α β R₁} {M₂ : Matrix α β R₂}
    (h : ∀ i j, M₁ i j = 1 ↔ M₂ i j = 1) :
    M₁.binaryRank ≤ M₂.binaryRank := by
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M₂
  rw [isOnesRectPartition_def] at hP
  have hP₁ : M₁.IsOnesRectPartition M₂.binaryRank A B := by
    rw [isOnesRectPartition_def]
    exact ⟨fun l i j hi hj ↦ (h i j).mpr (hP.1 l i j hi hj), hP.2.1,
      fun i j hij ↦ hP.2.2 i j ((h i j).mp hij)⟩
  exact hP₁.binaryRank_le

private lemma binaryRank_eq_of_eq_one_iff {α β R₁ R₂ : Type*}
    [Fintype α] [Fintype β] [One R₁] [One R₂]
    {M₁ : Matrix α β R₁} {M₂ : Matrix α β R₂}
    (h : ∀ i j, M₁ i j = 1 ↔ M₂ i j = 1) :
    M₁.binaryRank = M₂.binaryRank :=
  le_antisymm (binaryRank_le_of_eq_one_iff h) (binaryRank_le_of_eq_one_iff fun i j ↦ (h i j).symm)

private lemma circulantBlockDiag_eq_one_iff_rat
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {m : ℕ} (k n : Fin m → ℕ)
    (x y : Σ i : Fin m, Fin (n i)) :
    circulantBlockDiag R k n x y = 1 ↔ circulantBlockDiag ℚ k n x y = 1 := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp only [circulantBlockDiag_apply_eq, circulantZeros_apply]
    split_ifs <;> simp
  · simp [circulantBlockDiag_apply_ne u v hij]

private lemma circulantBlockDiag_eq_allOnes_iff_rat
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {m : ℕ} (k n : Fin m → ℕ) :
    circulantBlockDiag R k n = (Matrix.of fun _ _ ↦ 1) ↔
      circulantBlockDiag ℚ k n = (Matrix.of fun _ _ ↦ 1) := by
  constructor <;> intro h <;> ext x y
  · rw [of_apply, ← circulantBlockDiag_eq_one_iff_rat (R := R) k n x y, h, of_apply]
  · rw [of_apply, circulantBlockDiag_eq_one_iff_rat (R := R) k n x y, h, of_apply]

private lemma binaryRank_zoComplement_circulantBlockDiag_eq_rat
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m : ℕ} (k n : Fin m → ℕ) :
    (circulantBlockDiag R k n).zoComplement.binaryRank =
      (circulantBlockDiag ℚ k n).zoComplement.binaryRank := by
  refine binaryRank_eq_of_eq_one_iff fun x y ↦ ?_
  rw [(isZeroOne_circulantBlockDiag R k n).zoComplement_eq_one_iff,
    (isZeroOne_circulantBlockDiag ℚ k n).zoComplement_eq_one_iff,
    (isZeroOne_circulantBlockDiag R k n).eq_zero_iff_ne_one,
    (isZeroOne_circulantBlockDiag ℚ k n).eq_zero_iff_ne_one]
  exact not_congr (circulantBlockDiag_eq_one_iff_rat (R := R) k n x y)

private lemma binaryRank_circulantBlockDiag_two
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i) :
    (circulantBlockDiag R (fun _ ↦ 2) n).binaryRank =
      (∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ n i = 2).card := by
  rw [circulantBlockDiag_def, binaryRank_blockDiagonal']
  have hterm : ∀ i : Fin m,
      (circulantZeros R (n i) (n i - 2)).binaryRank + (if n i = 2 then 1 else 0) = n i := by
    intro i
    have hni := hn i
    by_cases h2 : n i = 2
    · rw [ite_eq_left h2]
      have : Nonempty (Fin (n i)) := ⟨⟨0, by omega⟩⟩
      rw [show n i - 2 = 0 by omega, circulantZeros_zero, binaryRank_allOnes]
      omega
    · rw [ite_eq_right h2, add_zero]
      have h3 : 3 ≤ n i := by omega
      have hceil : 2 ≤ ⌈(n i : ℝ) / 2⌉₊ := by
        have hlt : ((1 : ℕ) : ℝ) < (n i : ℝ) / 2 := by
          have hcast : (3 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast h3
          push_cast
          linarith
        exact Nat.lt_ceil.mpr hlt
      exact binaryRank_circulantZeros_sub (by decide) hceil
  have hsum :
      (∑ i : Fin m, (circulantZeros R (n i) (n i - 2)).binaryRank) +
        (Finset.univ.filter fun i : Fin m ↦ n i = 2).card =
      ∑ i : Fin m, n i := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  exact Nat.eq_sub_of_add_eq hsum

private lemma nonempty_of_isOnesRectPartition_binaryRank
    {R α β : Type*} [Fintype α] [Fintype β] [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix α β R} {A : Fin M.binaryRank → Set α} {B : Fin M.binaryRank → Set β}
    (hP : M.IsOnesRectPartition M.binaryRank A B) (l : Fin M.binaryRank) :
    (A l).Nonempty ∧ (B l).Nonempty := by
  let emb : Fin 1 ↪ Fin M.binaryRank := ⟨fun _ ↦ l, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hpeel := hP.binaryRank_sub_sum_rectMatrix_add_le emb
  rw [Fin.sum_univ_one] at hpeel
  change (M - rectMatrix (A l) (B l)).binaryRank + 1 ≤ M.binaryRank at hpeel
  refine ⟨Set.nonempty_iff_ne_empty.mpr fun hA0 ↦ ?_, Set.nonempty_iff_ne_empty.mpr fun hB0 ↦ ?_⟩
  · rw [show rectMatrix (R := R) (A l) (B l) = 0 from ext fun _ _ ↦ rectMatrix_apply_of_not_mem
      fun h ↦ by rw [hA0] at h; exact h.1, sub_zero] at hpeel
    omega
  · rw [show rectMatrix (R := R) (A l) (B l) = 0 from ext fun _ _ ↦ rectMatrix_apply_of_not_mem
      fun h ↦ by rw [hB0] at h; exact h.2, sub_zero] at hpeel
    omega

end Helpers

/-! ### Binary rank of `2`-regular matrices and their complements -/

section TwoRegularBinaryRank

/-- Over any additive commutative group with `1 ≠ 0`, if `2 ≤ n i` for all `i : Fin m` and
`circulantBlockDiag R (fun _ ↦ 2) n` is not the `2 × 2` all-ones matrix, then its binary rank equals
`(∑ i, n i) - #{i | n i = 2}` and the binary rank of its all-ones complement belongs to
`{(∑ i, n i) - #{i | Even (n i)}, (∑ i, n i) - #{i | Even (n i)} + 1}`. -/
theorem binaryRank_and_zoComplement_circulantBlockDiag_two
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i)
    (hne : ¬ (∑ i : Fin m, n i = 2 ∧
      circulantBlockDiag R (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1)) :
    (circulantBlockDiag R (fun _ ↦ 2) n).binaryRank =
      (∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ n i = 2).card ∧
    (circulantBlockDiag R (fun _ ↦ 2) n).zoComplement.binaryRank ∈
      ({(∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card,
        (∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card + 1} :
        Set ℕ) := by
  refine ⟨binaryRank_circulantBlockDiag_two hn, ?_⟩
  rw [binaryRank_zoComplement_circulantBlockDiag_eq_rat]
  cases m with
  | zero =>
    have hC0 : (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement = 0 :=
      ext fun ⟨i, _⟩ _ ↦ Fin.elim0 i
    rw [hC0, binaryRank_zero]
    simp
  | succ m' =>
    have hne_Q : ¬ (∑ i : Fin (m' + 1), n i = 2 ∧
        circulantBlockDiag ℚ (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1) := by
      rintro ⟨hsum2, hones_Q⟩
      exact hne ⟨hsum2, (circulantBlockDiag_eq_allOnes_iff_rat (R := R) (fun _ ↦ 2) n).mpr hones_Q⟩
    obtain ⟨hrank_eq, hrank_val⟩ := rank_circulantBlockDiag_two (K := ℚ) hn hne_Q
    have hcomp_rank : (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.rank =
        (∑ i : Fin (m' + 1), n i) - (Finset.univ.filter fun i : Fin (m' + 1) ↦ Even (n i)).card :=
      hrank_eq.symm.trans hrank_val
    have hlb : (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.rank ≤
        (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.binaryRank :=
      (isZeroOne_circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.rank_le_binaryRank
    have hub := binaryRank_zoComplement_circulantBlockDiag_le (K := ℚ) (k := fun _ ↦ 2)
      (Nat.succ_pos m') (fun _ ↦ by decide) hn
    have hsup_le :
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos m'⟩⟩)
          (fun i : Fin (m' + 1) ↦ if 2 < n i then Nat.gcd (n i) 2 else 1) ≤ 2 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      split_ifs
      · exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right (n i) 2)
      · decide
    have hub' : (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.binaryRank ≤
        (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement.rank + 2 - 1 :=
      hub.trans (Nat.sub_le_sub_right (Nat.add_le_add_left hsup_le _) 1)
    rw [hcomp_rank] at hlb hub'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Over any additive commutative group with `1 ≠ 0`, every nonempty `d × d` `2`-regular
`{0, 1}`-matrix `M` is equal up to row and column equivalences to a `(2 ; n₁, ..., nₘ)` circulant
block diagonal matrix with `0 < m`, `2 ≤ n i` for all `i`, and `∑ i, n i = d`; moreover, unless
`d = 2` and `M` is the all-ones matrix, `M.binaryRank = d - #{i | n i = 2}` and
`M.zoComplement.binaryRank ∈ {d - #{i | Even (n i)}, d - #{i | Even (n i)} + 1}`. -/
theorem exists_circulantBlockDiag_two_and_binaryRank
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) R} (hM : M.IsZeroOneRegular 2) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (e₁ e₂ : (Σ i : Fin m, Fin (n i)) ≃ Fin d),
      0 < m ∧ (∀ i, 2 ≤ n i) ∧ ∑ i : Fin m, n i = d ∧
        M.submatrix e₁ e₂ = circulantBlockDiag R (fun _ ↦ 2) n ∧
        (¬ (d = 2 ∧ M = Matrix.of fun _ _ ↦ 1) →
          M.binaryRank = d - (Finset.univ.filter fun i : Fin m ↦ n i = 2).card ∧
          M.zoComplement.binaryRank ∈
            ({d - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card,
              d - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card + 1} : Set ℕ)) := by
  obtain ⟨m, n, e₁, e₂, hm, hn, hsum, hsub⟩ :=
    exists_fin_submatrix_equiv_circulantBlockDiag_two hd hM
  refine ⟨m, n, e₁, e₂, hm, hn, hsum, hsub, fun hnot_ones ↦ ?_⟩
  have hne_diag : ¬ (∑ i : Fin m, n i = 2 ∧
      circulantBlockDiag R (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1) := by
    rintro ⟨hsum2, hdiag_ones⟩
    refine hnot_ones ⟨hsum.symm.trans hsum2, ext fun i j ↦ ?_⟩
    have hentry := congrFun (congrFun (hsub.trans hdiag_ones) (e₁.symm i)) (e₂.symm j)
    simpa only [submatrix_apply, Equiv.apply_symm_apply, of_apply] using hentry
  obtain ⟨hbin_diag, hcomp_diag⟩ := binaryRank_and_zoComplement_circulantBlockDiag_two hn hne_diag
  have hM_bin : M.binaryRank = (circulantBlockDiag R (fun _ ↦ 2) n).binaryRank := by
    rw [← hsub, binaryRank_submatrix_equiv]
  have hM_comp : M.zoComplement.binaryRank =
      (circulantBlockDiag R (fun _ ↦ 2) n).zoComplement.binaryRank := by
    rw [← hsub, zoComplement_submatrix, binaryRank_submatrix_equiv]
  refine ⟨by rw [hM_bin, hbin_diag, hsum], ?_⟩
  rw [hM_comp]
  simpa only [hsum] using hcomp_diag

/-! ### Exact complement binary rank for even and odd families -/

/-- Over any additive commutative group with `1 ≠ 0`, if `n₁, ..., nₘ` are even integers `≥ 2` with
`2 < n i` for at least one block `i`, then the all-ones complement of the `(2 ; n₁, ..., nₘ)`
circulant block diagonal matrix has binary rank `(∑ i, n i) - m + 1`. -/
theorem binaryRank_zoComplement_circulantBlockDiag_two_of_even
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i) (hev : ∀ i, Even (n i)) (hgt : ∃ i, 2 < n i) :
    (circulantBlockDiag R (fun _ ↦ 2) n).zoComplement.binaryRank =
      (∑ i : Fin m, n i) - m + 1 := by
  obtain ⟨i₀, hi₀⟩ := hgt
  rw [binaryRank_zoComplement_circulantBlockDiag_eq_rat]
  have hsum_gt : 2 < ∑ i : Fin m, n i :=
    hi₀.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hne_Q : ¬ (∑ i : Fin m, n i = 2 ∧
      circulantBlockDiag ℚ (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1) :=
    fun h ↦ hsum_gt.ne' h.1
  have hcard_ev : (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card = m := by
    rw [Finset.filter_true_of_mem fun i _ ↦ hev i, Finset.card_univ, Fintype.card_fin]
  have hmem := (binaryRank_and_zoComplement_circulantBlockDiag_two (R := ℚ) hn hne_Q).2
  obtain ⟨hrank_eq, hrank_val⟩ := rank_circulantBlockDiag_two (K := ℚ) hn hne_Q
  have hlb := rank_add_one_le_binaryRank_of_dvd (K := ℚ) (k := fun _ ↦ 2) (n := n)
    (fun _ ↦ by decide) hn (fun i ↦ even_iff_two_dvd.mp (hev i)) ⟨i₀, by decide, hi₀⟩
  rw [← hrank_eq, hrank_val, hcard_ev] at hlb
  rw [hcard_ev] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

private lemma card_odd_blocks_ones_zoComplement_two {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i) :
    let M := (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement
    let O_idx := Finset.univ.filter fun i : Fin m ↦ Odd (n i)
    let n_odd := ∑ i ∈ O_idx, n i
    (Finset.univ.filter
      fun z : (Σ i : Fin m, Fin (n i)) × (Σ i : Fin m, Fin (n i)) ↦
        Odd (n z.1.1) ∧ Odd (n z.2.1) ∧ M z.1 z.2 = 1).card =
      n_odd * (n_odd - 2) := by
  intro M O_idx n_odd
  let rowSet : (Σ i : Fin m, Fin (n i)) → Finset (Σ j : Fin m, Fin (n j)) :=
    fun x ↦ Finset.univ.filter fun y ↦ Odd (n y.1) ∧ M x y = 1
  have hrow_card : ∀ i ∈ O_idx, ∀ r : Fin (n i), (rowSet ⟨i, r⟩).card = n_odd - 2 := by
    intro i hi r
    have hsigma : rowSet ⟨i, r⟩ =
        O_idx.sigma fun j ↦ Finset.univ.filter fun c : Fin (n j) ↦ M ⟨i, r⟩ ⟨j, c⟩ = 1 := by
      ext ⟨j, c⟩
      simp [rowSet, O_idx]
    rw [hsigma, Finset.card_sigma, ← Finset.add_sum_erase _ _ hi]
    have hdiag : (Finset.univ.filter fun c : Fin (n i) ↦ M ⟨i, r⟩ ⟨i, c⟩ = 1).card = n i - 2 := by
      have hreg := (isZeroOneRegular_circulantZeros_sub (R := ℚ) (hn i)).zoComplement
      rw [Fintype.card_fin] at hreg
      have hnc := hreg.ncard_row r
      rw [Set.ncard_eq_toFinset_card _] at hnc
      refine Eq.trans ?_ hnc
      congr 1
      ext c
      simp [M, circulantBlockDiag_apply_eq]
    have hoff : ∀ j ∈ O_idx.erase i,
        (Finset.univ.filter fun c : Fin (n j) ↦ M ⟨i, r⟩ ⟨j, c⟩ = 1).card = n j := by
      intro j hj
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [Finset.filter_true_of_mem fun c _ ↦ by
        simp [M, circulantBlockDiag_apply_ne r c hji], Finset.card_univ, Fintype.card_fin]
    rw [hdiag, Finset.sum_congr rfl hoff]
    have hni := hn i
    have hsum_erase := Finset.add_sum_erase O_idx n hi
    change n i + (O_idx.erase i).sum n = n_odd at hsum_erase
    change n i - 2 + (O_idx.erase i).sum n = n_odd - 2
    omega
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow_sum : ∀ x : Σ i : Fin m, Fin (n i),
      (∑ y : Σ i : Fin m, Fin (n i),
        if Odd (n x.1) ∧ Odd (n y.1) ∧ M x y = 1 then 1 else 0) =
      if Odd (n x.1) then (rowSet x).card else 0 := fun x ↦ by
    by_cases hx : Odd (n x.1)
    · simp only [hx, true_and, ↓reduceIte, rowSet, Finset.card_filter]
    · simp [hx]
  simp_rw [hrow_sum, Fintype.sum_sigma]
  have hblk_sum : ∀ i : Fin m,
      (∑ r : Fin (n i), if Odd (n i) then (rowSet ⟨i, r⟩).card else 0) =
      if i ∈ O_idx then n i * (n_odd - 2) else 0 := fun i ↦ by
    by_cases hi : i ∈ O_idx
    · have hi_odd : Odd (n i) := (Finset.mem_filter.mp hi).2
      simp only [hi, hi_odd, ↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ ↦ hrow_card i hi r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    · have hnot_odd : ¬ Odd (n i) := fun ho ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
      simp [hi, hnot_odd]
  simp_rw [hblk_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_mul]
  rfl

private lemma exists_odd_block_mem_of_odd_ncard {m : ℕ} {n : Fin m → ℕ}
    {S : Set (Σ i : Fin m, Fin (n i))} (hodd_S : Odd S.ncard)
    (heven_dvd : ∀ i : Fin m, Even (n i) →
      2 ∣ {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S}.ncard) :
    ∃ i : Fin m, Odd (n i) ∧ ∃ r : Fin (n i), (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S := by
  have hdecomp : S.ncard = ∑ i : Fin m, {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S}.ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card S, show (Set.toFinite S).toFinset.card =
        ∑ i : Fin m, (Finset.univ.filter fun r : Fin (n i) ↦ (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S).card by
      rw [← Finset.card_sigma, show (Finset.univ.sigma fun i : Fin m ↦
          Finset.univ.filter fun r : Fin (n i) ↦ (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S) =
          (Set.toFinite S).toFinset by ext ⟨i, r⟩; simp]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Set.ncard_eq_toFinset_card _]; congr 1; ext r; simp
  let f : Fin m → ℕ := fun i ↦ {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S}.ncard
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ Even (n i))
    f).symm
  have hev_sum : 2 ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even (n i)), f i :=
    Finset.dvd_sum fun i hi ↦ heven_dvd i (Finset.mem_filter.mp hi).2
  by_contra! hnone
  have hodd_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ Even (n i)), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_odd : Odd (n i) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
    have hempty : {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (hnone i hi_odd)
    simp [f, hempty]
  rw [hodd_zero, add_zero] at hsplit
  have hev_S : Even S.ncard := even_iff_two_dvd.mpr (hdecomp ▸ hsplit ▸ hev_sum)
  exact (Nat.not_even_iff_odd.mpr hodd_S) hev_S

/-- Over any additive commutative group with `1 ≠ 0`, for integers `n₁, ..., nₘ ≥ 2`, if
`∑ i, n i` is odd and strictly greater than `2 * m_even + n_odd * (n_odd - 2)` (where `m_even`
counts even blocks and `n_odd` sums odd block sizes), then the all-ones complement of the
`(2 ; n₁, ..., nₘ)` circulant block diagonal matrix has binary rank `(∑ i, n i) - m_even + 1`. -/
theorem binaryRank_zoComplement_circulantBlockDiag_two_of_odd
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i) (hodd : Odd (∑ i : Fin m, n i))
    (hgt : 2 * (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (n i)), n i) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (n i)), n i) - 2) <
      ∑ i : Fin m, n i) :
    (circulantBlockDiag R (fun _ ↦ 2) n).zoComplement.binaryRank =
      (∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card + 1 := by
  rw [binaryRank_zoComplement_circulantBlockDiag_eq_rat]
  set M := (circulantBlockDiag ℚ (fun _ ↦ 2) n).zoComplement
  set N_tot := ∑ i : Fin m, n i
  set m_ev := (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card
  set n_odd := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (n i)), n i
  have hex_odd : ∃ i : Fin m, Odd (n i) := by
    by_contra! hall_ev
    have hev_tot : Even N_tot := even_iff_two_dvd.mpr
      (Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (hall_ev i))
    exact (Nat.not_even_iff_odd.mpr hodd) hev_tot
  obtain ⟨i₀, hi₀_odd⟩ := hex_odd
  have hi₀_ge3 : 3 ≤ n i₀ := by
    have h2 := hn i₀
    have hne2 : n i₀ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hi₀_odd) (h ▸ even_two)
    omega
  have hN_ge3 : 3 ≤ N_tot :=
    hi₀_ge3.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hodd_sub2 : Odd (N_tot - 2) := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t - 1, by omega⟩
  have hne_Q : ¬ (N_tot = 2 ∧ circulantBlockDiag ℚ (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1) :=
    fun h ↦ (by omega : N_tot ≠ 2) h.1
  have hmem := (binaryRank_and_zoComplement_circulantBlockDiag_two (R := ℚ) hn hne_Q).2
  change M.binaryRank ∈ ({N_tot - m_ev, N_tot - m_ev + 1} : Set ℕ) at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hbin_low | hbin_high
  · exfalso
    obtain ⟨hrank_eq, hrank_val⟩ := rank_circulantBlockDiag_two (K := ℚ) hn hne_Q
    have hM_rank : M.rank = N_tot - m_ev := hrank_eq.symm.trans hrank_val
    obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
    have hbal : ∀ (l : Fin M.binaryRank) (h : Fin m),
        IsRowBalancedInBlock (fun _ ↦ 2) n (A l) h ∧
          IsColBalancedInBlock (fun _ ↦ 2) n (B l) h := by
      intro l h
      by_contra hnot_bal
      have hnb : ¬ IsRowBalancedInBlock (fun _ ↦ 2) n (A l) h ∨
          ¬ IsColBalancedInBlock (fun _ ↦ 2) n (B l) h := by tauto
      have hle : M.rank + 1 ≤ M.binaryRank :=
        rank_add_one_le_of_not_balancedInBlock hn hP hnb
      omega
    have hdvd_rect : ∀ l : Fin M.binaryRank, (N_tot - 2) ∣ (A l).ncard * (B l).ncard := by
      intro l
      by_contra hnot_dvd
      have hle : M.rank + 1 ≤ M.binaryRank :=
        rank_add_one_le_of_ncard_mul_ne (by decide : 0 < 2) hn hP l fun ⟨e, he⟩ ↦ by
          rw [← Int.ofNat_sub (by omega : 2 ≤ ∑ i : Fin m, n i)] at he
          exact hnot_dvd (Int.ofNat_dvd.mp ⟨∑ i : Fin m, e i * (Nat.gcd (n i) 2 : ℤ),
            by rw [he, mul_comm]⟩)
      omega
    have hpos_rect : ∀ l : Fin M.binaryRank, 0 < (A l).ncard * (B l).ncard := by
      intro l
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_of_isOnesRectPartition_binaryRank hP l
      have hA : 0 < (A l).ncard := by
        classical
        rw [Set.ncard_eq_toFinset_card _]
        exact Finset.card_pos.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
      have hB : 0 < (B l).ncard := by
        classical
        rw [Set.ncard_eq_toFinset_card _]
        exact Finset.card_pos.mpr ⟨y, (Set.Finite.mem_toFinset _).mpr hy⟩
      exact Nat.mul_pos hA hB
    let S₁ : Finset (Fin M.binaryRank) :=
      Finset.univ.filter fun l : Fin M.binaryRank ↦ (A l).ncard * (B l).ncard = N_tot - 2
    have hge_compl : ∀ l ∈ S₁ᶜ, 2 * (N_tot - 2) ≤ (A l).ncard * (B l).ncard := by
      intro l hl
      have hne_eq : (A l).ncard * (B l).ncard ≠ N_tot - 2 := by
        simpa [S₁] using hl
      obtain ⟨q, hq⟩ := hdvd_rect l
      have hpos := hpos_rect l
      have hq_ge2 : 2 ≤ q := by
        rcases q with _ | _ | q'
        · simp [hq] at hpos
        · exfalso; exact hne_eq (by omega)
        · omega
      calc 2 * (N_tot - 2) = (N_tot - 2) * 2 := mul_comm _ _
        _ ≤ (N_tot - 2) * q := Nat.mul_le_mul_left _ hq_ge2
        _ = (A l).ncard * (B l).ncard := hq.symm
    have hM_reg : M.IsZeroOneRegular (N_tot - 2) := by
      simpa [M, N_tot] using (isZeroOneRegular_circulantBlockDiag_const (R := ℚ) hn).zoComplement
    have htotal_ones : ∑ l : Fin M.binaryRank, (A l).ncard * (B l).ncard =
        N_tot * (N_tot - 2) := by
      rw [hP.sum_ncard_mul_ncard, hM_reg.ncard_ones]
      simp [N_tot]
    have hsum_split := (Finset.sum_add_sum_compl S₁
      (fun l : Fin M.binaryRank ↦ (A l).ncard * (B l).ncard)).symm
    have hS₁_sum : ∑ l ∈ S₁, (A l).ncard * (B l).ncard = S₁.card * (N_tot - 2) := by
      rw [Finset.sum_congr rfl fun l hl ↦ (Finset.mem_filter.mp hl).2, Finset.sum_const,
        smul_eq_mul]
    have hS₁c_sum : S₁ᶜ.card * (2 * (N_tot - 2)) ≤ ∑ l ∈ S₁ᶜ, (A l).ncard * (B l).ncard := by
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hge_compl
    have hcard_compl : S₁.card + S₁ᶜ.card = N_tot - m_ev := by
      rw [Finset.card_add_card_compl, Fintype.card_fin, hbin_low]
    have hmul_le : (S₁.card + 2 * S₁ᶜ.card) * (N_tot - 2) ≤ N_tot * (N_tot - 2) := by
      calc (S₁.card + 2 * S₁ᶜ.card) * (N_tot - 2)
          = S₁.card * (N_tot - 2) + S₁ᶜ.card * (2 * (N_tot - 2)) := by ring
        _ ≤ (∑ l ∈ S₁, (A l).ncard * (B l).ncard) +
              (∑ l ∈ S₁ᶜ, (A l).ncard * (B l).ncard) := add_le_add hS₁_sum.symm.le hS₁c_sum
        _ = N_tot * (N_tot - 2) := hsum_split.symm.trans htotal_ones
    have hlin_le : S₁.card + 2 * S₁ᶜ.card ≤ N_tot :=
      Nat.le_of_mul_le_mul_right hmul_le (by omega)
    have hS₁_lb : N_tot - 2 * m_ev ≤ S₁.card := by omega
    let U_odd := Finset.univ.filter
      fun z : (Σ i : Fin m, Fin (n i)) × (Σ i : Fin m, Fin (n i)) ↦
        Odd (n z.1.1) ∧ Odd (n z.2.1) ∧ M z.1 z.2 = 1
    have hex_odd_entry : ∀ l : S₁,
        ∃ z : U_odd, z.1.1 ∈ A l.1 ∧ z.1.2 ∈ B l.1 := by
      intro l
      have hprod_odd : Odd ((A l.1).ncard * (B l.1).ncard) := by
        rw [(Finset.mem_filter.mp l.2).2]
        exact hodd_sub2
      have hA_odd : Odd (A l.1).ncard := (Nat.odd_mul.mp hprod_odd).1
      have hB_odd : Odd (B l.1).ncard := (Nat.odd_mul.mp hprod_odd).2
      obtain ⟨i₁, hi₁_odd, r₁, hr₁⟩ := exists_odd_block_mem_of_odd_ncard hA_odd fun i hi_ev ↦ by
        have hgcd : Nat.gcd (n i) 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hi_ev)
        simpa only [hgcd] using (hbal l.1 i).1.gcd_dvd_ncard
      obtain ⟨j₁, hj₁_odd, c₁, hc₁⟩ := exists_odd_block_mem_of_odd_ncard hB_odd fun j hj_ev ↦ by
        have hgcd : Nat.gcd (n j) 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hj_ev)
        simpa only [hgcd] using (hbal l.1 j).2.gcd_dvd_ncard
      exact ⟨⟨(⟨i₁, r₁⟩, ⟨j₁, c₁⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hi₁_odd, hj₁_odd, hP.apply_eq_one hr₁ hc₁⟩⟩, hr₁, hc₁⟩
    choose φ hφ using hex_odd_entry
    have hφ_inj : Function.Injective φ := fun l₁ l₂ heq ↦ by
      obtain ⟨hr₁, hc₁⟩ := hφ l₁
      obtain ⟨hr₂, hc₂⟩ := hφ l₂
      rw [heq] at hr₁ hc₁
      exact Subtype.ext (hP.eq_of_mem hr₁ hc₁ hr₂ hc₂)
    have hS₁_ub : S₁.card ≤ n_odd * (n_odd - 2) := by
      have hcard_le : Fintype.card S₁ ≤ Fintype.card U_odd :=
        Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_coe] at hcard_le
      exact hcard_le.trans_eq (card_odd_blocks_ones_zoComplement_two hn)
    omega
  · exact hbin_high

/-! ### Universal lower bound and extremal complement binary rank -/

private lemma ceil_three_mul_div_four_add_one_le_of_mul_le {r b : ℕ}
    (h : 3 * r + 4 ≤ 4 * b) :
    ⌈(3 * (r : ℝ)) / 4⌉₊ + 1 ≤ b := by
  have hb1 : 1 ≤ b := by omega
  have hle : 3 * r ≤ 4 * (b - 1) := by omega
  have hcast : (3 : ℝ) * (r : ℝ) ≤ 4 * ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  have hdiv : (3 * (r : ℝ)) / 4 ≤ ((b - 1 : ℕ) : ℝ) := by linarith
  have hceil : ⌈(3 * (r : ℝ)) / 4⌉₊ ≤ b - 1 := Nat.ceil_le.mpr hdiv
  omega

/-- Over any additive commutative group with `1 ≠ 0`, every finite `2`-regular `{0, 1}`-matrix `M`
with `M.binaryRank = r` and `4 ≤ r` satisfies
`⌈(3 * (r : ℝ)) / 4⌉₊ + 1 ≤ M.zoComplement.binaryRank`. -/
theorem ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement
    {α β R : Type*} [Fintype α] [Fintype β] [AddCommGroupWithOne R] [NeZero (1 : R)]
    {r : ℕ} (hr : 4 ≤ r) {M : Matrix α β R} (hM : M.IsZeroOneRegular 2)
    (hbin : M.binaryRank = r) :
    ⌈(3 * (r : ℝ)) / 4⌉₊ + 1 ≤ M.zoComplement.binaryRank := by
  have hcard_pos : 0 < Fintype.card α :=
    (by omega : 0 < r).trans_le (hbin ▸ binaryRank_le_card_left M)
  have : Nonempty α := Fintype.card_pos_iff.mp hcard_pos
  obtain ⟨m, n, e₁, e₂, _, hn, hsub⟩ := exists_submatrix_equiv_circulantBlockDiag_two hM
  set D := circulantBlockDiag R (fun _ ↦ 2) n
  have hD_bin : D.binaryRank = r := by
    rw [← hsub, binaryRank_submatrix_equiv, hbin]
  have hD_comp : D.zoComplement.binaryRank = M.zoComplement.binaryRank := by
    rw [← hsub, zoComplement_submatrix, binaryRank_submatrix_equiv]
  rw [← hD_comp]
  set N_tot := ∑ i : Fin m, n i
  let S₂ := Finset.univ.filter fun i : Fin m ↦ n i = 2
  let S_ev := Finset.univ.filter fun i : Fin m ↦ Even (n i)
  let S_l := Finset.univ.filter fun i : Fin m ↦ Even (n i) ∧ 2 < n i
  let S_odd := Finset.univ.filter fun i : Fin m ↦ Odd (n i)
  set m₂ := S₂.card
  set m_ev := S_ev.card
  set m_l := S_l.card
  have hr_eq : r = N_tot - m₂ := hD_bin.symm.trans (binaryRank_circulantBlockDiag_two hn)
  have hN_ge4 : 4 ≤ N_tot := by omega
  have hne : ¬ (N_tot = 2 ∧ D = Matrix.of fun _ _ ↦ 1) :=
    fun h ↦ (by omega : N_tot ≠ 2) h.1
  have hcomp_mem := (binaryRank_and_zoComplement_circulantBlockDiag_two hn hne).2
  change D.zoComplement.binaryRank ∈ ({N_tot - m_ev, N_tot - m_ev + 1} : Set ℕ) at hcomp_mem
  have hcomp_lb : N_tot - m_ev ≤ D.zoComplement.binaryRank := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcomp_mem
    rcases hcomp_mem with h1 | h2 <;> omega
  have hS_ev_union : S_ev = S₂ ∪ S_l := by
    ext i
    simp only [S_ev, S₂, S_l, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro hev
      rcases eq_or_lt_of_le (hn i) with h2 | hgt
      · exact Or.inl h2.symm
      · exact Or.inr ⟨hev, hgt⟩
    · rintro (h2 | ⟨hev, _⟩)
      · exact h2 ▸ even_two
      · exact hev
  have hS_disj : Disjoint S₂ S_l := by
    rw [Finset.disjoint_left]
    intro i hi₂ hil
    have h1 := (Finset.mem_filter.mp hi₂).2
    have h2 := (Finset.mem_filter.mp hil).2.2
    omega
  have hm_ev_eq : m_ev = m₂ + m_l := by
    dsimp only [m_ev, m₂, m_l]
    rw [hS_ev_union, Finset.card_union_of_disjoint hS_disj]
  have hsum_ev_odd : (∑ i ∈ S_ev, n i) + (∑ i ∈ S_odd, n i) = N_tot := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ Even (n i)) n
    have hnot_ev : (Finset.univ.filter fun i : Fin m ↦ ¬ Even (n i)) = S_odd := by
      ext i; simp [S_odd, Nat.not_even_iff_odd]
    rwa [hnot_ev] at hsplit
  have hsum_S₂ : ∑ i ∈ S₂, n i = 2 * m₂ := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hge4_Sl : ∀ i ∈ S_l, 4 ≤ n i := by
    intro i hi
    obtain ⟨⟨t, ht⟩, hgt⟩ := (Finset.mem_filter.mp hi).2
    omega
  have hsum_Sl_ge : 4 * m_l ≤ ∑ i ∈ S_l, n i := by
    calc 4 * m_l = ∑ _i ∈ S_l, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S_l, n i := Finset.sum_le_sum hge4_Sl
  have hsum_ev_eq : ∑ i ∈ S_ev, n i = 2 * m₂ + ∑ i ∈ S_l, n i := by
    rw [hS_ev_union, Finset.sum_union hS_disj, hsum_S₂]
  have hN_ge_ev : 2 * m₂ + 4 * m_l ≤ N_tot := by omega
  by_cases hall_ev : ∀ i : Fin m, Even (n i)
  · by_cases hex_gt2 : ∃ i : Fin m, 2 < n i
    · have hm_eq_ev : m = m_ev := by
        dsimp only [m_ev, S_ev]
        rw [Finset.filter_true_of_mem fun i _ ↦ hall_ev i, Finset.card_univ, Fintype.card_fin]
      have hcomp_eq : D.zoComplement.binaryRank = N_tot - m + 1 :=
        binaryRank_zoComplement_circulantBlockDiag_two_of_even (R := R) hn hall_ev hex_gt2
      refine ceil_three_mul_div_four_add_one_le_of_mul_le ?_
      rw [hcomp_eq]
      omega
    · push Not at hex_gt2
      have hSl_empty : S_l = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hgt := (Finset.mem_filter.mp hi).2.2
        have hle2 := hex_gt2 i
        omega
      have hml_zero : m_l = 0 := by simp [m_l, hSl_empty]
      refine ceil_three_mul_div_four_add_one_le_of_mul_le ?_
      omega
  · push Not at hall_ev
    obtain ⟨i₀, hi₀_odd⟩ := hall_ev
    have hi₀_ge3 : 3 ≤ n i₀ := by
      have h2 := hn i₀
      have hne2 : n i₀ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hi₀_odd) (h ▸ even_two)
      omega
    have hsum_odd_ge3 : 3 ≤ ∑ i ∈ S_odd, n i :=
      hi₀_ge3.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_odd⟩))
    have hr_ge : m₂ + 4 * m_l + 3 ≤ r := by omega
    rcases lt_or_eq_of_le hr_ge with hr_strict | hr_tight
    · refine ceil_three_mul_div_four_add_one_le_of_mul_le ?_
      omega
    · rcases Nat.eq_zero_or_pos m_l with hml0 | hml_pos
      · refine ceil_three_mul_div_four_add_one_le_of_mul_le ?_
        omega
      · have hn_odd_eq3 : ∑ i ∈ S_odd, n i = 3 := by omega
        have hN_eq : N_tot = 2 * m₂ + 4 * m_l + 3 := by omega
        have hN_odd : Odd N_tot := ⟨m₂ + 2 * m_l + 1, by omega⟩
        have hgt_odd :
            2 * m_ev + (∑ i ∈ S_odd, n i) * ((∑ i ∈ S_odd, n i) - 2) < N_tot := by
          rw [hn_odd_eq3]
          omega
        have hcomp_eq : D.zoComplement.binaryRank = N_tot - m_ev + 1 :=
          binaryRank_zoComplement_circulantBlockDiag_two_of_odd (R := R) hn hN_odd hgt_odd
        refine ceil_three_mul_div_four_add_one_le_of_mul_le ?_
        rw [hcomp_eq]
        omega

/-- Over any additive commutative group with `1 ≠ 0`, for every integer `4 ≤ r`, the smallest
possible binary rank of the all-ones complement of a square `2`-regular `{0, 1}`-matrix with binary
rank `r` is `⌈(3 * (r : ℝ)) / 4⌉₊ + 1`. -/
theorem isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two
    (R : Type*) [AddCommGroupWithOne R] [NeZero (1 : R)] {r : ℕ} (hr : 4 ≤ r) :
    IsLeast {b : ℕ | ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      M.IsZeroOneRegular 2 ∧ M.binaryRank = r ∧ M.zoComplement.binaryRank = b}
      (⌈(3 * (r : ℝ)) / 4⌉₊ + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, M, hM, hbin, hle⟩ :=
      exists_isZeroOneRegular_binaryRank_and_zoComplement_le R (k := 2) (by decide)
        (by omega : 2 * 2 ≤ r)
    have hle' : M.zoComplement.binaryRank ≤ ⌈(3 * (r : ℝ)) / 4⌉₊ + 1 := by
      refine hle.trans_eq ?_
      have harg : (((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ)) * (r : ℝ) = (3 * (r : ℝ)) / 4 := by
        push_cast
        ring
      rw [harg]
    have hge := ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement hr hM hbin
    exact ⟨n, M, hM, hbin, le_antisymm hle' hge⟩
  · rintro b ⟨n, M, hM, hbin, rfl⟩
    exact ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement hr hM hbin

end TwoRegularBinaryRank

/-! ### Intended-domain joint non-vacuity verification over `ℝ` -/

section NonVacuity

/-- Concrete non-vacuity witness over `ℝ`:
1. the complement of the `(2 ; 4, 2)` circulant block diagonal matrix over `ℝ` has binary rank `5`;
2. the complement of the `(2 ; 4, 3)` circulant block diagonal matrix over `ℝ` has binary rank `7`;
3. the `(2 ; 4, 4)` circulant block diagonal matrix `M` over `ℝ` is `2`-regular with
   `M.binaryRank = 8` and `M.zoComplement.binaryRank = 7`, attaining the least complement binary
   rank `7` among all square `2`-regular `{0, 1}`-matrices over `ℝ` of binary rank `8`. -/
theorem twoRegular_extremal_real_witness :
    let M₁ := circulantBlockDiag ℝ (fun _ ↦ 2) (fun i : Fin 2 ↦ if i = 0 then 4 else 2)
    let M₂ := circulantBlockDiag ℝ (fun _ ↦ 2) (fun i : Fin 2 ↦ if i = 0 then 4 else 3)
    let M := circulantBlockDiag ℝ (fun _ : Fin 2 ↦ 2) (fun _ ↦ 4)
    M₁.zoComplement.binaryRank = 5 ∧
      M₂.zoComplement.binaryRank = 7 ∧
      M.IsZeroOneRegular 2 ∧
      M.binaryRank = 8 ∧
      M.zoComplement.binaryRank = 7 ∧
      IsLeast {b : ℕ | ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
        N.IsZeroOneRegular 2 ∧ N.binaryRank = 8 ∧ N.zoComplement.binaryRank = b} 7 := by
  intro M₁ M₂ M
  have hM₁ : M₁.zoComplement.binaryRank = 5 := by
    have heq := binaryRank_zoComplement_circulantBlockDiag_two_of_even (R := ℝ)
      (n := fun i : Fin 2 ↦ if i = 0 then 4 else 2)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
      ⟨0, by decide⟩
    exact heq.trans (by decide)
  have hM₂ : M₂.zoComplement.binaryRank = 7 := by
    have heq := binaryRank_zoComplement_circulantBlockDiag_two_of_odd (R := ℝ)
      (n := fun i : Fin 2 ↦ if i = 0 then 4 else 3)
      (fun i ↦ by fin_cases i <;> decide)
      (by decide)
      (by decide)
    exact heq.trans (by decide)
  have hM_reg : M.IsZeroOneRegular 2 :=
    isZeroOneRegular_circulantBlockDiag_const (fun _ ↦ by decide)
  have hne : ¬ (∑ _ : Fin 2, (4 : ℕ) = 2 ∧ M = Matrix.of fun _ _ ↦ 1) :=
    fun h ↦ absurd h.1 (by decide)
  obtain ⟨hM_bin_raw, hM_comp_mem⟩ :=
    binaryRank_and_zoComplement_circulantBlockDiag_two (R := ℝ) (n := fun _ : Fin 2 ↦ 4)
      (fun _ ↦ by decide) hne
  have hM_bin : M.binaryRank = 8 := hM_bin_raw.trans (by decide)
  have hM_comp_ub : M.zoComplement.binaryRank ≤ 7 := by
    change M.zoComplement.binaryRank ∈
      ({(∑ _ : Fin 2, (4 : ℕ)) - (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card,
        (∑ _ : Fin 2, (4 : ℕ)) - (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card + 1} :
        Set ℕ) at hM_comp_mem
    have hsum8 : ∑ _ : Fin 2, (4 : ℕ) = 8 := by decide
    have hev2 : (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card = 2 := by decide
    rw [hsum8, hev2] at hM_comp_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM_comp_mem
    omega
  have hM_comp_lb : 7 ≤ M.zoComplement.binaryRank := by
    have hlb := ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement
      (by decide : 4 ≤ 8) hM_reg hM_bin
    have h7 : ⌈(3 * ((8 : ℕ) : ℝ)) / 4⌉₊ + 1 = 7 := by norm_num
    rwa [h7] at hlb
  have hleast : IsLeast {b : ℕ | ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
      N.IsZeroOneRegular 2 ∧ N.binaryRank = 8 ∧ N.zoComplement.binaryRank = b} 7 := by
    have hl := isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two ℝ (r := 8) (by decide)
    have h7 : ⌈(3 * ((8 : ℕ) : ℝ)) / 4⌉₊ + 1 = 7 := by norm_num
    rwa [h7] at hl
  exact ⟨hM₁, hM₂, hM_reg, hM_bin, le_antisymm hM_comp_ub hM_comp_lb, hleast⟩

end NonVacuity

end Papers.arxiv_2204_08942
