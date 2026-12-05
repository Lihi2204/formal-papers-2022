module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QRook
public import PaperLib.Combinatorics.Enumerative.HaglundRank
public import PaperLib.InformationTheory.Coding.FerrersRank
public import Papers.arxiv_2209_05114.Basic
public import Papers.arxiv_2209_05114.MDSConstructible
public import Papers.arxiv_2209_05114.RookDeletion

import Papers.arxiv_2209_05114.BallDegrees

/-!
# Trailing Degree of $q$-Rook Polynomials and Characterization of MDS-Constructible Pairs

This module establishes the closed diagonal formula for the trailing degree of the $q$-rook
polynomial of a proper Ferrers diagram and derives the rook-theoretic characterization of
MDS-constructible pairs from Section 2 of Gruica and Ravagnani's paper on the rook theory of the
Etzion–Silberstein conjecture (`arXiv:2209.05114`):

1. **Diagonal recursion for `∑ min r (diagCard B i)`
   (`sum_min_diagCard_eq_max_dropLastColProper`)**: unconditional proof that the truncated
   diagonal sum satisfies the same two-branch `max` recursion under `dropLastColProper` as the
   degree of Haglund's rank polynomial.
2. **Closed trailing-degree formula (`natDegree_haglundRankPoly_eq_sum_min_diagCard`,
   `natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`,
   `cast_natTrailingDegree_qRookPoly_eq_sum_max`)**: for every proper `n × m` Ferrers board `B`
   and `1 ≤ r` with `1 ≤ B.etzionSilbersteinBound r`,
   `(haglundRankPoly B r).natDegree = ∑ i ∈ Icc 1 (m + n - 1), min r (diagCard B i)` and
   `(qRookPoly B r).natTrailingDegree = ∑ i ∈ Icc 1 (m + n - 1), (diagCard B i - r)`.
3. **Rook-theoretic characterization of MDS-constructibility
   (`isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree`)**: for every proper
   `n × m` Ferrers board `B` and `1 ≤ d` with `1 ≤ B.etzionSilbersteinBound d`,
   `IsMDSConstructible B d ↔ B.etzionSilbersteinBound d = (qRookPoly B (d - 1)).natTrailingDegree`,
   accompanied by non-degenerate positive (`exampleFiveBoard` at `d = 4`) and negative
   (`FerrersBoard.full 5 6` at `d = 4`) witnesses.

## Main declarations

- `sum_min_diagCard_eq_max_dropLastColProper`
- `natDegree_haglundRankPoly_eq_sum_min_diagCard`,
  `natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`,
  `cast_natTrailingDegree_qRookPoly_eq_sum_max`
- `isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree`,
  `isMDSConstructible_exampleFiveBoard_four`,
  `not_isMDSConstructible_full_five_six_four`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:2}`):

- `\label{lem:techn}` (`main.tex:753–916`): `sum_min_diagCard_eq_max_dropLastColProper`.
- `\label{th:trai}` (`main.tex:743–747`, proof `main.tex:920–965`):
  `natDegree_haglundRankPoly_eq_sum_min_diagCard`,
  `natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`,
  `cast_natTrailingDegree_qRookPoly_eq_sum_max`.
- `\label{cor:main}` (`main.tex:1041–1048`):
  `isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree`,
  `isMDSConstructible_exampleFiveBoard_four`,
  `not_isMDSConstructible_full_five_six_four`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics
open scoped Polynomial

/-! ### Diagonal recursion for `∑ min r (diagCard B i)` -/

private theorem sum_Icc_min_dropLastColProper_eq {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (B.colHeight ⟨m - 2, by omega⟩ + m - 2),
        min k (diagCard (dropLastColProper B hm) j) =
      ∑ i ∈ Finset.Icc 2 (m + n - 1), min k (diagCard (dropLastColProper B hm) (i - 1)) := by
  set L' := B.colHeight ⟨m - 2, by omega⟩ + m - 2
  have hL'_le : L' ≤ m + n - 2 := by have hc := B.colHeight_le ⟨m - 2, by omega⟩; omega
  have hsub : Finset.Icc 1 L' ⊆ Finset.Icc 1 (m + n - 2) := Finset.Icc_subset_Icc_right hL'_le
  have hext :
      ∑ j ∈ Finset.Icc 1 L', min k (diagCard (dropLastColProper B hm) j) =
        ∑ j ∈ Finset.Icc 1 (m + n - 2), min k (diagCard (dropLastColProper B hm) j) := by
    rw [← Finset.sum_sdiff hsub]
    have hzero :
        ∑ j ∈ Finset.Icc 1 (m + n - 2) \ Finset.Icc 1 L',
            min k (diagCard (dropLastColProper B hm) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases Finset.mem_sdiff.mp hj with ⟨hj1, hj2⟩
      rw [Finset.mem_Icc] at hj1 hj2
      rw [diagCard_dropLastColProper_eq_zero_of_gt B hm (by omega), min_zero]
    rw [hzero, zero_add]
  rw [hext]
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro j _; simp
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro j _; simp

private theorem sum_Icc_two_split {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 2 (m + n - 1), f i =
      (∑ i ∈ Finset.Icc 2 n, f i) + ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), f i := by
  have hunion : Finset.Icc 2 (m + n - 1) = Finset.Icc 2 n ∪ Finset.Icc (n + 1) (m + n - 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 n) (Finset.Icc (n + 1) (m + n - 1)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    rw [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private theorem sum_Icc_one_split {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 N, f i = f 1 + ∑ i ∈ Finset.Icc 2 N, f i := by
  have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hins, Finset.sum_insert hnot]

private theorem diagCard_le_pred_of_lt_card_filter_row {n m r i : ℕ} (B : FerrersBoard n m)
    [B.IsProper] (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r)
    (hIn : r < ((Finset.Icc 1 n).filter fun k ↦ diagCard B k ≤ r).card)
    (hi : n + 1 ≤ i) :
    diagCard B i ≤ r - 1 := by
  set In := (Finset.Icc 1 n).filter fun k ↦ diagCard B k ≤ r
  have hr_min : r ≤ min n m := B.le_min_of_etzionSilbersteinBound_pos hr1 hκ
  have hrn : r ≤ n := hr_min.trans (min_le_left n m)
  have hsub : Finset.Icc 1 r ⊆ In := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkr.trans hrn⟩,
      (diagCard_eq_of_one_le_etzionSilbersteinBound B hr1 hκ hk).trans_le hkr⟩
  have hcard_r : (Finset.Icc 1 r).card = r := by simp [Nat.card_Icc]
  have hsdiff_pos : 0 < (In \ Finset.Icc 1 r).card := by
    have hpart := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hsdiff_pos
  rcases Finset.mem_sdiff.mp hi₀ with ⟨hi₀In, hi₀Not⟩
  rcases Finset.mem_filter.mp hi₀In with ⟨hi₀Icc, hi₀le⟩
  rw [Finset.mem_Icc] at hi₀Icc hi₀Not
  have hri₀ : r < i₀ := by omega
  by_cases hi₀_min : i₀ ≤ min n m
  · have hmin_le : diagCard B (min n m) ≤ r :=
      diagCard_le_of_lt_le_lt_min B hri₀ hi₀_min le_rfl hi₀le
    exact diagCard_le_pred_of_min_lt B (lt_of_lt_of_le hri₀ hi₀_min) hmin_le (by omega)
  · have hmn : m < n := by omega
    have hdn : diagCard B n ≤ r :=
      (diagCard_anti_of_min_le B (by omega) hi₀Icc.2).trans hi₀le
    have hdn1 : diagCard B (n + 1) + 1 ≤ diagCard B n :=
      diagCard_row_succ_lt_of_col_le B hmn.le
    have hdi : diagCard B i ≤ diagCard B (n + 1) :=
      diagCard_anti_of_min_le B (by omega) hi
    omega

/-- **Diagonal Recursion for Truncated Diagonal Sums**: for every proper `n × m` Ferrers board `B`
with `2 ≤ m` and integer `1 ≤ r` with `1 ≤ B.etzionSilbersteinBound r`,
`∑_{i = 1}^{m + n - 1} min r (diagCard B i)` equals the maximum of
`n + ∑_{i = 1}^{c_{m - 2} + m - 2} min (r - 1) (diagCard (dropLastColProper B hm) i)` and
`r + ∑_{i = 1}^{c_{m - 2} + m - 2} min r (diagCard (dropLastColProper B hm) i)`. -/
theorem sum_min_diagCard_eq_max_dropLastColProper {n m : ℕ} (B : FerrersBoard n m)
    [hprop : B.IsProper] (hm : 2 ≤ m) {r : ℕ} (hr1 : 1 ≤ r)
    (hκ : 1 ≤ B.etzionSilbersteinBound r) :
    ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) =
      max
        (n + ∑ i ∈ Finset.Icc 1 (B.colHeight ⟨m - 2, by omega⟩ + m - 2),
          min (r - 1) (diagCard (dropLastColProper B hm) i))
        (r + ∑ i ∈ Finset.Icc 1 (B.colHeight ⟨m - 2, by omega⟩ + m - 2),
          min r (diagCard (dropLastColProper B hm) i)) := by
  have hn1 : 1 ≤ n := hprop.row_pos
  have hd1 : diagCard B 1 = 1 := diagCard_one_of_isProper B
  have hmin1 : min r (diagCard B 1) = 1 := by rw [hd1]; omega
  let B' := dropLastColProper B hm
  let L' := B.colHeight ⟨m - 2, by omega⟩ + m - 2
  have hLHS_split :
      ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) =
        1 + (∑ i ∈ Finset.Icc 2 n, min r (diagCard B i)) +
          ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min r (diagCard B i) := by
    rw [sum_Icc_one_split (by omega), sum_Icc_two_split hm hn1, hmin1, add_assoc]
  have hBranch1 :
      n + ∑ i ∈ Finset.Icc 1 L', min (r - 1) (diagCard B' i) =
        1 + (∑ i ∈ Finset.Icc 2 n, min r (diagCard B i)) +
          ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min (r - 1) (diagCard B i) := by
    rw [sum_Icc_min_dropLastColProper_eq B hm hn1 (r - 1), sum_Icc_two_split hm hn1]
    have h2n :
        ∑ i ∈ Finset.Icc 2 n, min r (diagCard B i) =
          (∑ i ∈ Finset.Icc 2 n, min (r - 1) (diagCard B' (i - 1))) + (n - 1) := by
      have hterm : ∀ i ∈ Finset.Icc 2 n,
          min r (diagCard B i) = min (r - 1) (diagCard B' (i - 1)) + 1 := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
        have heq := diagCard_eq_succ_dropLastColProper B hm (by omega) hin
        change diagCard B i = diagCard B' (i - 1) + 1 at heq; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, Nat.card_Icc]
      congr 1
    have htail :
        ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min (r - 1) (diagCard B' (i - 1)) =
          ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min (r - 1) (diagCard B i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [diagCard_eq_dropLastColProper_of_gt B hm (Finset.mem_Icc.mp hi).1]
    rw [htail, h2n]; dsimp only [B']; omega
  set In := (Finset.Icc 1 n).filter fun i ↦ diagCard B i ≤ r
  have hIn_split :
      In.card = 1 + ((Finset.Icc 2 n).filter fun i ↦ diagCard B i ≤ r).card := by
    have hins : In = insert 1 ((Finset.Icc 2 n).filter fun i ↦ diagCard B i ≤ r) := by
      ext i
      simp only [In, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hi1, hin⟩, hle⟩
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨by omega, hin⟩, hle⟩
      · rintro (rfl | ⟨⟨hi2, hin⟩, hle⟩)
        · exact ⟨⟨le_rfl, hn1⟩, by rw [hd1]; exact hr1⟩
        · exact ⟨⟨by omega, hin⟩, hle⟩
    have hnot : (1 : ℕ) ∉ (Finset.Icc 2 n).filter fun i ↦ diagCard B i ≤ r := by simp
    rw [hins, Finset.card_insert_of_notMem hnot, add_comm]
  have hLHS_eq_In :
      ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) =
        In.card + ∑ i ∈ Finset.Icc 1 L', min r (diagCard B' i) := by
    rw [hLHS_split, sum_Icc_min_dropLastColProper_eq B hm hn1 r, sum_Icc_two_split hm hn1]
    have h2n :
        ∑ i ∈ Finset.Icc 2 n, min r (diagCard B i) =
          (∑ i ∈ Finset.Icc 2 n, min r (diagCard B' (i - 1))) +
            ((Finset.Icc 2 n).filter fun i ↦ diagCard B i ≤ r).card := by
      have hterm : ∀ i ∈ Finset.Icc 2 n,
          min r (diagCard B i) =
            min r (diagCard B' (i - 1)) + if diagCard B i ≤ r then 1 else 0 := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
        have heq := diagCard_eq_succ_dropLastColProper B hm (by omega) hin
        change diagCard B i = diagCard B' (i - 1) + 1 at heq
        split_ifs with hle <;> omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have htail :
        ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min r (diagCard B' (i - 1)) =
          ∑ i ∈ Finset.Icc (n + 1) (m + n - 1), min r (diagCard B i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [diagCard_eq_dropLastColProper_of_gt B hm (Finset.mem_Icc.mp hi).1]
    rw [h2n, htail, hIn_split]; dsimp only [B']; omega
  have hr_le_In : r ≤ In.card := by
    have hrn : r ≤ n := (B.le_min_of_etzionSilbersteinBound_pos hr1 hκ).trans (min_le_left n m)
    have hsub : Finset.Icc 1 r ⊆ In := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hir.trans hrn⟩,
        (diagCard_eq_of_one_le_etzionSilbersteinBound B hr1 hκ hi).trans_le hir⟩
    calc r = (Finset.Icc 1 r).card := by simp [Nat.card_Icc]
      _ ≤ In.card := Finset.card_le_card hsub
  have hB1_le :
      n + ∑ i ∈ Finset.Icc 1 L', min (r - 1) (diagCard B' i) ≤
        ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) := by
    rw [hBranch1, hLHS_split]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ by omega) _
  have hB2_le :
      r + ∑ i ∈ Finset.Icc 1 L', min r (diagCard B' i) ≤
        ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) := by
    rw [hLHS_eq_In]; exact Nat.add_le_add_right hr_le_In _
  rcases eq_or_lt_of_le hr_le_In with heq | hlt
  · apply le_antisymm _ (max_le hB1_le hB2_le)
    rw [hLHS_eq_In, ← heq]; exact le_max_right _ _
  · have hB1_eq :
        n + ∑ i ∈ Finset.Icc 1 L', min (r - 1) (diagCard B' i) =
          ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) := by
      rw [hBranch1, hLHS_split]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle := diagCard_le_pred_of_lt_card_filter_row B hr1 hκ hlt (Finset.mem_Icc.mp hi).1
      omega
    apply le_antisymm _ (max_le hB1_le hB2_le)
    rw [← hB1_eq]; exact le_max_left _ _

/-! ### Closed formula for `natDegree (haglundRankPoly B r)` and `natTrailingDegree` -/

private theorem natDegree_add_eq_max_of_leadingCoeff_pos {P Q : ℤ[X]} (hP : 0 < P.leadingCoeff)
    (hQ : 0 < Q.leadingCoeff) :
    (P + Q).natDegree = max P.natDegree Q.natDegree := by
  apply le_antisymm (Polynomial.natDegree_add_le P Q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_add]
  rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add,
      ← Polynomial.leadingCoeff]
    exact hQ.ne'
  · rw [heq, max_self, ← heq, ← Polynomial.leadingCoeff, heq, ← Polynomial.leadingCoeff]; omega
  · rw [max_eq_left hgt.le, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, add_zero,
      ← Polynomial.leadingCoeff]
    exact hP.ne'

private theorem x_pow_sub_x_pow_deg_and_lc {n r₀ : ℕ} (hrn : r₀ < n) :
    ((Polynomial.X : ℤ[X]) ^ n - Polynomial.X ^ r₀).natDegree = n ∧
      0 < ((Polynomial.X : ℤ[X]) ^ n - Polynomial.X ^ r₀).leadingCoeff := by
  have hdeg_lt : ((Polynomial.X : ℤ[X]) ^ r₀).degree < ((Polynomial.X : ℤ[X]) ^ n).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast hrn
  have hdeg : ((Polynomial.X : ℤ[X]) ^ n - Polynomial.X ^ r₀).degree =
      ((Polynomial.X : ℤ[X]) ^ n).degree := by
    rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]; rwa [Polynomial.degree_neg]
  have hndeg : ((Polynomial.X : ℤ[X]) ^ n - Polynomial.X ^ r₀).natDegree = n := by
    rw [Polynomial.natDegree_eq_of_degree_eq hdeg, Polynomial.natDegree_X_pow]
  have hlc : ((Polynomial.X : ℤ[X]) ^ n - Polynomial.X ^ r₀).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hndeg, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hrn),
      sub_zero]
  exact ⟨hndeg, by rw [hlc]; exact zero_lt_one⟩

private theorem one_le_etzionSilbersteinBound_dropLastCol_of_succ {n m r₀ : ℕ}
    (B : FerrersBoard n (m + 1)) (hr₀ : 1 ≤ r₀)
    (hκ : 1 ≤ B.etzionSilbersteinBound (r₀ + 1)) :
    1 ≤ B.dropLastCol.etzionSilbersteinBound r₀ := by
  rw [B.dropLastCol.le_etzionSilbersteinBound_iff hr₀]
  intro j hj
  have hkappa_eq : B.dropLastCol.kappaAt r₀ j = B.kappaAt (r₀ + 1) j := by
    rw [FerrersBoard.kappaAt_def, FerrersBoard.kappaAt_def]
    refine Finset.sum_bij (fun t _ ↦ t.castSucc) ?_ ?_ ?_ ?_
    · intro t ht
      have ht_lt : t.1 + r₀ < m + 1 + j := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc]; omega⟩
    · intro t₁ _ t₂ _ h; exact Fin.castSucc_inj.mp h
    · intro t ht
      have ht_lt : t.1 + (r₀ + 1) < m + 1 + 1 + j := (Finset.mem_filter.mp ht).2
      have hne_last : t ≠ Fin.last m := fun heq ↦ by rw [heq, Fin.val_last] at ht_lt; omega
      obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
      refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [Fin.val_castSucc] at ht_lt; omega
    · intro t _; rw [FerrersBoard.colHeight_dropLastCol]
  rw [hkappa_eq]
  exact hκ.trans (B.etzionSilbersteinBound_le_kappaAt (by omega))

private theorem diagCard_le_of_nonAttackingRooks_eq_empty {n m r₀ : ℕ} (B : FerrersBoard n m)
    (hemp : nonAttackingRooks B (r₀ + 1) = ∅) (i : ℕ) :
    diagCard B i ≤ r₀ := by
  by_contra hgt
  have hle : r₀ + 1 ≤ (diagCells B i).card := by rw [← diagCard_def]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hle
  have hCmem : C ∈ nonAttackingRooks B (r₀ + 1) := by
    refine mem_nonAttackingRooks.mpr ⟨?_, hCcard, ?_⟩
    · exact hCsub.trans (by rw [diagCells_def]; exact Finset.inter_subset_right)
    · exact isNonAttacking_of_subset_boardDiag
        (hCsub.trans (by rw [diagCells_def]; exact Finset.inter_subset_left))
  rw [hemp] at hCmem; exact Finset.notMem_empty C hCmem

/-- **Closed Formula for the Degree of Haglund's Rank Polynomial**: for every proper `n × m`
Ferrers board `B` and integer `1 ≤ r` with `1 ≤ B.etzionSilbersteinBound r`,
`(haglundRankPoly B r).natDegree = ∑_{i = 1}^{m + n - 1} min r (diagCard B i)`. -/
theorem natDegree_haglundRankPoly_eq_sum_min_diagCard {n m : ℕ} (B : FerrersBoard n m)
    [hprop : B.IsProper] {r : ℕ} (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r) :
    (haglundRankPoly B r).natDegree =
      ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) := by
  induction m generalizing n r with
  | zero => exact absurd hprop.col_pos (Nat.not_lt_zero 0)
  | succ m ih =>
    rcases m with _ | m'
    · have hr_min := B.le_min_of_etzionSilbersteinBound_pos hr1 hκ
      have hr_eq : r = 1 := by omega
      subst hr_eq
      have hc_last : B.colHeight (Fin.last 0) = n := hprop.colHeight_last
      have hpoly : haglundRankPoly B 1 = Polynomial.X ^ n - 1 := by
        rw [haglundRankPoly_succ_col_of_le B (Nat.zero_le _), hc_last,
          haglundRankPoly_col_zero_succ, mul_zero, zero_add, pow_zero, haglundRankPoly_zero,
          mul_one]
      have hndeg : (haglundRankPoly B 1).natDegree = n := by
        rw [hpoly, ← pow_zero (Polynomial.X : ℤ[X])]
        exact (x_pow_sub_x_pow_deg_and_lc hprop.row_pos).1
      rw [hndeg]
      have hdiag1 : ∀ i ∈ Finset.Icc 1 n, diagCard B i = 1 := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        apply le_antisymm ((diagCard_le_min B i).trans (min_le_right n 1))
        rw [diagCard_def, Finset.one_le_card]
        refine ⟨(⟨i - 1, by omega⟩, ⟨0, Nat.zero_lt_one⟩), mem_diagCells.mpr ⟨?_, ?_⟩⟩
        · rw [mem_boardDiag]; dsimp only; omega
        · exact hprop.last_col_mem _
      have hsum : ∑ i ∈ Finset.Icc 1 (1 + n - 1), min 1 (diagCard B i) = n := by
        rw [show 1 + n - 1 = n from by omega]
        have hcongr : ∑ i ∈ Finset.Icc 1 n, min 1 (diagCard B i) = ∑ _ ∈ Finset.Icc 1 n, 1 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hdiag1 i hi, min_self]
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
      exact hsum.symm
    · have hm : 2 ≤ m' + 1 + 1 := by omega
      rcases r with _ | r₀
      · omega
      have hr_min := B.le_min_of_etzionSilbersteinBound_pos hr1 hκ
      have hrn : r₀ + 1 ≤ n := hr_min.trans (min_le_left n (m' + 1 + 1))
      have hc_last : B.colHeight (Fin.last (m' + 1)) = n := by
        simpa [Fin.last] using hprop.colHeight_last
      set B' := dropLastColProper B hm
      set L' := B.colHeight ⟨m' + 1 + 1 - 2, by omega⟩ + (m' + 1 + 1) - 2
      have hL'_eq : (m' + 1) + B.colHeight ⟨m' + 1 + 1 - 2, by omega⟩ - 1 = L' := by omega
      have hrec_poly :
           haglundRankPoly B (r₀ + 1) =
            Polynomial.X ^ (r₀ + 1) * haglundRankPoly B' (r₀ + 1) +
              (Polynomial.X ^ n - Polynomial.X ^ r₀) * haglundRankPoly B' r₀ := by
        rw [haglundRankPoly_succ_col_of_le B (by rw [hc_last]; omega), hc_last,
          ← haglundRankPoly_dropLastColProper B hm (r₀ + 1),
          ← haglundRankPoly_dropLastColProper B hm r₀]
      have hB'r₀ :
          0 < (haglundRankPoly B' r₀).leadingCoeff ∧
            (haglundRankPoly B' r₀).natDegree =
              ∑ i ∈ Finset.Icc 1 L', min r₀ (diagCard B' i) := by
        rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀_pos
        · simp
        · have hκ' : 1 ≤ B'.etzionSilbersteinBound r₀ := by
            rw [etzionSilbersteinBound_dropLastColProper B hm]
            exact one_le_etzionSilbersteinBound_dropLastCol_of_succ B hr₀_pos hκ
          have hq' : qRookPoly B' r₀ ≠ 0 :=
            (qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound B' hr₀_pos).mpr hκ'
          refine ⟨leadingCoeff_haglundRankPoly_pos B' r₀ hq', ?_⟩
          rw [ih B' hr₀_pos hκ', hL'_eq]
      obtain ⟨hX_deg, hX_lc⟩ := x_pow_sub_x_pow_deg_and_lc (show r₀ < n from hrn)
      set P₂ := (Polynomial.X ^ n - Polynomial.X ^ r₀ : ℤ[X]) * haglundRankPoly B' r₀
      have hP₂_lc : 0 < P₂.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul]; exact mul_pos hX_lc hB'r₀.1
      have hP₂_deg : P₂.natDegree = n + ∑ i ∈ Finset.Icc 1 L', min r₀ (diagCard B' i) := by
        have hne1 : (Polynomial.X ^ n - Polynomial.X ^ r₀ : ℤ[X]) ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mp hX_lc.ne'
        have hne2 : haglundRankPoly B' r₀ ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mp hB'r₀.1.ne'
        rw [Polynomial.natDegree_mul hne1 hne2, hX_deg, hB'r₀.2]
      have hrec_diag := sum_min_diagCard_eq_max_dropLastColProper B hm hr1 hκ
      simp only [Nat.add_sub_cancel] at hrec_diag
      by_cases hq1 : qRookPoly B' (r₀ + 1) = 0
      · have hemp : nonAttackingRooks B' (r₀ + 1) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
            ((qRookPoly_ne_zero_iff B' (r₀ + 1)).mpr hne) hq1
        have hh1 : haglundRankPoly B' (r₀ + 1) = 0 := haglundRankPoly_eq_zero_of_eq_empty hemp
        have hsum_eq :
            ∑ i ∈ Finset.Icc 1 L', min (r₀ + 1) (diagCard B' i) =
              ∑ i ∈ Finset.Icc 1 L', min r₀ (diagCard B' i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle := diagCard_le_of_nonAttackingRooks_eq_empty B' hemp i; omega
        rw [hrec_poly, hh1, mul_zero, zero_add, hP₂_deg, hrec_diag, hsum_eq,
          max_eq_left (Nat.add_le_add_right hrn _)]
      · have hκ1 : 1 ≤ B'.etzionSilbersteinBound (r₀ + 1) :=
          (qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound B' (by omega)).mp hq1
        have hlc1 : 0 < (haglundRankPoly B' (r₀ + 1)).leadingCoeff :=
          leadingCoeff_haglundRankPoly_pos B' (r₀ + 1) hq1
        have hdeg1 :
            (haglundRankPoly B' (r₀ + 1)).natDegree =
              ∑ i ∈ Finset.Icc 1 L', min (r₀ + 1) (diagCard B' i) := by
          rw [ih B' (by omega) hκ1, hL'_eq]
        set P₁ := (Polynomial.X : ℤ[X]) ^ (r₀ + 1) * haglundRankPoly B' (r₀ + 1)
        have hP₁_lc : 0 < P₁.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul]; exact hlc1
        have hP₁_deg :
            P₁.natDegree = (r₀ + 1) + ∑ i ∈ Finset.Icc 1 L', min (r₀ + 1) (diagCard B' i) := by
          have hne2 : haglundRankPoly B' (r₀ + 1) ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mp hlc1.ne'
          rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne2,
            Polynomial.natDegree_X_pow, hdeg1]
        rw [hrec_poly, natDegree_add_eq_max_of_leadingCoeff_pos hP₁_lc hP₂_lc, hP₁_deg, hP₂_deg,
          max_comm, hrec_diag]

/-- **Closed Diagonal Formula for the Trailing Degree of `qRookPoly`**: for every proper `n × m`
Ferrers board `B` and integer `1 ≤ r` with `1 ≤ B.etzionSilbersteinBound r`,
`(qRookPoly B r).natTrailingDegree = ∑_{i = 1}^{m + n - 1} (diagCard B i - r)`. -/
theorem natTrailingDegree_qRookPoly_eq_sum_diagCard_sub {n m : ℕ} (B : FerrersBoard n m)
    [B.IsProper] {r : ℕ} (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r) :
    (qRookPoly B r).natTrailingDegree =
      ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - r) := by
  have hq : qRookPoly B r ≠ 0 :=
    (qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound B hr1).mpr hκ
  have hdu := natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly B r hq
  rw [natDegree_haglundRankPoly_eq_sum_min_diagCard B hr1 hκ, ← sum_diagCard_eq_card_cells B]
    at hdu
  have hpart :
      (∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i)) +
          ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - r) =
        ∑ i ∈ Finset.Icc 1 (m + n - 1), diagCard B i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  omega

/-- Integer `max 0 (|D_i ∩ B| - r)` presentation of
`natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`. -/
theorem cast_natTrailingDegree_qRookPoly_eq_sum_max {n m : ℕ} (B : FerrersBoard n m)
    [B.IsProper] {r : ℕ} (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r) :
    ((qRookPoly B r).natTrailingDegree : ℤ) =
      ∑ i ∈ Finset.Icc 1 (m + n - 1), max 0 ((diagCard B i : ℤ) - (r : ℤ)) := by
  rw [natTrailingDegree_qRookPoly_eq_sum_diagCard_sub B hr1 hκ, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by omega

/-! ### Rook-theoretic characterization of MDS-constructible pairs -/

/-- **Rook-Theoretic Characterization of MDS-Constructible Pairs**: for every proper `n × m`
Ferrers board `B` and integer `1 ≤ d` with `1 ≤ B.etzionSilbersteinBound d`, `(B, d)` is
MDS-constructible if and only if `B.etzionSilbersteinBound d` coincides with the trailing degree
`(qRookPoly B (d - 1)).natTrailingDegree`. -/
theorem isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree {n m : ℕ}
    (B : FerrersBoard n m) [B.IsProper] {d : ℕ} (hd1 : 1 ≤ d)
    (hκ : 1 ≤ B.etzionSilbersteinBound d) :
    IsMDSConstructible B d ↔
      B.etzionSilbersteinBound d = (qRookPoly B (d - 1)).natTrailingDegree := by
  have hd_min : d ≤ min n m := B.le_min_of_etzionSilbersteinBound_pos hd1 hκ
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · have htd0 : (qRookPoly B 0).natTrailingDegree = B.cells.card := by
      rw [qRookPoly_zero, ← one_mul ((Polynomial.X : ℤ[X]) ^ B.cells.card),
        Polynomial.natTrailingDegree_mul_X_pow one_ne_zero, Polynomial.natTrailingDegree_one,
        zero_add]
    simp only [Nat.sub_self, FerrersBoard.etzionSilbersteinBound_one, htd0]
    exact ⟨fun _ ↦ trivial, fun _ ↦ isMDSConstructible_one B⟩
  · have hr1 : 1 ≤ d - 1 := by omega
    have hκ_pred : 1 ≤ B.etzionSilbersteinBound (d - 1) :=
      hκ.trans (B.etzionSilbersteinBound_anti hr1 (Nat.sub_le d 1))
    rw [isMDSConstructible_iff, natTrailingDegree_qRookPoly_eq_sum_diagCard_sub B hr1 hκ_pred]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hd1, hd_min, h⟩⟩

/-- Non-degenerate positive witness on the non-rectangular proper `5 × 5` diagram
`exampleFiveBoard = [1, 3, 3, 4, 5]` at `d = 4`:
`κ = 3 = (qRookPoly exampleFiveBoard 3).natTrailingDegree`, so `(exampleFiveBoard, 4)` is
MDS-constructible. -/
theorem isMDSConstructible_exampleFiveBoard_four :
    exampleFiveBoard.IsProper ∧
      exampleFiveBoard.etzionSilbersteinBound 4 = 3 ∧
      (qRookPoly exampleFiveBoard 3).natTrailingDegree = 3 ∧
      IsMDSConstructible exampleFiveBoard 4 := by
  have hκ : exampleFiveBoard.etzionSilbersteinBound 4 = 3 := by decide
  have hκ3 : 1 ≤ exampleFiveBoard.etzionSilbersteinBound 3 := by decide
  have htd : (qRookPoly exampleFiveBoard 3).natTrailingDegree = 3 := by
    rw [natTrailingDegree_qRookPoly_eq_sum_diagCard_sub exampleFiveBoard (by omega) hκ3]
    decide
  refine ⟨inferInstance, hκ, htd, ?_⟩
  rw [isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree exampleFiveBoard
    (by omega) (by omega), hκ, htd]

/-- Non-degenerate negative witness on `FerrersBoard.full 5 6` at `d = 4`:
`κ(full 5 6, 4) = 12`, whereas `(qRookPoly (full 5 6) 3).natTrailingDegree = 6`, so
`(full 5 6, 4)` is not MDS-constructible. -/
theorem not_isMDSConstructible_full_five_six_four :
    (FerrersBoard.full 5 6).IsProper ∧
      (FerrersBoard.full 5 6).etzionSilbersteinBound 4 = 12 ∧
      (qRookPoly (FerrersBoard.full 5 6) 3).natTrailingDegree = 6 ∧
      ¬ IsMDSConstructible (FerrersBoard.full 5 6) 4 := by
  have hκ4 : (FerrersBoard.full 5 6).etzionSilbersteinBound 4 = 12 := by
    rw [FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]; decide
  have hκ3 : 1 ≤ (FerrersBoard.full 5 6).etzionSilbersteinBound 3 := by
    rw [FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]; decide
  have htd : (qRookPoly (FerrersBoard.full 5 6) 3).natTrailingDegree = 6 := by
    rw [natTrailingDegree_qRookPoly_eq_sum_diagCard_sub (FerrersBoard.full 5 6) (by omega) hκ3]
    decide
  refine ⟨inferInstance, hκ4, htd, ?_⟩
  rw [isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree (FerrersBoard.full 5 6)
    (by omega) (by omega), hκ4, htd]
  omega

end Papers.arxiv_2209_05114
