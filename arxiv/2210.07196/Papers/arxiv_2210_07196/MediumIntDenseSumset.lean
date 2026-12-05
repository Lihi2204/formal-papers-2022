module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Integer Core Sumset Solver for `arXiv:2210.07196`

This module provides the dense integer sumset covering lemmas used to establish the
unconditional integer medium-subset Cauchy–Davenport bound in `MediumIntSubsetSumset`:

1. `dense_int_zero_holes_sumset`: deterministic `O(√n)` subset covering of `[0, 2n - 2]` for
   hole-free intervals `A = B = [0, n - 1]`.
2. `dense_int_no_cuts_sumset`: dyadic-scale and middle-bridge covering via iterative greedy
   residue-class hitting for dense subsets `A, B ⊆ ℤ` satisfying the prefix and suffix hole-density
   conditions (`40 * hl(j) < j` and `40 * hr(j) < j`).

## Main declarations

* `Papers.arxiv_2210_07196.dense_int_zero_holes_sumset`
* `Papers.arxiv_2210_07196.dense_int_no_cuts_sumset`

## Source correspondence

Internal supporting machinery for the integer medium-subset Cauchy–Davenport theorem in
Section 2.2 of `main.tex` (`arXiv:2210.07196`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Deterministic Hole-Free Sumset Covering -/

private lemma card_le_max_add_one {A : Finset ℤ} (hA : A.Nonempty) (hAnn : ∀ a ∈ A, 0 ≤ a) :
    #A ≤ (A.max' hA).toNat + 1 := by
  have hsub : A ⊆ Finset.Icc 0 (A.max' hA) := fun a ha ↦
    Finset.mem_Icc.mpr ⟨hAnn a ha, Finset.le_max' A a ha⟩
  have hc := Finset.card_le_card hsub
  have hmax_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  rw [Int.card_Icc, sub_zero] at hc
  omega

private lemma eq_Icc_of_nonneg_card_max {A : Finset ℤ} (hA : A.Nonempty)
    (hnn : ∀ a ∈ A, 0 ≤ a) (hcard : (A.max' hA).toNat + 1 = #A) :
    A = Finset.Icc 0 (A.max' hA) := by
  have hsub : A ⊆ Finset.Icc 0 (A.max' hA) := fun a ha ↦
    Finset.mem_Icc.mpr ⟨hnn a ha, Finset.le_max' A a ha⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hmax_nn : 0 ≤ A.max' hA := hnn _ (Finset.max'_mem A hA)
  rw [Int.card_Icc, sub_zero]; omega

/-- Deterministic `O(√n)` subset covering for hole-free equal-sized integer intervals
`A = B = [0, n - 1]`: using `m = Nat.sqrt n + 1`, `A'` and `B'` have size at most `6 * √n` and
satisfy `2 * n - 1 ≤ #(A' + B')`. -/
theorem dense_int_zero_holes_sumset {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hzero : (A.max' hA).toNat + (B.max' hB).toNat + 2 = 2 * #A) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 6 * Real.sqrt (#A : ℝ) ∧
      (#B' : ℝ) ≤ 6 * Real.sqrt (#A : ℝ) ∧
      2 * #A - 1 ≤ #(A' + B') := by
  set n : ℕ := #A
  have hn_pos : 1 ≤ n := hA.card_pos
  have hA_max_ge := card_le_max_add_one hA hAnn
  have hB_max_ge := card_le_max_add_one hB hBnn
  have hA_max : (A.max' hA).toNat + 1 = #A := by omega
  have hB_max : (B.max' hB).toNat + 1 = #B := by omega
  have hmaxA_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  have hmaxB_nn : 0 ≤ B.max' hB := hBnn _ (Finset.max'_mem B hB)
  have hA_eq : A = Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
    have h := eq_Icc_of_nonneg_card_max hA hAnn hA_max
    have heq : A.max' hA = (n : ℤ) - 1 := by omega
    rwa [heq] at h
  have hB_eq : B = Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
    have h := eq_Icc_of_nonneg_card_max hB hBnn hB_max
    have heq : B.max' hB = (n : ℤ) - 1 := by omega
    rwa [heq] at h
  set m : ℕ := Nat.sqrt n + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_sq : n < m ^ 2 := by simpa [m, sq] using Nat.lt_succ_sqrt n
  set A_lo : Finset ℤ := Finset.Ico (0 : ℤ) (m : ℤ) |>.filter fun x ↦ x ≤ (n : ℤ) - 1
  set A_hi : Finset ℤ := Finset.Icc ((n : ℤ) - (m : ℤ)) ((n : ℤ) - 1) |>.filter fun x ↦ 0 ≤ x
  set A' : Finset ℤ := A_lo ∪ A_hi
  set B_lo : Finset ℤ :=
    (Finset.range m).image (fun k : ℕ ↦ (k * m : ℤ)) |>.filter fun x ↦ x ≤ (n : ℤ) - 1
  set B_hi : Finset ℤ :=
    (Finset.range m).image (fun k : ℕ ↦ (n : ℤ) - 1 - (k * m : ℤ)) |>.filter fun x ↦ 0 ≤ x
  set B' : Finset ℤ := B_lo ∪ B_hi
  have hA'_sub : A' ⊆ A := by
    rw [hA_eq]; intro x hx
    simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
      A_lo, A_hi] at hx
    rcases hx with ⟨⟨hx0, _⟩, hxn⟩ | ⟨⟨_, hxn⟩, hx0⟩ <;> exact Finset.mem_Icc.mpr ⟨hx0, hxn⟩
  have hB'_sub : B' ⊆ B := by
    rw [hB_eq]; intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx <;> rw [Finset.mem_filter, Finset.mem_image] at hx
    · rcases hx with ⟨⟨k, _, rfl⟩, hxn⟩; exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, hxn⟩
    · rcases hx with ⟨⟨k, _, rfl⟩, hx0⟩
      exact Finset.mem_Icc.mpr ⟨hx0, by
        have hkm : (0 : ℤ) ≤ (k : ℤ) * (m : ℤ) :=
          Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg m)
        linarith only [hkm]⟩
  have hA'_card : #A' ≤ 2 * m := by
    have h1 : #A_lo ≤ m := (Finset.card_filter_le _ _).trans_eq (by
      rw [Int.card_Ico, sub_zero]; exact Int.toNat_natCast m)
    have h2 : #A_hi ≤ m := (Finset.card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hB'_card : #B' ≤ 2 * m := by
    have h1 : #B_lo ≤ m := (Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans_eq (Finset.card_range m))
    have h2 : #B_hi ≤ m := (Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans_eq (Finset.card_range m))
    exact (Finset.card_union_le _ _).trans (by omega)
  have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 6 * Real.sqrt (n : ℝ) := by
    have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
    have hm_real : (m : ℝ) = (Nat.sqrt n : ℝ) + 1 := by push_cast [m]; rfl
    push_cast; linarith only [hm_real, hsq_le, h1_le]
  have hcover : Finset.Icc (0 : ℤ) (2 * (n : ℤ) - 2) ⊆ A' + B' := by
    intro z hz; rw [Finset.mem_Icc] at hz
    rcases le_or_gt z ((n : ℤ) - 1) with hz_lo | hz_hi
    · let zn : ℕ := z.toNat
      have hzn : (zn : ℤ) = z := Int.toNat_of_nonneg hz.1
      have hqr : (zn / m) * m + zn % m = zn := by rw [mul_comm]; exact Nat.div_add_mod zn m
      have hr_lt : zn % m < m := Nat.mod_lt zn hm_pos
      have h1 : (zn / m) * m ≤ zn := by omega
      have h2 : zn < n := by omega
      have hq_lt : zn / m < m := by nlinarith only [h1, hm_sq, h2]
      have hr_mem : ((zn % m : ℕ) : ℤ) ∈ A_lo := by
        simp only [A_lo, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hq_mem : ((zn / m : ℕ) * (m : ℤ) : ℤ) ∈ B_lo := by
        simp only [B_lo, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        exact ⟨⟨zn / m, hq_lt, by push_cast; ring⟩, by omega⟩
      exact Finset.mem_add.mpr ⟨_, Finset.mem_union_left _ hr_mem,
        _, Finset.mem_union_left _ hq_mem, by omega⟩
    · let wn : ℕ := ((2 * (n : ℤ) - 2) - z).toNat
      have hwn : (wn : ℤ) = (2 * (n : ℤ) - 2) - z := Int.toNat_of_nonneg (by omega)
      have hqr : (wn / m) * m + wn % m = wn := by rw [mul_comm]; exact Nat.div_add_mod wn m
      have hr_lt : wn % m < m := Nat.mod_lt wn hm_pos
      have h1 : (wn / m) * m ≤ wn := by omega
      have h2 : wn < n := by omega
      have hq_lt : wn / m < m := by nlinarith only [h1, hm_sq, h2]
      have hr_mem : ((n : ℤ) - 1 - (wn % m : ℕ)) ∈ A_hi := by
        simp only [A_hi, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hq_mem : ((n : ℤ) - 1 - ((wn / m : ℕ) * (m : ℤ))) ∈ B_hi := by
        simp only [B_hi, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        exact ⟨⟨wn / m, hq_lt, by push_cast; ring⟩, by omega⟩
      exact Finset.mem_add.mpr ⟨_, Finset.mem_union_right _ hr_mem,
        _, Finset.mem_union_right _ hq_mem, by omega⟩
  have hsum_card : 2 * n - 1 ≤ #(A' + B') := by
    have hc := Finset.card_le_card hcover; rw [Int.card_Icc, sub_zero] at hc; omega
  exact ⟨A', hA'_sub, B', hB'_sub,
    (Nat.cast_le.mpr hA'_card).trans h2m_le, (Nat.cast_le.mpr hB'_card).trans h2m_le, hsum_card⟩

/-! ### Prefix and Suffix Hole Bounds under No-Cut Hypotheses -/

private lemma card_filter_lt_orderEmbOfFin {s : Finset ℤ} {k : ℕ} (h : #s = k) (j : Fin k) :
    #(s.filter (· < s.orderEmbOfFin h j)) = (j : ℕ) := by
  let emb := s.orderEmbOfFin h
  have hsub : s.filter (· < emb j) =
      (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < (j : ℕ)).image emb := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, hlt⟩
      have hy_range : y ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin s h]; exact hy
      obtain ⟨i, rfl⟩ := hy_range
      exact ⟨i, emb.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h i, emb.lt_iff_lt.mpr hi⟩
  rw [hsub, Finset.card_image_of_injective _ emb.injective]
  have heq : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < (j : ℕ)) =
      (Finset.range (j : ℕ)).attach.image fun i ↦
        ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_range, Fin.mk.injEq, Subtype.exists]
    exact ⟨fun hij ↦ ⟨i, hij, rfl⟩, fun ⟨_, hik, h⟩ ↦ h ▸ hik⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Finset.card_range]

private lemma card_sdiff_Icc_le_of_no_cuts {A B : Finset ℤ}
    (hA : A.Nonempty) (_hB : B.Nonempty) (hAB : #A = #B)
    (h0A : (0 : ℤ) ∈ A) (hAnn : ∀ a ∈ A, 0 ≤ a)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j)
    {T : ℕ} (hT : (T : ℤ) ≤ A.max' hA) :
    #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) ≤ (A.max' hA).toNat + 1 - #A ∧
      40 * #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) ≤ T := by
  set S : Finset ℤ := A.filter (· ≤ (T : ℤ))
  have hS_eq : Finset.Icc (0 : ℤ) (T : ℤ) ∩ A = S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter, S]
    exact ⟨fun ⟨⟨_, hxT⟩, hxA⟩ ↦ ⟨hxA, hxT⟩, fun ⟨hxA, hxT⟩ ↦ ⟨⟨hAnn x hxA, hxT⟩, hxA⟩⟩
  have hIcc_card : #(Finset.Icc (0 : ℤ) (T : ℤ)) = T + 1 := by rw [Int.card_Icc, sub_zero]; omega
  have hcard_sdiff : #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) = T + 1 - #S := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.Icc (0 : ℤ) (T : ℤ)) A
    rw [hIcc_card, hS_eq] at h1; omega
  have hS_pos : 1 ≤ #S := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0A, by omega⟩⟩
  have hS_le_T : #S ≤ T + 1 := (Finset.card_le_card fun x hx ↦ Finset.mem_Icc.mpr
    ⟨hAnn x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩).trans_eq hIcc_card
  have hS_le_A : #S ≤ #A := Finset.card_filter_le _ _
  by_cases hSA : #S = #A
  · have hA_sub_S : A ⊆ S :=
      (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hSA.symm.le).symm.subset
    have hmax_le : A.max' hA ≤ (T : ℤ) := (Finset.mem_filter.mp (hA_sub_S (Finset.max'_mem A hA))).2
    have hmax_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
    have hT_eq : T = (A.max' hA).toNat := by
      rw [← Int.toNat_of_nonneg hmax_nn] at hmax_le hT; exact Int.ofNat.inj (le_antisymm hT hmax_le)
    have h1 : #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) = (A.max' hA).toNat + 1 - #A := by
      rw [hcard_sdiff, hSA, hT_eq]
    refine ⟨h1.le, ?_⟩
    by_cases hA1 : #A ≤ 1
    · have hmax0 : A.max' hA = 0 := le_antisymm
        (Finset.max'_le A hA 0 fun x hx ↦ (Finset.card_le_one.mp hA1 x hx 0 h0A).le)
        (Finset.le_max' A 0 h0A)
      have hT0 : T = 0 := by rw [hT_eq, hmax0]; rfl
      rw [h1, hmax0, hT0]; omega
    · set j : ℕ := #A - 1
      set u : ℤ := A.max' hA
      have huA : u ∈ A := Finset.max'_mem A hA
      have hfu : #(A.filter (· < u)) = j := by
        have hsub : A.filter (· < u) = A.erase u := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxu.ne, hxA⟩, fun ⟨hne, hxA⟩ ↦
            ⟨hxA, lt_of_le_of_ne (Finset.le_max' A x hxA) hne⟩⟩
        rw [hsub, Finset.card_erase_of_mem huA]
      have hlt := hleft u huA (B.orderEmbOfFin hAB.symm ⟨j, by omega⟩)
        (Finset.orderEmbOfFin_mem B hAB.symm ⟨j, by omega⟩) j (by omega) hfu
        (card_filter_lt_orderEmbOfFin hAB.symm ⟨j, by omega⟩)
      have hu_eq : u.toNat = T := hT_eq.symm
      omega
  · have hA_gt : (A.filter ((T : ℤ) < ·)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : A ⊆ S := fun x hx ↦ Finset.mem_filter.mpr ⟨hx, by
        by_contra hlt; push Not at hlt
        exact Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨hx, hlt⟩)⟩
      exact hSA (le_antisymm hS_le_A (Finset.card_le_card hsub))
    set u : ℤ := (A.filter ((T : ℤ) < ·)).min' hA_gt
    have hu_mem := Finset.mem_filter.mp (Finset.min'_mem _ hA_gt)
    have huA : u ∈ A := hu_mem.1
    have huT : (T : ℤ) < u := hu_mem.2
    have hfu_eq : A.filter (· < u) = S := by
      ext x; simp only [Finset.mem_filter, S]
      refine ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hxT⟩ ↦ ⟨hxA, lt_of_le_of_lt hxT huT⟩⟩
      by_contra hlt; push Not at hlt
      have hle : u ≤ x := Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hxA, by linarith only [hlt]⟩)
      linarith only [hxu, hle]
    set j : ℕ := #S
    have hj_lt : j < #A := by omega
    have hlt := hleft u huA (B.orderEmbOfFin hAB.symm ⟨j, hj_lt⟩)
      (Finset.orderEmbOfFin_mem B hAB.symm ⟨j, hj_lt⟩) j hS_pos (hfu_eq.symm ▸ rfl)
      (card_filter_lt_orderEmbOfFin hAB.symm ⟨j, hj_lt⟩)
    have hu_nn : 0 ≤ u := hAnn u huA
    have hu_ge : T + 1 ≤ u.toNat := Int.ofNat_le.mp (by
      rw [Int.toNat_of_nonneg hu_nn]; push_cast; linarith only [huT])
    have hj_le_u : j ≤ u.toNat := by omega
    have h40_u : 40 * (u.toNat - j) < j := by omega
    have h40 : 40 * #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) ≤ T := by rw [hcard_sdiff]; omega
    have hu_le_max : u ≤ A.max' hA := Finset.le_max' A u huA
    have h_tail : #A - j ≤ (A.max' hA).toNat - u.toNat + 1 := by
      set A_hi : Finset ℤ := A.filter (u ≤ ·)
      have hdisj : Disjoint S A_hi := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
        have : x ≤ (T : ℤ) := h1; linarith only [this, huT, h2]
      have hunion : S ∪ A_hi = A := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, S, A_hi]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
        by_cases hxu : x < u
        · exact Or.inl ⟨hx, by
            by_contra hgt; push Not at hgt
            have hle : u ≤ x := Finset.min'_le _ x
              (Finset.mem_filter.mpr ⟨hx, by linarith only [hgt]⟩)
            linarith only [hxu, hle]⟩
        · exact Or.inr ⟨hx, by linarith only [hxu]⟩
      have hcard_hi : #A_hi = #A - j := by
        have hsum := Finset.card_union_of_disjoint hdisj; rw [hunion] at hsum; omega
      have hsub_hi : A_hi ⊆ Finset.Icc u (A.max' hA) := fun x hx ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2,
          Finset.le_max' A x (Finset.mem_filter.mp hx).1⟩
      have hc := Finset.card_le_card hsub_hi
      rw [Int.card_Icc] at hc
      have hmax_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
      have hc' : ((#A - j : ℕ) : ℤ) ≤ A.max' hA + 1 - u := by
        rw [← hcard_hi]
        have : (#A_hi : ℤ) ≤ (A.max' hA + 1 - u).toNat := by exact_mod_cast hc
        rwa [Int.toNat_of_nonneg (by linarith only [hu_le_max])] at this
      push_cast [show j ≤ #A by omega] at hc'
      have hmax_eq : (A.max' hA : ℤ) = ((A.max' hA).toNat : ℤ) := (Int.toNat_of_nonneg hmax_nn).symm
      have hu_eq : u = (u.toNat : ℤ) := (Int.toNat_of_nonneg hu_nn).symm
      rw [hmax_eq, hu_eq] at hc'; omega
    exact ⟨(by rw [hcard_sdiff]; omega : #(Finset.Icc (0 : ℤ) (T : ℤ) \ A) ≤ u.toNat - j).trans
      (by omega), h40⟩

private lemma Icc_40_subset_of_no_cuts {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (h0A : (0 : ℤ) ∈ A) (hAnn : ∀ a ∈ A, 0 ≤ a)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j)
    (h40 : (40 : ℤ) ≤ A.max' hA) :
    Finset.Icc (0 : ℤ) 40 ⊆ A := by
  have h := (card_sdiff_Icc_le_of_no_cuts hA hB hAB h0A hAnn hleft (T := 40) h40).2
  change 40 * #(Finset.Icc (0 : ℤ) 40 \ A) ≤ 40 at h
  have hI40 : #(Finset.Icc (0 : ℤ) 40) = 41 := by decide
  by_cases h1 : #(Finset.Icc (0 : ℤ) 40 \ A) = 0
  · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1)
  · have hcard_sdiff : #(Finset.Icc (0 : ℤ) 40 \ A) = 1 := by omega
    have hcard_inter : #(Finset.Icc (0 : ℤ) 40 ∩ A) = 40 := by
      have hc := Finset.card_sdiff_add_card_inter (Finset.Icc (0 : ℤ) 40) A
      rw [hI40] at hc; omega
    set S : Finset ℤ := A.filter (· ≤ (40 : ℤ))
    have hS_eq : Finset.Icc (0 : ℤ) 40 ∩ A = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter, S]
      exact ⟨fun ⟨⟨_, hx⟩, hxA⟩ ↦ ⟨hxA, hx⟩, fun ⟨hxA, hx⟩ ↦ ⟨⟨hAnn x hxA, hx⟩, hxA⟩⟩
    have hS_card : #S = 40 := hS_eq ▸ hcard_inter
    have hA40 : 41 ≤ #A := by
      by_contra hle
      have hA_eq40 : #A = 40 := by
        have := Finset.card_le_card (Finset.inter_subset_right : Finset.Icc (0 : ℤ) 40 ∩ A ⊆ A)
        omega
      have hinter_eq : Finset.Icc (0 : ℤ) 40 ∩ A = A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hsub : A ⊆ Finset.Icc (0 : ℤ) 40 := hinter_eq ▸ Finset.inter_subset_left
      have hmax_eq : A.max' hA = 40 :=
        le_antisymm (Finset.mem_Icc.mp (hsub (Finset.max'_mem A hA))).2 h40
      set u : ℤ := A.max' hA
      have hfu : #(A.filter (· < u)) = 39 := by
        have hsub_u : A.filter (· < u) = A.erase u := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxu.ne, hxA⟩, fun ⟨hne, hxA⟩ ↦
            ⟨hxA, lt_of_le_of_ne (Finset.le_max' A x hxA) hne⟩⟩
        rw [hsub_u, Finset.card_erase_of_mem (Finset.max'_mem A hA), hA_eq40]
      have hlt := hleft u (Finset.max'_mem A hA) (B.orderEmbOfFin hAB.symm ⟨39, by omega⟩)
        (Finset.orderEmbOfFin_mem B hAB.symm ⟨39, by omega⟩) 39 (by omega) hfu
        (card_filter_lt_orderEmbOfFin hAB.symm ⟨39, by omega⟩)
      omega
    have hA_gt : (A.filter ((40 : ℤ) < ·)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : A ⊆ S := fun x hx ↦ Finset.mem_filter.mpr ⟨hx, by
        by_contra hlt; push Not at hlt
        exact Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨hx, by linarith only [hlt]⟩)⟩
      have := Finset.card_le_card hsub; omega
    set u : ℤ := (A.filter ((40 : ℤ) < ·)).min' hA_gt
    have hu_mem := Finset.mem_filter.mp (Finset.min'_mem _ hA_gt)
    have hfu_eq : A.filter (· < u) = S := by
      ext x; simp only [Finset.mem_filter, S]
      exact ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxA, by
          by_contra hlt; push Not at hlt
          have hle : u ≤ x := Finset.min'_le _ x
            (Finset.mem_filter.mpr ⟨hxA, by linarith only [hlt]⟩)
          linarith only [hxu, hle]⟩,
        fun ⟨hxA, hx⟩ ↦ ⟨hxA, lt_of_le_of_lt hx hu_mem.2⟩⟩
    have hlt := hleft u hu_mem.1 (B.orderEmbOfFin hAB.symm ⟨40, by omega⟩)
      (Finset.orderEmbOfFin_mem B hAB.symm ⟨40, by omega⟩) 40 (by omega) (by rw [hfu_eq, hS_card])
      (card_filter_lt_orderEmbOfFin hAB.symm ⟨40, by omega⟩)
    have hu_gt40 : 40 < u.toNat := Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (hAnn u hu_mem.1)]; push_cast; exact hu_mem.2)
    omega

private lemma left_end_cover_of_no_cuts {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (h40A : (40 : ℤ) ≤ A.max' hA) (h1600B : (1600 : ℤ) ≤ B.max' hB)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j) :
    Finset.Icc (0 : ℤ) 1600 ⊆
      (A.filter (· ≤ (40 : ℤ))) + (B.filter (· ≤ (1600 : ℤ))) := by
  have h40_sub := Icc_40_subset_of_no_cuts hA hB hAB h0A hAnn hleft h40A
  have hleft_sym : ∀ v ∈ B, ∀ u ∈ A, ∀ j : ℕ, 1 ≤ j →
      #(B.filter (· < v)) = j → #(A.filter (· < u)) = j →
      40 * ((v.toNat - j) + (u.toNat - j)) < j := fun v hv u hu j hj hfv hfu ↦ by
    have := hleft u hu v hv j hj hfu hfv; omega
  have hB_sdiff := (card_sdiff_Icc_le_of_no_cuts hB hA hAB.symm h0B hBnn hleft_sym
    (T := 1600) h1600B).2
  change 40 * #(Finset.Icc (0 : ℤ) 1600 \ B) ≤ 1600 at hB_sdiff
  intro x hx; rw [Finset.mem_Icc] at hx
  rcases le_or_gt x 40 with hx40 | hx40
  · exact Finset.mem_add.mpr ⟨x, Finset.mem_filter.mpr ⟨h40_sub (Finset.mem_Icc.mpr ⟨hx.1, hx40⟩),
      hx40⟩, 0, Finset.mem_filter.mpr ⟨h0B, by omega⟩, add_zero x⟩
  · let C : Finset ℤ := (Finset.Icc (0 : ℤ) 40).image (fun a ↦ x - a)
    have hC_card : #C = 41 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith), Int.card_Icc]; omega
    have hC_sub : C ⊆ Finset.Icc (0 : ℤ) 1600 := fun y hy ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; rw [Finset.mem_Icc] at ha ⊢; omega
    have hnot_sub : ¬ C ⊆ Finset.Icc (0 : ℤ) 1600 \ B := fun hsub ↦ by
      have := Finset.card_le_card hsub; omega
    obtain ⟨b, hbC, hb_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbC
    have hb_in : x - a ∈ B := by
      by_contra hnot
      exact hb_not (Finset.mem_sdiff.mpr ⟨hC_sub (Finset.mem_image_of_mem _ ha), hnot⟩)
    exact Finset.mem_add.mpr ⟨a, Finset.mem_filter.mpr ⟨h40_sub ha, (Finset.mem_Icc.mp ha).2⟩,
      x - a, Finset.mem_filter.mpr
        ⟨hb_in, (Finset.mem_Icc.mp (hC_sub (Finset.mem_image_of_mem _ ha))).2⟩,
      add_sub_cancel a x⟩

/-! ### Reflection Lemma -/

private lemma card_filter_lt_rev {A : Finset ℤ} {M x : ℤ} :
    #((A.image (fun a ↦ M - a)).filter (· < M - x)) = #(A.filter (x < ·)) := by
  refine Finset.card_nbij' (fun y ↦ M - y) (fun a ↦ M - a) ?_ ?_ (fun _ _ ↦ by ring)
    (fun _ _ ↦ by ring)
  · intro y hy; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hy
    rcases hy with ⟨⟨a, haA, rfl⟩, hlt⟩
    rw [Finset.mem_coe, Finset.mem_filter]; dsimp only
    rw [show M - (M - a) = a by ring]; exact ⟨haA, by linarith only [hlt]⟩
  · intro a ha; rw [Finset.mem_coe, Finset.mem_filter] at ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]; dsimp only
    exact ⟨⟨a, ha.1, rfl⟩, by linarith only [ha.2]⟩

/-! ### 100-Step Greedy Residue-Class Hitting Lemma -/

private lemma exists_greedy_step_sdiff_le {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (U : Finset ℤ) (cover : α → Finset ℤ) (E : ℕ)
    (hE : ∀ x ∈ U, #(S.filter fun s ↦ x ∉ cover s) ≤ E) :
    ∃ s ∈ S, #S * #(U.filter fun x ↦ x ∉ cover s) ≤ #U * E := by
  have hsum : ∑ s ∈ S, #(U.filter fun x ↦ x ∉ cover s) ≤ #U * E := by
    have h1 : ∑ s ∈ S, #(U.filter fun x ↦ x ∉ cover s) =
        ∑ x ∈ U, #(S.filter fun s ↦ x ∉ cover s) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    calc ∑ x ∈ U, #(S.filter fun s ↦ x ∉ cover s) ≤ ∑ _x ∈ U, E := Finset.sum_le_sum hE
      _ = #U * E := by simp
  by_contra hno
  push Not at hno
  have hsum_mul : ∑ _s ∈ S, (#U * E) < ∑ s ∈ S, (#S * #(U.filter fun x ↦ x ∉ cover s)) :=
    Finset.sum_lt_sum_of_nonempty hS fun s hs ↦ hno s hs
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_mul
  have hlt : #U * E < ∑ s ∈ S, #(U.filter fun x ↦ x ∉ cover s) :=
    Nat.lt_of_mul_lt_mul_left hsum_mul
  exact absurd hlt (not_lt.mpr hsum)

private lemma greedy_iter_cover {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (X : Finset ℤ) (cover : α → Finset ℤ) (E : ℕ)
    (hE : ∀ x ∈ X, #(S.filter fun s ↦ x ∉ cover s) ≤ E) :
    ∀ T : ℕ, ∃ choices : Finset α,
      choices ⊆ S ∧ #choices ≤ T ∧
      #S ^ T * #(X \ choices.biUnion cover) ≤ E ^ T * #X := by
  classical
  intro T
  induction T with
  | zero =>
    refine ⟨∅, Finset.empty_subset S, by simp, ?_⟩
    simp
  | @succ T ih =>
    rcases ih with ⟨choices, hsub, hcard, hbound⟩
    let U : Finset ℤ := X \ choices.biUnion cover
    have hE_U : ∀ x ∈ U, #(S.filter fun s ↦ x ∉ cover s) ≤ E := fun x hx ↦
      hE x (Finset.sdiff_subset hx)
    obtain ⟨s, hs, hstep⟩ := exists_greedy_step_sdiff_le S hS U cover E hE_U
    refine ⟨insert s choices, Finset.insert_subset_iff.mpr ⟨hs, hsub⟩,
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), ?_⟩
    have hsdiff_eq : X \ (insert s choices).biUnion cover = U.filter fun x ↦ x ∉ cover s := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_filter, U]
      constructor
      · rintro ⟨hxX, hnot⟩
        refine ⟨⟨hxX, fun ⟨t, ht, hxt⟩ ↦ hnot ⟨t, Or.inr ht, hxt⟩⟩, fun hxs ↦
          hnot ⟨s, Or.inl rfl, hxs⟩⟩
      · rintro ⟨⟨hxX, hnot⟩, hxs⟩
        refine ⟨hxX, ?_⟩
        rintro ⟨t, rfl | ht, hxt⟩
        · exact hxs hxt
        · exact hnot ⟨t, ht, hxt⟩
    rw [hsdiff_eq, pow_succ', pow_succ']
    calc #S * #S ^ T * #(U.filter fun x ↦ x ∉ cover s)
        = #S ^ T * (#S * #(U.filter fun x ↦ x ∉ cover s)) := by ring
      _ ≤ #S ^ T * (#U * E) := Nat.mul_le_mul_left _ hstep
      _ = E * (#S ^ T * #U) := by ring
      _ ≤ E * (E ^ T * #X) := Nat.mul_le_mul_left _ hbound
      _ = E * E ^ T * #X := by ring

private lemma eq_of_div_eq_of_dvd_sub {x y c : ℤ} {m : ℕ} (hm : 0 < m)
    (hxc : 0 ≤ x - c) (hyc : 0 ≤ y - c)
    (hdiv : (x - c).toNat / m = (y - c).toNat / m)
    (hdvd : (m : ℤ) ∣ x - y) : x = y := by
  rcases hdvd with ⟨t, ht⟩
  have h1 := Nat.div_mul_le_self (x - c).toNat m
  have h1' : (x - c).toNat < ((x - c).toNat / m + 1) * m :=
    (Nat.lt_mul_div_succ _ hm).trans_eq (mul_comm _ _)
  have h2 := Nat.div_mul_le_self (y - c).toNat m
  have h2' : (y - c).toNat < ((y - c).toNat / m + 1) * m :=
    (Nat.lt_mul_div_succ _ hm).trans_eq (mul_comm _ _)
  have hx_eq : ((x - c).toNat : ℤ) = x - c := Int.toNat_of_nonneg hxc
  have hy_eq : ((y - c).toNat : ℤ) = y - c := Int.toNat_of_nonneg hyc
  rw [hdiv] at h1 h1'
  have hmul : (((y - c).toNat / m + 1) * m : ℕ) = (y - c).toNat / m * m + m := by ring
  have hr1 : (((y - c).toNat / m * m : ℕ) : ℤ) ≤ x - c ∧
      x - c < (((y - c).toNat / m * m : ℕ) : ℤ) + (m : ℤ) := by
    rw [← hx_eq]
    refine ⟨by exact_mod_cast h1, ?_⟩
    exact_mod_cast (hmul ▸ h1')
  have hr2 : (((y - c).toNat / m * m : ℕ) : ℤ) ≤ y - c ∧
      y - c < (((y - c).toNat / m * m : ℕ) : ℤ) + (m : ℤ) := by
    rw [← hy_eq]
    refine ⟨by exact_mod_cast h2, ?_⟩
    exact_mod_cast (hmul ▸ h2')
  have hclose : -(m : ℤ) < x - y ∧ x - y < (m : ℤ) := ⟨by omega, by omega⟩
  have ht0 : t = 0 := by nlinarith only [ht, hclose]
  rw [ht0, mul_zero] at ht
  omega

private lemma greedy_interval_cover {A B : Finset ℤ}
    (x_lo x_hi : ℤ) (hx_le : x_lo ≤ x_hi)
    (a_lo : ℤ) (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hb_lo_nn : 0 ≤ x_lo - (a_lo + (q * m : ℕ) - 1))
    (E : ℕ)
    (hbad : ∀ x ∈ Finset.Icc x_lo x_hi,
      #((Finset.Ico a_lo (a_lo + (q * m : ℕ))).filter fun a ↦ a ∉ A ∨ x - a ∉ B) ≤ E) :
    let b_lo : ℤ := x_lo - (a_lo + (q * m : ℕ) - 1)
    let b_hi : ℤ := x_hi - a_lo
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      #A' ≤ 100 * m ∧
      #B' ≤ 100 * ((b_hi - b_lo).toNat / m + 1) ∧
      (q * m) ^ 100 * #(Finset.Icc x_lo x_hi \ (A' + B')) ≤
        E ^ 100 * #(Finset.Icc x_lo x_hi) := by
  intro b_lo b_hi
  let K : ℕ := q * m
  have hK_pos : 0 < K := Nat.mul_pos hq hm
  let A_sub : Fin q → Finset ℤ := fun j ↦
    A.filter fun a ↦ a_lo + ((j : ℕ) * m : ℕ) ≤ a ∧ a < a_lo + (((j : ℕ) + 1) * m : ℕ)
  let B_sub : Fin m → Finset ℤ := fun r ↦
    B.filter fun b ↦ b_lo ≤ b ∧ b ≤ b_hi ∧ b.toNat % m = (r : ℕ)
  let S : Finset (Fin q × Fin m) := Finset.univ
  have hS_ne : S.Nonempty := ⟨⟨⟨0, hq⟩, ⟨0, hm⟩⟩, Finset.mem_univ _⟩
  have hS_card : #S = K := by simp [S, K]
  let cover : Fin q × Fin m → Finset ℤ := fun jr ↦ A_sub jr.1 + B_sub jr.2
  have hE : ∀ x ∈ Finset.Icc x_lo x_hi, #(S.filter fun jr ↦ x ∉ cover jr) ≤ E := by
    intro x hx; rw [Finset.mem_Icc] at hx
    let goodA : Finset ℤ := (Finset.Ico a_lo (a_lo + (K : ℕ))).filter fun a ↦ a ∈ A ∧ x - a ∈ B
    let badA : Finset ℤ := (Finset.Ico a_lo (a_lo + (K : ℕ))).filter fun a ↦ a ∉ A ∨ x - a ∉ B
    have hpart : #goodA + #badA = K := by
      have hdisj : Disjoint goodA badA := Finset.disjoint_filter.mpr fun a _ ⟨h1, h2⟩ h ↦
        h.elim (fun hna ↦ hna h1) (fun hnb ↦ hnb h2)
      have hunion : goodA ∪ badA = Finset.Ico a_lo (a_lo + (K : ℕ)) := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, goodA, badA]
        exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ by
          by_cases h : a ∈ A ∧ x - a ∈ B
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, not_and_or.mp h⟩⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Int.card_Ico, add_sub_cancel_left] at hsum; omega
    let f : ℤ → Fin q × Fin m := fun a ↦
      ⟨⟨min ((a - a_lo).toNat / m) (q - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hq zero_lt_one)⟩,
       ⟨(x - a).toNat % m, Nat.mod_lt _ hm⟩⟩
    have hf_maps : Set.MapsTo f (goodA : Set ℤ) ((S.filter fun jr ↦ x ∈ cover jr) : Set _) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haI, haA, hxaB⟩ := ha
      rw [Finset.mem_Ico] at haI
      have hq_div : (a - a_lo).toNat / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      have hmin_eq : min ((a - a_lo).toNat / m) (q - 1) = (a - a_lo).toNat / m :=
        min_eq_left (by omega)
      have ha_sub : a ∈ A_sub (f a).1 := by
        refine Finset.mem_filter.mpr ⟨haA, ?_, ?_⟩
        · have h1 := Nat.div_mul_le_self (a - a_lo).toNat m
          have hj_eq : ((f a).1 : ℕ) = (a - a_lo).toNat / m := by simp [f, hmin_eq]
          rw [hj_eq]; omega
        · have h1 : (a - a_lo).toNat < ((a - a_lo).toNat / m + 1) * m :=
            (Nat.lt_mul_div_succ _ hm).trans_eq (mul_comm _ _)
          have hj_eq : ((f a).1 : ℕ) = (a - a_lo).toNat / m := by simp [f, hmin_eq]
          rw [hj_eq]; omega
      have hxa_sub : x - a ∈ B_sub (f a).2 :=
        Finset.mem_filter.mpr ⟨hxaB, by dsimp [b_lo]; omega, by dsimp [b_hi]; omega, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_add.mpr ⟨a, ha_sub, x - a, hxa_sub, add_sub_cancel a x⟩⟩)
    have hf_inj : Set.InjOn f (goodA : Set ℤ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
      have hq1 : (a₁ - a_lo).toNat / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      have hq2 : (a₂ - a_lo).toNat / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      have h1 : (f a₁).1.1 = (f a₂).1.1 := congrArg (fun p ↦ p.1.1) heq
      have h2 : (f a₁).2.1 = (f a₂).2.1 := congrArg (fun p ↦ p.2.1) heq
      dsimp [f] at h1 h2
      rw [min_eq_left (by omega), min_eq_left (by omega)] at h1
      have hdiv : (m : ℤ) ∣ a₁ - a₂ := by
        have hm1 : ((x - a₁).toNat : ℤ) % (m : ℤ) = ((x - a₂).toNat : ℤ) % (m : ℤ) := by
          exact_mod_cast h2
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hm1
        have h' := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm1)
        exact dvd_neg.mp (by simpa [sub_sub_sub_cancel_left] using h')
      exact eq_of_div_eq_of_dvd_sub hm (by omega) (by omega) h1 hdiv
    have hgood_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hsplit : #(S.filter fun jr ↦ x ∈ cover jr) + #(S.filter fun jr ↦ x ∉ cover jr) = K := by
      rw [← hS_card]; exact Finset.card_filter_add_card_filter_not _
    have hbad_le : #badA ≤ E := hbad x (Finset.mem_Icc.mpr hx)
    omega
  obtain ⟨choices, _, hchoices_card, hbound⟩ :=
    greedy_iter_cover S hS_ne (Finset.Icc x_lo x_hi) cover E hE 100
  let A' : Finset ℤ := choices.biUnion fun jr ↦ A_sub jr.1
  let B' : Finset ℤ := choices.biUnion fun jr ↦ B_sub jr.2
  have hA_sub_card : ∀ j : Fin q, #(A_sub j) ≤ m := fun j ↦ by
    have hsub : A_sub j ⊆ Finset.Ico (a_lo + ((j : ℕ) * m : ℕ)) (a_lo + (((j : ℕ) + 1) * m : ℕ)) :=
      fun a ha ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
    have hc := Finset.card_le_card hsub
    rw [Int.card_Ico] at hc
    have hmul : (((j : ℕ) + 1) * m : ℕ) = (j : ℕ) * m + m := by ring
    omega
  have hB_sub_card : ∀ r : Fin m, #(B_sub r) ≤ (b_hi - b_lo).toNat / m + 1 := fun r ↦ by
    let g : ℤ → ℕ := fun b ↦ (b - b_lo).toNat / m
    have hg_maps : Set.MapsTo g (B_sub r : Set ℤ)
        ((Finset.range ((b_hi - b_lo).toNat / m + 1)) : Set ℕ) := by
      intro b hb; rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
    have hg_inj : Set.InjOn g (B_sub r : Set ℤ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      have hdiv : (m : ℤ) ∣ b₁ - b₂ := by
        have hm1 : ((b₁.toNat : ℤ) % (m : ℤ)) = ((b₂.toNat : ℤ) % (m : ℤ)) := by
          exact_mod_cast hb₁.2.2.2.trans hb₂.2.2.2.symm
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hm1
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm1)
      exact eq_of_div_eq_of_dvd_sub hm (by omega) (by omega) heq hdiv
    exact (Finset.card_le_card_of_injOn g hg_maps hg_inj).trans_eq (Finset.card_range _)
  have hA'_card : #A' ≤ 100 * m := by
    calc #A' ≤ ∑ jr ∈ choices, #(A_sub jr.1) := Finset.card_biUnion_le
      _ ≤ ∑ _jr ∈ choices, m := Finset.sum_le_sum fun jr _ ↦ hA_sub_card jr.1
      _ = #choices * m := by simp
      _ ≤ 100 * m := Nat.mul_le_mul_right m hchoices_card
  have hB'_card : #B' ≤ 100 * ((b_hi - b_lo).toNat / m + 1) := by
    calc #B' ≤ ∑ jr ∈ choices, #(B_sub jr.2) := Finset.card_biUnion_le
      _ ≤ ∑ _jr ∈ choices, ((b_hi - b_lo).toNat / m + 1) :=
          Finset.sum_le_sum fun jr _ ↦ hB_sub_card jr.2
      _ = #choices * ((b_hi - b_lo).toNat / m + 1) := by simp
      _ ≤ 100 * ((b_hi - b_lo).toNat / m + 1) := Nat.mul_le_mul_right _ hchoices_card
  have hbi_sub : choices.biUnion cover ⊆ A' + B' := by
    intro z hz
    obtain ⟨jr, hjr, hzcov⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hzcov
    exact Finset.mem_add.mpr ⟨a, Finset.mem_biUnion.mpr ⟨jr, hjr, ha⟩,
      b, Finset.mem_biUnion.mpr ⟨jr, hjr, hb⟩, rfl⟩
  have hsdiff_sub :
      Finset.Icc x_lo x_hi \ (A' + B') ⊆ Finset.Icc x_lo x_hi \ choices.biUnion cover :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl hbi_sub
  rw [hS_card] at hbound
  exact ⟨A', Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _,
    B', Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _,
    hA'_card, hB'_card, (Nat.mul_le_mul_left _ (Finset.card_le_card hsdiff_sub)).trans hbound⟩

/-! ### Dyadic Scale Covering and Geometric Sum Helpers -/

private lemma sum_range_sqrt_two_pow (k : ℕ) :
    ∑ s ∈ Finset.range k, Real.sqrt ((2 ^ s : ℕ) : ℝ) ≤
      4 * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | @succ k ih =>
    rw [Finset.sum_range_succ]
    have hsqrt2 : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith only [h2, hnn]
    have hsplit : Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) =
        Real.sqrt 2 * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      rw [hpow, Real.sqrt_mul (by norm_num)]
    have hnn_k : 0 ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) := Real.sqrt_nonneg _
    calc ∑ s ∈ Finset.range k, Real.sqrt ((2 ^ s : ℕ) : ℝ) +
          Real.sqrt ((2 ^ k : ℕ) : ℝ)
        ≤ 4 * Real.sqrt ((2 ^ k : ℕ) : ℝ) + Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
          linarith only [ih]
      _ = 5 * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by ring
      _ ≤ (4 * Real.sqrt 2) * Real.sqrt ((2 ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt2 hnn_k
      _ = 4 * Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) := by rw [hsplit]; ring

private lemma sum_range_two_pow_lt (k : ℕ) : ∑ s ∈ Finset.range k, 2 ^ s < 2 ^ k := by
  induction k with
  | zero => simp
  | @succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma sum_range_inv_two_pow (k : ℕ) :
    ∑ s ∈ Finset.range k, ((1 / 2 : ℝ) ^ s) ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ s ∈ Finset.range n, ((1 / 2 : ℝ) ^ s) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | @succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith only [hnn]

private lemma dense_int_scale_left {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j)
    {L : ℕ} (hL_lo : 1600 ≤ L) (hL_hi : 2 * L ≤ (A.max' hA).toNat)
    (h2L_MB : 2 * L ≤ (B.max' hB).toNat) :
    let H : ℕ := (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 100 * Real.sqrt (L : ℝ) ∧
      (#B' : ℝ) ≤ 400 * Real.sqrt (L : ℝ) ∧
      (L ≤ 10 ^ 8 * H →
        4 ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) ≤ 2 * L) ∧
      (10 ^ 8 * H < L →
        (#(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) : ℝ) ≤
          (2 * (L : ℝ)) * ((6 * (H : ℝ)) / (L : ℝ)) ^ 100) := by
  intro H
  set M_A : ℕ := (A.max' hA).toNat
  set M_B : ℕ := (B.max' hB).toNat
  have hmaxA_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  have hmaxB_nn : 0 ≤ B.max' hB := hBnn _ (Finset.max'_mem B hB)
  set m : ℕ := Nat.sqrt L
  have hm_ge : 40 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_sq_le : m * m ≤ L := Nat.sqrt_le L
  have hL_lt_sq : L < (m + 1) * (m + 1) := Nat.lt_succ_sqrt L
  have hm40 : 40 * m ≤ L := by nlinarith only [hm_ge, hm_sq_le]
  set q : ℕ := (L / 2) / m
  set K : ℕ := q * m
  have hK_le : K ≤ L / 2 := Nat.div_mul_le_self (L / 2) m
  have hKm_gt : L / 2 < K + m := by
    have h1 := Nat.lt_mul_div_succ (L / 2) (by omega : 0 < m)
    rw [mul_comm, add_mul, one_mul] at h1; exact h1
  have h40K : 19 * L ≤ 40 * K := by omega
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hK_pos : 1 ≤ K := Nat.mul_pos hq_pos (by omega)
  have hb_lo_nn : 0 ≤ (L : ℤ) - (0 + (K : ℤ) - 1) := by omega
  have hA_holes := card_sdiff_Icc_le_of_no_cuts hA hB hAB h0A hAnn hleft (T := K) (by omega)
  have hleft_sym : ∀ v ∈ B, ∀ u ∈ A, ∀ j : ℕ, 1 ≤ j →
      #(B.filter (· < v)) = j → #(A.filter (· < u)) = j →
      40 * ((v.toNat - j) + (u.toNat - j)) < j := fun v hv u hu j hj hfv hfu ↦ by
    have := hleft u hu v hv j hj hfu hfv; omega
  have hB_holes := card_sdiff_Icc_le_of_no_cuts hB hA hAB.symm h0B hBnn hleft_sym
    (T := 2 * L) (by omega)
  have hA_card_max := card_le_max_add_one hA hAnn
  have hB_card_max := card_le_max_add_one hB hBnn
  have hA_H : (A.max' hA).toNat + 1 - #A ≤ H := by dsimp [H]; omega
  have hB_H : (B.max' hB).toNat + 1 - #B ≤ H := by dsimp [H]; omega
  set E : ℕ := min (2 * H) (K / 40 + (2 * L) / 40)
  have hbad : ∀ x ∈ Finset.Icc (L : ℤ) (2 * (L : ℤ)),
      #((Finset.Ico (0 : ℤ) ((0 : ℤ) + ((q * m : ℕ) : ℤ))).filter
        fun a ↦ a ∉ A ∨ x - a ∉ B) ≤ E := by
    intro x hx; rw [Finset.mem_Icc] at hx; rw [zero_add]
    let S_a : Finset ℤ := (Finset.Ico (0 : ℤ) (K : ℤ)).filter fun a ↦ a ∉ A
    let S_b : Finset ℤ := (Finset.Ico (0 : ℤ) (K : ℤ)).filter fun a ↦ x - a ∉ B
    have hsub_union :
        (Finset.Ico (0 : ℤ) ((q * m : ℕ) : ℤ)).filter (fun a ↦ a ∉ A ∨ x - a ∉ B) ⊆
          S_a ∪ S_b := fun a ha ↦ by
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ha.2.elim (fun hna ↦ Or.inl ⟨ha.1, hna⟩) (fun hnb ↦ Or.inr ⟨ha.1, hnb⟩)
    have hSa_sub : S_a ⊆ Finset.Icc (0 : ℤ) (K : ℤ) \ A := fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at ha
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1.1, ha.1.2.le⟩, ha.2⟩
    have hSb_maps : Set.MapsTo (fun a ↦ x - a) (S_b : Set ℤ)
        ((Finset.Icc (0 : ℤ) ((2 * L : ℕ) : ℤ) \ B : Finset ℤ) : Set ℤ) := fun a ha ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ha.2⟩)
    have hSa_card : #S_a ≤ min H (K / 40) := by
      have hSa := Finset.card_le_card hSa_sub
      exact le_min (hSa.trans (hA_holes.1.trans hA_H)) (by omega)
    have hSb_card : #S_b ≤ min H ((2 * L) / 40) := by
      have hc := Finset.card_le_card_of_injOn (fun a ↦ x - a) hSb_maps (fun _ _ _ _ h ↦ by linarith)
      exact le_min (hc.trans (hB_holes.1.trans hB_H)) (by omega)
    exact (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨A', hA'_sub, B', hB'_sub, hA'_card, hB'_card, hbound⟩ :=
    greedy_interval_cover (A := A) (B := B) (L : ℤ) (2 * (L : ℤ)) (by omega) 0 m q
      (by omega) hq_pos hb_lo_nn E hbad
  have hm_real : (m : ℝ) ≤ Real.sqrt (L : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith only [hm_sq_le] : m ^ 2 ≤ L))
  have hA'_real : (#A' : ℝ) ≤ 100 * Real.sqrt (L : ℝ) := by
    have h1 : (#A' : ℝ) ≤ (100 * m : ℕ) := by exact_mod_cast hA'_card
    push_cast at h1; nlinarith only [h1, hm_real]
  have hB'_real : (#B' : ℝ) ≤ 400 * Real.sqrt (L : ℝ) := by
    have hL2 : L ≤ 2 * m * m := by nlinarith only [hm_ge, hL_lt_sq]
    have h2K : 2 * K ≤ L := by omega
    have hL3 : L + K ≤ 3 * m * m := by nlinarith only [hL2, h2K]
    have hdiff_eq : (2 * (L : ℤ) - 0) - ((L : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1)) =
        (L : ℤ) + (K : ℤ) - 1 := by ring
    have hdiff : ((2 * (L : ℤ) - 0) - ((L : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1))).toNat ≤
        3 * m * m := by rw [hdiff_eq]; omega
    have hdiv : ((2 * (L : ℤ) - 0) -
        ((L : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1))).toNat / m + 1 ≤ 4 * m := by
      have := Nat.div_le_of_le_mul (by nlinarith only [hdiff, hm_ge] :
        ((2 * (L : ℤ) - 0) - ((L : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1))).toNat ≤ m * (3 * m))
      omega
    have h1 : (#B' : ℝ) ≤ (400 * m : ℕ) := by
      exact_mod_cast hB'_card.trans (by nlinarith only [hdiv])
    push_cast at h1; nlinarith only [h1, hm_real]
  have h4E : 4 * E ≤ K := by omega
  have hIcc_card : #(Finset.Icc (L : ℤ) (2 * (L : ℤ))) ≤ 2 * L := by
    rw [Int.card_Icc]; omega
  refine ⟨A', hA'_sub, B', hB'_sub, hA'_real, hB'_real, ?_, ?_⟩
  · intro _
    by_cases hE0 : E = 0
    · have h0 : K ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) = 0 := by
        simpa [K, hE0] using hbound
      rw [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 100 (by omega))]; omega
    · have h4E_pow : E ^ 100 * (4 ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B'))) ≤
          E ^ 100 * (2 * L) := by
        calc E ^ 100 * (4 ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')))
            = (4 * E) ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) := by
                rw [mul_pow]; ring
          _ ≤ K ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4E 100)
          _ ≤ E ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ))) := hbound
          _ ≤ E ^ 100 * (2 * L) := Nat.mul_le_mul_left _ hIcc_card
      exact Nat.le_of_mul_le_mul_left h4E_pow (pow_pos (by omega) 100)
  · intro _
    have hnat : K ^ 100 * #(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) ≤
        (2 * H) ^ 100 * (2 * L) :=
      hbound.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.min_le_left _ _) 100) hIcc_card)
    have hreal : (K : ℝ) ^ 100 * (#(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) : ℝ) ≤
        (2 * (H : ℝ)) ^ 100 * (2 * (L : ℝ)) := by exact_mod_cast hnat
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hdiv_le : 2 * (H : ℝ) / (K : ℝ) ≤ 6 * (H : ℝ) / (L : ℝ) := by
      rw [div_le_div_iff₀ hK_pos_r hL_pos_r]
      have : (L : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (by omega : L ≤ 3 * K)
      nlinarith only [this, (Nat.cast_nonneg H : (0 : ℝ) ≤ (H : ℝ))]
    have hpow_le := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (H : ℝ) / (K : ℝ)) hdiv_le 100
    have hU_le : (#(Finset.Icc (L : ℤ) (2 * (L : ℤ)) \ (A' + B')) : ℝ) ≤
        (2 * (L : ℝ)) * (2 * (H : ℝ) / (K : ℝ)) ^ 100 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hK_pos_r 100)]
      linarith only [hreal]
    exact hU_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))

private lemma exists_two_pow_between (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : ℕ, 2 ^ s ≤ k ∧ k < 2 ^ (s + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · exact ⟨0, by simp [hk1], by simp [hk1]⟩
    · obtain ⟨s', hs1, hs2⟩ := ih (k / 2) (by omega) (by omega)
      exact ⟨s' + 1, by rw [pow_succ']; omega, by rw [pow_succ']; omega⟩

private lemma dense_int_no_cuts_left_piece {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hn : 10 ^ 7 ≤ #A)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hMA_le_MB : (A.max' hA).toNat ≤ (B.max' hB).toNat)
    (hH_pos : 1 ≤ (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j) :
    let M_A : ℕ := (A.max' hA).toNat
    let H : ℕ := M_A + (B.max' hB).toNat + 2 - 2 * #A
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) ∧
      (#B' : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) ∧
      (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (A' + B')) : ℝ) ≤ (H : ℝ) / 100 := by
  classical
  intro M_A H
  have hmaxA_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  have hmaxB_nn : 0 ≤ B.max' hB := hBnn _ (Finset.max'_mem B hB)
  have hMA_ge := card_le_max_add_one hA hAnn
  have hMA_big : 10 ^ 6 ≤ M_A := by omega
  have hend_cov := left_end_cover_of_no_cuts hA hB hAB h0A h0B hAnn hBnn
    (by omega : (40 : ℤ) ≤ A.max' hA) (by omega : (1600 : ℤ) ≤ B.max' hB) hleft
  let A_end : Finset ℤ := A.filter (· ≤ (40 : ℤ))
  let B_end : Finset ℤ := B.filter (· ≤ (1600 : ℤ))
  have hA_end_card : #A_end ≤ 41 := (Finset.card_le_card fun a ha ↦
    Finset.mem_Icc.mpr ⟨hAnn a (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩).trans_eq
    (by rw [Int.card_Icc]; rfl)
  have hB_end_card : #B_end ≤ 1601 := (Finset.card_le_card fun b hb ↦
    Finset.mem_Icc.mpr ⟨hBnn b (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩).trans_eq
    (by rw [Int.card_Icc]; rfl)
  let L_top : ℕ := M_A / 2
  obtain ⟨A_top, hA_top_sub, B_top, hB_top_sub, hA_top_card, hB_top_card, htop_reg1, htop_reg2⟩ :=
    dense_int_scale_left hA hB hAB h0A h0B hAnn hBnn hleft
      (L := L_top) (by omega) (by omega) (by omega)
  let S_all : Finset ℕ := (Finset.range (M_A + 1)).filter fun s ↦ 2 * (1600 * 2 ^ s) ≤ M_A
  have hs_spec : ∀ s : ℕ, ∃ p : Finset ℤ × Finset ℤ,
      (s ∈ S_all →
        p.1 ⊆ A ∧ p.2 ⊆ B ∧
        (#p.1 : ℝ) ≤ 100 * Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) ∧
        (#p.2 : ℝ) ≤ 400 * Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) ∧
        (1600 * 2 ^ s ≤ 10 ^ 8 * H →
          4 ^ 100 * #(Finset.Icc ((1600 * 2 ^ s : ℕ) : ℤ)
            (2 * ((1600 * 2 ^ s : ℕ) : ℤ)) \ (p.1 + p.2)) ≤ 2 * (1600 * 2 ^ s)) ∧
        (10 ^ 8 * H < 1600 * 2 ^ s →
          (#(Finset.Icc ((1600 * 2 ^ s : ℕ) : ℤ)
            (2 * ((1600 * 2 ^ s : ℕ) : ℤ)) \ (p.1 + p.2)) : ℝ) ≤
            (2 * ((1600 * 2 ^ s : ℕ) : ℝ)) *
              ((6 * (H : ℝ)) / ((1600 * 2 ^ s : ℕ) : ℝ)) ^ 100)) := by
    intro s
    by_cases hs : s ∈ S_all
    · have hs_hi : 2 * (1600 * 2 ^ s) ≤ M_A := (Finset.mem_filter.mp hs).2
      have hs_lo : 1600 ≤ 1600 * 2 ^ s := Nat.le_mul_of_pos_right 1600 (pow_pos (by omega) s)
      obtain ⟨As, hAs, Bs, hBs, hAc, hBc, hr1, hr2⟩ :=
        dense_int_scale_left hA hB hAB h0A h0B hAnn hBnn hleft hs_lo hs_hi (by omega)
      exact ⟨⟨As, Bs⟩, fun _ ↦ ⟨hAs, hBs, hAc, hBc, hr1, hr2⟩⟩
    · exact ⟨⟨∅, ∅⟩, fun h ↦ absurd h hs⟩
  let A_s : ℕ → Finset ℤ := fun s ↦ (Classical.choose (hs_spec s)).1
  let B_s : ℕ → Finset ℤ := fun s ↦ (Classical.choose (hs_spec s)).2
  let A' : Finset ℤ := A_end ∪ S_all.biUnion A_s ∪ A_top
  let B' : Finset ℤ := B_end ∪ S_all.biUnion B_s ∪ B_top
  have hsum_sqrt : ∑ s ∈ S_all, Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) ≤ 4 * Real.sqrt (M_A : ℝ) := by
    by_cases hSne : S_all.Nonempty
    · let s_max : ℕ := S_all.max' hSne
      have hs_max_le : 2 * (1600 * 2 ^ s_max) ≤ M_A :=
        (Finset.mem_filter.mp (Finset.max'_mem S_all hSne)).2
      have hterm : ∀ s : ℕ, Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) =
          40 * Real.sqrt ((2 ^ s : ℕ) : ℝ) := fun s ↦ by
        rw [show ((1600 * 2 ^ s : ℕ) : ℝ) = (40 : ℝ) ^ 2 * ((2 ^ s : ℕ) : ℝ) by push_cast; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsum1 : ∑ s ∈ S_all, Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) ≤
          40 * ∑ s ∈ Finset.range (s_max + 1), Real.sqrt ((2 ^ s : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun s _ ↦ hterm s).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_all s hs)))
            fun _ _ _ ↦ by positivity)
      have hpow_MA : 40 * Real.sqrt ((2 ^ (s_max + 1) : ℕ) : ℝ) ≤ Real.sqrt (M_A : ℝ) := by
        rw [← hterm (s_max + 1)]
        exact Real.sqrt_le_sqrt (by
          exact_mod_cast (by rw [pow_succ']; omega : 1600 * 2 ^ (s_max + 1) ≤ M_A))
      nlinarith only [hsum1, sum_range_sqrt_two_pow (s_max + 1), hpow_MA]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]; positivity
  have h1601_le : (1601 : ℝ) ≤ 100 * Real.sqrt (M_A : ℝ) := by
    have h2 : (1000 : ℝ) ≤ Real.sqrt (M_A : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1000 ^ 2 ≤ M_A))
    linarith only [h2]
  have hL_top_sqrt : Real.sqrt (L_top : ℝ) ≤ Real.sqrt (M_A : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L_top ≤ M_A))
  have hA'_card : (#A' : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) := by
    have hc : (#A' : ℝ) ≤ (#A_end : ℝ) + ∑ s ∈ S_all, (#(A_s s) : ℝ) + (#A_top : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)) _)
    have hsum_As : ∑ s ∈ S_all, (#(A_s s) : ℝ) ≤ 100 * (4 * Real.sqrt (M_A : ℝ)) := by
      calc ∑ s ∈ S_all, (#(A_s s) : ℝ)
          ≤ ∑ s ∈ S_all, 100 * Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) :=
            Finset.sum_le_sum fun s hs ↦ (Classical.choose_spec (hs_spec s) hs).2.2.1
        _ = 100 * ∑ s ∈ S_all, Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 100 * (4 * Real.sqrt (M_A : ℝ)) := by nlinarith only [hsum_sqrt]
    have hAe : (#A_end : ℝ) ≤ 1601 := by exact_mod_cast (by omega : #A_end ≤ 1601)
    linarith only [hc, hAe, h1601_le, hsum_As, hA_top_card, hL_top_sqrt]
  have hB'_card : (#B' : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) := by
    have hc : (#B' : ℝ) ≤ (#B_end : ℝ) + ∑ s ∈ S_all, (#(B_s s) : ℝ) + (#B_top : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)) _)
    have hsum_Bs : ∑ s ∈ S_all, (#(B_s s) : ℝ) ≤ 400 * (4 * Real.sqrt (M_A : ℝ)) := by
      calc ∑ s ∈ S_all, (#(B_s s) : ℝ)
          ≤ ∑ s ∈ S_all, 400 * Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) :=
            Finset.sum_le_sum fun s hs ↦ (Classical.choose_spec (hs_spec s) hs).2.2.2.1
        _ = 400 * ∑ s ∈ S_all, Real.sqrt ((1600 * 2 ^ s : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 400 * (4 * Real.sqrt (M_A : ℝ)) := by nlinarith only [hsum_sqrt]
    have hBe : (#B_end : ℝ) ≤ 1601 := by exact_mod_cast hB_end_card
    linarith only [hc, hBe, h1601_le, hsum_Bs, hB_top_card, hL_top_sqrt]
  let U_top : Finset ℤ := Finset.Icc (L_top : ℤ) (2 * (L_top : ℤ)) \ (A_top + B_top)
  let U_s : ℕ → Finset ℤ := fun s ↦
    Finset.Icc ((1600 * 2 ^ s : ℕ) : ℤ) (2 * ((1600 * 2 ^ s : ℕ) : ℤ)) \ (A_s s + B_s s)
  have hcov_sub : Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (A' + B') ⊆ U_top ∪ S_all.biUnion U_s := by
    intro x hx; rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hx0, hxMA⟩, hx_not⟩
    have hx_gt1600 : 1600 < x := by
      by_contra hle; push Not at hle
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (hend_cov (Finset.mem_Icc.mpr ⟨hx0, hle⟩))
      exact hx_not (Finset.mem_add.mpr ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ ha),
        b, Finset.mem_union_left _ (Finset.mem_union_left _ hb), rfl⟩)
    rcases le_or_gt (L_top : ℤ) x with hx_top | hx_dy
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hx_top, by omega⟩, fun hmem ↦ ?_⟩)
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmem
      exact hx_not (Finset.mem_add.mpr ⟨a, Finset.mem_union_right _ ha,
        b, Finset.mem_union_right _ hb, rfl⟩)
    · obtain ⟨s, hs_lo, hs_hi⟩ :=
        exists_two_pow_between (x.toNat / 1600) (Nat.div_pos (by omega) (by omega))
      have hx_lo_s : ((1600 * 2 ^ s : ℕ) : ℤ) ≤ x := by
        have h1 : 1600 * 2 ^ s ≤ 1600 * (x.toNat / 1600) := Nat.mul_le_mul_left 1600 hs_lo
        have h2 : 1600 * (x.toNat / 1600) ≤ x.toNat := Nat.mul_div_le _ _
        omega
      have hx_hi_s : x ≤ 2 * ((1600 * 2 ^ s : ℕ) : ℤ) := by
        have h1 : x.toNat < 1600 * (x.toNat / 1600 + 1) := by
          have := Nat.lt_mul_div_succ x.toNat (by omega : 0 < 1600); linarith only [this]
        have h3 : 1600 * 2 ^ (s + 1) = 2 * (1600 * 2 ^ s) := by rw [pow_succ']; ring
        have h4 : x.toNat ≤ 2 * (1600 * 2 ^ s) := by nlinarith only [h1, hs_hi, h3]
        omega
      have hs_mem : s ∈ S_all := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := @Nat.lt_two_pow_self s; omega), by omega⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs_mem,
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx_lo_s, hx_hi_s⟩, fun hmem ↦ ?_⟩⟩)
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmem
      exact hx_not (Finset.mem_add.mpr
        ⟨a, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs_mem,
          ha⟩)),
         b, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs_mem,
           hb⟩)),
         rfl⟩)
  let S_1 : Finset ℕ := S_all.filter fun s ↦ 1600 * 2 ^ s ≤ 10 ^ 8 * H
  let S_2 : Finset ℕ := S_all.filter fun s ↦ 10 ^ 8 * H < 1600 * 2 ^ s
  have hS_split : S_all = S_1 ∪ S_2 := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, S_1, S_2]
    exact ⟨fun hs ↦ (le_or_gt (1600 * 2 ^ s) (10 ^ 8 * H)).elim
      (fun h ↦ Or.inl ⟨hs, h⟩) (fun h ↦ Or.inr ⟨hs, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hpow4 : (10 ^ 12 : ℝ) ≤ (4 : ℝ) ^ 100 := by norm_num
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hU_top_bound : (#U_top : ℝ) ≤ (H : ℝ) / 300 := by
    by_cases htop : L_top ≤ 10 ^ 8 * H
    · have h2 : (4 ^ 100 : ℝ) * (#U_top : ℝ) ≤ 2 * (10 ^ 8 : ℝ) * (H : ℝ) := by
        exact_mod_cast ((htop_reg1 htop).trans (Nat.mul_le_mul_left 2 htop)).trans_eq (by ring)
      nlinarith only [h2, hpow4, (Nat.cast_nonneg #U_top : (0 : ℝ) ≤ (#U_top : ℝ)), hH_nn]
    · push Not at htop
      have hL_pos_r : (0 : ℝ) < (L_top : ℝ) := by exact_mod_cast (by omega : 0 < L_top)
      have hdiv_le : (6 * (H : ℝ)) / (L_top : ℝ) ≤ 6 / 10 ^ 8 := by
        rw [div_le_div_iff₀ hL_pos_r (by norm_num)]
        have : (10 ^ 8 : ℝ) * (H : ℝ) < (L_top : ℝ) := by exact_mod_cast htop
        nlinarith only [this, hH_nn]
      have hpow2 : ((6 * (H : ℝ)) / (L_top : ℝ)) ^ 100 ≤ ((6 * (H : ℝ)) / (L_top : ℝ)) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (hdiv_le.trans (by norm_num)) (by omega)
      have h4 : (2 * (L_top : ℝ)) * ((6 * (H : ℝ)) / (L_top : ℝ)) ^ 100 ≤
          12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ) := by
        calc (2 * (L_top : ℝ)) * ((6 * (H : ℝ)) / (L_top : ℝ)) ^ 100
            ≤ (2 * (L_top : ℝ)) * ((6 * (H : ℝ) / (L_top : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = (12 * (H : ℝ)) * ((6 * (H : ℝ)) / (L_top : ℝ)) := by field_simp; ring
          _ ≤ (12 * (H : ℝ)) * (6 / 10 ^ 8 : ℝ) :=
              mul_le_mul_of_nonneg_left hdiv_le (by positivity)
          _ = 12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ) := by ring
      linarith only [htop_reg2 htop, h4, hH_nn]
  have hS1_bound : ∑ s ∈ S_1, (#(U_s s) : ℝ) ≤ (H : ℝ) / 300 := by
    by_cases h1ne : S_1.Nonempty
    · let s_max : ℕ := S_1.max' h1ne
      have hs_max_le : 1600 * 2 ^ s_max ≤ 10 ^ 8 * H :=
        (Finset.mem_filter.mp (Finset.max'_mem S_1 h1ne)).2
      have h4sum : 4 ^ 100 * ∑ s ∈ S_1, #(U_s s) ≤ 4 * 10 ^ 8 * H := by
        calc 4 ^ 100 * ∑ s ∈ S_1, #(U_s s)
            = ∑ s ∈ S_1, 4 ^ 100 * #(U_s s) := Finset.mul_sum _ _ _
          _ ≤ ∑ s ∈ S_1, 2 * (1600 * 2 ^ s) := Finset.sum_le_sum fun s hs ↦
              (Classical.choose_spec (hs_spec s) (Finset.mem_filter.mp hs).1).2.2.2.2.1
                (Finset.mem_filter.mp hs).2
          _ ≤ ∑ s ∈ Finset.range (s_max + 1), 3200 * 2 ^ s :=
              (Finset.sum_le_sum_of_subset (fun s hs ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_1 s hs)))).trans_eq'
                (Finset.sum_congr rfl fun _ _ ↦ by ring)
          _ = 3200 * ∑ s ∈ Finset.range (s_max + 1), 2 ^ s := (Finset.mul_sum _ _ _).symm
          _ ≤ 3200 * 2 ^ (s_max + 1) :=
              Nat.mul_le_mul_left 3200 (sum_range_two_pow_lt (s_max + 1)).le
          _ ≤ 4 * 10 ^ 8 * H := by rw [pow_succ']; nlinarith only [hs_max_le]
      have hreal : (4 ^ 100 : ℝ) * ∑ s ∈ S_1, (#(U_s s) : ℝ) ≤ (4 * 10 ^ 8 : ℝ) * (H : ℝ) := by
        exact_mod_cast h4sum
      have hsum_nn : (0 : ℝ) ≤ ∑ s ∈ S_1, (#(U_s s) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith only [hreal, hpow4, hsum_nn, hH_nn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1ne, Finset.sum_empty]; positivity
  have hS2_bound : ∑ s ∈ S_2, (#(U_s s) : ℝ) ≤ (H : ℝ) / 300 := by
    by_cases h2ne : S_2.Nonempty
    · let s_min : ℕ := S_2.min' h2ne
      have hs_min_gt : 10 ^ 8 * H < 1600 * 2 ^ s_min :=
        (Finset.mem_filter.mp (Finset.min'_mem S_2 h2ne)).2
      let L_min : ℕ := 1600 * 2 ^ s_min
      have hL_min_pos : (0 : ℝ) < (L_min : ℝ) := by positivity
      have hdiv_min : (6 * (H : ℝ)) / (L_min : ℝ) ≤ 6 / 10 ^ 8 := by
        rw [div_le_div_iff₀ hL_min_pos (by norm_num)]
        have : (10 ^ 8 : ℝ) * (H : ℝ) < (L_min : ℝ) := by exact_mod_cast hs_min_gt
        nlinarith only [this, hH_nn]
      have hterm_geom : ∀ s ∈ S_2, (#(U_s s) : ℝ) ≤
          (12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ)) * (1 / 2 : ℝ) ^ (s - s_min) := by
        intro s hs
        have hs_ge : s_min ≤ s := Finset.min'_le S_2 s hs
        let L_s : ℕ := 1600 * 2 ^ s
        have hL_eq : (L_s : ℝ) = ((2 ^ (s - s_min) : ℕ) : ℝ) * (L_min : ℝ) := by
          exact_mod_cast (show L_s = 2 ^ (s - s_min) * L_min by
            dsimp [L_s, L_min]
            rw [mul_left_comm, ← pow_add (2 : ℕ) (s - s_min) s_min, Nat.sub_add_cancel hs_ge])
        have hL_s_ge : (L_min : ℝ) ≤ (L_s : ℝ) := by
          rw [hL_eq]
          have h1 : (1 : ℝ) ≤ ((2 ^ (s - s_min) : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow _ 2 (by omega)
          nlinarith only [h1, hL_min_pos]
        have hdiv_s := div_le_div_of_nonneg_left (by positivity : 0 ≤
          6 * (H : ℝ)) hL_min_pos hL_s_ge
        have hpow_2 : ((6 * (H : ℝ)) / (L_s : ℝ)) ^ 100 ≤ ((6 * (H : ℝ)) / (L_s : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity)
            (hdiv_s.trans (hdiv_min.trans (by norm_num))) (by omega)
        have hterm := (Classical.choose_spec (hs_spec s) (Finset.mem_filter.mp hs).1).2.2.2.2.2
          (Finset.mem_filter.mp hs).2
        have h1 : (#(U_s s) : ℝ) ≤ 2 * (L_s : ℝ) * ((6 * (H : ℝ)) / (L_s : ℝ)) ^ 2 :=
          hterm.trans (mul_le_mul_of_nonneg_left hpow_2 (by positivity))
        have hLs_pos : (0 : ℝ) < (L_s : ℝ) := by positivity
        have h_inv_2 : (1 : ℝ) / ((2 ^ (s - s_min) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (s - s_min) := by
          push_cast; rw [one_div, ← inv_pow, ← one_div]
        have h4 : 2 * (L_s : ℝ) * ((6 * (H : ℝ)) / (L_s : ℝ)) ^ 2 =
            (12 * ((6 * (H : ℝ)) / (L_min : ℝ)) * (H : ℝ)) * (1 / 2 : ℝ) ^ (s - s_min) := by
          rw [hL_eq, ← h_inv_2]; field_simp; ring
        calc (#(U_s s) : ℝ)
            ≤ (12 * ((6 * (H : ℝ)) / (L_min : ℝ)) * (H : ℝ)) * (1 / 2 : ℝ) ^ (s - s_min) :=
              h4 ▸ h1
          _ ≤ (12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ)) * (1 / 2 : ℝ) ^ (s - s_min) := by gcongr
      have hS2_inj : Set.InjOn (fun s ↦ s - s_min) (S_2 : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
        dsimp only at heq
        have h1 : s_min ≤ s₁ := Finset.min'_le S_2 s₁ hs₁
        have h2 : s_min ≤ s₂ := Finset.min'_le S_2 s₂ hs₂
        omega
      have hsum_le2 : ∑ s ∈ S_2, (1 / 2 : ℝ) ^ (s - s_min) ≤ 2 := by
        calc ∑ s ∈ S_2, (1 / 2 : ℝ) ^ (s - s_min)
            = ∑ t ∈ S_2.image (fun s ↦ s - s_min), (1 / 2 : ℝ) ^ t :=
              (Finset.sum_image (fun x hx y hy h ↦ hS2_inj hx hy h)).symm
          _ ≤ ∑ t ∈ Finset.range (M_A + 1), (1 / 2 : ℝ) ^ t :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
                obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
                have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
                exact Finset.mem_range.mpr (by omega)) (fun _ _ _ ↦ by positivity)
          _ ≤ 2 := sum_range_inv_two_pow _
      calc ∑ s ∈ S_2, (#(U_s s) : ℝ)
          ≤ ∑ s ∈ S_2, (12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ)) * (1 / 2 : ℝ) ^ (s - s_min) :=
            Finset.sum_le_sum hterm_geom
        _ = (12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ)) * ∑ s ∈ S_2, (1 / 2 : ℝ) ^ (s - s_min) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (12 * (6 / 10 ^ 8 : ℝ) * (H : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
        _ ≤ (H : ℝ) / 300 := by linarith only [hH_nn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2ne, Finset.sum_empty]; positivity
  have hcov_card : #(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (A' + B')) ≤
      #U_top + ∑ s ∈ S_all, #(U_s s) :=
    (Finset.card_le_card hcov_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcov_real : (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (A' + B')) : ℝ) ≤
      (#U_top : ℝ) + ∑ s ∈ S_1, (#(U_s s) : ℝ) + ∑ s ∈ S_2, (#(U_s s) : ℝ) := by
    have hdisj : Disjoint S_1 S_2 := Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by omega
    have hsum_all : ∑ s ∈ S_all, #(U_s s) = ∑ s ∈ S_1, #(U_s s) + ∑ s ∈ S_2, #(U_s s) := by
      rw [hS_split, Finset.sum_union hdisj]
    exact_mod_cast (by omega : #(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (A' + B')) ≤
      #U_top + ∑ s ∈ S_1, #(U_s s) + ∑ s ∈ S_2, #(U_s s))
  exact ⟨A', Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.biUnion_subset.mpr fun s hs ↦ (Classical.choose_spec (hs_spec s) hs).1)) hA_top_sub,
    B', Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.biUnion_subset.mpr fun s hs ↦ (Classical.choose_spec (hs_spec s) hs).2.1)) hB_top_sub,
    hA'_card, hB'_card, by linarith only [hcov_real, hU_top_bound, hS1_bound, hS2_bound]⟩

/-! ### Middle Bridge and Symmetric Dense Sumset Theorem -/

private lemma dense_int_bridge_scale {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hn : 10 ^ 7 ≤ #A)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hMA_le_MB : (A.max' hA).toNat ≤ (B.max' hB).toNat)
    (hH_pos : 1 ≤ (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A)
    (hH_lt : 40 * ((A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A) < #A - 1) :
    let M_A : ℕ := (A.max' hA).toNat
    let M_B : ℕ := (B.max' hB).toNat
    let H : ℕ := M_A + M_B + 2 - 2 * #A
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 100 * Real.sqrt (M_A : ℝ) ∧
      (#B' : ℝ) ≤ 200 * Real.sqrt (M_A : ℝ) ∧
      (#(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) : ℝ) ≤ (H : ℝ) / 100 := by
  intro M_A M_B H
  have hmaxA_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  have hmaxB_nn : 0 ≤ B.max' hB := hBnn _ (Finset.max'_mem B hB)
  have hMA_ge := card_le_max_add_one hA hAnn
  have hMB_ge := card_le_max_add_one hB hBnn
  set m : ℕ := Nat.sqrt M_A
  have hm_ge : 3000 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_sq_le : m * m ≤ M_A := Nat.sqrt_le M_A
  have hMA_lt_sq : M_A < (m + 1) * (m + 1) := Nat.lt_succ_sqrt M_A
  have hm3000 : 3000 * m ≤ M_A := by nlinarith only [hm_ge, hm_sq_le]
  set q : ℕ := (M_A / 2) / m
  set K : ℕ := q * m
  have hK_le : K ≤ M_A / 2 := Nat.div_mul_le_self (M_A / 2) m
  have hKm_gt : M_A / 2 < K + m := by
    have h1 := Nat.lt_mul_div_succ (M_A / 2) (by omega : 0 < m)
    rw [mul_comm, add_mul, one_mul] at h1; exact h1
  have h40K : 19 * M_A ≤ 40 * K := by omega
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hK_pos : 1 ≤ K := Nat.mul_pos hq_pos (by omega)
  have hA_sdiff : #(Finset.Icc (0 : ℤ) (M_A : ℤ) \ A) ≤ H := by
    have hsub : A ⊆ Finset.Icc (0 : ℤ) (M_A : ℤ) := fun a ha ↦
      Finset.mem_Icc.mpr ⟨hAnn a ha, by have := Finset.le_max' A a ha; omega⟩
    have hc := Finset.card_sdiff_add_card_inter (Finset.Icc (0 : ℤ) (M_A : ℤ)) A
    rw [Finset.inter_eq_right.mpr hsub, Int.card_Icc, sub_zero] at hc; omega
  have hB_sdiff : #(Finset.Icc (0 : ℤ) (M_B : ℤ) \ B) ≤ H := by
    have hsub : B ⊆ Finset.Icc (0 : ℤ) (M_B : ℤ) := fun b hb ↦
      Finset.mem_Icc.mpr ⟨hBnn b hb, by have := Finset.le_max' B b hb; omega⟩
    have hc := Finset.card_sdiff_add_card_inter (Finset.Icc (0 : ℤ) (M_B : ℤ)) B
    rw [Finset.inter_eq_right.mpr hsub, Int.card_Icc, sub_zero] at hc; omega
  have hbad : ∀ x ∈ Finset.Icc (M_A : ℤ) (M_B : ℤ),
      #((Finset.Ico (0 : ℤ) ((0 : ℤ) + ((q * m : ℕ) : ℤ))).filter
        fun a ↦ a ∉ A ∨ x - a ∉ B) ≤ 2 * H := by
    intro x hx; rw [Finset.mem_Icc] at hx; rw [zero_add]
    let S_a : Finset ℤ := (Finset.Ico (0 : ℤ) (K : ℤ)).filter fun a ↦ a ∉ A
    let S_b : Finset ℤ := (Finset.Ico (0 : ℤ) (K : ℤ)).filter fun a ↦ x - a ∉ B
    have hsub : (Finset.Ico (0 : ℤ) ((q * m : ℕ) : ℤ)).filter (fun a ↦ a ∉ A ∨ x - a ∉ B) ⊆
        S_a ∪ S_b := fun a ha ↦ by
      rw [Finset.mem_filter] at ha; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ha.2.elim (fun hna ↦ Or.inl ⟨ha.1, hna⟩) (fun hnb ↦ Or.inr ⟨ha.1, hnb⟩)
    have hSa_sub : S_a ⊆ Finset.Icc (0 : ℤ) (M_A : ℤ) \ A := fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at ha
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1.1, by omega⟩, ha.2⟩
    have hSb_maps : Set.MapsTo (fun a ↦ x - a) (S_b : Set ℤ)
        ((Finset.Icc (0 : ℤ) (M_B : ℤ) \ B : Finset ℤ) : Set ℤ) := fun a ha ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ha.2⟩)
    have hSb_card := Finset.card_le_card_of_injOn (fun a ↦ x - a) hSb_maps
      (fun _ _ _ _ h ↦ by linarith)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by have := Finset.card_le_card hSa_sub; omega))
  obtain ⟨A', hA'_sub, B', hB'_sub, hA'_card, hB'_card, hbound⟩ :=
    greedy_interval_cover (A := A) (B := B) (M_A : ℤ) (M_B : ℤ) (by omega) 0 m q
      (by omega) hq_pos (by omega) (2 * H) hbad
  have hm_real : (m : ℝ) ≤ Real.sqrt (M_A : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith only [hm_sq_le] : m ^ 2 ≤ M_A))
  have hA'_real : (#A' : ℝ) ≤ 100 * Real.sqrt (M_A : ℝ) := by
    have h1 : (#A' : ℝ) ≤ (100 * m : ℕ) := by exact_mod_cast hA'_card
    push_cast at h1; nlinarith only [h1, hm_real]
  have h40H : 40 * H < M_A := by dsimp only [H, M_A, M_B] at *; omega
  have hB'_real : (#B' : ℝ) ≤ 200 * Real.sqrt (M_A : ℝ) := by
    have hdiff_eq : ((M_B : ℤ) - 0) - ((M_A : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1)) =
        ((M_B : ℤ) - (M_A : ℤ)) + (K : ℤ) - 1 := by ring
    have h2K : 2 * K ≤ M_A := by omega
    have hHK : H + K ≤ m * m := by nlinarith only [hm_ge, hMA_lt_sq, h2K, h40H]
    have hMB_MA : M_B - M_A ≤ H := by dsimp only [H, M_A, M_B] at *; omega
    have hdiff : (((M_B : ℤ) - 0) - ((M_A : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1))).toNat ≤
        m * m := by rw [hdiff_eq]; omega
    have hdiv : (((M_B : ℤ) - 0) -
        ((M_A : ℤ) - (0 + ((q * m : ℕ) : ℤ) - 1))).toNat / m + 1 ≤ 2 * m := by
      have := Nat.div_le_of_le_mul hdiff; omega
    have h1 : (#B' : ℝ) ≤ (200 * m : ℕ) := by
      exact_mod_cast hB'_card.trans (by nlinarith only [hdiv])
    push_cast at h1; nlinarith only [h1, hm_real]
  have h8E : 8 * (2 * H) ≤ K := by omega
  have hIcc_card : #(Finset.Icc (M_A : ℤ) (M_B : ℤ)) ≤ 2 * H := by rw [Int.card_Icc]; omega
  have hnat_bound : 8 ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) ≤ 2 * H := by
    have hmul : (2 * H) ^ 100 * (8 ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B'))) ≤
        (2 * H) ^ 100 * (2 * H) := by
      calc (2 * H) ^ 100 * (8 ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')))
          = (8 * (2 * H)) ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) := by
              rw [mul_pow]; ring
        _ ≤ K ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8E 100)
        _ ≤ (2 * H) ^ 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ)) := hbound
        _ ≤ (2 * H) ^ 100 * (2 * H) := Nat.mul_le_mul_left _ hIcc_card
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) 100)
  have h100 : 100 * #(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) ≤ H := by
    have : 200 ≤ 8 ^ 100 := by decide
    nlinarith only [hnat_bound, this]
  have hreal : (100 : ℝ) * (#(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (A' + B')) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast h100
  exact ⟨A', hA'_sub, B', hB'_sub, hA'_real, hB'_real, by linarith only [hreal]⟩

private lemma dense_int_no_cuts_sumset_ordered {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hn : 10 ^ 7 ≤ #A)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hMA_le_MB : (A.max' hA).toNat ≤ (B.max' hB).toNat)
    (hH_pos : 1 ≤ (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A)
    (hH_lt : 40 * ((A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A) < #A - 1)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j)
    (hright : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (u < ·)) = j → #(B.filter (v < ·)) = j →
      40 * (((A.max' hA).toNat - u.toNat - j) + ((B.max' hB).toNat - v.toNat - j)) < j) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) ∧
      (#B' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) ∧
      2 * #A - 1 ≤ #(A' + B') := by
  set M_A : ℕ := (A.max' hA).toNat
  set M_B : ℕ := (B.max' hB).toNat
  set H : ℕ := M_A + M_B + 2 - 2 * #A
  have hmaxA_nn : 0 ≤ A.max' hA := hAnn _ (Finset.max'_mem A hA)
  have hmaxB_nn : 0 ≤ B.max' hB := hBnn _ (Finset.max'_mem B hB)
  have hMA_ge := card_le_max_add_one hA hAnn
  have hMB_ge := card_le_max_add_one hB hBnn
  obtain ⟨AL, hAL_sub, BL, hBL_sub, hAL_c, hBL_c, hL_miss⟩ :=
    dense_int_no_cuts_left_piece hA hB hAB hn h0A h0B hAnn hBnn hMA_le_MB hH_pos hleft
  obtain ⟨AM, hAM_sub, BM, hBM_sub, hAM_c, hBM_c, hM_miss⟩ :=
    dense_int_bridge_scale hA hB hAB hn hAnn hBnn hMA_le_MB hH_pos hH_lt
  let A_rev : Finset ℤ := A.image fun a ↦ (M_A : ℤ) - a
  let B_rev : Finset ℤ := B.image fun b ↦ (M_B : ℤ) - b
  have hA_rev_ne : A_rev.Nonempty := ⟨0, Finset.mem_image.mpr ⟨A.max' hA, Finset.max'_mem A hA,
    by omega⟩⟩
  have hB_rev_ne : B_rev.Nonempty := ⟨0, Finset.mem_image.mpr ⟨B.max' hB, Finset.max'_mem B hB,
    by omega⟩⟩
  have hA_rev_card : #A_rev = #A :=
    Finset.card_image_of_injective A fun _ _ h ↦ by linarith only [h]
  have hB_rev_card : #B_rev = #B :=
    Finset.card_image_of_injective B fun _ _ h ↦ by linarith only [h]
  have hA_rev_nn : ∀ a ∈ A_rev, 0 ≤ a := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; have := Finset.le_max' A x hx; omega
  have hB_rev_nn : ∀ b ∈ B_rev, 0 ≤ b := fun b hb ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb; have := Finset.le_max' B y hy; omega
  have hA_rev_max : A_rev.max' hA_rev_ne = (M_A : ℤ) := le_antisymm
    (Finset.max'_le A_rev hA_rev_ne (M_A : ℤ) fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; have := hAnn a ha; omega)
    (Finset.le_max' A_rev (M_A : ℤ) (Finset.mem_image.mpr ⟨0, h0A, by omega⟩))
  have hB_rev_max : B_rev.max' hB_rev_ne = (M_B : ℤ) := le_antisymm
    (Finset.max'_le B_rev hB_rev_ne (M_B : ℤ) fun y hy ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy; have := hBnn b hb; omega)
    (Finset.le_max' B_rev (M_B : ℤ) (Finset.mem_image.mpr ⟨0, h0B, by omega⟩))
  have hMA_rev : (A_rev.max' hA_rev_ne).toNat = M_A := by
    rw [hA_rev_max]; exact Int.toNat_natCast M_A
  have hMB_rev : (B_rev.max' hB_rev_ne).toNat = M_B := by
    rw [hB_rev_max]; exact Int.toNat_natCast M_B
  have hleft_rev : ∀ u' ∈ A_rev, ∀ v' ∈ B_rev, ∀ j : ℕ, 1 ≤ j →
      #(A_rev.filter (· < u')) = j → #(B_rev.filter (· < v')) = j →
      40 * ((u'.toNat - j) + (v'.toNat - j)) < j := by
    intro u' hu' v' hv' j hj hfu' hfv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    rw [card_filter_lt_rev] at hfu' hfv'
    have hu_le : u ≤ (M_A : ℤ) := by have := Finset.le_max' A u hu; omega
    have hv_le : v ≤ (M_B : ℤ) := by have := Finset.le_max' B v hv; omega
    have hu_nn : 0 ≤ u := hAnn u hu
    have hv_nn : 0 ≤ v := hBnn v hv
    rw [show ((M_A : ℤ) - u).toNat = M_A - u.toNat by omega,
        show ((M_B : ℤ) - v).toNat = M_B - v.toNat by omega]
    exact hright u hu v hv j hj hfu' hfv'
  obtain ⟨AR_rev, hAR_rev_sub, BR_rev, hBR_rev_sub, hAR_rev_c, hBR_rev_c, hR_miss_rev⟩ :=
    dense_int_no_cuts_left_piece hA_rev_ne hB_rev_ne (by omega) (by omega)
      (Finset.mem_image.mpr ⟨A.max' hA, Finset.max'_mem A hA, by omega⟩)
      (Finset.mem_image.mpr ⟨B.max' hB, Finset.max'_mem B hB, by omega⟩)
      hA_rev_nn hB_rev_nn (by rw [hMA_rev, hMB_rev]; exact hMA_le_MB)
      (by rw [hMA_rev, hMB_rev, hA_rev_card]; exact hH_pos) hleft_rev
  rw [hMA_rev] at hAR_rev_c hBR_rev_c
  rw [hMA_rev, hMB_rev, hA_rev_card] at hR_miss_rev
  let AR : Finset ℤ := AR_rev.image fun x ↦ (M_A : ℤ) - x
  let BR : Finset ℤ := BR_rev.image fun y ↦ (M_B : ℤ) - y
  have hAR_sub : AR ⊆ A := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (hAR_rev_sub hx)
    simpa using ha₀
  have hBR_sub : BR ⊆ B := fun b hb ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (hBR_rev_sub hy)
    simpa using hb₀
  have hR_miss : (#(Finset.Icc ((M_B : ℤ) + 1) ((M_A : ℤ) + (M_B : ℤ)) \ (AR + BR)) : ℝ) ≤
      (H : ℝ) / 100 := by
    have hmaps : Set.MapsTo (fun z ↦ (M_A : ℤ) + (M_B : ℤ) - z)
        ((Finset.Icc ((M_B : ℤ) + 1) ((M_A : ℤ) + (M_B : ℤ)) \ (AR + BR) : Finset ℤ) : Set ℤ)
        ((Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (AR_rev + BR_rev) : Finset ℤ) : Set ℤ) := by
      intro z hz; rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc] at hz
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      intro hmem; obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hmem
      exact hz.2 (Finset.mem_add.mpr ⟨(M_A : ℤ) - x, Finset.mem_image_of_mem _ hx,
        (M_B : ℤ) - y, Finset.mem_image_of_mem _ hy, by omega⟩)
    have hle := Finset.card_le_card_of_injOn (fun z ↦ (M_A : ℤ) + (M_B : ℤ) - z) hmaps
      (fun _ _ _ _ h ↦ by linarith only [h])
    have hle_r : (#(Finset.Icc ((M_B : ℤ) + 1) ((M_A : ℤ) + (M_B : ℤ)) \ (AR + BR)) : ℝ) ≤
        (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (AR_rev + BR_rev)) : ℝ) := by exact_mod_cast hle
    exact hle_r.trans hR_miss_rev
  let A' : Finset ℤ := AL ∪ AM ∪ AR
  let B' : Finset ℤ := BL ∪ BM ∪ BR
  have hsqrt_MA : Real.sqrt (M_A : ℝ) ≤ 2 * Real.sqrt (#A : ℝ) := by
    have h1 := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : M_A ≤ 4 * #A) :
      (M_A : ℝ) ≤ 4 * (#A : ℝ))
    have h4 : Real.sqrt (4 * (#A : ℝ)) = 2 * Real.sqrt (#A : ℝ) := by
      rw [show (4 : ℝ) * (#A : ℝ) = 2 ^ 2 * (#A : ℝ) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    linarith only [h1, h4]
  have hAR_c : (#AR : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hAR_rev_c
  have hBR_c : (#BR : ℝ) ≤ 2500 * Real.sqrt (M_A : ℝ) :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hBR_rev_c
  have hA'_c : (#A' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) := by
    have hcr : (#A' : ℝ) ≤ (#AL : ℝ) + (#AM : ℝ) + (#AR : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith only [hcr, hAL_c, hAM_c, hAR_c, hsqrt_MA]
  have hB'_c : (#B' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) := by
    have hcr : (#B' : ℝ) ≤ (#BL : ℝ) + (#BM : ℝ) + (#BR : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith only [hcr, hBL_c, hBM_c, hBR_c, hsqrt_MA]
  have hcov_all : Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)) \ (A' + B') ⊆
      (Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (AL + BL)) ∪
        (Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (AM + BM)) ∪
        (Finset.Icc ((M_B : ℤ) + 1) ((M_A : ℤ) + (M_B : ℤ)) \ (AR + BR)) := by
    intro z hz; rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
    have hL_sub : AL + BL ⊆ A' + B' := Finset.add_subset_add
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
    have hM_sub : AM + BM ⊆ A' + B' := Finset.add_subset_add
      (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)
    have hR_sub : AR + BR ⊆ A' + B' :=
      Finset.add_subset_add Finset.subset_union_right Finset.subset_union_right
    rcases le_or_gt z ((M_A : ℤ) - 1) with hz1 | hz1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hz.1.1, hz1⟩, fun h ↦ hz.2 (hL_sub h)⟩))
    · rcases le_or_gt z (M_B : ℤ) with hz2 | hz2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hz2⟩, fun h ↦ hz.2 (hM_sub h)⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hz.1.2⟩, fun h ↦ hz.2 (hR_sub h)⟩)
  have hmiss_le : #(Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)) \ (A' + B')) ≤ H := by
    have hcr0 : (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)) \ (A' + B')) : ℝ) ≤
        (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (AL + BL)) : ℝ) +
        (#(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (AM + BM)) : ℝ) +
        (#(Finset.Icc ((M_B : ℤ) + 1) ((M_A : ℤ) + (M_B : ℤ)) \ (AR + BR)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_all).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    change (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) - 1) \ (AL + BL)) : ℝ) ≤ (H : ℝ) / 100 at hL_miss
    change (#(Finset.Icc (M_A : ℤ) (M_B : ℤ) \ (AM + BM)) : ℝ) ≤ (H : ℝ) / 100 at hM_miss
    have hmiss_r : (#(Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)) \ (A' + B')) : ℝ) ≤ (H : ℝ) := by
      linarith only [hcr0, hL_miss, hM_miss, hR_miss, (Nat.cast_nonneg H : (0 : ℝ) ≤ (H : ℝ))]
    exact Nat.cast_le.mp hmiss_r
  have hsum_ge : 2 * #A - 1 ≤ #(A' + B') := by
    have hc := Finset.card_sdiff_add_card_inter (Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)))
      (A' + B')
    have hinter := Finset.card_le_card (Finset.inter_subset_right :
      Finset.Icc (0 : ℤ) ((M_A : ℤ) + (M_B : ℤ)) ∩ (A' + B') ⊆ A' + B')
    rw [Int.card_Icc, sub_zero] at hc; omega
  exact ⟨A', Finset.union_subset (Finset.union_subset hAL_sub hAM_sub) hAR_sub,
    B', Finset.union_subset (Finset.union_subset hBL_sub hBM_sub) hBR_sub,
    hA'_c, hB'_c, hsum_ge⟩

/-- Dyadic-scale and middle-bridge `O(√n)` subset covering for dense integer sets `A, B ⊆ ℤ`
with `min A = min B = 0`, `#A = #B ≥ 10 ^ 7`, bounded total holes `40 * H < #A - 1`, and
prefix/suffix no-cut conditions. -/
theorem dense_int_no_cuts_sumset {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hn : 10 ^ 7 ≤ #A)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hAnn : ∀ a ∈ A, 0 ≤ a) (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hH_lt : 40 * ((A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A) < #A - 1)
    (hleft : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (· < u)) = j → #(B.filter (· < v)) = j →
      40 * ((u.toNat - j) + (v.toNat - j)) < j)
    (hright : ∀ u ∈ A, ∀ v ∈ B, ∀ j : ℕ, 1 ≤ j →
      #(A.filter (u < ·)) = j → #(B.filter (v < ·)) = j →
      40 * (((A.max' hA).toNat - u.toNat - j) + ((B.max' hB).toNat - v.toNat - j)) < j) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) ∧
      (#B' : ℝ) ≤ 10400 * Real.sqrt (#A : ℝ) ∧
      2 * #A - 1 ≤ #(A' + B') := by
  by_cases hH0 : (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A = 0
  · have hA_ge := card_le_max_add_one hA hAnn
    have hB_ge := card_le_max_add_one hB hBnn
    obtain ⟨A', hA', B', hB', hcA, hcB, hsum⟩ :=
      dense_int_zero_holes_sumset hA hB hAB hAnn hBnn (by omega)
    have hnn : 0 ≤ Real.sqrt (#A : ℝ) := Real.sqrt_nonneg _
    exact ⟨A', hA', B', hB', by linarith only [hcA, hnn], by linarith only [hcB, hnn], hsum⟩
  · have hH_pos : 1 ≤ (A.max' hA).toNat + (B.max' hB).toNat + 2 - 2 * #A := by omega
    rcases le_or_gt (A.max' hA).toNat (B.max' hB).toNat with hle | hgt
    · exact dense_int_no_cuts_sumset_ordered hA hB hAB hn h0A h0B hAnn hBnn hle hH_pos hH_lt
        hleft hright
    · have hleft_sym : ∀ v ∈ B, ∀ u ∈ A, ∀ j : ℕ, 1 ≤ j →
          #(B.filter (· < v)) = j → #(A.filter (· < u)) = j →
          40 * ((v.toNat - j) + (u.toNat - j)) < j := fun v hv u hu j hj hfv hfu ↦ by
        have := hleft u hu v hv j hj hfu hfv; omega
      have hright_sym : ∀ v ∈ B, ∀ u ∈ A, ∀ j : ℕ, 1 ≤ j →
          #(B.filter (v < ·)) = j → #(A.filter (u < ·)) = j →
          40 * (((B.max' hB).toNat - v.toNat - j) + ((A.max' hA).toNat - u.toNat - j)) < j :=
        fun v hv u hu j hj hfv hfu ↦ by
          have := hright u hu v hv j hj hfu hfv; omega
      obtain ⟨B', hB', A', hA', hcB, hcA, hsum⟩ :=
        dense_int_no_cuts_sumset_ordered hB hA hAB.symm (by omega) h0B h0A hBnn hAnn hgt.le
          (by omega) (by omega) hleft_sym hright_sym
      rw [add_comm B' A', ← hAB] at hsum
      rw [← hAB] at hcB hcA
      exact ⟨A', hA', B', hB', hcA, hcB, hsum⟩

end Papers.arxiv_2210_07196
