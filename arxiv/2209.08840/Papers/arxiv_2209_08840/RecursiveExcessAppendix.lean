module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.InclusionExclusionPaths

/-!
# Appendix A: First- and Second-Order Excess Matrix Decompositions

Formalization of Appendix A of Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`), deriving the first-order and second-order inclusion-exclusion
decompositions of the recursive excess matrix `F_k` and bridging `(repeatPairs k).powersetCard 2`
to the ordered quadruple sum.

## Main declarations

- `Papers.arxiv_2209_08840.sum_repeatPairs_sub_prev_mul_adjMatrix`: first-order excess
  decomposition isolating repeating-node pairs ending at index `k`.
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_eq_quad`: identification of the ordered
  pair-of-pairs sum over `repeatPairs k` with the nested `Icc` quadruple sum.
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_split_j2_eq`: repaired split separating
  `j₂ = k` from `j₂ ≤ k - 1` with the `q₂ ≤ k` guard preserved on the `j₂ = k` sum.
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_split_full_eq`: repaired four-way split
  separating both `j₁ = k` and `j₂ = k` with the `q₂ ≤ k` guards preserved.
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_optimised_eq`: four-term excess
  decomposition pulling out the one-step `(k - 1)` extension and factoring the
  `j₁ = k, j₂ ≤ k - 1` and `j₁ = k, j₂ = k` sums into matrix power/Hadamard form.
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_extended_eq`: repaired six-term
  decomposition partitioning `i₂` relative to `j₁` (`i₂ < j₁`, `i₂ = j₁`, and `j₁ < i₂`).
- `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_eq`: final second-order excess
  decomposition expressing the ordered pair-of-pairs sum as the one-step `(k - 1)` extension plus
  five explicit closed-form matrix sums.
- `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_eq_ordered`: bridge identifying
  the `(repeatPairs k).powersetCard 2` sum with the ordered pair-of-pairs sum.
- `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_eq_quad`: bridge identifying
  the `(repeatPairs k).powersetCard 2` sum with the nested `Icc` quadruple sum.
- `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_sub_prev_mul_adjMatrix`:
  closed-form second-order excess difference for `(repeatPairs k).powersetCard 2`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Appendix A:
- Lines 608–615: `Papers.arxiv_2209_08840.sum_repeatPairs_sub_prev_mul_adjMatrix`.
-  (repaired):
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_eq_quad`,
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_split_j2_eq`,
  `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_eq_ordered`,
  `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_eq_quad`.
-  (repaired):
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_split_full_eq`.
- :
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_optimised_eq`.
-  (repaired):
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_extended_eq`.
- :
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_eq`,
  `Papers.arxiv_2209_08840.sum_powersetCard_two_repeatInterMatrix_sub_prev_mul_adjMatrix`.

## Formalization Notes

- Lines 610 and 614 print `i + 2` for `i_1 + 2` in the lower summation bound of `j_1`.
-  and  drop the
  `j_2 ≥ q_2` guard on the `j_2 = k` sum (spuriously including `i_2 = i_1, j_1 = k`, where
  `M(W_{(i_1, k)}[k])` is nonzero, whereas `i_2 = i_1, j_1 = k - 1` vanishes).
- Line 657 of  prints `j_1 = j_1 + 2` and `i_2 = i_1`
  instead of `j_1 = i_1 + 2` and `i_2 = j_1 + 1` (corrected in
   on line 669).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. First-Order Excess Decomposition -/

section FirstOrderExcess

private lemma repeatPairs_eq_union_edge {k : ℕ} (hk : 2 ≤ k) :
    repeatPairs k = repeatPairs (k - 1) ∪ (Finset.range (k - 1)).image (fun i ↦ (i, k)) := by
  ext ⟨i, j⟩
  simp only [mem_repeatPairs_iff, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hj : j = k
    · exact Or.inr ⟨i, by omega, rfl, hj.symm⟩
    · exact Or.inl ⟨h1, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨a, ha, rfl, rfl⟩) <;> exact ⟨by omega, by omega⟩

private lemma disjoint_repeatPairs_edge {k : ℕ} (hk : 1 ≤ k) :
    Disjoint (repeatPairs (k - 1)) ((Finset.range (k - 1)).image (fun i ↦ (i, k))) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  rw [mem_repeatPairs_iff] at h1
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
  rcases h2 with ⟨_, _, _, rfl⟩
  omega

/-- First-order excess decomposition: for `k ≥ 2`, subtracting the one-step extension of the
order-`(k - 1)` repeating-walk sum from the order-`k` repeating-walk sum leaves
`∑ i ∈ Finset.range (k - 1), A^i * (1 ⊙ A^(k - i))`. -/
theorem sum_repeatPairs_sub_prev_mul_adjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    (∑ p ∈ repeatPairs k, repeatWalkMatrix G R k p.1 p.2) -
        (∑ p ∈ repeatPairs (k - 1), repeatWalkMatrix G R (k - 1) p.1 p.2) * G.adjMatrix R =
      ∑ i ∈ Finset.range (k - 1), G.adjMatrix R ^ i * (1 ⊙ (G.adjMatrix R ^ (k - i))) := by
  rw [repeatPairs_eq_union_edge hk, Finset.sum_union (disjoint_repeatPairs_edge (by omega))]
  have hprev : ∑ p ∈ repeatPairs (k - 1), repeatWalkMatrix G R k p.1 p.2 =
      (∑ p ∈ repeatPairs (k - 1), repeatWalkMatrix G R (k - 1) p.1 p.2) * G.adjMatrix R := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_repeatPairs_iff] at hp
    rw [repeatWalkMatrix_eq G R (by omega) (by omega), repeatWalkMatrix_eq G R (by omega) hp.2]
    simp only [mul_assoc, ← pow_succ, show (k - 1 - p.2) + 1 = k - p.2 by omega]
  have hedge : ∑ p ∈ (Finset.range (k - 1)).image (fun i ↦ (i, k)),
      repeatWalkMatrix G R k p.1 p.2 =
      ∑ i ∈ Finset.range (k - 1), G.adjMatrix R ^ i * (1 ⊙ (G.adjMatrix R ^ (k - i))) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [repeatWalkMatrix_eq G R (by omega) le_rfl, Nat.sub_self, pow_zero, mul_one]
  rw [hprev, hedge, add_sub_cancel_left]

end FirstOrderExcess

/-! ### 2. Second-Order Excess Decompositions -/

section SecondOrderExcess

private lemma sum_repeatPairs_icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ repeatPairs k, f p =
      ∑ i ∈ Finset.Icc 0 (k - 2), ∑ j ∈ Finset.Icc (i + 2) k, f (i, j) := by
  rw [Finset.sum_sigma' (Finset.Icc 0 (k - 2)) (fun i ↦ Finset.Icc (i + 2) k)
    (fun i j ↦ f (i, j))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [mem_repeatPairs_iff] at hp
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, by omega⟩, hp.1, hp.2⟩
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂; cases heq; rfl
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hij
    exact ⟨(i, j), mem_repeatPairs_iff.mpr ⟨hij.2.1, hij.2.2⟩, rfl⟩

private lemma sum_Icc_split_top {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k) (q : ℕ)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc q k, f j = (∑ j ∈ Finset.Icc q (k - 1), f j) + if q ≤ k then f k else 0 := by
  by_cases hqk : q ≤ k
  · have hpart : Finset.Icc q k = insert k (Finset.Icc q (k - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Icc q (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hpart, Finset.sum_insert hnot, add_comm]
    simp [hqk]
  · rw [Finset.Icc_eq_empty hqk, Finset.Icc_eq_empty (by omega : ¬q ≤ k - 1)]
    simp [hqk]

private lemma repeatInterMatrix_pred_k_self_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k i₁ : ℕ}
    (hk : 1 ≤ k) :
    repeatInterMatrix G R k {(i₁, k - 1), (i₁, k)} = 0 :=
  repeatInterMatrix_eq_zero_of_adj G R (a := k - 1) (by omega) fun w hw ↦ by
    have h1 := ((mem_repeatInterWalkFinset_iff G).mp hw).2 (i₁, k - 1) (by simp)
    have h2 := ((mem_repeatInterWalkFinset_iff G).mp hw).2 (i₁, k) (by simp)
    rw [Nat.sub_add_cancel hk]
    exact h1.symm.trans h2

private lemma repeatInterMatrix_pred_k_cross_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k i₁ : ℕ}
    (hk : 1 ≤ k) :
    repeatInterMatrix G R k {(i₁, k - 1), (k - 1, k)} = 0 :=
  repeatInterMatrix_eq_zero_of_adj G R (a := k - 1) (by omega) fun w hw ↦ by
    rw [Nat.sub_add_cancel hk]
    exact ((mem_repeatInterWalkFinset_iff G).mp hw).2 (k - 1, k) (by simp)

/-- Identification of the ordered pair-of-pairs sum over `repeatPairs k` with the nested `Icc`
quadruple sum. -/
theorem sum_ordered_repeatPair_inter_eq_quad {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ p₁ ∈ repeatPairs k,
      ∑ p₂ ∈ repeatPairs k with p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2),
        repeatInterMatrix G R k {p₁, p₂} =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
            repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} := by
  rw [sum_repeatPairs_icc]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  rw [Finset.mem_Icc] at hj₁
  rw [Finset.sum_sigma' (Finset.Icc i₁ (k - 2))
    (fun i₂ ↦ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k)
    (fun i₂ j₂ ↦ repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)})]
  refine Finset.sum_bij (fun p₂ _ ↦ ⟨p₂.1, p₂.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p₂ hp₂
    rw [Finset.mem_filter, mem_repeatPairs_iff] at hp₂
    rcases hp₂ with ⟨⟨h1, h2⟩, hord⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, h2⟩
    split_ifs with heq
    · rcases hord with hlt | ⟨_, hle⟩ <;> omega
    · exact h1
  · intro a _ b _ heq
    cases a; cases b; cases heq; rfl
  · rintro ⟨i₂, j₂⟩ hij
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hij
    by_cases heq : i₂ = i₁
    · subst heq
      simp only [↓reduceIte] at hij
      exact ⟨(i₂, j₂), Finset.mem_filter.mpr
        ⟨mem_repeatPairs_iff.mpr ⟨by omega, hij.2.2⟩, Or.inr ⟨rfl, hij.2.1⟩⟩, rfl⟩
    · simp only [heq, ↓reduceIte] at hij
      exact ⟨(i₂, j₂), Finset.mem_filter.mpr
        ⟨mem_repeatPairs_iff.mpr ⟨hij.2.1, hij.2.2⟩,
          Or.inl (lt_of_le_of_ne hij.1.1 (Ne.symm heq))⟩, rfl⟩

/-- Repaired split of the quadruple intersection sum separating `j₂ = k` from `j₂ ≤ k - 1`,
preserving the guard `(if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k` on the `j₂ = k` sum. -/
theorem sum_ordered_repeatPair_inter_split_j2_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} =
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} := by
  by_cases hk : k = 0
  · subst hk
    simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  have hinner (i₁ j₁ : ℕ) :
      (∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) =
      (∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) +
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} := by
    have hsplit (i₂ : ℕ) := sum_Icc_split_top hk1 (if i₂ = i₁ then j₁ + 2 else i₂ + 2)
      (fun j₂ ↦ repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)})
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp_rw [hinner, Finset.sum_add_distrib]

/-- Repaired four-way split of the quadruple intersection sum separating `j₁ = k` from
`j₁ ≤ k - 1` and `j₂ = k` from `j₂ ≤ k - 1`, preserving the `q₂ ≤ k` guards on the `j₂ = k`
terms. -/
theorem sum_ordered_repeatPair_inter_split_full_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} =
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, k), (i₂, j₂)}) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, k), (i₂, k)} := by
  rw [sum_ordered_repeatPair_inter_split_j2_eq]
  by_cases hk2 : k < 2
  · have he1 (i₁ : ℕ) : Finset.Icc (i₁ + 2) k = ∅ := Finset.Icc_eq_empty (by omega)
    have he2 (i₁ : ℕ) : Finset.Icc (i₁ + 2) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have he3 (i₁ i₂ : ℕ) :
        Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1) = ∅ :=
      Finset.Icc_eq_empty (by split_ifs <;> omega)
    have he4 : ∀ i₁ ∈ Finset.Icc 0 (k - 2),
        (Finset.Icc i₁ (k - 2)).filter (fun i₂ ↦ (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k) = ∅ :=
      fun i₁ hi₁ ↦ Finset.filter_eq_empty_iff.mpr fun i₂ hi₂ ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂
        split_ifs <;> omega
    simp only [he1, he2, he3, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    have h4sum : (∑ i₁ ∈ Finset.Icc 0 (k - 2),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, k), (i₂, k)}) = 0 :=
      Finset.sum_eq_zero fun i₁ hi₁ ↦ by rw [he4 i₁ hi₁, Finset.sum_empty]
    rw [h4sum, add_zero]
  have hk1 : 1 ≤ k := by omega
  have hs1 : ∀ i₁ ∈ Finset.Icc 0 (k - 2),
      (∑ j₁ ∈ Finset.Icc (i₁ + 2) k, ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) =
      (∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) +
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, k), (i₂, j₂)} := fun i₁ hi₁ ↦ by
    rw [Finset.mem_Icc] at hi₁
    rw [sum_Icc_split_top hk1 (i₁ + 2) (fun j₁ ↦ ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
      ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
        repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)})]
    simp [show i₁ + 2 ≤ k by omega]
  have hs2 : ∀ i₁ ∈ Finset.Icc 0 (k - 2),
      (∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
      (∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, k), (i₂, k)} := fun i₁ hi₁ ↦ by
    rw [Finset.mem_Icc] at hi₁
    rw [sum_Icc_split_top hk1 (i₁ + 2) (fun j₁ ↦
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, j₁), (i₂, k)})]
    simp [show i₁ + 2 ≤ k by omega]
  rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2]
  simp only [Finset.sum_add_distrib, add_assoc]

private lemma sum_split_full_term1_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 3), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 3),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R (k - 1) {(i₁, j₁), (i₂, j₂)} * G.adjMatrix R := by
  by_cases hk3 : k < 3
  · have he (i₁ : ℕ) : Finset.Icc (i₁ + 2) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [he]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 3 ≤ k - 2))]
  · refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [Finset.mem_Icc] at hi₁ hj₁
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 3 ≤ k - 2))]
    · refine Finset.sum_congr rfl fun i₂ hi₂ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      rw [Finset.mem_Icc] at hi₂ hj₂
      refine repeatInterMatrix_mul_adjMatrix G R (by omega) fun p hp ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
    · intro i₂ hi₂ hnot
      rw [Finset.mem_Icc] at hi₂ hnot
      have heq : i₂ ≠ i₁ := by omega
      simp only [heq, ↓reduceIte]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · intro i₁ hi₁ hnot
    rw [Finset.mem_Icc] at hi₁ hnot
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_split_full_term2_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
      ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
        repeatInterMatrix G R k {(i₁, k), (i₂, j₂)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          G.adjMatrix R ^ i₁ *
            (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
              G.adjMatrix R ^ (k - j₂))) := by
  refine Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ hi₂ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  rw [Finset.mem_Icc] at hi₂ hj₂
  exact repeatInterMatrix_pair_head_tail G R hi₂.1 (by split_ifs at hj₂ <;> omega) (by omega)

private lemma sum_split_full_term3_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then j₁ + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} := by
  refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  rw [Finset.mem_Icc] at hi₁ hj₁
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i₂ hi₂ hnot ↦ ?_
  rw [Finset.mem_Icc] at hi₂
  simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
  have hgt : k < if i₂ = i₁ then j₁ + 2 else i₂ + 2 :=
    Nat.lt_of_not_ge (hnot hi₂)
  have heq : i₂ = i₁ := by split_ifs at hgt with h <;> [exact h; omega]
  subst heq
  simp only [↓reduceIte] at hgt
  have hjk : j₁ = k - 1 := by omega
  subst hjk
  exact repeatInterMatrix_pred_k_self_zero G R (by omega)

private lemma sum_split_full_term4_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    (∑ i₁ ∈ Finset.Icc 0 (k - 2),
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, k), (i₂, k)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  by_cases hk2 : k < 2
  · have h4 : ∀ i₁ ∈ Finset.Icc 0 (k - 2),
        (Finset.Icc i₁ (k - 2)).filter (fun i₂ ↦ (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k) = ∅ :=
      fun i₁ hi₁ ↦ Finset.filter_eq_empty_iff.mpr fun i₂ hi₂ ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂
        split_ifs <;> omega
    have hr (i₁ : ℕ) : Finset.Icc (i₁ + 2) (k - 2) = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hr, Finset.sum_empty, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun i₁ hi₁ ↦ by rw [h4 i₁ hi₁, Finset.sum_empty]
  have hinner (i₁ : ℕ) (hi₁ : i₁ ∈ Finset.Icc 0 (k - 2)) :
      (∑ i₂ ∈ Finset.Icc i₁ (k - 2) with (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k,
        repeatInterMatrix G R k {(i₁, k), (i₂, k)}) =
      ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
    rw [Finset.mem_Icc] at hi₁
    have hfilt : (Finset.Icc i₁ (k - 2)).filter
        (fun i₂ ↦ (if i₂ = i₁ then k + 2 else i₂ + 2) ≤ k) = Finset.Icc (i₁ + 1) (k - 2) := by
      ext i₂
      simp only [Finset.mem_filter, Finset.mem_Icc]
      split_ifs <;> omega
    rw [hfilt, ← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : i₁ + 1 ≤ i₁ + 2))]
    · refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
      rw [Finset.mem_Icc] at hi₂
      exact repeatInterMatrix_pair_shared_mid G R (k := k) (i₁ := i₁) (m := i₂)
        (by omega) (by omega) fun w _ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨fun ⟨h1k, h2k⟩ ↦ ⟨h1k.trans h2k.symm, h2k⟩,
            fun ⟨h12, h2k⟩ ↦ ⟨h12.trans h2k, h2k⟩⟩
    · intro i₂ hi₂ hnot
      rw [Finset.mem_Icc] at hi₂ hnot
      have heq : i₂ = i₁ + 1 := by omega
      subst heq
      exact repeatInterMatrix_eq_zero_of_adj G R (a := i₁) (by omega) fun w hw ↦
        ((mem_repeatInterWalkFinset_iff G).mp hw).2 (i₁, k) (by simp) |>.trans
          (((mem_repeatInterWalkFinset_iff G).mp hw).2 (i₁ + 1, k) (by simp)).symm
  rw [Finset.sum_congr rfl hinner]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 4 ≤ k - 2))
    fun i₁ hi₁ hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hi₁ hnot
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Optimised four-term decomposition of the quadruple intersection sum: drops the vanishing
`i₂ = i₁, j₁ = k - 1` term, pulls out the one-step `(k - 1)` extension, and expresses the
`j₁ = k, j₂ ≤ k - 1` and `j₁ = k, j₂ = k` sums in matrix power/Hadamard form. -/
theorem sum_ordered_repeatPair_inter_optimised_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} =
      (∑ i₁ ∈ Finset.Icc 0 (k - 3), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 3),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R (k - 1) {(i₁, j₁), (i₂, j₂)} * G.adjMatrix R) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          G.adjMatrix R ^ i₁ *
            (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
              G.adjMatrix R ^ (k - j₂)))) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  rw [sum_ordered_repeatPair_inter_split_full_eq, sum_split_full_term1_eq,
    sum_split_full_term2_eq, sum_split_full_term3_eq, sum_split_full_term4_eq]

/-- Repaired six-term decomposition of the quadruple intersection sum partitioning `i₂` in the
`(j₁ ≤ k - 1, j₂ = k)` term according to `i₂ < j₁`, `i₂ = j₁`, and `j₁ < i₂`. -/
theorem sum_ordered_repeatPair_inter_extended_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
      ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
          repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} =
      (∑ i₁ ∈ Finset.Icc 0 (k - 3), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 3),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R (k - 1) {(i₁, j₁), (i₂, j₂)} * G.adjMatrix R) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          G.adjMatrix R ^ i₁ *
            (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
              G.adjMatrix R ^ (k - j₂)))) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        repeatInterMatrix G R k {(i₁, j₁), (j₁, k)}) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  rw [sum_ordered_repeatPair_inter_optimised_eq]
  have hterm3 :
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        repeatInterMatrix G R k {(i₁, j₁), (j₁, k)}) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} := by
    have hinner (i₁ j₁ : ℕ) (hi₁ : i₁ ∈ Finset.Icc 0 (k - 2))
        (hj₁ : j₁ ∈ Finset.Icc (i₁ + 2) (k - 1)) :
        (∑ i₂ ∈ Finset.Icc i₁ (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
        (∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) +
        repeatInterMatrix G R k {(i₁, j₁), (j₁, k)} +
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)} := by
      rw [Finset.mem_Icc] at hi₁ hj₁
      by_cases hjk : j₁ = k - 1
      · subst hjk
        rw [show k - 1 - 1 = k - 2 by omega,
          Finset.Icc_eq_empty (by omega : ¬k - 1 + 1 ≤ k - 2),
          Finset.sum_empty, repeatInterMatrix_pred_k_cross_zero G R (by omega), add_zero, add_zero]
      · have hpart : Finset.Icc i₁ (k - 2) =
            (Finset.Icc i₁ (j₁ - 1) ∪ {j₁}) ∪ Finset.Icc (j₁ + 1) (k - 2) := by
          ext i₂
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
          omega
        have hd1 : Disjoint (Finset.Icc i₁ (j₁ - 1)) {j₁} :=
          Finset.disjoint_singleton_right.mpr (by simp only [Finset.mem_Icc]; omega)
        have hd2 : Disjoint (Finset.Icc i₁ (j₁ - 1) ∪ {j₁}) (Finset.Icc (j₁ + 1) (k - 2)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
          omega
        rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hsum := Finset.sum_congr rfl fun i₁ hi₁ ↦
      Finset.sum_congr rfl fun j₁ hj₁ ↦ hinner i₁ j₁ hi₁ hj₁
    simpa only [Finset.sum_add_distrib] using hsum
  rw [hterm3]
  ac_rfl

/-- Second-order excess decomposition (ordered pair-of-pairs sum): splits the ordered
double sum of pairwise intersections of repeating-node walk sets into the one-step extension of
order `k - 1` plus five explicit closed-form walk-matrix sums. -/
theorem sum_ordered_repeatPair_inter_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ p₁ ∈ repeatPairs k,
      ∑ p₂ ∈ repeatPairs k with p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2),
        repeatInterMatrix G R k {p₁, p₂} =
      (∑ p₁ ∈ repeatPairs (k - 1),
        ∑ p₂ ∈ repeatPairs (k - 1) with p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2),
          repeatInterMatrix G R (k - 1) {p₁, p₂}) * G.adjMatrix R +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          G.adjMatrix R ^ i₁ *
            (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
              G.adjMatrix R ^ (k - j₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1),
          G.adjMatrix R ^ i₁ *
            ((G.adjMatrix R ^ (i₂ - i₁)) ⊙ (G.adjMatrix R ^ (j₁ - i₂)) ⊙
              (G.adjMatrix R ^ (k - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2),
          G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
            G.adjMatrix R ^ (i₂ - j₁) * (1 ⊙ (G.adjMatrix R ^ (k - i₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  rw [sum_ordered_repeatPair_inter_eq_quad, sum_ordered_repeatPair_inter_extended_eq]
  have hT1 :
      (∑ i₁ ∈ Finset.Icc 0 (k - 3), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (k - 3),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) (k - 1),
            repeatInterMatrix G R (k - 1) {(i₁, j₁), (i₂, j₂)} * G.adjMatrix R) =
      (∑ p₁ ∈ repeatPairs (k - 1),
        ∑ p₂ ∈ repeatPairs (k - 1) with p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2),
          repeatInterMatrix G R (k - 1) {p₁, p₂}) * G.adjMatrix R := by
    simp_rw [← Finset.sum_mul]
    rw [sum_ordered_repeatPair_inter_eq_quad G R (k - 1), show k - 1 - 2 = k - 3 by omega]
  have hT3 :
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1),
          G.adjMatrix R ^ i₁ *
            ((G.adjMatrix R ^ (i₂ - i₁)) ⊙ (G.adjMatrix R ^ (j₁ - i₂)) ⊙
              (G.adjMatrix R ^ (k - j₁))) := by
    refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦
      Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
    rw [Finset.mem_Icc] at hi₁ hj₁ hi₂
    exact repeatInterMatrix_pair_triple_cross G R hi₂.1 (by omega) (by omega)
  have hT4 :
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        repeatInterMatrix G R k {(i₁, j₁), (j₁, k)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - j₁))) := by
    by_cases hk2 : k < 2
    · have he1 (i₁ : ℕ) : Finset.Icc (i₁ + 2) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 (i₁ : ℕ) : Finset.Icc (i₁ + 2) (k - 2) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [he1, he2]
    have hinner (i₁ : ℕ) (hi₁ : i₁ ∈ Finset.Icc 0 (k - 2)) :
        (∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1), repeatInterMatrix G R k {(i₁, j₁), (j₁, k)}) =
        ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 2),
          G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
            (1 ⊙ (G.adjMatrix R ^ (k - j₁))) := by
      rw [Finset.mem_Icc] at hi₁
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 2 ≤ k - 1))]
      · refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        rw [Finset.mem_Icc] at hj₁
        exact repeatInterMatrix_pair_shared_mid G R (k := k) (i₁ := i₁) (m := j₁)
          (by omega) (by omega) fun _ _ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      · intro j₁ hj₁ hnot
        rw [Finset.mem_Icc] at hj₁ hnot
        have hjk : j₁ = k - 1 := by omega
        subst hjk
        exact repeatInterMatrix_pred_k_cross_zero G R (by omega)
    rw [Finset.sum_congr rfl hinner]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 4 ≤ k - 2))
      fun i₁ hi₁ hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hi₁ hnot
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hT5 :
      (∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2), repeatInterMatrix G R k {(i₁, j₁), (i₂, k)}) =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2),
          G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
            G.adjMatrix R ^ (i₂ - j₁) * (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
    refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦
      Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
    rw [Finset.mem_Icc] at hi₁ hj₁ hi₂
    exact repeatInterMatrix_pair_disjoint_sub G R (by omega) (by omega) (by omega)
  rw [hT1, hT3, hT4, hT5]

end SecondOrderExcess

/-! ### 3. Bridge from Second-Order Inclusion-Exclusion (`powersetCard 2`) -/

section PowersetCardTwoBridge

private lemma repeatInterMatrix_pair_adj_col_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k i j : ℕ}
    (hj : j + 1 ≤ k) :
    repeatInterMatrix G R k {(i, j), (i, j + 1)} = 0 := by
  ext u v
  have hemp : repeatInterWalkFinset G k {(i, j), (i, j + 1)} u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_repeatInterWalkFinset_iff] at hw
    have h1 : w ∈ repeatWalkFinset G k i j u v :=
      (mem_repeatWalkFinset_iff G).mpr ⟨hw.1, hw.2 (i, j) (by simp)⟩
    have h2 : w ∈ repeatWalkFinset G k i (j + 1) u v :=
      (mem_repeatWalkFinset_iff G).mpr ⟨hw.1, hw.2 (i, j + 1) (by simp)⟩
    exact Finset.disjoint_left.mp (disjoint_repeatWalkFinset_adj_col G hj u v) h1 h2
  rw [repeatInterMatrix_apply, Matrix.zero_apply, hemp, Finset.card_empty, Nat.cast_zero]

/-- Bridge between the second-order inclusion-exclusion sum over `(repeatPairs k).powersetCard 2`
and the ordered pair-of-pairs sum: lexicographically ordered pairs biject with 2-element subsets
of `repeatPairs k`, and the adjacent-column pair `{(i, j), (i, j + 1)}` has zero intersection
matrix. -/
theorem sum_powersetCard_two_repeatInterMatrix_eq_ordered {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ S ∈ (repeatPairs k).powersetCard 2, repeatInterMatrix G R k S =
      ∑ p₁ ∈ repeatPairs k,
        ∑ p₂ ∈ repeatPairs k with p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2),
          repeatInterMatrix G R k {p₁, p₂} := by
  let lex : (ℕ × ℕ) × (ℕ × ℕ) → Prop :=
    fun q ↦ q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 < q.2.2)
  have hbij :
      ∑ q ∈ (repeatPairs k ×ˢ repeatPairs k).filter lex, repeatInterMatrix G R k {q.1, q.2} =
        ∑ S ∈ (repeatPairs k).powersetCard 2, repeatInterMatrix G R k S := by
    refine Finset.sum_bij (fun q _ ↦ ({q.1, q.2} : Finset (ℕ × ℕ))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨hp1, hp2⟩, hlex⟩
      have hne : q.1 ≠ q.2 := by
        intro heq
        dsimp only [lex] at hlex
        rw [heq] at hlex
        omega
      rw [Finset.mem_powersetCard, Finset.card_pair hne]
      refine ⟨?_, rfl⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_filter] at hq₁ hq₂
      simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at heq
      have hm1 : q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 := (heq q₁.1).mp (Or.inl rfl)
      have hm2 : q₁.2 = q₂.1 ∨ q₁.2 = q₂.2 := (heq q₁.2).mp (Or.inr rfl)
      have hl1 := hq₁.2
      have hl2 := hq₂.2
      dsimp only [lex] at hl1 hl2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · rw [h1, h2] at hl1
        omega
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hl1
        omega
      · rw [h1, h2] at hl1
        omega
    · intro S hS
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hS
      rcases hS with ⟨hsub, a, b, hne, rfl⟩
      have ha : a ∈ repeatPairs k := hsub (by simp)
      have hb : b ∈ repeatPairs k := hsub (by simp)
      have htri : lex (a, b) ∨ lex (b, a) := by
        dsimp only [lex]
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h2 ↦ hne (Prod.ext h1 h2)
          by_cases hlt : a.2 < b.2
          · exact Or.inl (Or.inr ⟨h1, hlt⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, by omega⟩)
        · by_cases hlt : a.1 < b.1
          · exact Or.inl (Or.inl hlt)
          · exact Or.inr (Or.inl (by omega))
      rcases htri with hab | hba
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩,
          Finset.pair_comm b a⟩
  rw [← hbij, Finset.sum_filter, Finset.sum_product]
  simp_rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  have hsub :
      (repeatPairs k).filter (fun p₂ ↦ p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 + 2 ≤ p₂.2)) ⊆
        (repeatPairs k).filter (fun p₂ ↦ p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 < p₂.2)) := by
    intro p₂ hp₂
    rw [Finset.mem_filter] at hp₂ ⊢
    refine ⟨hp₂.1, ?_⟩
    rcases hp₂.2 with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by omega⟩
  refine (Finset.sum_subset hsub fun p₂ hp₂ hnot ↦ ?_).symm
  rw [Finset.mem_filter, mem_repeatPairs_iff] at hp₂
  simp only [Finset.mem_filter, mem_repeatPairs_iff, not_and] at hnot
  have hnotord := hnot hp₂.1
  have heq1 : p₂.1 = p₁.1 := by
    rcases hp₂.2 with hlt | ⟨heq, _⟩
    · exact absurd (Or.inl hlt) hnotord
    · exact heq.symm
  have heq2 : p₂.2 = p₁.2 + 1 := by
    rcases hp₂.2 with hlt | ⟨_, hlt⟩
    · omega
    · by_contra hne
      exact hnotord (Or.inr ⟨heq1.symm, by omega⟩)
  have hp2eq : p₂ = (p₁.1, p₁.2 + 1) := Prod.ext heq1 heq2
  rw [hp2eq]
  exact repeatInterMatrix_pair_adj_col_zero G R (by omega)

/-- Identification of the second-order inclusion-exclusion sum over `(repeatPairs k).powersetCard 2`
with the nested `Icc` quadruple sum. -/
theorem sum_powersetCard_two_repeatInterMatrix_eq_quad {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    ∑ S ∈ (repeatPairs k).powersetCard 2, repeatInterMatrix G R k S =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) k,
        ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
          ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then j₁ + 2 else i₂ + 2) k,
            repeatInterMatrix G R k {(i₁, j₁), (i₂, j₂)} := by
  rw [sum_powersetCard_two_repeatInterMatrix_eq_ordered, sum_ordered_repeatPair_inter_eq_quad]

/-- Closed-form second-order excess difference for `(repeatPairs k).powersetCard 2`: subtracting
the one-step extension of the order-`(k - 1)` sum leaves the five explicit closed-form matrix
sums of Appendix A. -/
theorem sum_powersetCard_two_repeatInterMatrix_sub_prev_mul_adjMatrix {V : Type*}
    (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Ring R] (k : ℕ) :
    (∑ S ∈ (repeatPairs k).powersetCard 2, repeatInterMatrix G R k S) -
        (∑ S ∈ (repeatPairs (k - 1)).powersetCard 2, repeatInterMatrix G R (k - 1) S) *
          G.adjMatrix R =
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ i₂ ∈ Finset.Icc i₁ (k - 2),
        ∑ j₂ ∈ Finset.Icc (if i₂ = i₁ then k + 2 else i₂ + 2) (k - 1),
          G.adjMatrix R ^ i₁ *
            (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁) * (1 ⊙ (G.adjMatrix R ^ (j₂ - i₂))) *
              G.adjMatrix R ^ (k - j₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc i₁ (j₁ - 1),
          G.adjMatrix R ^ i₁ *
            ((G.adjMatrix R ^ (i₂ - i₁)) ⊙ (G.adjMatrix R ^ (j₁ - i₂)) ⊙
              (G.adjMatrix R ^ (k - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - j₁))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 2), ∑ j₁ ∈ Finset.Icc (i₁ + 2) (k - 1),
        ∑ i₂ ∈ Finset.Icc (j₁ + 1) (k - 2),
          G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (j₁ - i₁))) *
            G.adjMatrix R ^ (i₂ - j₁) * (1 ⊙ (G.adjMatrix R ^ (k - i₂))) +
      ∑ i₁ ∈ Finset.Icc 0 (k - 4), ∑ i₂ ∈ Finset.Icc (i₁ + 2) (k - 2),
        G.adjMatrix R ^ i₁ * (1 ⊙ (G.adjMatrix R ^ (i₂ - i₁))) *
          (1 ⊙ (G.adjMatrix R ^ (k - i₂))) := by
  rw [sum_powersetCard_two_repeatInterMatrix_eq_ordered G R k,
    sum_powersetCard_two_repeatInterMatrix_eq_ordered G R (k - 1),
    sum_ordered_repeatPair_inter_eq G R k]
  abel

end PowersetCardTwoBridge

end Papers.arxiv_2209_08840
