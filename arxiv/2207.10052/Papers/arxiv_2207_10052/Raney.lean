module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.Defs

/-!
# Discrete Raney Lemmas and the Cyclic Raney Hypergraph Construction

This module develops finite discrete Raney cyclic-shift theorems and constructs Sidorenko's cyclic
Raney hypergraph (`cyclicRaneyHypergraph`, Construction 4 in Section 4.2 of Sidorenko 1995, cited in
Raffaella Mulas and Jiaxi Nie, *On Turán numbers for disconnected hypergraphs*,
`arXiv:2207.10052v2`, `Turan.tex`, Section 5, lines 378 and 399–405)
directly under standard Lean axioms.

Given `r ≥ 3`, `l ≥ r - 1`, and a partition `part : Fin n → Fin l`, a composition
`d : Fin (r - 1) → ℕ` summing to `r` is a **Raney composition** (`IsRaneyComposition r d`) if
every proper nonempty prefix satisfies `(r - 1) * ∑_{j ≤ m} d j > r * (m + 1)`. An `r`-subset
`e : Finset (Fin n)` is an edge of `cyclicRaneyHypergraph r l hl part` iff there exists a shift
`i : Fin l` such that every `v ∈ e` satisfies `(part v - i).val < r - 1` and the fiber profile
`raneyFiberProfile hl part e i` is a Raney composition of `r`.

## Main declarations

- **Discrete Raney lemmas and Raney compositions**:
  `Papers.arxiv_2207_10052.exists_forall_sum_filter_pos_of_pos_sum`,
  `Papers.arxiv_2207_10052.exists_shift_forall_le_sum_of_add_one_le`,
  `Papers.arxiv_2207_10052.IsRaneyComposition`,
  `Papers.arxiv_2207_10052.isRaneyComposition_def`,
  `Papers.arxiv_2207_10052.isRaneyComposition_iff`,
  `Papers.arxiv_2207_10052.IsRaneyComposition.sum_eq`,
  `Papers.arxiv_2207_10052.IsRaneyComposition.prefix_lt`,
  `Papers.arxiv_2207_10052.IsRaneyComposition.two_le_zero`,
  `Papers.arxiv_2207_10052.existsUnique_shift_isRaneyComposition`.
- **Cyclic Raney hypergraph, uniqueness of shift, covering, independence, and connectedness**:
  `Papers.arxiv_2207_10052.raneyFiberProfile`,
  `Papers.arxiv_2207_10052.raneyFiberProfile_def`,
  `Papers.arxiv_2207_10052.sum_raneyFiberProfile_eq_card`,
  `Papers.arxiv_2207_10052.cyclicRaneyHypergraph`,
  `Papers.arxiv_2207_10052.cyclicRaneyHypergraph_def`,
  `Papers.arxiv_2207_10052.edges_cyclicRaneyHypergraph`,
  `Papers.arxiv_2207_10052.mem_edges_cyclicRaneyHypergraph_iff`,
  `Papers.arxiv_2207_10052.shift_eq_of_isRaneyComposition`,
  `Papers.arxiv_2207_10052.existsUnique_shift_of_mem_edges_cyclicRaneyHypergraph`,
  `Papers.arxiv_2207_10052.isSubsetEdgeCover_cyclicRaneyHypergraph`,
  `Papers.arxiv_2207_10052.indepNum_cyclicRaneyHypergraph`,
  `Papers.arxiv_2207_10052.isConnected_cyclicRaneyHypergraph`.

## Source correspondence

All references below correspond to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 5 (lines 378 and 399–405): discrete Raney shift lemmas, `IsRaneyComposition`,
  `cyclicRaneyHypergraph`, shift uniqueness, `(l + 1)`-subset edge covering, `indepNum = l`, and
  connectedness under fiber size `≥ 2`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Finite Discrete Raney Lemmas and Raney Compositions -/

section Raney

private lemma fin_add_right_injective {N : ℕ} (k : Fin N) :
    Function.Injective (fun t : Fin N ↦ k + t) := by
  intro t₁ t₂ hEq
  have hval := congrArg Fin.val hEq
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

private lemma fin_add_assoc {N : ℕ} (a b c : Fin N) : a + (b + c) = (a + b) + c := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_assoc]

private lemma fin_add_sub_cancel {N : ℕ} (k j : Fin N) : k + (j - k) = j := by
  apply Fin.ext
  have hsub := Fin.coe_int_sub_eq_ite j k
  have hadd := Fin.coe_int_add_eq_ite k (j - k)
  split_ifs at hsub hadd <;> omega

private lemma fin_sub_add_cancel {N : ℕ} (k t : Fin N) : (k + t) - k = t := by
  apply Fin.ext
  have hadd := Fin.coe_int_add_eq_ite k t
  have hsub := Fin.coe_int_sub_eq_ite (k + t) k
  split_ifs at hadd hsub <;> omega

private lemma card_filter_le_fin {N : ℕ} (m : ℕ) (hm : m < N) :
    #(univ.filter fun t : Fin N ↦ t.1 ≤ m) = m + 1 := by
  have heq : univ.filter (fun t : Fin N ↦ t.1 ≤ m) =
      (range (m + 1)).attach.image fun x ↦
        ⟨x.1, Nat.lt_of_lt_of_le (mem_range.mp x.2) hm⟩ := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range,
      Fin.ext_iff]
    exact ⟨fun ht ↦ ⟨t.1, by omega, rfl⟩, fun ⟨a, _, hta⟩ ↦ by omega⟩
  rw [heq, card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)),
    card_attach, card_range]

private lemma fin_cyclic_prefix_sum_cases {N : ℕ} (f : Fin N → ℤ) (k m : Fin N) :
    let P : Fin N → ℤ := fun x ↦ ∑ j ∈ univ.filter (fun j : Fin N ↦ j.1 < x.1), f j
    let S : ℤ := ∑ j : Fin N, f j
    (m.1 + 1 = N → ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) = S) ∧
    (∀ h : k.1 + m.1 + 1 < N,
      ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) = P ⟨k.1 + m.1 + 1, h⟩ - P k) ∧
    (k.1 + m.1 + 1 = N →
      ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) = S - P k) ∧
    (∀ (hm : m.1 + 1 < N) (hk : N < k.1 + m.1 + 1),
      ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) =
        S + P ⟨k.1 + m.1 + 1 - N, by omega⟩ - P k) := by
  intro P S
  have hsplit : ∀ x : Fin N, P x + ∑ j ∈ univ.filter (fun j : Fin N ↦ x.1 ≤ j.1), f j = S := by
    intro x
    have hdisj : Disjoint (univ.filter (fun j : Fin N ↦ j.1 < x.1))
        (univ.filter (fun j : Fin N ↦ x.1 ≤ j.1)) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : univ.filter (fun j : Fin N ↦ j.1 < x.1) ∪
        univ.filter (fun j : Fin N ↦ x.1 ≤ j.1) = univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← sum_union hdisj, hunion]
  refine ⟨fun hm ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_, fun hm hk ↦ ?_⟩
  · have hfilt : univ.filter (fun t : Fin N ↦ t.1 ≤ m.1) = univ := by
      ext t; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
    rw [hfilt]
    exact Fintype.sum_bijective (fun t ↦ k + t)
      ⟨fin_add_right_injective k, fun j ↦ ⟨j - k, fin_add_sub_cancel k j⟩⟩ _ _ fun _ ↦ rfl
  · have hbij : ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) =
        ∑ j ∈ univ.filter (fun j : Fin N ↦ k.1 ≤ j.1 ∧ j.1 < k.1 + m.1 + 1), f j :=
      sum_bij (fun t _ ↦ k + t)
        (fun t ht ↦ mem_filter.mpr ⟨mem_univ _, by
          have htm := (mem_filter.mp ht).2
          rw [Fin.val_add_eq_of_add_lt (by omega)]; omega⟩)
        (fun _ _ _ _ h ↦ fin_add_right_injective k h)
        (fun j hj ↦ ⟨⟨j.1 - k.1, by have := (mem_filter.mp hj).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hj).2; dsimp only; omega⟩,
          Fin.ext (by
            have := (mem_filter.mp hj).2
            rw [Fin.val_add_eq_of_add_lt (by dsimp only; omega)]; dsimp only; omega)⟩)
        (fun _ _ ↦ rfl)
    have hdisj : Disjoint (univ.filter (fun j : Fin N ↦ j.1 < k.1))
        (univ.filter (fun j : Fin N ↦ k.1 ≤ j.1 ∧ j.1 < k.1 + m.1 + 1)) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : univ.filter (fun j : Fin N ↦ j.1 < k.1) ∪
        univ.filter (fun j : Fin N ↦ k.1 ≤ j.1 ∧ j.1 < k.1 + m.1 + 1) =
        univ.filter (fun j : Fin N ↦ j.1 < k.1 + m.1 + 1) := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    have hsum_eq : P k + ∑ j ∈ univ.filter (fun j : Fin N ↦ k.1 ≤ j.1 ∧ j.1 < k.1 + m.1 + 1), f j =
        P ⟨k.1 + m.1 + 1, hlt⟩ := by dsimp only [P]; rw [← sum_union hdisj, hunion]
    linarith [hbij, hsum_eq]
  · have hbij : ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) =
        ∑ j ∈ univ.filter (fun j : Fin N ↦ k.1 ≤ j.1), f j :=
      sum_bij (fun t _ ↦ k + t)
        (fun t ht ↦ mem_filter.mpr ⟨mem_univ _, by
          have htm := (mem_filter.mp ht).2
          rw [Fin.val_add_eq_of_add_lt (by omega)]; omega⟩)
        (fun _ _ _ _ h ↦ fin_add_right_injective k h)
        (fun j hj ↦ ⟨⟨j.1 - k.1, by have := (mem_filter.mp hj).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hj).2; dsimp only; omega⟩,
          Fin.ext (by
            have := (mem_filter.mp hj).2
            rw [Fin.val_add_eq_of_add_lt (by dsimp only; omega)]; dsimp only; omega)⟩)
        (fun _ _ ↦ rfl)
    linarith [hbij, hsplit k]
  · let a : ℕ := k.1 + m.1 + 1 - N
    have hdisj : Disjoint (univ.filter (fun j : Fin N ↦ k.1 ≤ j.1))
        (univ.filter (fun j : Fin N ↦ j.1 < a)) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hbij : ∑ t ∈ univ.filter (fun t : Fin N ↦ t.1 ≤ m.1), f (k + t) =
        ∑ j ∈ univ.filter (fun j : Fin N ↦ k.1 ≤ j.1) ∪
          univ.filter (fun j : Fin N ↦ j.1 < a), f j := by
      refine sum_bij (fun t _ ↦ k + t) ?_ (fun _ _ _ _ h ↦ fin_add_right_injective k h) ?_
        fun _ _ ↦ rfl
      · intro t ht
        have htm : t.1 ≤ m.1 := (mem_filter.mp ht).2
        rw [mem_union, mem_filter, mem_filter]
        have hval := Fin.val_add_eq_ite k t
        split_ifs at hval <;> [right; left] <;> exact ⟨mem_univ _, by omega⟩
      · intro j hj
        rcases mem_union.mp hj with hj1 | hj2
        · have hkj := (mem_filter.mp hj1).2
          refine ⟨⟨j.1 - k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by rw [Fin.val_add_eq_of_add_lt (by dsimp only; omega)]; dsimp only; omega)⟩
        · have hja := (mem_filter.mp hj2).2
          refine ⟨⟨j.1 + N - k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by rw [Fin.val_add_eq_ite]; dsimp only; split_ifs <;> omega)⟩
    rw [hbij, sum_union hdisj]
    have htail : ∑ j ∈ univ.filter (fun j : Fin N ↦ k.1 ≤ j.1), f j = S - P k := by
      linarith [hsplit k]
    rw [htail]; dsimp only [P]; ring

/-- **Finite discrete Raney lemma.** If `w : Fin l → ℤ` has strictly positive sum `0 < ∑ i, w i`,
there exists a cyclic shift `i : Fin l` such that every nonempty prefix sum `∑_{t ≤ m} w (i + t)`
is strictly positive. -/
theorem exists_forall_sum_filter_pos_of_pos_sum {l : ℕ} {w : Fin l → ℤ} (hw : 0 < ∑ i, w i) :
    ∃ i : Fin l, ∀ m : Fin l,
      0 < ∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ m.1), w (i + t) := by
  have hl_pos : 0 < l := by
    by_contra hl0; have hlz : l = 0 := by omega
    subst hlz; simp at hw
  let P : Fin l → ℤ := fun x ↦ ∑ j ∈ univ.filter (fun j : Fin l ↦ j.1 < x.1), w j
  obtain ⟨xmin, _, hxmin⟩ := exists_min_image (univ : Finset (Fin l)) P
    ⟨⟨0, hl_pos⟩, mem_univ _⟩
  let minSet : Finset (Fin l) := univ.filter (fun x ↦ P x = P xmin)
  have hminSet_ne : minSet.Nonempty := ⟨xmin, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let i₀ : Fin l := minSet.max' hminSet_ne
  have hi₀_min : ∀ x : Fin l, P i₀ ≤ P x :=
    have hi₀_eq : P i₀ = P xmin := (mem_filter.mp (max'_mem minSet hminSet_ne)).2
    fun x ↦ hi₀_eq ▸ hxmin x (mem_univ x)
  have hi₀_last : ∀ x : Fin l, i₀ < x → P i₀ < P x := fun x hlt ↦ by
    have hle : P i₀ ≤ P x := hi₀_min x
    by_contra hnot
    exact (not_le_of_gt hlt) (le_max' minSet x (mem_filter.mpr
      ⟨mem_univ x, (by omega : P x = P i₀).trans (mem_filter.mp (max'_mem minSet hminSet_ne)).2⟩))
  have hP0 : P ⟨0, hl_pos⟩ = 0 := by
    dsimp only [P]
    rw [show univ.filter (fun j : Fin l ↦ j.1 < (⟨0, hl_pos⟩ : Fin l).1) = ∅ by ext j; simp,
      sum_empty]
  refine ⟨i₀, fun m ↦ ?_⟩
  rcases fin_cyclic_prefix_sum_cases w i₀ m with ⟨h1, h2, h3, h4⟩
  by_cases hm : m.1 + 1 = l
  · rw [h1 hm]; exact hw
  · have hm_lt : m.1 + 1 < l := by omega
    rcases lt_trichotomy (i₀.1 + m.1 + 1) l with hk_lt | hk_eq | hk_gt
    · rw [h2 hk_lt]; linarith [hi₀_last ⟨i₀.1 + m.1 + 1, hk_lt⟩ (Fin.lt_def.mpr (by simp))]
    · rw [h3 hk_eq]; linarith [hi₀_min ⟨0, hl_pos⟩, hP0]
    · rw [h4 hm_lt hk_gt]; linarith [hi₀_min ⟨i₀.1 + m.1 + 1 - l, by omega⟩]

/-- **Natural-number Raney prefix lemma.** If `s : Fin l → ℕ` satisfies `l + 1 ≤ ∑ i, s i`, then
there exists a cyclic shift `i : Fin l` such that `m.1 + 2 ≤ ∑_{t ≤ m} s (i + t)` for all
`m : Fin l`. -/
theorem exists_shift_forall_le_sum_of_add_one_le {l : ℕ} {s : Fin l → ℕ} (hs : l + 1 ≤ ∑ i, s i) :
    ∃ i : Fin l, ∀ m : Fin l,
      m.1 + 2 ≤ ∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ m.1), s (i + t) := by
  let w : Fin l → ℤ := fun i ↦ (s i : ℤ) - 1
  have hw : 0 < ∑ i, w i := by
    have hsum : ∑ i : Fin l, ((s i : ℤ) - 1) = (∑ i : Fin l, (s i : ℤ)) - l := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsZ : (l : ℤ) + 1 ≤ ∑ i : Fin l, (s i : ℤ) := by exact_mod_cast hs
    dsimp only [w]; linarith
  obtain ⟨i, hi⟩ := exists_forall_sum_filter_pos_of_pos_sum hw
  refine ⟨i, fun m ↦ ?_⟩
  have hm := hi m
  have hsum : ∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ m.1), w (i + t) =
      (∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ m.1), (s (i + t) : ℤ)) -
        ((m.1 + 1 : ℕ) : ℤ) := by
    dsimp only [w]
    rw [sum_sub_distrib, sum_const, card_filter_le_fin m.1 m.2, nsmul_eq_mul, mul_one]
  rw [hsum] at hm
  have hZ : ((m.1 + 2 : ℕ) : ℤ) ≤ ∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ m.1),
      (s (i + t) : ℤ) := by push_cast at hm ⊢; omega
  exact_mod_cast hZ

/-- A profile `d : Fin (r - 1) → ℕ` is a **Raney composition** of `r` if its entries sum to `r` and
every proper nonempty prefix `j.1 ≤ m.1` (`m.1 + 1 < r - 1`) satisfies
`r * (m.1 + 1) < (r - 1) * ∑_{j ≤ m} d j`. -/
def IsRaneyComposition (r : ℕ) (d : Fin (r - 1) → ℕ) : Prop :=
  ∑ j, d j = r ∧
    ∀ m : Fin (r - 1), m.1 + 1 < r - 1 →
      r * (m.1 + 1) < (r - 1) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsRaneyComposition`. -/
lemma isRaneyComposition_def (r : ℕ) (d : Fin (r - 1) → ℕ) :
    IsRaneyComposition r d = (∑ j, d j = r ∧
      ∀ m : Fin (r - 1), m.1 + 1 < r - 1 →
        r * (m.1 + 1) < (r - 1) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j) := by
  rfl

/-- Characterization of `IsRaneyComposition r d`. -/
@[simp, grind =]
theorem isRaneyComposition_iff {r : ℕ} {d : Fin (r - 1) → ℕ} :
    IsRaneyComposition r d ↔ ∑ j, d j = r ∧
      ∀ m : Fin (r - 1), m.1 + 1 < r - 1 →
        r * (m.1 + 1) < (r - 1) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j := by
  rfl

/-- Decidability of `IsRaneyComposition r d`. -/
instance instDecidableIsRaneyComposition (r : ℕ) (d : Fin (r - 1) → ℕ) :
    Decidable (IsRaneyComposition r d) :=
  decidable_of_iff' _ isRaneyComposition_iff

/-- A Raney composition of `r` has total sum `r`. -/
theorem IsRaneyComposition.sum_eq {r : ℕ} {d : Fin (r - 1) → ℕ} (hd : IsRaneyComposition r d) :
    ∑ j, d j = r :=
  (isRaneyComposition_iff.mp hd).1

/-- A Raney composition satisfies the strict prefix inequality for every `m.1 + 1 < r - 1`. -/
theorem IsRaneyComposition.prefix_lt {r : ℕ} {d : Fin (r - 1) → ℕ} (hd : IsRaneyComposition r d)
    {m : Fin (r - 1)} (hm : m.1 + 1 < r - 1) :
    r * (m.1 + 1) < (r - 1) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j :=
  (isRaneyComposition_iff.mp hd).2 m hm

/-- When `3 ≤ r`, the initial coordinate `d 0` of any Raney composition of `r` is at least `2`. -/
theorem IsRaneyComposition.two_le_zero {r : ℕ} (hr : 3 ≤ r) {d : Fin (r - 1) → ℕ}
    (hd : IsRaneyComposition r d) : 2 ≤ d ⟨0, by omega⟩ := by
  have hlt := hd.prefix_lt (m := ⟨0, by omega⟩) (by simp; omega)
  have hfilt : univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ 0) = {⟨0, by omega⟩} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
  change r * (0 + 1) < (r - 1) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ 0), d j at hlt
  rw [hfilt, sum_singleton] at hlt
  have h1 : ((r * (0 + 1) : ℕ) : ℤ) < (((r - 1) * d ⟨0, by omega⟩ : ℕ) : ℤ) := by
    exact_mod_cast hlt
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h1
  by_contra hlt2
  have hd1 : (d ⟨0, by omega⟩ : ℤ) ≤ 1 := by exact_mod_cast (by omega : d ⟨0, by omega⟩ ≤ 1)
  nlinarith

private lemma sum_raney_shift_eq {r : ℕ} {v : Fin (r - 1) → ℕ} (t : Fin (r - 1)) :
    ∑ j : Fin (r - 1), v (t + j) = ∑ j : Fin (r - 1), v j :=
  Fintype.sum_bijective (fun j ↦ t + j)
    ⟨fin_add_right_injective t, fun u ↦ ⟨u - t, fin_add_sub_cancel t u⟩⟩ _ _ fun _ ↦ rfl

private lemma isRaneyComposition_shift_unique {r : ℕ} {v : Fin (r - 1) → ℕ}
    {t₁ t₂ : Fin (r - 1)} (h₁ : IsRaneyComposition r (fun j ↦ v (t₁ + j)))
    (h₂ : IsRaneyComposition r (fun j ↦ v (t₂ + j))) : t₁ = t₂ := by
  by_contra hne
  let a : Fin (r - 1) := t₂ - t₁
  have ha_pos : 0 < a.1 := by
    have hs := Fin.coe_int_sub_eq_ite t₂ t₁
    have hne_val : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hne
    dsimp only [a]; split_ifs at hs <;> omega
  have ha_lt : a.1 < r - 1 := a.2
  let m₁ : Fin (r - 1) := ⟨a.1 - 1, by omega⟩
  let m₂ : Fin (r - 1) := ⟨r - 1 - a.1 - 1, by omega⟩
  have hprefix₁ := h₁.prefix_lt (m := m₁) (by simp [m₁]; omega)
  have hprefix₂ := h₂.prefix_lt (m := m₂) (by simp [m₂]; omega)
  let S₁ : Finset (Fin (r - 1)) := univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m₁.1)
  let S₂_shifted : Finset (Fin (r - 1)) :=
    (univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m₂.1)).image (fun j ↦ a + j)
  have hS₂_eq : ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m₂.1), v (t₂ + j) =
      ∑ u ∈ S₂_shifted, v (t₁ + u) := by
    rw [sum_image (fun j₁ _ j₂ _ h ↦ fin_add_right_injective a h)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [fin_add_assoc, show t₁ + a = t₂ from fin_add_sub_cancel t₁ t₂]
  have hS₂_filt : S₂_shifted = univ.filter (fun u : Fin (r - 1) ↦ a.1 ≤ u.1) := by
    ext u; simp only [S₂_shifted, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; have hju : j.1 ≤ r - 1 - a.1 - 1 := hj
      rw [Fin.val_add_eq_of_add_lt (by omega)]; omega
    · intro hau; refine ⟨⟨u.1 - a.1, by omega⟩, by simp [m₂]; omega, Fin.ext ?_⟩
      rw [Fin.val_add_eq_of_add_lt (by dsimp only; omega)]; dsimp only; omega
  have hdisj : Disjoint S₁ S₂_shifted := by
    rw [hS₂_filt]; exact disjoint_filter.mpr fun j _ h1 h2 ↦ by simp [m₁] at h1; omega
  have hunion : S₁ ∪ S₂_shifted = univ := by
    rw [hS₂_filt]; ext j; simp only [S₁, mem_union, mem_filter, mem_univ, true_and, iff_true, m₁]
    omega
  have hsum_tot : (∑ j ∈ S₁, v (t₁ + j)) + ∑ u ∈ S₂_shifted, v (t₁ + u) = r := by
    rw [← sum_union hdisj, hunion]; exact h₁.sum_eq
  rw [hS₂_eq] at hprefix₂
  rw [show m₁.1 + 1 = a.1 by simp [m₁]; omega] at hprefix₁
  rw [show m₂.1 + 1 = r - 1 - a.1 by simp [m₂]; omega] at hprefix₂
  have h1Z : (r : ℤ) * (a.1 : ℤ) < ((r : ℤ) - 1) * (∑ j ∈ S₁, v (t₁ + j) : ℤ) := by
    have := Nat.cast_lt (α := ℤ).mpr hprefix₁
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this; exact this
  have h2Z : (r : ℤ) * ((r : ℤ) - 1 - a.1) <
      ((r : ℤ) - 1) * (∑ u ∈ S₂_shifted, v (t₁ + u) : ℤ) := by
    have := Nat.cast_lt (α := ℤ).mpr hprefix₂
    push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : a.1 ≤ r - 1)] at this
    exact this
  have htotZ : (∑ j ∈ S₁, (v (t₁ + j) : ℤ)) + ∑ u ∈ S₂_shifted, (v (t₁ + u) : ℤ) = r := by
    exact_mod_cast hsum_tot
  nlinarith

/-- **Discrete Raney theorem on `Fin (r - 1)`.** For `2 ≤ r`, every composition
`v : Fin (r - 1) → ℕ` summing to `r` admits a unique cyclic shift `t : Fin (r - 1)` such that
`fun j ↦ v (t + j)` is a Raney composition of `r`. -/
theorem existsUnique_shift_isRaneyComposition {r : ℕ} (hr : 2 ≤ r) {v : Fin (r - 1) → ℕ}
    (hv : ∑ j, v j = r) :
    ∃! t : Fin (r - 1), IsRaneyComposition r (fun j ↦ v (t + j)) := by
  have hr1_pos : 0 < r - 1 := by omega
  let w : Fin (r - 1) → ℤ := fun j ↦ ((r : ℤ) - 1) * (v j : ℤ) - (r : ℤ)
  have hw_sum : ∑ j : Fin (r - 1), w j = 0 := by
    dsimp only [w]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvZ : ∑ j : Fin (r - 1), (v j : ℤ) = (r : ℤ) := by exact_mod_cast hv
    rw [hvZ, Nat.cast_sub (by omega), Nat.cast_one]; ring
  let P : Fin (r - 1) → ℤ := fun x ↦ ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 < x.1), w j
  obtain ⟨k₀, _, hk₀⟩ := exists_min_image (univ : Finset (Fin (r - 1))) P
    ⟨⟨0, hr1_pos⟩, mem_univ _⟩
  have hk₀_strict : ∀ x : Fin (r - 1), x ≠ k₀ → P k₀ < P x := by
    intro x hne
    have hle : P k₀ ≤ P x := hk₀ x (mem_univ x)
    by_contra hnot
    have heq : P x = P k₀ := by omega
    have hdiff_zero : ∀ a b : Fin (r - 1), a.1 < b.1 → P a = P b → False := by
      intro a b hab hPab
      have hdisj : Disjoint (univ.filter (fun j : Fin (r - 1) ↦ j.1 < a.1))
          (univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1)) :=
        disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : univ.filter (fun j : Fin (r - 1) ↦ j.1 < a.1) ∪
          univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1) =
          univ.filter (fun j : Fin (r - 1) ↦ j.1 < b.1) := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
      have hseg : ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1), w j = 0 := by
        have hsum_eq : P a + ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1), w j =
            P b := by dsimp only [P]; rw [← sum_union hdisj, hunion]
        linarith
      have hcard : #(univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1)) = b.1 - a.1 := by
        have heq_img : univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1) =
            (Ico a.1 b.1).attach.image fun u ↦ ⟨u.1, lt_trans (mem_Ico.mp u.2).2 b.2⟩ := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            mem_Ico, Fin.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j.1, ⟨h1, h2⟩, rfl⟩, fun ⟨u, ⟨h1, h2⟩, hju⟩ ↦ by omega⟩
        rw [heq_img, card_image_of_injective _ (fun u₁ u₂ h ↦ Subtype.ext (Fin.ext_iff.mp h)),
          card_attach, Nat.card_Ico]
      have hw_rw : ∀ j : Fin (r - 1), w j = ((r : ℤ) - 1) * ((v j : ℤ) - 1) - 1 :=
        fun j ↦ by dsimp only [w]; ring
      simp_rw [hw_rw, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one, ← mul_sum] at hseg
      have hdvd : ((r : ℤ) - 1) ∣ ((b.1 - a.1 : ℕ) : ℤ) :=
        ⟨∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1), ((v j : ℤ) - 1),
          by linarith⟩
      have hle_dvd := Int.le_of_dvd (by omega) hdvd
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hdiff_zero x k₀ hlt heq
    · exact hdiff_zero k₀ x hlt heq.symm
  have hP0 : P ⟨0, hr1_pos⟩ = 0 := by
    dsimp only [P]
    rw [show univ.filter (fun j : Fin (r - 1) ↦ j.1 < (⟨0, hr1_pos⟩ : Fin (r - 1)).1) = ∅ by
      ext j; simp, sum_empty]
  have hk₀_raney : IsRaneyComposition r (fun j ↦ v (k₀ + j)) := by
    refine isRaneyComposition_iff.mpr ⟨(sum_raney_shift_eq k₀).trans hv, fun m hm ↦ ?_⟩
    rcases fin_cyclic_prefix_sum_cases w k₀ m with ⟨_, h2, h3, h4⟩
    have hpos : 0 < ∑ t ∈ univ.filter (fun t : Fin (r - 1) ↦ t.1 ≤ m.1), w (k₀ + t) := by
      rcases lt_trichotomy (k₀.1 + m.1 + 1) (r - 1) with hk_lt | hk_eq | hk_gt
      · rw [h2 hk_lt]
        linarith [hk₀_strict ⟨k₀.1 + m.1 + 1, hk_lt⟩ (fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp only at this; omega)]
      · rw [h3 hk_eq, hw_sum]
        have hne0 : (⟨0, hr1_pos⟩ : Fin (r - 1)) ≠ k₀ := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        linarith [hk₀_strict ⟨0, hr1_pos⟩ hne0, hP0]
      · rw [h4 hm hk_gt, hw_sum]
        have hne : (⟨k₀.1 + m.1 + 1 - (r - 1), by omega⟩ : Fin (r - 1)) ≠ k₀ := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        linarith [hk₀_strict _ hne]
    dsimp only [w] at hpos
    rw [sum_sub_distrib, sum_const, card_filter_le_fin m.1 m.2, nsmul_eq_mul, ← mul_sum] at hpos
    have hZ : (r : ℤ) * ((m.1 + 1 : ℕ) : ℤ) <
        ((r - 1 : ℕ) : ℤ) * ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1),
          (v (k₀ + j) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    exact_mod_cast hZ
  exact ⟨k₀, hk₀_raney, fun _ ht ↦ isRaneyComposition_shift_unique ht hk₀_raney⟩

end Raney

/-! ### Cyclic Raney Hypergraph: Witness Uniqueness, Covering, Independence, and Connectedness -/

section CyclicRaneyHypergraph

/-- Fiber profile of a vertex subset `e : Finset (Fin n)` relative to a shift `i : Fin l` under
partition `part : Fin n → Fin l`: `j ↦ #{v ∈ e | part v = i + Fin.castLE hl j}`. -/
def raneyFiberProfile {n r l : ℕ} (hl : r - 1 ≤ l) (part : Fin n → Fin l)
    (e : Finset (Fin n)) (i : Fin l) : Fin (r - 1) → ℕ :=
  fun j ↦ #(e.filter fun v ↦ part v = i + Fin.castLE hl j)

/-- Definitional unfolding of `Papers.arxiv_2207_10052.raneyFiberProfile`. -/
lemma raneyFiberProfile_def {n r l : ℕ} (hl : r - 1 ≤ l) (part : Fin n → Fin l)
    (e : Finset (Fin n)) (i : Fin l) :
    raneyFiberProfile hl part e i = fun j ↦ #(e.filter fun v ↦ part v = i + Fin.castLE hl j) := by
  rfl

private lemma fin_castLE_add_injective {r l : ℕ} (hl : r - 1 ≤ l) (i : Fin l) :
    Function.Injective (fun j : Fin (r - 1) ↦ i + Fin.castLE hl j) := by
  intro j₁ j₂ hEq
  have hval : ((i + Fin.castLE hl j₁ : Fin l) : ℤ) = ((i + Fin.castLE hl j₂ : Fin l) : ℤ) :=
    congrArg (fun x : Fin l ↦ (x : ℤ)) hEq
  have h1 := Fin.coe_int_add_eq_ite i (Fin.castLE hl j₁)
  have h2 := Fin.coe_int_add_eq_ite i (Fin.castLE hl j₂)
  apply Fin.ext
  have hj₁ := j₁.2; have hj₂ := j₂.2
  simp only [Fin.val_castLE] at h1 h2
  split_ifs at h1 h2 <;> omega

private lemma eq_add_castLE_of_sub_val_lt {r l : ℕ} (hl : r - 1 ≤ l) {x i : Fin l}
    (hx : (x - i).val < r - 1) :
    x = i + Fin.castLE hl ⟨(x - i).val, hx⟩ := by
  apply Fin.ext
  have hs := Fin.coe_int_sub_eq_ite x i
  have ha := Fin.coe_int_add_eq_ite i (Fin.castLE hl ⟨(x - i).val, hx⟩)
  simp only [Fin.val_castLE] at ha
  split_ifs at hs ha <;> omega

private lemma fin_add_castLE_sub_cancel {r l : ℕ} (hl : r - 1 ≤ l) (i : Fin l) (j : Fin (r - 1)) :
    (i + Fin.castLE hl j) - i = Fin.castLE hl j := by
  apply Fin.ext
  have ha := Fin.coe_int_add_eq_ite i (Fin.castLE hl j)
  have hs := Fin.coe_int_sub_eq_ite (i + Fin.castLE hl j) i
  simp only [Fin.val_castLE] at ha hs ⊢
  split_ifs at ha hs <;> omega

/-- When every `v ∈ e` has `(part v - i).val < r - 1`, the fiber profile
`raneyFiberProfile hl part e i` sums to `#e`. -/
theorem sum_raneyFiberProfile_eq_card {n r l : ℕ} (hl : r - 1 ≤ l) {part : Fin n → Fin l}
    {e : Finset (Fin n)} {i : Fin l} (he : ∀ v ∈ e, (part v - i).val < r - 1) :
    ∑ j : Fin (r - 1), raneyFiberProfile hl part e i j = #e := by
  have heq_card : ∑ j : Fin (r - 1), raneyFiberProfile hl part e i j =
      ∑ j : Fin (r - 1), #{v ∈ e | (part v - i).val = j.1} := by
    refine sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
    ext v; simp only [mem_filter]
    refine and_congr_right fun hve ↦ ?_
    constructor
    · intro hpart
      have h1 : i + Fin.castLE hl j = i + Fin.castLE hl ⟨(part v - i).val, he v hve⟩ :=
        hpart.symm.trans (eq_add_castLE_of_sub_val_lt hl (he v hve))
      exact congrArg Fin.val (fin_castLE_add_injective hl i h1).symm
    · intro hj
      rw [← show (⟨(part v - i).val, he v hve⟩ : Fin (r - 1)) = j from Fin.ext hj]
      exact eq_add_castLE_of_sub_val_lt hl (he v hve)
  rw [heq_card]
  have hpart_e : e = (univ : Finset (Fin (r - 1))).biUnion
      fun j ↦ e.filter (fun v ↦ (part v - i).val = j.1) := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun hv ↦ ⟨⟨(part v - i).val, he v hv⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : ((univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint
      fun j ↦ e.filter (fun v ↦ (part v - i).val = j.1) := fun j₁ _ j₂ _ hne ↦
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Fin.ext (h1.symm.trans h2))
  calc
    ∑ j : Fin (r - 1), #{v ∈ e | (part v - i).val = j.1} =
        #((univ : Finset (Fin (r - 1))).biUnion
          fun j ↦ e.filter (fun v ↦ (part v - i).val = j.1)) := (card_biUnion hdisj).symm
    _ = #e := congrArg Finset.card hpart_e.symm

/-- **Cyclic Raney hypergraph** (Sidorenko's Construction 4): given `r`, `l` with `r - 1 ≤ l`, and
a partition `part : Fin n → Fin l`, an `r`-subset `e : Finset (Fin n)` is an edge iff there exists
`i : Fin l` such that every `v ∈ e` has `(part v - i).val < r - 1` and
`raneyFiberProfile hl part e i` is a Raney composition of `r`. -/
def cyclicRaneyHypergraph {n : ℕ} (r l : ℕ) (hl : r - 1 ≤ l) (part : Fin n → Fin l) :
    UniformHypergraph r (Fin n) where
  edges := Finset.filter (fun e ↦ ∃ i : Fin l, (∀ v ∈ e, (part v - i).val < r - 1) ∧
    IsRaneyComposition r (raneyFiberProfile hl part e i)) ((univ : Finset (Fin n)).powersetCard r)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `Papers.arxiv_2207_10052.cyclicRaneyHypergraph`. -/
lemma cyclicRaneyHypergraph_def {n : ℕ} (r l : ℕ) (hl : r - 1 ≤ l) (part : Fin n → Fin l) :
    cyclicRaneyHypergraph r l hl part =
      ⟨Finset.filter (fun e ↦ ∃ i : Fin l, (∀ v ∈ e, (part v - i).val < r - 1) ∧
          IsRaneyComposition r (raneyFiberProfile hl part e i))
          ((univ : Finset (Fin n)).powersetCard r),
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- Edge finset of `cyclicRaneyHypergraph r l hl part`. -/
lemma edges_cyclicRaneyHypergraph {n : ℕ} (r l : ℕ) (hl : r - 1 ≤ l) (part : Fin n → Fin l) :
    (cyclicRaneyHypergraph r l hl part).edges =
      Finset.filter (fun e ↦ ∃ i : Fin l, (∀ v ∈ e, (part v - i).val < r - 1) ∧
          IsRaneyComposition r (raneyFiberProfile hl part e i))
          ((univ : Finset (Fin n)).powersetCard r) := by
  rfl

/-- Membership characterization for `(cyclicRaneyHypergraph r l hl part).edges`. -/
@[simp, grind =]
theorem mem_edges_cyclicRaneyHypergraph_iff {n r l : ℕ} {hl : r - 1 ≤ l}
    {part : Fin n → Fin l} {e : Finset (Fin n)} :
    e ∈ (cyclicRaneyHypergraph r l hl part).edges ↔
      #e = r ∧ ∃ i : Fin l, (∀ v ∈ e, (part v - i).val < r - 1) ∧
        IsRaneyComposition r (raneyFiberProfile hl part e i) := by
  rw [edges_cyclicRaneyHypergraph, mem_filter, mem_powersetCard]
  simp only [subset_univ, true_and]

/-- **Uniqueness of the Raney shift `i : Fin l`:** for `3 ≤ r`, `r - 1 ≤ l`, and any `e` of
cardinality `r`, at most one shift `i : Fin l` witnesses the Raney condition for `e`. -/
theorem shift_eq_of_isRaneyComposition {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l)
    {part : Fin n → Fin l} {e : Finset (Fin n)} (he : #e = r) {i₁ i₂ : Fin l}
    (hv₁ : ∀ v ∈ e, (part v - i₁).val < r - 1)
    (hd₁ : IsRaneyComposition r (raneyFiberProfile hl part e i₁))
    (hv₂ : ∀ v ∈ e, (part v - i₂).val < r - 1)
    (hd₂ : IsRaneyComposition r (raneyFiberProfile hl part e i₂)) : i₁ = i₂ := by
  by_contra hne
  let t : Fin l := i₂ - i₁
  have ht_pos : 0 < t.1 := by
    have hs := Fin.coe_int_sub_eq_ite i₂ i₁
    have hne_val : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
    dsimp only [t]; split_ifs at hs <;> omega
  have ht_lt : t.1 < l := t.2
  have hrel : ∀ v ∈ e,
      ((part v - i₂).val = (part v - i₁).val - t.1 ∧ t.1 ≤ (part v - i₁).val) ∨
      ((part v - i₂).val = (part v - i₁).val + l - t.1 ∧ (part v - i₁).val < t.1) := by
    intro v hv
    have hs1 := Fin.coe_int_sub_eq_ite (part v) i₁
    have hs2 := Fin.coe_int_sub_eq_ite (part v) i₂
    have hst := Fin.coe_int_sub_eq_ite i₂ i₁
    have hdiff_mod : (((part v - i₁).val : ℤ) - (part v - i₂).val) = (t.1 : ℤ) ∨
        (((part v - i₁).val : ℤ) - (part v - i₂).val) = (t.1 : ℤ) - l ∨
        (((part v - i₁).val : ℤ) - (part v - i₂).val) = (t.1 : ℤ) + l := by
      dsimp only [t]; split_ifs at hs1 hs2 hst <;> omega
    have hj1 := hv₁ v hv; have hj2 := hv₂ v hv
    rcases hdiff_mod with h | h | h <;> [left; right; exfalso] <;> omega
  by_cases htr : r - 1 ≤ t.1
  · have hzero : raneyFiberProfile hl part e i₂ ⟨0, by omega⟩ = 0 := by
      rw [raneyFiberProfile_def, card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv_filt
      rcases mem_filter.mp hv_filt with ⟨hve, hpart⟩
      have h0val : (part v - i₂).val = 0 := by
        have ha := Fin.coe_int_add_eq_ite i₂ (Fin.castLE hl ⟨0, by omega⟩)
        have hs := Fin.coe_int_sub_eq_ite (part v) i₂
        have hpv : (part v).1 = (i₂ + Fin.castLE hl ⟨0, by omega⟩).1 := congrArg Fin.val hpart
        simp only [Fin.val_castLE] at ha; split_ifs at ha hs <;> omega
      rcases hrel v hve with ⟨_, _⟩ | ⟨_, _⟩
      · have := hv₁ v hve; omega
      · omega
    have htwo := hd₂.two_le_zero hr
    omega
  · have ht_r1 : t.1 < r - 1 := by omega
    let a : ℕ := t.1
    let A : Finset (Fin n) := e.filter fun v ↦ (part v - i₁).val < a
    let B : Finset (Fin n) := e.filter fun v ↦ a ≤ (part v - i₁).val
    have hdisj : Disjoint A B := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B = e := by
      ext v; simp only [A, B, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hv ↦ if h : (part v - i₁).val < a then Or.inl ⟨hv, h⟩ else Or.inr ⟨hv, by omega⟩⟩
    have hAB : #A + #B = r := by rw [← card_union_of_disjoint hdisj, hunion, he]
    let m₁ : Fin (r - 1) := ⟨a - 1, by omega⟩
    let m₂ : Fin (r - 1) := ⟨r - 1 - a - 1, by omega⟩
    have hfilt_sum : ∀ (i : Fin l) (m : Fin (r - 1)) (hv : ∀ v ∈ e, (part v - i).val < r - 1),
        #(e.filter fun v ↦ (part v - i).val ≤ m.1) =
          ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1),
            raneyFiberProfile hl part e i j := by
      intro i m hv
      have hbi : e.filter (fun v ↦ (part v - i).val ≤ m.1) =
          (univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1)).biUnion
            fun j ↦ e.filter (fun v ↦ part v = i + Fin.castLE hl j) := by
        ext v; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        refine ⟨fun ⟨hve, hvm⟩ ↦ ⟨⟨(part v - i).val, hv v hve⟩, hvm, hve,
          eq_add_castLE_of_sub_val_lt hl (hv v hve)⟩, fun ⟨j, hj, hve, hp⟩ ↦ ⟨hve, ?_⟩⟩
        have h1 : i + Fin.castLE hl j = i + Fin.castLE hl ⟨(part v - i).val, hv v hve⟩ :=
          hp.symm.trans (eq_add_castLE_of_sub_val_lt hl (hv v hve))
        have hj_eq := congrArg Fin.val (fin_castLE_add_injective hl i h1)
        dsimp only at hj_eq; omega
      have hdisj_f : ((univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1)) :
          Set (Fin (r - 1))).PairwiseDisjoint
          fun j ↦ e.filter (fun v ↦ part v = i + Fin.castLE hl j) := fun j₁ _ j₂ _ hne_j ↦
        disjoint_filter.mpr fun _ _ h1 h2 ↦ hne_j (fin_castLE_add_injective hl i (h1.symm.trans h2))
      rw [hbi, card_biUnion hdisj_f]; rfl
    have hA_filt : A = e.filter (fun v ↦ (part v - i₁).val ≤ m₁.1) := by
      ext v; simp only [A, mem_filter, m₁]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have hB_filt : B = e.filter (fun v ↦ (part v - i₂).val ≤ m₂.1) := by
      ext v; simp only [B, mem_filter, m₂]
      refine ⟨fun ⟨hve, hav⟩ ↦ ⟨hve, ?_⟩, fun ⟨hve, hvm⟩ ↦ ⟨hve, ?_⟩⟩
      · rcases hrel v hve with ⟨hval, _⟩ | ⟨_, hlt⟩
        · have := hv₁ v hve; omega
        · exact absurd hav (not_le_of_gt hlt)
      · rcases hrel v hve with ⟨_, hle⟩ | ⟨_, _⟩
        · exact hle
        · have := hv₂ v hve; exfalso; omega
    have hpref₁ := hd₁.prefix_lt (m := m₁) (by simp [m₁]; omega)
    have hpref₂ := hd₂.prefix_lt (m := m₂) (by simp [m₂]; omega)
    rw [← hfilt_sum i₁ m₁ hv₁, ← hA_filt, show m₁.1 + 1 = a by simp [m₁]; omega] at hpref₁
    rw [← hfilt_sum i₂ m₂ hv₂, ← hB_filt, show m₂.1 + 1 = r - 1 - a by simp [m₂]; omega] at hpref₂
    have h1Z : (r : ℤ) * (a : ℤ) < ((r : ℤ) - 1) * (#A : ℤ) := by
      have := Nat.cast_lt (α := ℤ).mpr hpref₁
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this; exact this
    have h2Z : (r : ℤ) * ((r : ℤ) - 1 - a) < ((r : ℤ) - 1) * (#B : ℤ) := by
      have := Nat.cast_lt (α := ℤ).mpr hpref₂
      push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : a ≤ r - 1)] at this
      exact this
    have hABZ : (#A : ℤ) + (#B : ℤ) = r := by exact_mod_cast hAB
    nlinarith

/-- Every edge of `cyclicRaneyHypergraph r l hl part` (`3 ≤ r`, `r - 1 ≤ l`) has a **unique**
witnessing shift `i : Fin l`. -/
theorem existsUnique_shift_of_mem_edges_cyclicRaneyHypergraph {n r l : ℕ} (hr : 3 ≤ r)
    (hl : r - 1 ≤ l) {part : Fin n → Fin l} {e : Finset (Fin n)}
    (he : e ∈ (cyclicRaneyHypergraph r l hl part).edges) :
    ∃! i : Fin l, (∀ v ∈ e, (part v - i).val < r - 1) ∧
      IsRaneyComposition r (raneyFiberProfile hl part e i) := by
  rcases mem_edges_cyclicRaneyHypergraph_iff.mp he with ⟨her, i, hvi, hdi⟩
  exact ⟨i, ⟨hvi, hdi⟩, fun i' ⟨hvi', hdi'⟩ ↦
    shift_eq_of_isRaneyComposition hr hl her hvi' hdi' hvi hdi⟩

private def greedyPrefixSum (s : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => min (greedyPrefixSum s r j + s j) r

private lemma greedyPrefixSum_eq_min (s : ℕ → ℕ) (r j : ℕ) :
    greedyPrefixSum s r j = min r (∑ t ∈ range j, s t) := by
  induction j with
  | zero => simp [greedyPrefixSum]
  | succ j ih => rw [greedyPrefixSum, ih, sum_range_succ]; omega

private lemma sum_greedy_diff_eq (s : ℕ → ℕ) (r j : ℕ) :
    ∑ t ∈ range j, (greedyPrefixSum s r (t + 1) - greedyPrefixSum s r t) =
      greedyPrefixSum s r j := by
  induction j with
  | zero => simp [greedyPrefixSum]
  | succ j ih =>
    rw [sum_range_succ, ih]
    have hle : greedyPrefixSum s r j ≤ greedyPrefixSum s r (j + 1) := by
      rw [greedyPrefixSum_eq_min, greedyPrefixSum_eq_min, sum_range_succ]; omega
    omega

/-- **Subset-edge covering (`l + 1`)**: for `3 ≤ r` and `r - 1 ≤ l`, any `(l + 1)`-subset of
`Fin n` contains an edge of `cyclicRaneyHypergraph r l hl part`. -/
theorem isSubsetEdgeCover_cyclicRaneyHypergraph {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l)
    (part : Fin n → Fin l) :
    IsSubsetEdgeCover (l + 1) (cyclicRaneyHypergraph r l hl part) := by
  rw [isSubsetEdgeCover_iff]
  intro S hScard
  let s : Fin l → ℕ := fun i ↦ #(S.filter fun v ↦ part v = i)
  have hs_sum : ∑ i : Fin l, s i = l + 1 := by
    have hpart_S : S = (univ : Finset (Fin l)).biUnion fun i ↦ S.filter (fun v ↦ part v = i) := by
      ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun hv ↦ ⟨part v, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
    have hdisj : ((univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint
        fun i ↦ S.filter (fun v ↦ part v = i) := fun i₁ _ i₂ _ hne ↦
      disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    calc
      ∑ i : Fin l, s i = #((univ : Finset (Fin l)).biUnion
          fun i ↦ S.filter (fun v ↦ part v = i)) := (card_biUnion hdisj).symm
      _ = #S := congrArg Finset.card hpart_S.symm
      _ = l + 1 := hScard
  obtain ⟨i₀, hi₀⟩ := exists_shift_forall_le_sum_of_add_one_le (le_of_eq hs_sum.symm)
  let s' : ℕ → ℕ := fun t ↦ if ht : t < r - 1 then s (i₀ + Fin.castLE hl ⟨t, ht⟩) else 0
  let dNat : ℕ → ℕ := fun t ↦ greedyPrefixSum s' r (t + 1) - greedyPrefixSum s' r t
  let d : Fin (r - 1) → ℕ := fun j ↦ dNat j.1
  have hd_le : ∀ j : Fin (r - 1), d j ≤ s (i₀ + Fin.castLE hl j) := fun j ↦ by
    have h1 : greedyPrefixSum s' r (j.1 + 1) ≤ greedyPrefixSum s' r j.1 + s' j.1 := by
      rw [greedyPrefixSum]; exact min_le_left _ _
    have h2 : s' j.1 = s (i₀ + Fin.castLE hl j) := by
      dsimp only [s']; split_ifs <;> [rfl; omega]
    dsimp only [d, dNat]; omega
  have hprefix_ge : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → min r (k + 1) ≤ greedyPrefixSum s' r k := by
    intro k hk1 hk2
    rw [greedyPrefixSum_eq_min]
    have hs'_sum : ∑ t ∈ range k, s' t =
        ∑ t ∈ univ.filter (fun t : Fin l ↦ t.1 ≤ k - 1), s (i₀ + t) := by
      refine sum_bij (fun t ht ↦ ⟨t, by have := mem_range.mp ht; omega⟩) ?_
        (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_ ?_
      · intro t ht; exact mem_filter.mpr ⟨mem_univ _, by
          have := mem_range.mp ht; dsimp only; omega⟩
      · intro t ht; exact ⟨t.1, mem_range.mpr (by have := (mem_filter.mp ht).2; omega), Fin.ext rfl⟩
      · intro t ht
        have ht_lt : t < r - 1 := lt_of_lt_of_le (mem_range.mp ht) hk2
        dsimp only [s']; split_ifs; rfl
    rw [hs'_sum]
    have hge := hi₀ ⟨k - 1, by omega⟩
    rw [show k - 1 + 2 = k + 1 by omega] at hge
    exact min_le_min_left r hge
  have hd_sum : ∑ j : Fin (r - 1), d j = r := by
    have hsum_range : ∑ j : Fin (r - 1), d j = ∑ t ∈ range (r - 1), dNat t :=
      sum_bij (fun j _ ↦ j.1) (fun j _ ↦ mem_range.mpr j.2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, mem_range.mp ht⟩, mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [hsum_range, sum_greedy_diff_eq]
    have hle : greedyPrefixSum s' r (r - 1) ≤ r := by
      rw [greedyPrefixSum_eq_min]; exact min_le_left _ _
    have hge := hprefix_ge (r - 1) (by omega) le_rfl
    rw [show r - 1 + 1 = r by omega, min_self] at hge
    omega
  have hd_raney : IsRaneyComposition r d := by
    refine isRaneyComposition_iff.mpr ⟨hd_sum, fun m hm ↦ ?_⟩
    have hsum_m : ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j =
        greedyPrefixSum s' r (m.1 + 1) := by
      have heq_range : ∑ j ∈ univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1), d j =
          ∑ t ∈ range (m.1 + 1), dNat t :=
        sum_bij (fun j _ ↦ j.1)
          (fun _ hj ↦ mem_range.mpr (by have := (mem_filter.mp hj).2; omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, lt_trans (mem_range.mp ht) hm⟩,
            mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp ht; dsimp only; omega⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_range, sum_greedy_diff_eq]
    rw [hsum_m]
    have hge := hprefix_ge (m.1 + 1) (by omega) (by omega)
    rw [min_eq_right (by omega : m.1 + 1 + 1 ≤ r)] at hge
    have hstrict : r * (m.1 + 1) < (r - 1) * (m.1 + 2) := by
      have hZ : (r : ℤ) * ((m.1 : ℤ) + 1) < ((r : ℤ) - 1) * ((m.1 : ℤ) + 2) := by
        have := Nat.cast_lt (α := ℤ).mpr hm
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this; linarith
      have hnatZ : ((r * (m.1 + 1) : ℕ) : ℤ) < (((r - 1) * (m.1 + 2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; exact hZ
      exact Nat.cast_lt.mp hnatZ
    exact lt_of_lt_of_le hstrict (Nat.mul_le_mul_left (r - 1) hge)
  have hex_sub : ∀ j : Fin (r - 1),
      ∃ E : Finset (Fin n), E ⊆ S.filter (fun v ↦ part v = i₀ + Fin.castLE hl j) ∧ #E = d j :=
    fun j ↦ exists_subset_card_eq (hd_le j)
  choose E hES hEcard using hex_sub
  let e : Finset (Fin n) := (univ : Finset (Fin (r - 1))).biUnion E
  have hdisj_E : ((univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint E :=
    fun j₁ _ j₂ _ hne ↦ disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne (fin_castLE_add_injective hl i₀
        ((mem_filter.mp (hES j₁ hv₁)).2.symm.trans (mem_filter.mp (hES j₂ hv₂)).2))
  have he_card : #e = r := by
    rw [card_biUnion hdisj_E, sum_congr rfl fun j _ ↦ hEcard j, hd_sum]
  have he_range : ∀ v ∈ e, (part v - i₀).val < r - 1 := fun v hv ↦ by
    rcases mem_biUnion.mp hv with ⟨j, _, hvj⟩
    rw [(mem_filter.mp (hES j hvj)).2, fin_add_castLE_sub_cancel hl i₀ j, Fin.val_castLE]
    exact j.2
  have he_prof : raneyFiberProfile hl part e i₀ = d := by
    rw [raneyFiberProfile_def]
    funext j
    have hfilt_eq : e.filter (fun v ↦ part v = i₀ + Fin.castLE hl j) = E j := by
      ext v; simp only [e, mem_filter, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨⟨j', hvj'⟩, hp⟩ ↦ (fin_castLE_add_injective hl i₀
          ((mem_filter.mp (hES j' hvj')).2.symm.trans hp)) ▸ hvj',
        fun hvj ↦ ⟨⟨j, hvj⟩, (mem_filter.mp (hES j hvj)).2⟩⟩
    rw [hfilt_eq, hEcard j]
  refine ⟨e, mem_edges_cyclicRaneyHypergraph_iff.mpr ⟨he_card, i₀, he_range, ?_⟩,
    biUnion_subset.mpr fun j _ ↦ (hES j).trans (filter_subset _ S)⟩
  rwa [he_prof]

/-- **Independence number:** for `3 ≤ r` and `r - 1 ≤ l`, if every fiber of `part : Fin n → Fin l`
is nonempty, then `(cyclicRaneyHypergraph r l hl part).indepNum = l`. -/
theorem indepNum_cyclicRaneyHypergraph {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l)
    {part : Fin n → Fin l} (hne : ∀ i : Fin l, ∃ v : Fin n, part v = i) :
    (cyclicRaneyHypergraph r l hl part).indepNum = l := by
  have hle : (cyclicRaneyHypergraph r l hl part).indepNum ≤ l := by
    have hlt := (isSubsetEdgeCover_iff_indepNum_lt (k := l + 1)
      (G := cyclicRaneyHypergraph r l hl part) (by omega)).mp
      (isSubsetEdgeCover_cyclicRaneyHypergraph hr hl part)
    omega
  choose f hf using hne
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦ by rw [← hf i₁, ← hf i₂, hEq]
  let I : Finset (Fin n) := univ.image f
  have hI_card : #I = l := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  have hI_ind : (cyclicRaneyHypergraph r l hl part).IsStrongIndep I := by
    rw [isStrongIndep_iff]
    intro e he hsub
    rcases mem_edges_cyclicRaneyHypergraph_iff.mp he with ⟨_, i, _, hd⟩
    have htwo := hd.two_le_zero hr
    have hle1 : raneyFiberProfile hl part e i ⟨0, by omega⟩ ≤ 1 := by
      rw [raneyFiberProfile_def, card_le_one]
      intro v₁ hv₁ v₂ hv₂
      rcases mem_image.mp (hsub (mem_filter.mp hv₁).1) with ⟨j₁, _, rfl⟩
      rcases mem_image.mp (hsub (mem_filter.mp hv₂).1) with ⟨j₂, _, rfl⟩
      have hp₁ := (mem_filter.mp hv₁).2; have hp₂ := (mem_filter.mp hv₂).2
      rw [hf j₁] at hp₁; rw [hf j₂] at hp₂; rw [hp₁.trans hp₂.symm]
    omega
  have hle2 : #I ≤ (cyclicRaneyHypergraph r l hl part).indepNum :=
    card_le_indepNum_of_isStrongIndep hI_ind
  omega

/-- **Connectedness:** for `3 ≤ r` and `r - 1 ≤ l`, if every fiber of `part : Fin n → Fin l` has
cardinality at least `2`, then `IsConnected (cyclicRaneyHypergraph r l hl part)`. -/
theorem isConnected_cyclicRaneyHypergraph {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l)
    {part : Fin n → Fin l}
    (hsize : ∀ i : Fin l, 2 ≤ #(univ.filter fun v : Fin n ↦ part v = i)) :
    IsConnected (cyclicRaneyHypergraph r l hl part) := by
  let G := cyclicRaneyHypergraph r l hl part
  have hl_pos : 0 < l := by omega
  have hn_pos : 0 < n := by
    obtain ⟨v, _⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (hsize ⟨0, hl_pos⟩))
    exact Fin.pos v
  let d₀ : Fin (r - 1) → ℕ := fun j ↦ if j.1 = 0 then 2 else 1
  have hd₀_sum : ∑ j : Fin (r - 1), d₀ j = r := by
    have h0 : ⟨0, by omega⟩ ∈ (univ : Finset (Fin (r - 1))) := mem_univ _
    rw [← add_sum_erase univ d₀ h0]
    have hrest : ∑ j ∈ univ.erase ⟨0, by omega⟩, d₀ j = r - 2 := by
      have hconst : ∀ j ∈ univ.erase (⟨0, by omega⟩ : Fin (r - 1)), d₀ j = 1 := fun j hj ↦ by
        have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
        simp [d₀, hj0]
      rw [sum_congr rfl hconst, sum_const, card_erase_of_mem h0, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]; omega
    rw [show d₀ ⟨0, by omega⟩ = 2 by simp [d₀], hrest]; omega
  have hd₀_raney : IsRaneyComposition r d₀ := by
    refine isRaneyComposition_iff.mpr ⟨hd₀_sum, fun m hm ↦ ?_⟩
    let S := univ.filter (fun j : Fin (r - 1) ↦ j.1 ≤ m.1)
    have h0S : (⟨0, by omega⟩ : Fin (r - 1)) ∈ S := mem_filter.mpr ⟨mem_univ _, by simp⟩
    have hS_sum : ∑ j ∈ S, d₀ j = m.1 + 2 := by
      rw [← add_sum_erase S d₀ h0S]
      have hrest : ∑ j ∈ S.erase ⟨0, by omega⟩, d₀ j = m.1 := by
        have hconst : ∀ j ∈ S.erase (⟨0, by omega⟩ : Fin (r - 1)), d₀ j = 1 := fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
          simp [d₀, hj0]
        rw [sum_congr rfl hconst, sum_const, card_erase_of_mem h0S,
          card_filter_le_fin m.1 m.2, smul_eq_mul, mul_one]; omega
      rw [show d₀ ⟨0, by omega⟩ = 2 by simp [d₀], hrest]; omega
    rw [hS_sum]
    have hZ : (r : ℤ) * ((m.1 : ℤ) + 1) < ((r : ℤ) - 1) * ((m.1 : ℤ) + 2) := by
      have := Nat.cast_lt (α := ℤ).mpr hm
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this; linarith
    have hnatZ : ((r * (m.1 + 1) : ℕ) : ℤ) < (((r - 1) * (m.1 + 2) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; exact hZ
    exact Nat.cast_lt.mp hnatZ
  have hfiber_edge : ∀ i : Fin l, ∀ u w : Fin n, part u = i → part w = i → u ≠ w →
      ∀ y : Fin n, part y = i + Fin.castLE hl ⟨1, by omega⟩ →
      ∃ e ∈ G.edges, u ∈ e ∧ w ∈ e ∧ y ∈ e := by
    intro i u w hu hw huw y hy
    have hex_rep : ∀ j : Fin (r - 1), 1 < j.1 →
        ∃ x : Fin n, part x = i + Fin.castLE hl j := fun j _ ↦ by
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by omega)
        (hsize (i + Fin.castLE hl j)))
      exact ⟨x, (mem_filter.mp hx).2⟩
    choose g hg using hex_rep
    let E : Fin (r - 1) → Finset (Fin n) := fun j ↦
      if h0 : j.1 = 0 then {u, w} else if h1 : j.1 = 1 then {y} else {g j (by omega)}
    let e : Finset (Fin n) := (univ : Finset (Fin (r - 1))).biUnion E
    have hE_sub : ∀ j : Fin (r - 1), ∀ v ∈ E j, part v = i + Fin.castLE hl j := by
      intro j v hv; dsimp only [E] at hv
      split_ifs at hv with h0 h1
      · have ha : i + Fin.castLE hl j = i := by
          apply Fin.ext
          have hadd := Fin.coe_int_add_eq_ite i (Fin.castLE hl j)
          simp only [Fin.val_castLE, h0] at hadd; split_ifs at hadd <;> omega
        rcases mem_insert.mp hv with rfl | hvw
        · exact hu.trans ha.symm
        · rw [mem_singleton.mp hvw]; exact hw.trans ha.symm
      · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h1
        rw [mem_singleton.mp hv, hj1]; exact hy
      · rw [mem_singleton.mp hv]; exact hg j (by omega)
    have hdisj : ((univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint E :=
      fun j₁ _ j₂ _ hne ↦ disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne (fin_castLE_add_injective hl i ((hE_sub j₁ v hv₁).symm.trans (hE_sub j₂ v hv₂)))
    have hE_card : ∀ j : Fin (r - 1), #(E j) = d₀ j := fun j ↦ by
      dsimp only [E, d₀]; split_ifs <;> [exact card_pair huw; exact card_singleton y;
        exact card_singleton _]
    have he_card : #e = r := by
      rw [card_biUnion hdisj, sum_congr rfl fun j _ ↦ hE_card j, hd₀_sum]
    have he_range : ∀ v ∈ e, (part v - i).val < r - 1 := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨j, _, hvj⟩
      rw [hE_sub j v hvj, fin_add_castLE_sub_cancel hl i j, Fin.val_castLE]
      exact j.2
    have he_prof : raneyFiberProfile hl part e i = d₀ := by
      rw [raneyFiberProfile_def]
      funext j
      have hfilt_eq : e.filter (fun v ↦ part v = i + Fin.castLE hl j) = E j := by
        ext v; simp only [e, mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨⟨j', hvj'⟩, hp⟩ ↦ (fin_castLE_add_injective hl i
            ((hE_sub j' v hvj').symm.trans hp)) ▸ hvj',
          fun hvj ↦ ⟨⟨j, hvj⟩, hE_sub j v hvj⟩⟩
      rw [hfilt_eq, hE_card j]
    refine ⟨e, mem_edges_cyclicRaneyHypergraph_iff.mpr ⟨he_card, i, he_range, ?_⟩,
      mem_biUnion.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp [E]⟩,
      mem_biUnion.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp [E]⟩,
      mem_biUnion.mpr ⟨⟨1, by omega⟩, mem_univ _, by simp [E]⟩⟩
    rwa [he_prof]
  have hsame_fiber : ∀ u w : Fin n, part u = part w → G.toHypergraph.VertReachable u w := by
    intro u w hpart
    by_cases huw : u = w
    · subst huw; exact Hypergraph.VertReachable.refl (by simp)
    · obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega)
        (hsize (part u + Fin.castLE hl ⟨1, by omega⟩)))
      obtain ⟨e, he, hue, hwe, _⟩ := hfiber_edge (part u) u w rfl hpart.symm huw y
        (mem_filter.mp hy).2
      exact Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr he)
        (Finset.mem_coe.mpr hue) (Finset.mem_coe.mpr hwe)
  have hstep : ∀ i : Fin l, ∃ u y : Fin n,
      part u = i ∧ part y = i + Fin.castLE hl ⟨1, by omega⟩ ∧
        G.toHypergraph.VertReachable u y := by
    intro i
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (hsize i)
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega)
      (hsize (i + Fin.castLE hl ⟨1, by omega⟩)))
    obtain ⟨e, he, hue, _, hye⟩ := hfiber_edge i u w (mem_filter.mp hu).2 (mem_filter.mp hw).2 huw
      y (mem_filter.mp hy).2
    exact ⟨u, y, (mem_filter.mp hu).2, (mem_filter.mp hy).2,
      Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr he)
        (Finset.mem_coe.mpr hue) (Finset.mem_coe.mpr hye)⟩
  have hreach_shift : ∀ (k : ℕ) (u v : Fin n),
      (part v).1 = ((part u).1 + k) % l → G.toHypergraph.VertReachable u v := by
    intro k
    induction k with
    | zero =>
      intro u v hmod
      apply hsame_fiber; apply Fin.ext
      rw [Nat.add_zero, Nat.mod_eq_of_lt (part u).2] at hmod; exact hmod.symm
    | succ k ih =>
      intro u v hmod
      let i_mid : Fin l := ⟨((part u).1 + k) % l, Nat.mod_lt _ hl_pos⟩
      obtain ⟨w₁, w₂, hw₁, hw₂, hreach₁₂⟩ := hstep i_mid
      have hpart_w₂v : part w₂ = part v := by
        apply Fin.ext
        rw [hw₂, Fin.val_add, Fin.val_castLE]
        have h1 : (((part u).1 + k) % l + 1) % l = ((part u).1 + (k + 1)) % l := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact h1.trans hmod.symm
      exact (ih u w₁ (hw₁ ▸ rfl)).trans (hreach₁₂.trans (hsame_fiber w₂ v hpart_w₂v))
  rw [isConnected_def, Hypergraph.isConnected_def]
  refine ⟨⟨⟨0, hn_pos⟩, by simp⟩, fun u _ v _ ↦ hreach_shift (part v - part u).1 u v ?_⟩
  have hs := Fin.coe_int_sub_eq_ite (part v) (part u)
  split_ifs at hs with hle
  · have hval : (part v - part u).1 = (part v).1 - (part u).1 := by omega
    rw [hval, show (part u).1 + ((part v).1 - (part u).1) = (part v).1 by omega,
      Nat.mod_eq_of_lt (part v).2]
  · have hval : (part v - part u).1 = l + (part v).1 - (part u).1 := by omega
    rw [hval, show (part u).1 + (l + (part v).1 - (part u).1) = (part v).1 + l by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (part v).2]

end CyclicRaneyHypergraph

end Papers.arxiv_2207_10052
