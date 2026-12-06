module

/- Source paper attribution (adapted work):
   Adapted from: Nathan Nichols, "The Binary Enots Wolley Sequence",
   arXiv:2207.01448 (v2, 2022-10-03), https://arxiv.org/abs/2207.01448.
   Copyright (c) 2022 Nathan Nichols, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original author is implied.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2207_01448.Sequence

/-!
# First Bit Appearance and Candidate Pigeonhole Criterion

Formalizes Theorem 2 (`theorem7` in the source) — with the sharp index-range repair `n > 1`
(equivalently `v ≥ 1`) — and Theorem 3 (`theorem2` in the source) of Nathan Nichols, *The Binary
Enots Wolley Sequence* (`arXiv:2207.01448v2`).

## Main declarations

* `Papers.arxiv_2207_01448.eq_two_pow_add_two_pow_of_isFirstBitAt`: if `n > 1` is the least
  positive integer with `v ∈ supp(a(n))`, then `a(n) = 2 ^ v + 2 ^ w` where `w` is the least
  element of `supp(a(n - 1)) \ supp(a(n - 2))`.
* `Papers.arxiv_2207_01448.popcount_eq_two_of_isFirstBitAt`: repaired Theorem 2 (`theorem7`) — for
  `n > 1`, the first term containing bit `v` has binary weight `2`.
* `Papers.arxiv_2207_01448.one_lt_iff_one_le_of_isFirstBitAt`: `1 < n ↔ 1 ≤ v` at first
  appearance.
* `Papers.arxiv_2207_01448.isIntroducedBy_of_isFirstBitAt`: bit introduction witness
  (Definition 7).
* `Papers.arxiv_2207_01448.mem_range_of_finset_isCandidateAt`,
  `Papers.arxiv_2207_01448.mem_range_of_encard_isCandidateAt`,
  `Papers.arxiv_2207_01448.mem_range_of_infinite_isCandidateAt`: Theorem 3 (`theorem2`) — if `k`
  with `s₂(k) ≥ 2` is a candidate at `k` or more indices `i > 2`, then `k` appears in the sequence.

## Source correspondence

* `main_enots.tex`:
  * Theorem 2 (`theorem7`) — `eq_two_pow_add_two_pow_of_isFirstBitAt`,
    `popcount_eq_two_of_isFirstBitAt`, `popcount_eq_two_of_isFirstBitAt_of_one_le`
  * Theorem 3 (`theorem2`) — `mem_range_of_finset_isCandidateAt`,
    `mem_range_of_encard_isCandidateAt`, `mem_range_of_infinite_isCandidateAt`
-/

public section

namespace Papers.arxiv_2207_01448

/-! ### Repaired Theorem 2 (`theorem7`): first appearance of a bit -/

/-- Exact formula for the first term `a(n)` (`n > 1`) containing bit `v`:
`a(n) = 2 ^ v + 2 ^ w`, where `w` is the least element of
`supp(a(n - 1)) \ supp(a(n - 2))`. -/
theorem eq_two_pow_add_two_pow_of_isFirstBitAt {v n : ℕ} (hn : 1 < n)
    (hfirst : IsFirstBitAt v n) :
    ∃ w, w ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) \
        Finset.equivBitIndices (binaryEnotsWolley (n - 2)) ∧
      (∀ u ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) \
        Finset.equivBitIndices (binaryEnotsWolley (n - 2)), w ≤ u) ∧
      v ≠ w ∧
      binaryEnotsWolley n = 2 ^ v + 2 ^ w := by
  let T : Finset ℕ :=
    Finset.equivBitIndices (binaryEnotsWolley (n - 1)) \
      Finset.equivBitIndices (binaryEnotsWolley (n - 2))
  have hT : T.Nonempty := binaryEnotsWolley_sdiff_nonempty (by omega)
  let w : ℕ := T.min' hT
  have hw_mem : w ∈ T := Finset.min'_mem T hT
  have hw_min : ∀ u ∈ T, w ≤ u := fun u hu ↦ Finset.min'_le T u hu
  have hw_p1 : w ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) :=
    (Finset.mem_sdiff.mp hw_mem).1
  have hw_not_p2 : w ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) :=
    (Finset.mem_sdiff.mp hw_mem).2
  have hv_not_p1 : v ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) :=
    hfirst.2.2 (n - 1) (by omega) (by omega)
  have hv_not_p2 : v ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) := by
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
    · have h0 : Finset.equivBitIndices 0 = ∅ := by decide
      simp [binaryEnotsWolley_zero, h0]
    · exact hfirst.2.2 (n - 2) (by omega) (by omega)
  have hvw : v ≠ w := fun h ↦ hv_not_p1 (h ▸ hw_p1)
  have hsupp : Finset.equivBitIndices (2 ^ v + 2 ^ w) = {v, w} :=
    equivBitIndices_two_pow_add_two_pow hvw
  have hunused : ∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ 2 ^ v + 2 ^ w := by
    intro j hj1 hjn heq
    have hv_mem : v ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
      rw [heq, hsupp]
      simp
    exact hfirst.2.2 j hj1 hjn hv_mem
  have hcand : IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1))
      (2 ^ v + 2 ^ w) := by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [Finset.not_disjoint_iff]
      exact ⟨w, by simp [hsupp], hw_p1⟩
    · rw [Finset.disjoint_left, hsupp]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv_not_p2
      · exact hw_not_p2
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨by simp [hsupp], hv_not_p1⟩⟩
  have hle : binaryEnotsWolley n ≤ 2 ^ v + 2 ^ w :=
    binaryEnotsWolley_min_of_candidate hn hunused hcand
  have hge : 2 ^ v + 2 ^ w ≤ binaryEnotsWolley n := by
    have hndisj := binaryEnotsWolley_not_disjoint_sub_one hn
    have hdisj := binaryEnotsWolley_disjoint_sub_two hn
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨w', hw'_n, hw'_p1⟩ := hndisj
    have hw'_not_p2 : w' ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) :=
      Finset.disjoint_left.mp hdisj hw'_n
    have hw'_T : w' ∈ T := Finset.mem_sdiff.mpr ⟨hw'_p1, hw'_not_p2⟩
    have hww' : w ≤ w' := hw_min w' hw'_T
    have hvw' : v ≠ w' := fun h ↦ hv_not_p1 (h ▸ hw'_p1)
    have hsub : {v, w'} ⊆ Finset.equivBitIndices (binaryEnotsWolley n) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hfirst.2.1
      · exact hw'_n
    have hsum_le : ∑ x ∈ ({v, w'} : Finset ℕ), 2 ^ x ≤
        ∑ x ∈ Finset.equivBitIndices (binaryEnotsWolley n), 2 ^ x :=
      Finset.sum_le_sum_of_subset hsub
    have hrhs : ∑ x ∈ Finset.equivBitIndices (binaryEnotsWolley n), 2 ^ x = binaryEnotsWolley n :=
      Finset.equivBitIndices.symm_apply_apply (binaryEnotsWolley n)
    rw [Finset.sum_pair hvw', hrhs] at hsum_le
    have hpow_le : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right (by omega) hww'
    omega
  exact ⟨w, hw_mem, hw_min, hvw, le_antisymm hle hge⟩

/-- If `n > 1` is the least positive integer such that `v ∈ supp(a(n))`, then `a(n)` has binary
weight `2`. -/
theorem popcount_eq_two_of_isFirstBitAt {v n : ℕ} (hn : 1 < n) (hfirst : IsFirstBitAt v n) :
    (binaryEnotsWolley n).popcount = 2 := by
  obtain ⟨w, _, _, hvw, heq⟩ := eq_two_pow_add_two_pow_of_isFirstBitAt hn hfirst
  rw [heq, Nat.popcount_def, equivBitIndices_two_pow_add_two_pow hvw, Finset.card_pair hvw]

/-- `IsFirstBitAt 0 1` holds for bit `0` at `a(1) = 1`. -/
theorem isFirstBitAt_zero_one : IsFirstBitAt 0 1 := by
  refine ⟨le_rfl, ?_, fun j hj1 hjlt ↦ by omega⟩
  rw [binaryEnotsWolley_one, show (1 : ℕ) = 2 ^ 0 by rfl, equivBitIndices_two_pow]
  simp

/-- `IsFirstBitAt 1 2` holds for bit `1` at `a(2) = 3`. -/
theorem isFirstBitAt_one_two : IsFirstBitAt 1 2 := by
  refine ⟨by omega, ?_, fun j hj1 hjlt ↦ ?_⟩
  · rw [binaryEnotsWolley_two, show (3 : ℕ) = 2 ^ 0 + 2 ^ 1 by rfl,
      equivBitIndices_two_pow_add_two_pow (by decide)]
    simp
  · obtain rfl : j = 1 := by omega
    rw [binaryEnotsWolley_one, show (1 : ℕ) = 2 ^ 0 by rfl, equivBitIndices_two_pow]
    simp

/-- For a first appearance `IsFirstBitAt v n`, we have `1 < n ↔ 1 ≤ v`. -/
theorem one_lt_iff_one_le_of_isFirstBitAt {v n : ℕ} (hfirst : IsFirstBitAt v n) :
    1 < n ↔ 1 ≤ v := by
  constructor
  · intro hn
    by_contra hv
    obtain rfl : v = 0 := by omega
    exact absurd (isFirstBitAt_unique hfirst isFirstBitAt_zero_one) (by omega)
  · intro hv
    by_contra hn
    have hn1 : 1 ≤ n := hfirst.1
    obtain rfl : n = 1 := by omega
    have hmem := hfirst.2.1
    rw [binaryEnotsWolley_one, show (1 : ℕ) = 2 ^ 0 by rfl, equivBitIndices_two_pow] at hmem
    simp only [Finset.mem_singleton] at hmem
    omega

/-- For a first appearance `IsFirstBitAt v n`, we have `2 < n ↔ 2 ≤ v`. -/
theorem two_lt_iff_two_le_of_isFirstBitAt {v n : ℕ} (hfirst : IsFirstBitAt v n) :
    2 < n ↔ 2 ≤ v := by
  constructor
  · intro hn
    by_contra hv
    have hv' : v < 2 := by omega
    interval_cases v
    · exact absurd (isFirstBitAt_unique hfirst isFirstBitAt_zero_one) (by omega)
    · exact absurd (isFirstBitAt_unique hfirst isFirstBitAt_one_two) (by omega)
  · intro hv
    by_contra hn
    have hn1 : 1 ≤ n := hfirst.1
    have hn' : n ≤ 2 := by omega
    interval_cases n
    · have hmem := hfirst.2.1
      rw [binaryEnotsWolley_one, show (1 : ℕ) = 2 ^ 0 by rfl, equivBitIndices_two_pow] at hmem
      simp only [Finset.mem_singleton] at hmem
      omega
    · have hmem := hfirst.2.1
      rw [binaryEnotsWolley_two, show (3 : ℕ) = 2 ^ 0 + 2 ^ 1 by rfl,
        equivBitIndices_two_pow_add_two_pow (by decide)] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

/-- For any `v ≥ 1`, if `n` is the least positive integer with `v ∈ supp(a(n))`, then `a(n)` has
binary weight `2`. -/
theorem popcount_eq_two_of_isFirstBitAt_of_one_le {v n : ℕ} (hv : 1 ≤ v)
    (hfirst : IsFirstBitAt v n) : (binaryEnotsWolley n).popcount = 2 :=
  popcount_eq_two_of_isFirstBitAt ((one_lt_iff_one_le_of_isFirstBitAt hfirst).mpr hv) hfirst

/-- For any `v ≥ 2`, if `n` is the least positive integer with `v ∈ supp(a(n))`, then `a(n)` has
binary weight `2`. -/
theorem popcount_eq_two_of_isFirstBitAt_of_two_le {v n : ℕ} (hv : 2 ≤ v)
    (hfirst : IsFirstBitAt v n) : (binaryEnotsWolley n).popcount = 2 :=
  popcount_eq_two_of_isFirstBitAt_of_one_le (by omega) hfirst

/-- If `n > 1` and `IsFirstBitAt v n`, then `2 ^ v` is introduced by `2 ^ w` for the least
`w ∈ supp(a(n - 1)) \ supp(a(n - 2))`. -/
theorem isIntroducedBy_of_isFirstBitAt {v n : ℕ} (hn : 1 < n) (hfirst : IsFirstBitAt v n) :
    ∃ w, w ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) \
        Finset.equivBitIndices (binaryEnotsWolley (n - 2)) ∧
      IsIntroducedBy v w := by
  obtain ⟨w, hw, _, _, heq⟩ := eq_two_pow_add_two_pow_of_isFirstBitAt hn hfirst
  exact ⟨w, hw, n, hfirst, heq⟩

/-! ### Theorem 3 (`theorem2`): candidate pigeonhole criterion -/

/-- Candidate pigeonhole criterion (finite set form): if `k > 0` satisfies `IsCandidateAt k i` at
all `i ∈ S` and `k ≤ S.card`, then `k` appears in `binaryEnotsWolley`. -/
theorem mem_range_of_finset_isCandidateAt {k : ℕ} (hk_pos : 0 < k)
    {S : Finset ℕ} (hS : ∀ i ∈ S, IsCandidateAt k i) (hcard : k ≤ S.card) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = k := by
  by_contra hnot
  push Not at hnot
  have himg_sub : S.image binaryEnotsWolley ⊆ Finset.Ico 1 k := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, hiS, rfl⟩ := hy
    have hcand := hS i hiS
    have hle : binaryEnotsWolley i ≤ k :=
      binaryEnotsWolley_min_of_candidate (by have := hcand.1; omega)
        (fun j hj1 _ ↦ hnot j hj1) hcand.2.2
    have hne : binaryEnotsWolley i ≠ k := hnot i (by have := hcand.1; omega)
    have hpos : 1 ≤ binaryEnotsWolley i := binaryEnotsWolley_pos (by have := hcand.1; omega)
    exact Finset.mem_Ico.mpr ⟨hpos, lt_of_le_of_ne hle hne⟩
  have hinj : Set.InjOn binaryEnotsWolley (S : Set ℕ) := fun i hi j hj hij ↦ by
    have hi2 := (hS i hi).1
    have hj2 := (hS j hj).1
    exact binaryEnotsWolley_injective_of_pos (by omega) (by omega) hij
  have hcard_le : S.card ≤ k - 1 := by
    calc
      S.card = (S.image binaryEnotsWolley).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico 1 k).card := Finset.card_le_card himg_sub
      _ = k - 1 := Nat.card_Ico 1 k
  omega

/-- Candidate pigeonhole criterion (`Set.encard` form): if `k > 0` satisfies `IsCandidateAt k i` at
all `i ∈ S` where `S : Set ℕ` satisfies `k ≤ S.encard`, then `k` appears in `binaryEnotsWolley`. -/
theorem mem_range_of_encard_isCandidateAt {k : ℕ} (hk_pos : 0 < k)
    {S : Set ℕ} (hS : ∀ i ∈ S, IsCandidateAt k i) (hcard : (k : ℕ∞) ≤ S.encard) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = k := by
  by_cases hfin : S.Finite
  · have hle : k ≤ hfin.toFinset.card := by
      rw [← ENat.natCast_le_natCast, ← hfin.encard_eq_coe_toFinset_card]
      exact hcard
    exact mem_range_of_finset_isCandidateAt hk_pos
      (fun i hi ↦ hS i (hfin.mem_toFinset.mp hi)) hle
  · obtain ⟨T, hTsub, hTcard⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq k
    exact mem_range_of_finset_isCandidateAt hk_pos (fun i hi ↦ hS i (hTsub hi))
      (le_of_eq hTcard.symm)

/-- Candidate pigeonhole criterion (infinite set form): if `k > 0` satisfies `IsCandidateAt k i` at
infinitely many indices `i`, then `k` appears in `binaryEnotsWolley`. -/
theorem mem_range_of_infinite_isCandidateAt {k : ℕ} (hk_pos : 0 < k)
    {S : Set ℕ} (hinf : S.Infinite) (hS : ∀ i ∈ S, IsCandidateAt k i) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = k :=
  mem_range_of_encard_isCandidateAt hk_pos hS (by rw [hinf.encard_eq]; exact le_top)

end Papers.arxiv_2207_01448
