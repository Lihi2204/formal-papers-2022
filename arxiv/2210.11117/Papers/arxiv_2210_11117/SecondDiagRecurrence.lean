module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic

/-!
# Second-Diagonal Leading-Zero Counts for Upper-Diagonal CNMs

This module defines the number of leading zeros along the second diagonal of a complete
non-ambiguous matrix (`CNM`), the counting functions `f(n, k)` (`secondDiagLeadZeroCount`) and
`s(n, k)` (`secondDiagLeadZeroSum`) for upper-diagonal CNMs, and the partition identity summing
`f(n, k)` over `k < n` inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.secondDiagLeadZeros`: the number of leading
  `false` entries along the second diagonal of a CNM, with `secondDiagLeadZeros_def` and
  characterizing lemmas `secondDiagLeadZeros_le`, `secondDiagLeadZeros_eq_iff_lt`,
  `secondDiagLeadZeros_eq_pred_iff`, and `ge_secondDiagLeadZeros_iff`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroCount` and
  `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroSum`: the counts `f(n, k)` and
  cumulative sums `s(n, k)` of upper-diagonal `n × n` CNMs by leading zeros in the second
  diagonal, with `_def` lemmas.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.sum_secondDiagLeadZeroCount`,
  `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroSum_pred_eq_card`, and
  `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroCount_one_zero`: partition and
  base-case identities.

## Source correspondence

Corresponds to Section 4.1.3 (Definition 4.18, Definition 4.19, and Remark 4.20,
lines 698–711) of Chen and Ohlig, `arXiv:2210.11117v6`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

/-! ### Leading zeros along the second diagonal -/

/-- The number of leading `false` entries in the second diagonal of a CNM `M`: the smallest index
`k < n - 1` where `M.secondDiagEntry ⟨k, _⟩ = true`, or `n - 1` if all entries are `false`. -/
def secondDiagLeadZeros {n : ℕ} (M : CNM n) : ℕ :=
  let S := Finset.univ.filter fun k : Fin (n - 1) ↦ M.secondDiagEntry k = true
  if h : S.Nonempty then (S.min' h).val else n - 1

/-- Definitional unfolding of `CNM.secondDiagLeadZeros`. -/
theorem secondDiagLeadZeros_def {n : ℕ} (M : CNM n) :
    M.secondDiagLeadZeros =
      let S := Finset.univ.filter fun k : Fin (n - 1) ↦ M.secondDiagEntry k = true
      if h : S.Nonempty then (S.min' h).val else n - 1 := by
  rw [secondDiagLeadZeros]

/-- The number of leading zeros in the second diagonal of an `n × n` CNM is at most `n - 1`. -/
theorem secondDiagLeadZeros_le {n : ℕ} (M : CNM n) : M.secondDiagLeadZeros ≤ n - 1 := by
  rw [M.secondDiagLeadZeros_def]
  dsimp only
  split_ifs with h
  · exact le_of_lt (Finset.min' _ h).isLt
  · exact le_rfl

/-- Characterization of `M.secondDiagLeadZeros = k` when `k < n - 1`. -/
theorem secondDiagLeadZeros_eq_iff_lt {n : ℕ} (M : CNM n) {k : ℕ} (hk : k < n - 1) :
    M.secondDiagLeadZeros = k ↔
      (∀ j : Fin (n - 1), j.val < k → M.secondDiagEntry j = false) ∧
        M.secondDiagEntry ⟨k, hk⟩ = true := by
  rw [secondDiagLeadZeros_def]
  dsimp only
  set S := Finset.univ.filter fun i : Fin (n - 1) ↦ M.secondDiagEntry i = true
  constructor
  · intro heq
    split_ifs at heq with h
    · set m := S.min' h
      have hm_mem : m ∈ S := Finset.min'_mem S h
      rw [Finset.mem_filter] at hm_mem
      refine ⟨fun j hj ↦ ?_, (Fin.ext heq : m = ⟨k, hk⟩) ▸ hm_mem.2⟩
      cases hval : M.secondDiagEntry j
      · rfl
      · have hle : m ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval⟩)
        have hval_le : k ≤ j.val := heq ▸ hle
        omega
    · omega
  · rintro ⟨hfalse, htrue⟩
    have hkS : (⟨k, hk⟩ : Fin (n - 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    split_ifs with h
    · set m := S.min' h
      have hle : m.val ≤ k := Finset.min'_le S ⟨k, hk⟩ hkS
      have hge : k ≤ m.val := by
        by_contra hlt
        have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S h)
        rw [hfalse m (lt_of_not_ge hlt)] at hm_mem
        exact Bool.false_ne_true hm_mem.2
      omega
    · exact False.elim (h ⟨⟨k, hk⟩, hkS⟩)

/-- Characterization of `M.secondDiagLeadZeros = n - 1` (all entries on the second diagonal are
`false`). -/
theorem secondDiagLeadZeros_eq_pred_iff {n : ℕ} (M : CNM n) :
    M.secondDiagLeadZeros = n - 1 ↔ ∀ j : Fin (n - 1), M.secondDiagEntry j = false := by
  rw [secondDiagLeadZeros_def]
  dsimp only
  set S := Finset.univ.filter fun i : Fin (n - 1) ↦ M.secondDiagEntry i = true
  constructor
  · intro heq j
    split_ifs at heq with h
    · have := (S.min' h).isLt
      omega
    · cases hval : M.secondDiagEntry j
      · rfl
      · exact False.elim (h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval⟩⟩)
  · intro hall
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      rw [Finset.mem_filter, hall j] at hj
      exact False.elim (Bool.false_ne_true hj.2)
    · rfl

/-- Characterization of `k ≤ M.secondDiagLeadZeros` for `k ≤ n - 1`. -/
theorem ge_secondDiagLeadZeros_iff {n : ℕ} (M : CNM n) {k : ℕ} (hk : k ≤ n - 1) :
    k ≤ M.secondDiagLeadZeros ↔
      ∀ j : Fin (n - 1), j.val < k → M.secondDiagEntry j = false := by
  rw [secondDiagLeadZeros_def]
  dsimp only
  set S := Finset.univ.filter fun i : Fin (n - 1) ↦ M.secondDiagEntry i = true
  constructor
  · intro hle j hj
    cases hval : M.secondDiagEntry j
    · rfl
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval⟩
      split_ifs at hle with h
      · have : (S.min' h).val ≤ j.val := Finset.min'_le S j hjS
        omega
      · exact False.elim (h ⟨j, hjS⟩)
  · intro hfalse
    split_ifs with h
    · by_contra hlt
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S h)
      rw [hfalse (S.min' h) (lt_of_not_ge hlt)] at hm_mem
      exact Bool.false_ne_true hm_mem.2
    · exact hk

/-- Concrete evaluation on `CNM.one`. -/
theorem one_secondDiagLeadZeros : CNM.one.secondDiagLeadZeros = 0 :=
  Nat.le_zero.mp CNM.one.secondDiagLeadZeros_le

/-- Concrete evaluation on `CNM.two`. -/
theorem two_secondDiagLeadZeros : CNM.two.secondDiagLeadZeros = 0 :=
  (CNM.two.secondDiagLeadZeros_eq_iff_lt (by omega)).mpr
    ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), CNM.two_secondDiagEntry⟩

/-- Concrete evaluation on `CNM.three`. -/
theorem three_secondDiagLeadZeros : CNM.three.secondDiagLeadZeros = 0 :=
  (CNM.three.secondDiagLeadZeros_eq_iff_lt (by omega)).mpr
    ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), CNM.three_secondDiagEntry_zero⟩

end CNM

/-! ### Counting functions `f(n, k)` and `s(n, k)` -/

/-- The number `f(n, k)` of upper-diagonal `n × n` CNMs whose second diagonal has exactly `k`
leading `false` entries. -/
def secondDiagLeadZeroCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun M : CNM n ↦ M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k).card

/-- Definitional unfolding of `secondDiagLeadZeroCount`. -/
theorem secondDiagLeadZeroCount_def (n k : ℕ) :
    secondDiagLeadZeroCount n k =
      (Finset.univ.filter fun M : CNM n ↦ M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k).card := by
  rw [secondDiagLeadZeroCount]

/-- The cumulative sum `s(n, k) = ∑ j ∈ Finset.range (k + 1), f(n, j)`. -/
def secondDiagLeadZeroSum (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), secondDiagLeadZeroCount n j

/-- Definitional unfolding of `secondDiagLeadZeroSum`. -/
theorem secondDiagLeadZeroSum_def (n k : ℕ) :
    secondDiagLeadZeroSum n k = ∑ j ∈ Finset.range (k + 1), secondDiagLeadZeroCount n j := by
  rw [secondDiagLeadZeroSum]

/-- Partitioning upper-diagonal `n × n` CNMs by their number of leading zeros in the second diagonal
recovers the total number of upper-diagonal `n × n` CNMs for `0 < n`. -/
theorem sum_secondDiagLeadZeroCount {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range n, secondDiagLeadZeroCount n j =
      Fintype.card {M : CNM n // M.IsUpperDiagonal} := by
  rw [Fintype.card_subtype]
  symm
  have hmaps : ∀ M ∈ (Finset.univ.filter fun M : CNM n ↦ M.IsUpperDiagonal),
      M.secondDiagLeadZeros ∈ Finset.range n := fun M _ ↦ by
    rw [Finset.mem_range]
    have := M.secondDiagLeadZeros_le
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [secondDiagLeadZeroCount_def, Finset.filter_filter]

/-- The full cumulative sum `s(n, n - 1)` equals the total number of upper-diagonal `n × n` CNMs
for `0 < n`. -/
theorem secondDiagLeadZeroSum_pred_eq_card {n : ℕ} (hn : 0 < n) :
    secondDiagLeadZeroSum n (n - 1) = Fintype.card {M : CNM n // M.IsUpperDiagonal} := by
  rw [secondDiagLeadZeroSum_def, Nat.sub_add_cancel hn, sum_secondDiagLeadZeroCount hn]

/-- Base case `f(1, 0) = 1`: there is a unique upper-diagonal `1 × 1` CNM, and its empty second
diagonal has `0` leading zeros. -/
theorem secondDiagLeadZeroCount_one_zero : secondDiagLeadZeroCount 1 0 = 1 := by
  rw [secondDiagLeadZeroCount_def]
  have hset : (Finset.univ.filter fun M : CNM 1 ↦
      M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = 0) = {CNM.one} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext ⟨i, j⟩
      fin_cases i
      fin_cases j
      exact ⟨fun _ ↦ CNM.one.root_mem, fun _ ↦ M.root_mem⟩
    · rintro rfl
      exact ⟨CNM.one_isUpperDiagonal, CNM.one_secondDiagLeadZeros⟩
  rw [hset, Finset.card_singleton]

/-- Vanishing outside the valid range: `f(n, k) = 0` whenever `0 < n` and `n ≤ k`. -/
theorem secondDiagLeadZeroCount_eq_zero_of_ge {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    secondDiagLeadZeroCount n k = 0 := by
  rw [secondDiagLeadZeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ ⟨_, hlead⟩
  have hle := M.secondDiagLeadZeros_le
  omega

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
