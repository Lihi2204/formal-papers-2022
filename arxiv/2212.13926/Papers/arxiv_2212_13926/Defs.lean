module

/- Source paper attribution (adapted work):
   Adapted from: Darlison Nyirenda, "A note on Andrews-MacMahon theorem",
   arXiv:2212.13926, https://arxiv.org/abs/2212.13926.
   Copyright (c) 2022 Darlison Nyirenda, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Classes for Nyirenda's Generalized Andrews–MacMahon Theorem

This module defines the multiplicity-restricted and part-congruence-restricted partition sets
appearing in Darlison Nyirenda's *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`),
directly on Mathlib's `Nat.Partition`:

- **Multiplicity-sequence constructor (`ofCount`)**: constructs a `Nat.Partition n`
  from a sequence of multiplicities `d : ℕ → ℕ` supported on `Finset.Icc 1 N` with weight `n`.
- **MacMahon partition classes (`macMahonMulSet`, `macMahonPartSet`)**: partitions of `n` whose
  odd multiplicities are greater than `1`, and partitions of `n` whose odd parts are congruent to
  `3 [MOD 6]`.
- **Andrews partition classes (`andrewsMulSet`, `andrewsPartSet`)**: partitions of `n` whose odd
  multiplicities are at least `2 * r + 1`, and partitions of `n` whose parts are even or
  congruent to `2 * r + 1 [MOD 4 * r + 2]`.
- **Generalized Nyirenda–Mugwangwavari classes (`nyirendaMulSet`, `nyirendaPartSet`)**:
  partitions of `n` in which multiplicities congruent to `j * a [MOD p]` are at least
  `j * (p * r + a)` for `j < p`, and partitions of `n` in which parts not divisible by `p` are
  congruent to `-s * (p * r + a) [ZMOD p ^ 2 * r + p * a]` for `1 ≤ s ≤ p - 1`.

## Main declarations

- `Papers.arxiv_2212_13926.ofCount`, `Papers.arxiv_2212_13926.count_ofCount`,
  `Papers.arxiv_2212_13926.sum_Icc_count_mul_eq`,
  `Papers.arxiv_2212_13926.ofCount_count_eq`
- `Papers.arxiv_2212_13926.macMahonMulSet`, `Papers.arxiv_2212_13926.macMahonPartSet`
- `Papers.arxiv_2212_13926.andrewsMulSet`, `Papers.arxiv_2212_13926.andrewsPartSet`,
  `Papers.arxiv_2212_13926.macMahonMulSet_eq_andrewsMulSet`,
  `Papers.arxiv_2212_13926.macMahonPartSet_eq_andrewsPartSet`
- `Papers.arxiv_2212_13926.nyirendaMulSet`, `Papers.arxiv_2212_13926.nyirendaPartSet`,
  `Papers.arxiv_2212_13926.andrewsMulSet_eq_nyirendaMulSet`,
  `Papers.arxiv_2212_13926.andrewsPartSet_eq_nyirendaPartSet`,
  `Papers.arxiv_2212_13926.mem_nyirendaPartSet_iff_dvd`

## Source correspondence

Source file: `main.tex`:

- Lines 59–61: partition weight and multiplicity presentation via `Nat.Partition` and
  `ofCount`.
- Lines 62–67: `macMahonMulSet` ($A(n)$) and `macMahonPartSet` ($B(n)$).
- Lines 83–85: `andrewsMulSet` and `andrewsPartSet`.
- Lines 89–95: `nyirendaMulSet` ($\tilde{A}(n)$) and `nyirendaPartSet`
  ($\tilde{B}(n)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13926

/-! ### Multiplicity-Sequence Constructor for `Nat.Partition` -/

/-- Constructs a partition of `n` from a multiplicity function `d : ℕ → ℕ` on `Finset.Icc 1 N`
whose weighted sum `∑ i ∈ Finset.Icc 1 N, i * d i` equals `n`. -/
def ofCount (n N : ℕ) (d : ℕ → ℕ) (hsum : ∑ i ∈ Finset.Icc 1 N, i * d i = n) : n.Partition where
  parts := ∑ i ∈ Finset.Icc 1 N, d i • ({i} : Multiset ℕ)
  parts_pos := by
    intro i hi
    rw [Multiset.mem_sum] at hi
    obtain ⟨j, hj, hij⟩ := hi
    have hij' : i ∈ ({j} : Multiset ℕ) := (Multiset.mem_nsmul.mp hij).2
    rw [Multiset.mem_singleton] at hij'
    subst hij'
    exact (Finset.mem_Icc.mp hj).1
  parts_sum := by
    rw [Multiset.sum_sum]
    simpa [Multiset.sum_nsmul, smul_eq_mul, mul_comm] using hsum

/-- The multiplicity of `m` in `ofCount n N d hsum`. -/
@[simp]
theorem count_ofCount (n N : ℕ) (d : ℕ → ℕ) (hsum : ∑ i ∈ Finset.Icc 1 N, i * d i = n)
    (m : ℕ) :
    (ofCount n N d hsum).parts.count m = if m ∈ Finset.Icc 1 N then d m else 0 := by
  classical
  dsimp [ofCount]
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hm : m ∈ Finset.Icc 1 N
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro h
      exact (h hm).elim
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    have hjm : m ≠ j := fun h ↦ hm (h ▸ hj)
    simp [hjm]

/-- When `1 ≤ m ≤ N`, the multiplicity of `m` in `ofCount n N d hsum` is `d m`. -/
theorem count_ofCount_of_mem {n N : ℕ} {d : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.Icc 1 N, i * d i = n) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (ofCount n N d hsum).parts.count m = d m := by
  simp [Finset.mem_Icc.mpr ⟨hm1, hmN⟩]

/-- Membership criterion for parts of `ofCount n N d hsum`. -/
@[simp]
theorem mem_ofCount_parts {n N : ℕ} {d : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.Icc 1 N, i * d i = n) {m : ℕ} :
    m ∈ (ofCount n N d hsum).parts ↔ 1 ≤ m ∧ m ≤ N ∧ 0 < d m := by
  rw [← Multiset.count_pos, count_ofCount]
  split_ifs with hm
  · simp only [Finset.mem_Icc] at hm
    exact ⟨fun hd ↦ ⟨hm.1, hm.2, hd⟩, fun h ↦ h.2.2⟩
  · simp only [Finset.mem_Icc, not_and, not_le] at hm
    refine ⟨fun h ↦ (Nat.not_lt_zero 0 h).elim, fun ⟨h1, hN, _⟩ ↦ ?_⟩
    exact absurd hN (not_le_of_gt (hm h1))

/-- Two `ofCount` partitions with equal positive-index counts are equal. -/
theorem ofCount_eq_ofCount {n N₁ N₂ : ℕ} {d₁ d₂ : ℕ → ℕ}
    {hsum₁ : ∑ i ∈ Finset.Icc 1 N₁, i * d₁ i = n}
    {hsum₂ : ∑ i ∈ Finset.Icc 1 N₂, i * d₂ i = n}
    (h : ∀ m, 1 ≤ m → (ofCount n N₁ d₁ hsum₁).parts.count m =
      (ofCount n N₂ d₂ hsum₂).parts.count m) :
    ofCount n N₁ d₁ hsum₁ = ofCount n N₂ d₂ hsum₂ :=
  Nat.Partition.ext <| Nat.Partition.parts_eq_of_count_succ fun k ↦ h (k + 1) (Nat.succ_pos k)

/-- The weighted sum of part multiplicities over `Finset.Icc 1 N` equals `n` whenever `n ≤ N`. -/
theorem sum_Icc_count_mul_eq {n N : ℕ} (l : n.Partition) (hN : n ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, i * l.parts.count i = n := by
  have hsub : l.parts.toFinset ⊆ Finset.Icc 1 N := by
    intro i hi
    rw [Multiset.mem_toFinset] at hi
    exact Finset.mem_Icc.mpr ⟨l.parts_pos hi, (l.le_of_mem_parts hi).trans hN⟩
  calc
    ∑ i ∈ Finset.Icc 1 N, i * l.parts.count i
      = ∑ i ∈ l.parts.toFinset, i * l.parts.count i := by
          symm
          apply Finset.sum_subset hsub
          intro i _ hi
          rw [Multiset.mem_toFinset] at hi
          simp [Multiset.count_eq_zero.mpr hi]
    _ = ∑ i ∈ l.parts.toFinset, l.parts.count i • i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_mul, mul_comm]
    _ = l.parts.sum := by rw [← Finset.sum_multiset_count]
    _ = n := l.parts_sum

/-- Rebuilding a partition `l : n.Partition` via `ofCount` recovers `l` when `n ≤ N`. -/
@[simp]
theorem ofCount_count_eq {n N : ℕ} (l : n.Partition) (hN : n ≤ N) :
    ofCount n N (fun i ↦ l.parts.count i) (sum_Icc_count_mul_eq l hN) = l := by
  apply Nat.Partition.ext
  apply Nat.Partition.parts_eq_of_count_succ
  intro k
  rw [count_ofCount]
  by_cases hk : k + 1 ≤ N
  · simp [hk]
  · simp only [Finset.mem_Icc, hk, and_false, ↓reduceIte]
    symm
    rw [Multiset.count_eq_zero]
    intro hmem
    exact hk ((l.le_of_mem_parts hmem).trans hN)

/-! ### MacMahon, Andrews, and Nyirenda–Mugwangwavari Partition Classes -/

/-- The set `A(n)` of partitions of `n` in which every odd multiplicity is greater than `1`. -/
def macMahonMulSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦ ∀ i ∈ l.parts, Odd (l.parts.count i) → 1 < l.parts.count i

/-- Definitional unfolding of `macMahonMulSet`. -/
theorem macMahonMulSet_def (n : ℕ) :
    macMahonMulSet n =
      Finset.univ.filter fun l : n.Partition ↦
        ∀ i ∈ l.parts, Odd (l.parts.count i) → 1 < l.parts.count i :=
  by rfl

/-- Membership characterization for `macMahonMulSet`. -/
@[simp]
theorem mem_macMahonMulSet {n : ℕ} {l : n.Partition} :
    l ∈ macMahonMulSet n ↔ ∀ i, Odd (l.parts.count i) → 1 < l.parts.count i := by
  simp only [macMahonMulSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h i hodd ↦ h i (Multiset.count_pos.mp ?_) hodd, fun h i _ hodd ↦ h i hodd⟩
  exact Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hodd

/-- Equivalent characterization of `macMahonMulSet`: no part has multiplicity `1`. -/
theorem mem_macMahonMulSet_iff_count_ne_one {n : ℕ} {l : n.Partition} :
    l ∈ macMahonMulSet n ↔ ∀ i, l.parts.count i ≠ 1 := by
  rw [mem_macMahonMulSet]
  constructor
  · intro h i hi
    have := h i (hi ▸ odd_one)
    omega
  · intro h i hodd
    have hne0 : l.parts.count i ≠ 0 := fun hz ↦ by simp [hz] at hodd
    have hne1 : l.parts.count i ≠ 1 := h i
    omega

/-- The set `B(n)` of partitions of `n` in which every odd part is congruent to `3 [MOD 6]`. -/
def macMahonPartSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦ ∀ x ∈ l.parts, Odd x → x ≡ 3 [MOD 6]

/-- Definitional unfolding of `macMahonPartSet`. -/
theorem macMahonPartSet_def (n : ℕ) :
    macMahonPartSet n =
      Finset.univ.filter fun l : n.Partition ↦ ∀ x ∈ l.parts, Odd x → x ≡ 3 [MOD 6] :=
  by rfl

/-- Membership characterization for `macMahonPartSet`. -/
@[simp]
theorem mem_macMahonPartSet {n : ℕ} {l : n.Partition} :
    l ∈ macMahonPartSet n ↔ ∀ x ∈ l.parts, Odd x → x ≡ 3 [MOD 6] := by
  simp [macMahonPartSet]

/-- For `r : ℕ`, the set of partitions of `n` in which parts with odd multiplicity appear at least
`2 * r + 1` times. -/
def andrewsMulSet (r n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦ ∀ i ∈ l.parts, Odd (l.parts.count i) → 2 * r + 1 ≤ l.parts.count i

/-- Definitional unfolding of `andrewsMulSet`. -/
theorem andrewsMulSet_def (r n : ℕ) :
    andrewsMulSet r n =
      Finset.univ.filter fun l : n.Partition ↦
        ∀ i ∈ l.parts, Odd (l.parts.count i) → 2 * r + 1 ≤ l.parts.count i :=
  by rfl

/-- Membership characterization for `andrewsMulSet`. -/
@[simp]
theorem mem_andrewsMulSet {r n : ℕ} {l : n.Partition} :
    l ∈ andrewsMulSet r n ↔ ∀ i, Odd (l.parts.count i) → 2 * r + 1 ≤ l.parts.count i := by
  simp only [andrewsMulSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h i hodd ↦ h i (Multiset.count_pos.mp ?_) hodd, fun h i _ hodd ↦ h i hodd⟩
  exact Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hodd

/-- For `r : ℕ`, the set of partitions of `n` in which every part is even or congruent to
`2 * r + 1 [MOD 4 * r + 2]`. -/
def andrewsPartSet (r n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦ ∀ x ∈ l.parts, Even x ∨ x ≡ 2 * r + 1 [MOD 4 * r + 2]

/-- Definitional unfolding of `andrewsPartSet`. -/
theorem andrewsPartSet_def (r n : ℕ) :
    andrewsPartSet r n =
      Finset.univ.filter fun l : n.Partition ↦
        ∀ x ∈ l.parts, Even x ∨ x ≡ 2 * r + 1 [MOD 4 * r + 2] :=
  by rfl

/-- Membership characterization for `andrewsPartSet`. -/
@[simp]
theorem mem_andrewsPartSet {r n : ℕ} {l : n.Partition} :
    l ∈ andrewsPartSet r n ↔ ∀ x ∈ l.parts, Even x ∨ x ≡ 2 * r + 1 [MOD 4 * r + 2] := by
  simp [andrewsPartSet]

/-- MacMahon's multiplicity set `macMahonMulSet n` coincides with `andrewsMulSet 1 n`. -/
theorem macMahonMulSet_eq_andrewsMulSet (n : ℕ) : macMahonMulSet n = andrewsMulSet 1 n := by
  ext l
  simp only [mem_macMahonMulSet, mem_andrewsMulSet]
  constructor <;> intro h i hodd
  · obtain ⟨k, hk⟩ := hodd
    have hgt := h i ⟨k, hk⟩
    omega
  · obtain ⟨k, hk⟩ := hodd
    have hge := h i ⟨k, hk⟩
    omega

/-- MacMahon's part set `macMahonPartSet n` coincides with `andrewsPartSet 1 n`. -/
theorem macMahonPartSet_eq_andrewsPartSet (n : ℕ) : macMahonPartSet n = andrewsPartSet 1 n := by
  ext l
  simp only [mem_macMahonPartSet, mem_andrewsPartSet]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← Nat.not_even_iff_odd]
  tauto

/-- The generalized multiplicity-restricted set `\tilde{A}(n)` of partitions of `n` in which
multiplicities congruent to `j * a [MOD p]` are at least `j * (p * r + a)` for
`j = 0, 1, ..., p - 1`. -/
def nyirendaMulSet (a p r n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦
    ∀ i ∈ l.parts, ∀ j ∈ Finset.range p,
      l.parts.count i ≡ j * a [MOD p] → j * (p * r + a) ≤ l.parts.count i

/-- Definitional unfolding of `nyirendaMulSet`. -/
theorem nyirendaMulSet_def (a p r n : ℕ) :
    nyirendaMulSet a p r n =
      Finset.univ.filter fun l : n.Partition ↦
        ∀ i ∈ l.parts, ∀ j ∈ Finset.range p,
          l.parts.count i ≡ j * a [MOD p] → j * (p * r + a) ≤ l.parts.count i :=
  by rfl

/-- Membership characterization for `nyirendaMulSet` over parts in `l.parts`. -/
@[simp]
theorem mem_nyirendaMulSet {a p r n : ℕ} {l : n.Partition} :
    l ∈ nyirendaMulSet a p r n ↔
      ∀ i ∈ l.parts, ∀ j ∈ Finset.range p,
        l.parts.count i ≡ j * a [MOD p] → j * (p * r + a) ≤ l.parts.count i := by
  simp [nyirendaMulSet]

/-- Under `Nat.Coprime a p`, membership in `nyirendaMulSet` holds across all `i : ℕ`. -/
theorem mem_nyirendaMulSet_iff_forall {a p r n : ℕ} (hcop : Nat.Coprime a p)
    {l : n.Partition} :
    l ∈ nyirendaMulSet a p r n ↔
      ∀ i, ∀ j ∈ Finset.range p,
        l.parts.count i ≡ j * a [MOD p] → j * (p * r + a) ≤ l.parts.count i := by
  rw [mem_nyirendaMulSet]
  refine ⟨fun h i j hj hmod ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i ∈ l.parts
  · exact h i hi j hj hmod
  · rw [Multiset.count_eq_zero.mpr hi] at hmod ⊢
    have hjlt : j < p := Finset.mem_range.mp hj
    have hdvd : p ∣ j * a := Nat.modEq_zero_iff_dvd.mp hmod.symm
    have hpdvdj : p ∣ j := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hpdvdj hjlt
    simp [hj0]

/-- The generalized part-restricted set `\tilde{B}(n)` of partitions of `n` wherein parts not
divisible by `p` are congruent to `-s * (p * r + a) [ZMOD p ^ 2 * r + p * a]` for
`s = 1, ..., p - 1`. -/
def nyirendaPartSet (a p r n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun l ↦
    ∀ x ∈ l.parts, ¬ p ∣ x →
      ∃ s ∈ Finset.Icc 1 (p - 1),
        (x : ℤ) ≡ -(s : ℤ) * ((p : ℤ) * r + a) [ZMOD ((p : ℤ) ^ 2 * r + p * a)]

/-- Definitional unfolding of `nyirendaPartSet`. -/
theorem nyirendaPartSet_def (a p r n : ℕ) :
    nyirendaPartSet a p r n =
      Finset.univ.filter fun l : n.Partition ↦
        ∀ x ∈ l.parts, ¬ p ∣ x →
          ∃ s ∈ Finset.Icc 1 (p - 1),
            (x : ℤ) ≡ -(s : ℤ) * ((p : ℤ) * r + a) [ZMOD ((p : ℤ) ^ 2 * r + p * a)] :=
  by rfl

/-- Membership characterization for `nyirendaPartSet`. -/
@[simp]
theorem mem_nyirendaPartSet {a p r n : ℕ} {l : n.Partition} :
    l ∈ nyirendaPartSet a p r n ↔
      ∀ x ∈ l.parts, ¬ p ∣ x →
        ∃ s ∈ Finset.Icc 1 (p - 1),
          (x : ℤ) ≡ -(s : ℤ) * ((p : ℤ) * r + a) [ZMOD ((p : ℤ) ^ 2 * r + p * a)] := by
  simp [nyirendaPartSet]

/-- Andrews's multiplicity set `andrewsMulSet r n` coincides with `nyirendaMulSet 1 2 r n`. -/
theorem andrewsMulSet_eq_nyirendaMulSet (r n : ℕ) :
    andrewsMulSet r n = nyirendaMulSet 1 2 r n := by
  ext l
  simp only [mem_andrewsMulSet, mem_nyirendaMulSet_iff_forall (Nat.coprime_one_left 2),
    Finset.mem_range]
  constructor
  · intro h i j hj hmod
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp
    · simp only [one_mul] at hmod ⊢
      exact h i (Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hmod))
  · intro h i hodd
    have h1 := h i 1 (by omega)
    simp only [one_mul] at h1
    exact h1 (Nat.odd_iff.mp hodd)

/-- Andrews's part set `andrewsPartSet r n` coincides with `nyirendaPartSet 1 2 r n`. -/
theorem andrewsPartSet_eq_nyirendaPartSet (r n : ℕ) :
    andrewsPartSet r n = nyirendaPartSet 1 2 r n := by
  ext l
  simp only [mem_andrewsPartSet, mem_nyirendaPartSet]
  refine forall₂_congr fun x _ ↦ ?_
  have hnot : ¬ (2 : ℕ) ∣ x ↔ ¬ Even x := by rw [even_iff_two_dvd]
  have hmod_iff : (x : ℤ) ≡ -1 * (((2 : ℕ) : ℤ) * r + ((1 : ℕ) : ℤ))
      [ZMOD (((2 : ℕ) : ℤ) ^ 2 * r + ((2 : ℕ) : ℤ) * ((1 : ℕ) : ℤ))] ↔
      x ≡ 2 * r + 1 [MOD 4 * r + 2] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k + 1, ?_⟩
      have hk' : (-1 * (2 * (r : ℤ) + 1) - (x : ℤ)) = (4 * (r : ℤ) + 2) * k := by
        simpa [Nat.cast_ofNat] using hk
      calc
        ((2 * r + 1 : ℕ) : ℤ) - (x : ℤ)
          = (-1 * (2 * (r : ℤ) + 1) - (x : ℤ)) + (4 * (r : ℤ) + 2) := by push_cast; ring
        _ = (4 * (r : ℤ) + 2) * k + (4 * (r : ℤ) + 2) := by rw [hk']
        _ = (4 * (r : ℤ) + 2) * (k + 1) := by ring
    · refine ⟨k - 1, ?_⟩
      have hk' : ((2 * r + 1 : ℕ) : ℤ) - (x : ℤ) = (4 * (r : ℤ) + 2) * k := by
        simpa [Nat.cast_ofNat] using hk
      calc
        (-1 * (((2 : ℕ) : ℤ) * r + ((1 : ℕ) : ℤ)) - (x : ℤ))
          = (((2 * r + 1 : ℕ) : ℤ) - (x : ℤ)) - (4 * (r : ℤ) + 2) := by push_cast; ring
        _ = (4 * (r : ℤ) + 2) * k - (4 * (r : ℤ) + 2) := by rw [hk']
        _ = (((2 : ℕ) : ℤ) ^ 2 * r + ((2 : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) * (k - 1) := by
              push_cast; ring
  constructor
  · intro h hx
    refine ⟨1, by decide, ?_⟩
    rcases h with hev | hmod
    · exact absurd (even_iff_two_dvd.mp hev) hx
    · exact hmod_iff.mpr hmod
  · intro h
    by_cases hev : Even x
    · exact Or.inl hev
    · right
      obtain ⟨s, hs, hmod⟩ := h (by rwa [hnot])
      have hs1 : s = 1 := by
        simp only [Finset.mem_Icc] at hs
        omega
      subst hs1
      exact hmod_iff.mp (by simpa using hmod)

/-- For coprime `a < p`, a partition belongs to `nyirendaPartSet a p r n` if and only if every
part not divisible by `p` is divisible by `p * r + a`. -/
theorem mem_nyirendaPartSet_iff_dvd {a p r n : ℕ} (hcop : Nat.Coprime a p) (hlt : a < p)
    {l : n.Partition} :
    l ∈ nyirendaPartSet a p r n ↔ ∀ x ∈ l.parts, ¬ p ∣ x → p * r + a ∣ x := by
  rw [mem_nyirendaPartSet]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hp1 : p = 1 := by simpa using hcop
    subst hp1
    simp
  · have hp2 : 2 ≤ p := by omega
    refine forall₂_congr fun x _ ↦ forall_congr' fun hndvd ↦ ?_
    constructor
    · rintro ⟨s, _, hmod⟩
      have hzdvd : ((p * r + a : ℕ) : ℤ) ∣ (x : ℤ) := by
        have hM : ((p * r + a : ℕ) : ℤ) ∣ ((p : ℤ) ^ 2 * r + p * a) := by
          refine ⟨(p : ℤ), ?_⟩
          push_cast
          ring
        have hsub : ((p * r + a : ℕ) : ℤ) ∣ (x : ℤ) - (-(s : ℤ) * ((p : ℤ) * r + a)) :=
          hM.trans (Int.modEq_iff_dvd.mp hmod.symm)
        have hrhs : ((p * r + a : ℕ) : ℤ) ∣ -(s : ℤ) * ((p : ℤ) * r + a) := by
          refine ⟨-(s : ℤ), ?_⟩
          push_cast
          ring
        simpa using hsub.add hrhs
      exact Int.ofNat_dvd.mp hzdvd
    · rintro ⟨u, rfl⟩
      have hndvdu : ¬ p ∣ u := fun hpu ↦ hndvd (dvd_mul_of_dvd_right hpu _)
      have hmod_ne : u % p ≠ 0 := fun h0 ↦ hndvdu (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : u % p < p := Nat.mod_lt u (by omega)
      refine ⟨p - u % p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Int.modEq_iff_dvd]
      have hdiv : u = p * (u / p) + u % p := (Nat.div_add_mod u p).symm
      refine ⟨-((u / p + 1 : ℕ) : ℤ), ?_⟩
      have hsub : ((p - u % p : ℕ) : ℤ) = (p : ℤ) - ((u % p : ℕ) : ℤ) :=
        Int.ofNat_sub hmod_lt.le
      calc
        -(↑(p - u % p) : ℤ) * ((p : ℤ) * r + a) - ↑((p * r + a) * u)
          = ((p * r + a : ℕ) : ℤ) * (-((p : ℤ) - ↑(u % p)) - (u : ℤ)) := by
              rw [hsub]
              push_cast
              ring
        _ = ((p * r + a : ℕ) : ℤ) * (-((p : ℤ) - ↑(u % p)) - (p * (u / p) + u % p : ℕ)) := by
              congr 2
              exact_mod_cast hdiv
        _ = ((p : ℤ) ^ 2 * r + p * a) * -((u / p + 1 : ℕ) : ℤ) := by
              push_cast
              ring

/-- When `a = 0` (so `p = 1`), `nyirendaMulSet 0 p r n` contains all partitions of `n`. -/
theorem nyirendaMulSet_of_zero_eq_univ {p r n : ℕ} (hcop : Nat.Coprime 0 p) :
    nyirendaMulSet 0 p r n = Finset.univ := by
  have hp1 : p = 1 := by simpa using hcop
  subst hp1
  ext l
  simp

/-- When `a = 0` (so `p = 1`), `nyirendaPartSet 0 p r n` contains all partitions of `n`. -/
theorem nyirendaPartSet_of_zero_eq_univ {p r n : ℕ} (hcop : Nat.Coprime 0 p) :
    nyirendaPartSet 0 p r n = Finset.univ := by
  have hp1 : p = 1 := by simpa using hcop
  subst hp1
  ext l
  simp

end Papers.arxiv_2212_13926
