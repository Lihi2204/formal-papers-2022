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

public import Papers.arxiv_2208_01224.KBonacciTilings

import Mathlib.Data.Fintype.Lattice

/-!
# Ruler Hash Marks and Long-Tile Intersections

This module formalizes the hash-mark bijection and long-tile intersection spacing conditions used
to evaluate partial sums of $k$-bonacci numbers $\sum_{i=0}^n f_i^{(k)}$ via inclusion-exclusion.
The shifted-coordinate bijection and intersection-sum identity live in
`Papers.arxiv_2208_01224.LongTileShift`.

## Main declarations

- `Papers.arxiv_2208_01224.boundedTilingsLe`: finite set of ruler tilings of total length at
  most $n$ using tiles of lengths $1$ through $k$.
- `Papers.arxiv_2208_01224.card_boundedTilingsLe`,
  `Papers.arxiv_2208_01224.boundedTilingsLe_eq_univ_of_le`: equality between
  `#(boundedTilingsLe k n)` and $\sum_{i=0}^n f_i^{(k)}$ for $k \ge 1$, and equality with
  `Finset.univ` when $n \le k$.
- `Papers.arxiv_2208_01224.hashMarks`, `Papers.arxiv_2208_01224.rulerTilingHashEquiv`,
  `Papers.arxiv_2208_01224.card_rulerTiling`: positive hash marks of a ruler tiling of length
  at most $n$, their bijection with subsets of `{1, ..., n}`, and the total count $2^n$.
- `Papers.arxiv_2208_01224.longTileSet`,
  `Papers.arxiv_2208_01224.mem_longTileSet_iff_hashMarks`,
  `Papers.arxiv_2208_01224.boundedTilingsLe_eq_inf_compl`,
  `Papers.arxiv_2208_01224.card_mul_succ_add_le_max'`,
  `Papers.arxiv_2208_01224.nonempty_inf_longTileSet_conditions`: sets $U_j$ of tilings having
  a tile of length exceeding $k$ ending at position $j$, their complement intersection
  representation of `boundedTilingsLe k n`, and the spacing conditions on nonempty
  $J$-intersections.

## Source correspondence

- `K-Nacci-2021-FQR3b-preprint.tex`:
  -  (Section 2, proof lines 352–376):
    `Papers.arxiv_2208_01224.boundedTilingsLe`,
    `Papers.arxiv_2208_01224.card_boundedTilingsLe`,
    `Papers.arxiv_2208_01224.boundedTilingsLe_eq_univ_of_le`,
    `Papers.arxiv_2208_01224.hashMarks`,
    `Papers.arxiv_2208_01224.rulerTilingHashEquiv`,
    `Papers.arxiv_2208_01224.card_rulerTiling`.
  - Section 2, proof lines 386–411: `Papers.arxiv_2208_01224.longTileSet`,
    `Papers.arxiv_2208_01224.mem_longTileSet_iff_hashMarks`,
    `Papers.arxiv_2208_01224.boundedTilingsLe_eq_inf_compl`.
  -  (Section 2, lines 414–431):
    `Papers.arxiv_2208_01224.nonempty_inf_longTileSet_conditions`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_01224

open scoped Finset

/-! ### Tilings of length at most n -/

/-- The finite set of ruler tilings of total length at most $n$ using tiles of lengths
$1$ through $k$. -/
def boundedTilingsLe (k n : ℕ) : Finset (Σ m : Fin (n + 1), Composition m.1) :=
  Finset.univ.filter fun t ↦ ∀ b ∈ t.2.blocks, b ≤ k

/-- Explicit filter formula for `Papers.arxiv_2208_01224.boundedTilingsLe`. -/
theorem boundedTilingsLe_def (k n : ℕ) :
    boundedTilingsLe k n = Finset.univ.filter fun t ↦ ∀ b ∈ t.2.blocks, b ≤ k := by
  simp [boundedTilingsLe]

/-- Membership in `boundedTilingsLe k n`: every tile length in `t.2.blocks` is at most $k$. -/
@[simp, grind =]
theorem mem_boundedTilingsLe_iff {k n : ℕ} {t : Σ m : Fin (n + 1), Composition m.1} :
    t ∈ boundedTilingsLe k n ↔ ∀ b ∈ t.2.blocks, b ≤ k := by
  simp [boundedTilingsLe]

/-- For $k \ge 1$, the number of $k$-bounded ruler tilings of total length at most $n$ equals the
partial sum $\sum_{i=0}^n f_i^{(k)}$. -/
theorem card_boundedTilingsLe {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    #(boundedTilingsLe k n) = ∑ i ∈ Finset.range (n + 1), kbonacci k (i : ℤ) := by
  have hsigma :
      boundedTilingsLe k n =
        (Finset.univ : Finset (Fin (n + 1))).sigma fun m ↦ boundedTilings k m.1 := by
    ext t
    simp [mem_boundedTilings_iff]
  rw [hsigma, Finset.card_sigma,
    Fin.sum_univ_eq_sum_range (fun i ↦ #(boundedTilings k i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (kbonacci_nat_eq_card_boundedTilings hk i).symm

/-- When $n \le k$, every ruler tiling of total length at most $n$ uses tiles of length
at most $k$. -/
theorem boundedTilingsLe_eq_univ_of_le {k n : ℕ} (h : n ≤ k) :
    boundedTilingsLe k n = Finset.univ := by
  ext t
  simp only [mem_boundedTilingsLe_iff, Finset.mem_univ, iff_true]
  intro b hb
  exact le_trans (t.2.blocks_le hb) (le_trans (Nat.lt_succ_iff.mp t.1.isLt) h)

/-! ### Hash marks and the powerset bijection -/

/-- The positive hash marks of a ruler tiling of length at most $n$, obtained by taking the
boundary positions of `t.2` as natural numbers and erasing `0`. -/
def hashMarks {n : ℕ} (t : Σ m : Fin (n + 1), Composition m.1) : Finset ℕ :=
  (t.2.boundaries.map Fin.valEmbedding).erase 0

/-- Explicit formula for `Papers.arxiv_2208_01224.hashMarks`. -/
theorem hashMarks_def {n : ℕ} (t : Σ m : Fin (n + 1), Composition m.1) :
    hashMarks t = (t.2.boundaries.map Fin.valEmbedding).erase 0 := by
  simp [hashMarks]

/-- Every positive hash mark of a ruler tiling of length at most $n$ lies in $\{1, \dots, n\}$. -/
theorem hashMarks_subset_Icc {n : ℕ} (t : Σ m : Fin (n + 1), Composition m.1) :
    hashMarks t ⊆ Finset.Icc 1 n := by
  intro p hp
  rw [hashMarks_def, Finset.mem_erase, Finset.mem_map] at hp
  rcases hp with ⟨hp0, b, _, rfl⟩
  simp only [Fin.valEmbedding_apply, Finset.mem_Icc]
  have hb : (b : ℕ) ≤ t.1.1 := Nat.lt_succ_iff.mp b.isLt
  have ht : t.1.1 ≤ n := Nat.lt_succ_iff.mp t.1.isLt
  have hb_pos : 1 ≤ (b : ℕ) := Nat.pos_of_ne_zero (by simpa using hp0)
  exact ⟨hb_pos, le_trans hb ht⟩

/-- Membership in `hashMarks t`: $p$ is a positive hash mark iff $p$ is the right endpoint
`t.2.sizeUpTo (i.1 + 1)` of some tile `i` of `t.2`. -/
theorem mem_hashMarks_iff {n : ℕ} {t : Σ m : Fin (n + 1), Composition m.1} {p : ℕ} :
    p ∈ hashMarks t ↔ ∃ i : Fin t.2.length, t.2.sizeUpTo (i.1 + 1) = p := by
  rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
  constructor
  · rintro ⟨hp0, b, hb, rfl⟩
    simp only [Fin.valEmbedding_apply] at hp0 ⊢
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨r, rfl⟩
    have hval : (t.2.boundary.toEmbedding r : ℕ) = t.2.sizeUpTo r.1 := rfl
    rw [hval] at hp0 ⊢
    have hr0 : r.1 ≠ 0 := by
      intro h0
      apply hp0
      rw [h0, Composition.sizeUpTo_zero]
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hi_lt : i < t.2.length := by omega
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    rw [hi]
  · rintro ⟨i, rfl⟩
    have hpos : 0 < t.2.sizeUpTo (i.1 + 1) := by
      rw [t.2.sizeUpTo_succ i.isLt]
      have hb : 1 ≤ t.2.blocks[i.1] := t.2.one_le_blocks' i.isLt
      omega
    refine ⟨Nat.ne_of_gt hpos, t.2.boundary ⟨i.1 + 1, Nat.add_lt_add_right i.isLt 1⟩, ?_, rfl⟩
    simp [Composition.boundaries]

private theorem composition_subsingleton_zero (c₁ c₂ : Composition 0) : c₁ = c₂ := by
  ext1
  rw [(Composition.blocks_eq_nil c₁).mpr rfl, (Composition.blocks_eq_nil c₂).mpr rfl]

private def tilingOfHashMarks {n : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) :
    Σ m : Fin (n + 1), Composition m.1 :=
  if hne : S.Nonempty then
    let m := S.max' hne
    have hm_mem : m ∈ Finset.Icc 1 n := hS (S.max'_mem hne)
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm_mem).2
    let cas : CompositionAsSet m :=
      { boundaries := Finset.univ.filter fun x : Fin (m + 1) ↦ x.1 = 0 ∨ x.1 ∈ S
        zero_mem := by simp
        getLast_mem := by
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
          exact Or.inr (S.max'_mem hne) }
    ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, (compositionEquiv m).symm cas⟩
  else
    ⟨0, Composition.ones 0⟩

private theorem hashMarks_tilingOfHashMarks {n : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) :
    hashMarks (tilingOfHashMarks S hS) = S := by
  rw [tilingOfHashMarks]
  split_ifs with hne
  · set m := S.max' hne
    set cas : CompositionAsSet m :=
      { boundaries := Finset.univ.filter fun x : Fin (m + 1) ↦ x.1 = 0 ∨ x.1 ∈ S
        zero_mem := by simp
        getLast_mem := by
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
          exact Or.inr (S.max'_mem hne) }
    ext p
    rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
    change p ≠ 0 ∧ (∃ a ∈ ((compositionEquiv m).symm cas).boundaries, a.1 = p) ↔ p ∈ S
    have hbound : ((compositionEquiv m).symm cas).boundaries = cas.boundaries :=
      CompositionAsSet.toComposition_boundaries cas
    rw [hbound]
    constructor
    · rintro ⟨hp0, a, ha, rfl⟩
      simp only [cas, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with h0 | haS
      · exact (hp0 h0).elim
      · exact haS
    · intro hpS
      have hp_Icc : p ∈ Finset.Icc 1 n := hS hpS
      have hp0 : p ≠ 0 := by
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
        omega
      have hp_le : p ≤ m := S.le_max' p hpS
      refine ⟨hp0, ⟨p, Nat.lt_succ_of_le hp_le⟩, ?_, rfl⟩
      simp only [cas, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hpS
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext p
    rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
    simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
    rintro hp0 a _ rfl
    exact hp0 (Fin.eq_zero a ▸ rfl)

private theorem tilingOfHashMarks_hashMarks {n : ℕ}
    (t : Σ m : Fin (n + 1), Composition m.1) :
    tilingOfHashMarks (hashMarks t) (hashMarks_subset_Icc t) = t := by
  rcases t with ⟨⟨m, hm⟩, c⟩
  rw [tilingOfHashMarks]
  split_ifs with hne
  · have hm_pos : 0 < m := by
      rcases hne with ⟨p, hp⟩
      rw [hashMarks_def, Finset.mem_erase, Finset.mem_map] at hp
      rcases hp with ⟨hp0, b, _, rfl⟩
      have hb_pos : 0 < b.1 := Nat.pos_of_ne_zero (by simpa using hp0)
      exact lt_of_lt_of_le hb_pos (Nat.lt_succ_iff.mp b.isLt)
    have hm_mem : m ∈ hashMarks ⟨⟨m, hm⟩, c⟩ := by
      rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
      refine ⟨Nat.ne_of_gt hm_pos, Fin.last m, c.toCompositionAsSet.getLast_mem, ?_⟩
      simp
    have hm_max : (hashMarks ⟨⟨m, hm⟩, c⟩).max' hne = m := by
      refine le_antisymm ?_ (Finset.le_max' _ _ hm_mem)
      refine Finset.max'_le _ _ _ fun p hp ↦ ?_
      rw [hashMarks_def, Finset.mem_erase, Finset.mem_map] at hp
      rcases hp with ⟨_, b, _, rfl⟩
      exact Nat.lt_succ_iff.mp b.isLt
    refine Sigma.ext (Fin.ext hm_max) ?_
    set cas : CompositionAsSet ((hashMarks ⟨⟨m, hm⟩, c⟩).max' hne) :=
      { boundaries := Finset.univ.filter fun x ↦
          x.1 = 0 ∨ x.1 ∈ hashMarks ⟨⟨m, hm⟩, c⟩
        zero_mem := by simp
        getLast_mem := by
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
          exact Or.inr (Finset.max'_mem _ hne) }
    have hcomp_eq : (compositionEquiv ((hashMarks ⟨⟨m, hm⟩, c⟩).max' hne)).symm cas =
        c.cast hm_max.symm := by
      apply (compositionEquiv _).injective
      rw [Equiv.apply_symm_apply]
      ext ⟨x, hx⟩
      simp only [cas, Finset.mem_filter, Finset.mem_univ, true_and]
      change (x = 0 ∨ x ∈ hashMarks ⟨⟨m, hm⟩, c⟩) ↔
        (⟨x, hx⟩ : Fin ((hashMarks ⟨⟨m, hm⟩, c⟩).max' hne + 1)) ∈
          (c.cast hm_max.symm).toCompositionAsSet.boundaries
      have hx' : x < m + 1 := by omega
      have hcast_bound :
          (⟨x, hx⟩ : Fin ((hashMarks ⟨⟨m, hm⟩, c⟩).max' hne + 1)) ∈
            (c.cast hm_max.symm).toCompositionAsSet.boundaries ↔
            (⟨x, hx'⟩ : Fin (m + 1)) ∈ c.boundaries := by
        simp only [Composition.toCompositionAsSet_boundaries, Composition.boundaries,
          Finset.mem_map, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨⟨a.1, a.2⟩, Fin.ext ?_⟩ <;>
          simpa [Composition.boundary, Composition.sizeUpTo] using congrArg Fin.val ha
      have hmem_hm :
          x ∈ hashMarks ⟨⟨m, hm⟩, c⟩ ↔ x ≠ 0 ∧ ∃ b ∈ c.boundaries, (b : ℕ) = x := by
        rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
        simp only [Fin.valEmbedding_apply]
      rw [hcast_bound, hmem_hm]
      constructor
      · rintro (rfl | ⟨_, b, hb, hbx⟩)
        · exact c.toCompositionAsSet.zero_mem
        · have hb_eq : b = ⟨x, hx'⟩ := Fin.ext hbx
          exact hb_eq ▸ hb
      · intro hmem
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · refine Or.inr ⟨hx0, ⟨x, hx'⟩, hmem, rfl⟩
    change ((compositionEquiv ((hashMarks ⟨⟨m, hm⟩, c⟩).max' hne)).symm cas) ≍ c
    rw [hcomp_eq]
    exact Composition.cast_heq c hm_max.symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hlast : m ∈ hashMarks ⟨⟨m, hm⟩, c⟩ := by
        rw [hashMarks_def, Finset.mem_erase, Finset.mem_map]
        exact ⟨hm_ne, Fin.last m, c.toCompositionAsSet.getLast_mem, by simp⟩
      rw [hne] at hlast
      simp at hlast
    refine Sigma.ext (Fin.ext hm0.symm) ?_
    subst hm0
    exact heq_of_eq (composition_subsingleton_zero _ _)

/-- Equivalence between ruler tilings of length at most $n$ and subsets of $\{1, \dots, n\}$,
sending each tiling to its finset of positive hash marks. -/
def rulerTilingHashEquiv (n : ℕ) :
    (Σ m : Fin (n + 1), Composition m.1) ≃ ↥((Finset.Icc 1 n).powerset) where
  toFun t := ⟨hashMarks t, Finset.mem_powerset.mpr (hashMarks_subset_Icc t)⟩
  invFun S := tilingOfHashMarks S.1 (Finset.mem_powerset.mp S.2)
  left_inv t := tilingOfHashMarks_hashMarks t
  right_inv S := Subtype.ext (hashMarks_tilingOfHashMarks S.1 (Finset.mem_powerset.mp S.2))

/-- Evaluation of `rulerTilingHashEquiv n` as the finset of positive hash marks. -/
@[simp]
theorem rulerTilingHashEquiv_apply (n : ℕ) (t : Σ m : Fin (n + 1), Composition m.1) :
    (rulerTilingHashEquiv n t : Finset ℕ) = hashMarks t := by
  simp [rulerTilingHashEquiv]

/-- Applying `hashMarks` to `(rulerTilingHashEquiv n).symm S` recovers the underlying subset `S`. -/
@[simp]
theorem hashMarks_rulerTilingHashEquiv_symm (n : ℕ) (S : ↥((Finset.Icc 1 n).powerset)) :
    hashMarks ((rulerTilingHashEquiv n).symm S) = (S : Finset ℕ) := by
  have h := congr_arg Subtype.val ((rulerTilingHashEquiv n).apply_symm_apply S)
  rwa [rulerTilingHashEquiv_apply] at h

/-- There are $2^n$ ruler tilings of total length at most $n$ with unrestricted tile lengths. -/
theorem card_rulerTiling (n : ℕ) :
    Fintype.card (Σ m : Fin (n + 1), Composition m.1) = 2 ^ n := by
  rw [Fintype.card_congr (rulerTilingHashEquiv n), Fintype.card_coe, Finset.card_powerset,
    Nat.card_Icc]
  simp

/-! ### Long-tile intersections and spacing conditions -/

/-- The finite set $U_j$ of ruler tilings of total length at most $n$ that contain a tile of
length strictly greater than $k$ with its right end at integer position $j$. -/
def longTileSet (k n j : ℕ) : Finset (Σ m : Fin (n + 1), Composition m.1) :=
  Finset.univ.filter fun t ↦
    ∃ i : Fin t.2.length, k < t.2.blocksFun i ∧ t.2.sizeUpTo (i.1 + 1) = j

/-- Explicit filter formula for `Papers.arxiv_2208_01224.longTileSet`. -/
theorem longTileSet_def (k n j : ℕ) :
    longTileSet k n j =
      Finset.univ.filter fun t ↦
        ∃ i : Fin t.2.length, k < t.2.blocksFun i ∧ t.2.sizeUpTo (i.1 + 1) = j := by
  simp [longTileSet]

/-- Membership in `longTileSet k n j`: `t.2` has some tile `i` of length $> k$ ending at `j`. -/
@[simp, grind =]
theorem mem_longTileSet_iff {k n j : ℕ} {t : Σ m : Fin (n + 1), Composition m.1} :
    t ∈ longTileSet k n j ↔
      ∃ i : Fin t.2.length, k < t.2.blocksFun i ∧ t.2.sizeUpTo (i.1 + 1) = j := by
  simp [longTileSet]

/-- Hash-mark characterization of `longTileSet k n j`: a tiling has a tile of length $> k$
ending at $j$ iff $j$ is a positive hash mark with $k < j$ and every earlier positive hash mark
$r < j$ satisfies $r + k < j$. -/
theorem mem_longTileSet_iff_hashMarks {k n j : ℕ} {t : Σ m : Fin (n + 1), Composition m.1} :
    t ∈ longTileSet k n j ↔
      j ∈ hashMarks t ∧ k < j ∧ ∀ r ∈ hashMarks t, r < j → r + k < j := by
  constructor
  · intro ht
    rw [mem_longTileSet_iff] at ht
    rcases ht with ⟨i, hlen, rfl⟩
    refine ⟨mem_hashMarks_iff.mpr ⟨i, rfl⟩, ?_, ?_⟩
    · rw [t.2.sizeUpTo_succ' i]
      omega
    · intro r hr hrlt
      rw [mem_hashMarks_iff] at hr
      rcases hr with ⟨i', rfl⟩
      have hi_lt : i'.1 + 1 < i.1 + 1 := by
        by_contra hge
        have hle : i.1 + 1 ≤ i'.1 + 1 := by omega
        exact (not_le_of_gt hrlt) (t.2.monotone_sizeUpTo hle)
      have hi_le : i'.1 + 1 ≤ i.1 := by omega
      have hmono : t.2.sizeUpTo (i'.1 + 1) ≤ t.2.sizeUpTo i.1 := t.2.monotone_sizeUpTo hi_le
      rw [t.2.sizeUpTo_succ' i]
      omega
  · rintro ⟨hj, hk, hr⟩
    rw [mem_hashMarks_iff] at hj
    rcases hj with ⟨i, hi⟩
    rw [mem_longTileSet_iff]
    refine ⟨i, ?_, hi⟩
    cases hi0 : i.1 with
    | zero =>
      have hsucc := t.2.sizeUpTo_succ' i
      rw [hi0, Composition.sizeUpTo_zero, zero_add] at hsucc
      rw [hi0, zero_add] at hi
      rw [← hi, hsucc, zero_add] at hk
      exact hk
    | succ i₀ =>
      have hi₀_lt : i₀ < t.2.length := by omega
      let i' : Fin t.2.length := ⟨i₀, hi₀_lt⟩
      have hr_mem : t.2.sizeUpTo (i'.1 + 1) ∈ hashMarks t := mem_hashMarks_iff.mpr ⟨i', rfl⟩
      have hr_lt : t.2.sizeUpTo (i'.1 + 1) < j := by
        rw [← hi]
        change t.2.sizeUpTo (i₀ + 1) < t.2.sizeUpTo (i.1 + 1)
        rw [← hi0]
        exact t.2.sizeUpTo_strict_mono i.isLt
      have hsep := hr _ hr_mem hr_lt
      have hsucc := t.2.sizeUpTo_succ' i
      have hi'_eq : t.2.sizeUpTo (i'.1 + 1) = t.2.sizeUpTo i.1 := by
        change t.2.sizeUpTo (i₀ + 1) = t.2.sizeUpTo i.1
        rw [hi0]
      rw [← hi, hsucc, hi'_eq] at hsep
      omega

/-- A ruler tiling of total length at most $n$ has all tiles of length at most $k$ iff it lies
in the complement of `longTileSet k n j` for every $j \in \{1, \dots, n\}$. -/
theorem boundedTilingsLe_eq_inf_compl (k n : ℕ) :
    boundedTilingsLe k n = (Finset.Icc 1 n).inf fun j ↦ (longTileSet k n j)ᶜ := by
  ext t
  rw [mem_boundedTilingsLe_iff, Finset.mem_inf]
  simp only [Finset.mem_compl, mem_longTileSet_iff, not_exists, not_and]
  constructor
  · intro hblocks j _ i hgt _
    have hmem : t.2.blocksFun i ∈ t.2.blocks := t.2.blocksFun_mem_blocks i
    exact (not_lt_of_ge (hblocks _ hmem)) hgt
  · intro hcompl b hb
    rw [← t.2.ofFn_blocksFun, List.mem_ofFn] at hb
    rcases hb with ⟨i, rfl⟩
    have hj_mem : t.2.sizeUpTo (i.1 + 1) ∈ Finset.Icc 1 n :=
      hashMarks_subset_Icc t (mem_hashMarks_iff.mpr ⟨i, rfl⟩)
    by_contra hgt
    exact hcompl (t.2.sizeUpTo (i.1 + 1)) hj_mem i (not_le.mp hgt) rfl

/-- Any nonempty finite set $D \subseteq \mathbb{N}$ whose minimum exceeds $a + k$ and whose
distinct elements are separated by more than $k$ satisfies $a + |D|(k + 1) \le \max D$. -/
theorem card_mul_succ_add_le_max' {k a : ℕ} {D : Finset ℕ} (hD : D.Nonempty)
    (hmin : a + k < D.min' hD)
    (hsep : ∀ j₁ ∈ D, ∀ j₂ ∈ D, j₁ < j₂ → j₁ + k < j₂) :
    a + #D * (k + 1) ≤ D.max' hD := by
  induction hn : #D using Nat.strongRecOn generalizing D with
  | ind m ih =>
    rcases m with _ | m
    · exact ((Finset.card_ne_zero_of_mem hD.choose_spec) hn).elim
    · rcases m with _ | m
      · rw [Finset.card_eq_one] at hn
        rcases hn with ⟨x, rfl⟩
        simp only [Finset.min'_singleton, Finset.max'_singleton] at hmin ⊢
        omega
      · set M := D.max' hD
        set D' := D.erase M
        have hM_mem : M ∈ D := Finset.max'_mem D hD
        have hcard' : #D' = m + 1 := by
          rw [Finset.card_erase_of_mem hM_mem, hn]
          rfl
        have hD' : D'.Nonempty := Finset.card_pos.mp (by omega)
        have hmin' : a + k < D'.min' hD' := by
          have hsub : D'.min' hD' ∈ D := Finset.mem_of_mem_erase (Finset.min'_mem D' hD')
          exact lt_of_lt_of_le hmin (Finset.min'_le D _ hsub)
        have hsep' : ∀ j₁ ∈ D', ∀ j₂ ∈ D', j₁ < j₂ → j₁ + k < j₂ :=
          fun j₁ hj₁ j₂ hj₂ hlt ↦
            hsep j₁ (Finset.mem_of_mem_erase hj₁) j₂ (Finset.mem_of_mem_erase hj₂) hlt
        have ih' := ih (m + 1) (by omega) hD' hmin' hsep' hcard'
        have hmax'_mem : D'.max' hD' ∈ D := Finset.mem_of_mem_erase (Finset.max'_mem D' hD')
        have hmax'_ne : D'.max' hD' ≠ M := Finset.ne_of_mem_erase (Finset.max'_mem D' hD')
        have hmax'_lt : D'.max' hD' < M :=
          lt_of_le_of_ne (Finset.le_max' D _ hmax'_mem) hmax'_ne
        have hstep : D'.max' hD' + k < M := hsep _ hmax'_mem M hM_mem hmax'_lt
        have hmul_step : (m + 1 + 1) * (k + 1) = (m + 1) * (k + 1) + (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        calc
          a + (m + 1 + 1) * (k + 1) = a + (m + 1) * (k + 1) + (k + 1) := by
            rw [hmul_step, Nat.add_assoc]
          _ ≤ D'.max' hD' + (k + 1) := Nat.add_le_add_right ih' _
          _ ≤ M := hstep

/-- If the intersection $\bigcap_{j \in J} U_j$ is nonempty for $J \subseteq \{1, \dots, n\}$,
then every element of $J$ exceeds $k$, any two elements of $J$ are separated by more than $k$, and
$|J|(k + 1) \le n$. -/
theorem nonempty_inf_longTileSet_conditions {k n : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 n) (hne : (J.inf (longTileSet k n)).Nonempty) :
    (∀ j ∈ J, k < j) ∧ (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂) ∧ #J * (k + 1) ≤ n := by
  rcases hne with ⟨t, ht⟩
  rw [Finset.mem_inf] at ht
  have hpos : ∀ j ∈ J, k < j := fun j hj ↦
    (mem_longTileSet_iff_hashMarks.mp (ht j hj)).2.1
  have hsep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂ := by
    intro j₁ hj₁ j₂ hj₂ hlt
    have hm₁ : j₁ ∈ hashMarks t := (mem_longTileSet_iff_hashMarks.mp (ht j₁ hj₁)).1
    exact (mem_longTileSet_iff_hashMarks.mp (ht j₂ hj₂)).2.2 j₁ hm₁ hlt
  refine ⟨hpos, hsep, ?_⟩
  by_cases hJne : J.Nonempty
  · have hmin : 0 + k < J.min' hJne := by
      simpa using hpos (J.min' hJne) (Finset.min'_mem J hJne)
    have hbound := card_mul_succ_add_le_max' hJne hmin hsep
    have hmax_le : J.max' hJne ≤ n := (Finset.mem_Icc.mp (hJ (Finset.max'_mem J hJne))).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    subst hJne
    simp

end Papers.arxiv_2208_01224
