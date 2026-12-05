module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comb Board Tilings, Two-Parameter Triangles, and Residue-Class Bijection

Foundational definitions and structural bijections for tilings of linear $N$-boards
`Finset.Icc 1 N` using unit squares and $(1, m-1; t)$-combs, following Sections 1 and 2 of
Michael A. Allen, *On a Two-Parameter Family of Generalizations of Pascal's Triangle*
(`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.comb`, `Papers.arxiv_2209_01377.unitComb`:
  $(w, g; t)$-combs and $(1, m-1; t)$-combs on positive-integer board cells.
- `Papers.arxiv_2209_01377.IsCombTile`, `Papers.arxiv_2209_01377.IsCombTiling`,
  `Papers.arxiv_2209_01377.combCount`, `Papers.arxiv_2209_01377.boardCombTilings`:
  board tilings with unit squares and $(1, m-1; t)$-combs.
- `Papers.arxiv_2209_01377.ch`, `Papers.arxiv_2209_01377.chb`,
  `Papers.arxiv_2209_01377.rowSum`, `Papers.arxiv_2209_01377.antidiagSum`:
  the triangles $\binom{n}{k}_{m,t}$ (`ch`) and $\langle n \mid k \rangle_{m,t}$ (`chb`), row
  sums, and $(1, \mu)$-antidiagonal sums.
- `Papers.arxiv_2209_01377.ch_eq_chb`, `Papers.arxiv_2209_01377.ch_eq_chb_int`,
  `Papers.arxiv_2209_01377.antidiagSum_eq_sum_ch`:
  relation between `ch` and `chb` and antidiagonal row correspondence.
- `Papers.arxiv_2209_01377.combBoardTupleEquiv`,
  `Papers.arxiv_2209_01377.combTilingEquivTuple`,
  `Papers.arxiv_2209_01377.ch_eq_sum_prod_omino`:
  residue-class bijection between $(1, m-1; t)$-comb tilings of an $(mj + r)$-board and
  $t$-omino tilings of $r$ $(j+1)$-boards and $m - r$ $j$-boards.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 1 & Section 2: `comb`, `unitComb`, `IsCombTiling`, `ch`, `chb`,
    Identity `\label{I:ch=chb}` (`ch_eq_chb`), Lemma `\label{L:bij}` (`combTilingEquivTuple`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Combs and Board Tilings -/

/-- A $(w, g; t)$-comb starting at cell `a`: `t` rectangular teeth of width `w` separated by gaps
of width `g`. -/
def comb (w g t a : ℕ) : Finset ℕ :=
  (Finset.range t).biUnion fun q ↦
    Finset.Icc (a + q * (w + g)) (a + q * (w + g) + w - 1)

/-- Unfolding lemma for `comb`. -/
theorem comb_def (w g t a : ℕ) :
    comb w g t a = (Finset.range t).biUnion fun q ↦
      Finset.Icc (a + q * (w + g)) (a + q * (w + g) + w - 1) := rfl

/-- A $(1, m - 1; t)$-comb starting at cell `a`: `t` unit-square teeth at
`a, a + m, ..., a + (t - 1) * m`. -/
def unitComb (m t a : ℕ) : Finset ℕ :=
  (Finset.range t).image fun q ↦ a + q * m

/-- Unfolding lemma for `unitComb`. -/
theorem unitComb_def (m t a : ℕ) :
    unitComb m t a = (Finset.range t).image fun q ↦ a + q * m := rfl

@[simp, grind =]
theorem mem_unitComb_iff {m t a x : ℕ} :
    x ∈ unitComb m t a ↔ ∃ q < t, a + q * m = x := by
  simp [unitComb]

/-- For `1 ≤ m`, a `(1, m - 1; t)`-comb equals `unitComb m t a`. -/
theorem comb_one_sub_eq_unitComb {m : ℕ} (hm : 1 ≤ m) (t a : ℕ) :
    comb 1 (m - 1) t a = unitComb m t a := by
  ext x
  simp only [comb, mem_biUnion, mem_range, mem_Icc, mem_unitComb_iff]
  have h1m : 1 + (m - 1) = m := Nat.add_sub_cancel' hm
  refine ⟨fun ⟨q, hq, hlo, hhi⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hEq⟩ ↦ ⟨q, hq, ?_, ?_⟩⟩
  · rw [h1m] at hlo hhi
    omega
  · rw [h1m, hEq]
  · rw [h1m, hEq]
    omega

/-- A `(1, m - 1; t)`-comb has `t` cells whenever `1 ≤ m`. -/
@[simp]
theorem card_unitComb {m : ℕ} (hm : 1 ≤ m) (t a : ℕ) : #(unitComb m t a) = t := by
  rw [unitComb, Finset.card_image_of_injective, Finset.card_range]
  intro q₁ q₂ h
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h)

/-- A `(1, m - 1; t)`-comb is nonempty whenever `1 ≤ t`. -/
theorem nonempty_unitComb {m t a : ℕ} (ht : 1 ≤ t) : (unitComb m t a).Nonempty :=
  ⟨a, mem_unitComb_iff.mpr ⟨0, ht, by simp⟩⟩

/-- The leftmost cell of `unitComb m t a` is `a` when `1 ≤ t`. -/
@[simp]
theorem min'_unitComb {m t a : ℕ} (ht : 1 ≤ t) :
    (unitComb m t a).min' (nonempty_unitComb ht) = a := by
  apply le_antisymm
  · exact Finset.min'_le _ a (mem_unitComb_iff.mpr ⟨0, ht, by simp⟩)
  · rw [Finset.le_min'_iff]
    intro x hx
    rcases mem_unitComb_iff.mp hx with ⟨q, _, rfl⟩
    omega

/-- The rightmost cell of `unitComb m t a` is `a + (t - 1) * m` when `1 ≤ t`. -/
@[simp]
theorem max'_unitComb {m t a : ℕ} (ht : 1 ≤ t) :
    (unitComb m t a).max' (nonempty_unitComb ht) = a + (t - 1) * m := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    rcases mem_unitComb_iff.mp hx with ⟨q, hq, rfl⟩
    have hq1 : q ≤ t - 1 := Nat.le_pred_of_lt hq
    exact Nat.add_le_add_left (Nat.mul_le_mul_right m hq1) a
  · exact Finset.le_max' _ _ (mem_unitComb_iff.mpr ⟨t - 1, by omega, rfl⟩)

/-- `unitComb m t` is injective in its starting cell when `1 ≤ t`. -/
@[simp]
theorem unitComb_inj {m t a b : ℕ} (ht : 1 ≤ t) :
    unitComb m t a = unitComb m t b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have ha := min'_unitComb (m := m) (a := a) ht
  have hb := min'_unitComb (m := m) (a := b) ht
  simp only [h] at ha
  exact ha.symm.trans hb

/-- When `m = 1` and `1 ≤ t`, `unitComb 1 t a` is the contiguous interval `[a, a + t - 1]`. -/
theorem unitComb_one_eq_Icc {t a : ℕ} (ht : 1 ≤ t) :
    unitComb 1 t a = Finset.Icc a (a + t - 1) := by
  ext x
  simp only [mem_unitComb_iff, mul_one, mem_Icc]
  refine ⟨fun ⟨q, hq, hEq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hlo, hhi⟩ ↦ ⟨x - a, by omega, by omega⟩⟩

/-- Every element of `unitComb m t a` is at least `a`. -/
theorem le_of_mem_unitComb {m t a x : ℕ} (hx : x ∈ unitComb m t a) : a ≤ x := by
  rcases mem_unitComb_iff.mp hx with ⟨q, _, rfl⟩
  omega

/-- Every element of `unitComb m t a` is at most `a + (t - 1) * m`. -/
theorem le_max_of_mem_unitComb {m t a x : ℕ} (hx : x ∈ unitComb m t a) :
    x ≤ a + (t - 1) * m := by
  rcases mem_unitComb_iff.mp hx with ⟨q, hq, rfl⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right m (Nat.le_pred_of_lt hq)) a

/-- A finset `I` is an admissible tile for `(m, t)` if it is either a unit square `{a}` or a
`(1, m - 1; t)`-comb `unitComb m t a`. -/
def IsCombTile (m t : ℕ) (I : Finset ℕ) : Prop :=
  (∃ a, I = {a}) ∨ (∃ a, I = unitComb m t a)

/-- Unfolding lemma for `IsCombTile`. -/
theorem isCombTile_def (m t : ℕ) (I : Finset ℕ) :
    IsCombTile m t I = ((∃ a, I = {a}) ∨ (∃ a, I = unitComb m t a)) := rfl

@[simp, grind =]
theorem isCombTile_iff {m t : ℕ} {I : Finset ℕ} :
    IsCombTile m t I ↔ (∃ a, I = {a}) ∨ (∃ a, I = unitComb m t a) := Iff.rfl

/-- Every singleton `{a}` is an admissible tile. -/
theorem isCombTile_singleton (m t a : ℕ) : IsCombTile m t {a} := Or.inl ⟨a, rfl⟩

/-- Every `(1, m - 1; t)`-comb is an admissible tile. -/
theorem isCombTile_unitComb (m t a : ℕ) : IsCombTile m t (unitComb m t a) := Or.inr ⟨a, rfl⟩

/-- Every admissible tile has cardinality `1` or `t` whenever `1 ≤ m`. -/
theorem card_eq_one_or_eq_of_isCombTile {m t : ℕ} (hm : 1 ≤ m) {I : Finset ℕ}
    (hI : IsCombTile m t I) : #I = 1 ∨ #I = t := by
  rcases hI with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl (Finset.card_singleton a)
  · exact Or.inr (card_unitComb hm t a)

/-- A partition `P` of the $N$-board `Finset.Icc 1 N` is a `(1, m - 1; t)`-comb tiling if every
part is either a unit square or a `(1, m - 1; t)`-comb. -/
def IsCombTiling (m t N : ℕ) (P : Finpartition (Finset.Icc 1 N)) : Prop :=
  ∀ I ∈ P.parts, IsCombTile m t I

/-- Unfolding lemma for `IsCombTiling`. -/
theorem isCombTiling_def (m t N : ℕ) (P : Finpartition (Finset.Icc 1 N)) :
    IsCombTiling m t N P = ∀ I ∈ P.parts, IsCombTile m t I := rfl

@[simp, grind =]
theorem isCombTiling_iff {m t N : ℕ} {P : Finpartition (Finset.Icc 1 N)} :
    IsCombTiling m t N P ↔ ∀ I ∈ P.parts, IsCombTile m t I := Iff.rfl

/-- Number of `t`-cell parts (i.e., combs when `1 ≤ m` and `2 ≤ t`) in a partition `P`. -/
def combCount (t : ℕ) {N : ℕ} (P : Finpartition (Finset.Icc 1 N)) : ℕ :=
  #(P.parts.filter fun I ↦ #I = t)

/-- Unfolding lemma for `combCount`. -/
theorem combCount_def (t : ℕ) {N : ℕ} (P : Finpartition (Finset.Icc 1 N)) :
    combCount t P = #(P.parts.filter fun I ↦ #I = t) := rfl

/-- `combCount t P` is at most the total number of parts of `P`. -/
theorem combCount_le_card_parts (t : ℕ) {N : ℕ} (P : Finpartition (Finset.Icc 1 N)) :
    combCount t P ≤ #P.parts :=
  Finset.card_filter_le P.parts _

/-- In any `(1, m - 1; t)`-comb tiling of an `N`-board with `1 ≤ m` and `2 ≤ t`, the total number
of tiles plus `(t - 1)` times the number of combs equals `N`. -/
theorem card_parts_add_mul_combCount {m t N : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    {P : Finpartition (Finset.Icc 1 N)} (hP : IsCombTiling m t N P) :
    #P.parts + (t - 1) * combCount t P = N := by
  have hsum : ∑ I ∈ P.parts, #I = N := by
    have hs := P.sum_card_parts
    rw [Nat.card_Icc] at hs
    omega
  have hsplit : ∑ I ∈ P.parts, #I =
      ∑ I ∈ P.parts, (1 + if #I = t then t - 1 else 0) := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rcases card_eq_one_or_eq_of_isCombTile hm (hP I hI) with h1 | htI
    · have hne : (1 : ℕ) ≠ t := by omega
      simp [h1, hne]
    · simp [htI]
      omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- The finite set of all `(1, m - 1; t)`-comb tilings of an `N`-board using `k` combs. -/
noncomputable def boardCombTilings (m t N k : ℕ) : Finset (Finpartition (Finset.Icc 1 N)) :=
  @Finset.filter _ (fun P ↦ IsCombTiling m t N P ∧ combCount t P = k) (Classical.decPred _)
    Finset.univ

/-- Unfolding lemma for `boardCombTilings`. -/
theorem boardCombTilings_def (m t N k : ℕ) :
    boardCombTilings m t N k =
      @Finset.filter _ (fun P ↦ IsCombTiling m t N P ∧ combCount t P = k) (Classical.decPred _)
        Finset.univ := rfl

@[simp, grind =]
theorem mem_boardCombTilings_iff {m t N k : ℕ} {P : Finpartition (Finset.Icc 1 N)} :
    P ∈ boardCombTilings m t N k ↔ IsCombTiling m t N P ∧ combCount t P = k := by
  simp [boardCombTilings]

/-! ### The Two-Parameter Families of Triangles -/

/-- The less compact triangle entry $\binom{n}{k}_{m,t}$: number of tilings of an `n`-board using
`k` `(1, m - 1; t)`-combs and `n - k * t` unit squares (extended by `0` for `n < 0` or `k < 0`). -/
noncomputable def ch (m t : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n then
    if 0 ≤ k then #(boardCombTilings m t n.toNat k.toNat) else 0
  else 0

/-- Unfolding lemma for `ch`. -/
theorem ch_def (m t : ℕ) (n k : ℤ) :
    ch m t n k = if 0 ≤ n then
      if 0 ≤ k then #(boardCombTilings m t n.toNat k.toNat) else 0
    else 0 := rfl

@[simp]
theorem ch_ofNat (m t n k : ℕ) :
    ch m t n k = #(boardCombTilings m t n k) := by
  simp [ch]

theorem ch_of_neg_left (m t : ℕ) {n : ℤ} (hn : n < 0) (k : ℤ) : ch m t n k = 0 := by
  simp [ch, not_le.mpr hn]

theorem ch_of_neg_right (m t : ℕ) (n : ℤ) {k : ℤ} (hk : k < 0) : ch m t n k = 0 := by
  simp [ch, not_le.mpr hk]

/-- If `2 ≤ t`, `1 ≤ m`, and `n < k * t`, no `n`-board tiling can have `k` combs, so `ch = 0`. -/
theorem ch_eq_zero_of_lt_mul {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) {n k : ℕ}
    (hnk : n < k * t) : ch m t n k = 0 := by
  rw [ch_ofNat, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rcases mem_boardCombTilings_iff.mp hP with ⟨hP_tile, hP_cnt⟩
  have h1 := card_parts_add_mul_combCount hm ht hP_tile
  have h2 := combCount_le_card_parts t P
  rw [hP_cnt] at h1 h2
  have ht1 : t = 1 + (t - 1) := by omega
  have hkt : k * t ≤ #P.parts + (t - 1) * k := by
    calc k * t = k * (1 + (t - 1)) := by rw [← ht1]
      _ = k + (t - 1) * k := by ring
      _ ≤ #P.parts + (t - 1) * k := Nat.add_le_add_right h2 _
  omega

/-- The compact triangle entry $\langle n \mid k \rangle_{m,t}$: number of `n`-tile tilings of
boards using `k` `(1, m - 1; t)`-combs and `n - k` unit squares (extended by `0` outside
`0 ≤ k ≤ n`). -/
noncomputable def chb (m t : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n then
    if 0 ≤ k then
      if k ≤ n then #(boardCombTilings m t (n.toNat + (t - 1) * k.toNat) k.toNat) else 0
    else 0
  else 0

/-- Unfolding lemma for `chb`. -/
theorem chb_def (m t : ℕ) (n k : ℤ) :
    chb m t n k = if 0 ≤ n then
      if 0 ≤ k then
        if k ≤ n then #(boardCombTilings m t (n.toNat + (t - 1) * k.toNat) k.toNat) else 0
      else 0
    else 0 := rfl

@[simp]
theorem chb_ofNat (m t n k : ℕ) :
    chb m t n k = if k ≤ n then #(boardCombTilings m t (n + (t - 1) * k) k) else 0 := by
  simp [chb]

theorem chb_of_neg_left (m t : ℕ) {n : ℤ} (hn : n < 0) (k : ℤ) : chb m t n k = 0 := by
  simp [chb, not_le.mpr hn]

theorem chb_of_neg_right (m t : ℕ) (n : ℤ) {k : ℤ} (hk : k < 0) : chb m t n k = 0 := by
  simp [chb, not_le.mpr hk]

theorem chb_of_lt (m t : ℕ) {n k : ℤ} (hnk : n < k) : chb m t n k = 0 := by
  simp [chb, not_le.mpr hnk]

/-- At `(0, 0)`, `chb m t 0 0 = 1`. -/
@[simp]
theorem chb_zero_zero (m t : ℕ) : chb m t 0 0 = 1 := by
  have huniv : boardCombTilings m t 0 0 = {⊥} := by
    ext P
    rw [mem_boardCombTilings_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ Finpartition.ext ?_, fun h ↦ h ▸ ⟨fun I hI ↦ ?_, ?_⟩⟩
    · rw [P.parts_eq_empty_iff.mpr (by simp),
        (⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)]
    · rw [(⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)] at hI
      exact (Finset.notMem_empty I hI).elim
    · rw [combCount_def, (⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)]
      simp
  simp [chb, huniv]

/-- Sum of the `n`-th row of `chb m t` (or `0` for `n < 0`). -/
noncomputable def rowSum (m t : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then ∑ k ∈ Finset.range (n.toNat + 1), chb m t n k else 0

/-- Unfolding lemma for `rowSum`. -/
theorem rowSum_def (m t : ℕ) (n : ℤ) :
    rowSum m t n = if 0 ≤ n then ∑ k ∈ Finset.range (n.toNat + 1), chb m t n k else 0 := rfl

@[simp]
theorem rowSum_ofNat (m t n : ℕ) :
    rowSum m t n = ∑ k ∈ Finset.range (n + 1), chb m t n k := by
  simp [rowSum]

@[simp]
theorem rowSum_of_neg (m t : ℕ) {n : ℤ} (hn : n < 0) : rowSum m t n = 0 := by
  simp [rowSum, not_le.mpr hn]

/-- Sum of the `n`-th `(1, μ)`-antidiagonal of `chb m t` (or `0` for `n < 0`). -/
noncomputable def antidiagSum (m t μ : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then
    ∑ k ∈ Finset.range (n.toNat / (μ + 1) + 1), chb m t (n - (μ : ℤ) * k) k
  else 0

/-- Unfolding lemma for `antidiagSum`. -/
theorem antidiagSum_def (m t μ : ℕ) (n : ℤ) :
    antidiagSum m t μ n = if 0 ≤ n then
      ∑ k ∈ Finset.range (n.toNat / (μ + 1) + 1), chb m t (n - (μ : ℤ) * k) k
    else 0 := rfl

@[simp]
theorem antidiagSum_ofNat (m t μ n : ℕ) :
    antidiagSum m t μ n =
      ∑ k ∈ Finset.range (n / (μ + 1) + 1), chb m t ((n : ℤ) - (μ : ℤ) * k) k := by
  simp [antidiagSum]

@[simp]
theorem antidiagSum_of_neg (m t μ : ℕ) {n : ℤ} (hn : n < 0) : antidiagSum m t μ n = 0 := by
  simp [antidiagSum, not_le.mpr hn]

/-! ### Identity 1 (`I:ch=chb`) and Antidiagonal Sum Relation -/

/-- Identity 1 (`I:ch=chb`): For `1 ≤ m`, `2 ≤ t`, and all integers `n, k`,
`ch m t n k = chb m t (n - (t - 1) * k) k`. -/
theorem ch_eq_chb_int {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n k : ℤ) :
    ch m t n k = chb m t (n - (t - 1 : ℤ) * k) k := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn
      lift k to ℕ using hk
      by_cases hntk : n < k * t
      · rw [ch_eq_zero_of_lt_mul hm ht hntk]
        have hlt : (n : ℤ) - (t - 1 : ℤ) * k < k := by
          have hntkZ : (n : ℤ) < (k : ℤ) * t := by exact_mod_cast hntk
          linarith
        rw [chb_of_lt m t hlt]
      · rw [ch_ofNat]
        have hge : k * t ≤ n := Nat.le_of_not_lt hntk
        have hmul_le : (t - 1) * k ≤ n := by
          have : (t - 1) * k ≤ t * k := Nat.mul_le_mul_right k (Nat.sub_le t 1)
          rw [Nat.mul_comm t k] at this
          exact le_trans this hge
        have hk_le_nat : k ≤ n - (t - 1) * k := by
          have : k + (t - 1) * k = k * t := by
            have ht1 : t = 1 + (t - 1) := by omega
            calc k + (t - 1) * k = k * (1 + (t - 1)) := by ring
              _ = k * t := by rw [← ht1]
          omega
        have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
        have hsub_nonneg : (0 : ℤ) ≤ (n : ℤ) - (t - 1 : ℤ) * k := by
          rw [← hcast]
          exact_mod_cast Nat.zero_le (n - (t - 1) * k)
        have hk_le : (k : ℤ) ≤ (n : ℤ) - (t - 1 : ℤ) * k := by
          rw [← hcast, ← Int.natCast_mul, ← Int.ofNat_sub hmul_le]
          exact Int.ofNat_le.mpr hk_le_nat
        have hnat : ((n : ℤ) - (t - 1 : ℤ) * k).toNat = n - (t - 1) * k := by
          rw [← hcast, ← Int.natCast_mul, ← Int.ofNat_sub hmul_le, Int.toNat_natCast]
        have hadd : n - (t - 1) * k + (t - 1) * k = n := Nat.sub_add_cancel hmul_le
        simp only [chb, hsub_nonneg, Int.natCast_nonneg, hk_le, ↓reduceIte, Int.toNat_natCast]
        rw [hnat, hadd]
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      rw [ch_of_neg_right m t n hklt, chb_of_neg_right m t _ hklt]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [ch_of_neg_left m t hnlt k]
    by_cases hk : 0 ≤ k
    · have ht1 : (1 : ℤ) ≤ t := by omega
      have hsub : n - (t - 1 : ℤ) * k < 0 := by nlinarith
      rw [chb_of_neg_left m t hsub]
    · rw [chb_of_neg_right m t _ (Int.lt_of_not_ge hk)]

/-- Identity 1 (`I:ch=chb`, natural-number form): For `1 ≤ m` and `2 ≤ t`,
`ch m t n k = chb m t (n - (t - 1) * k) k`. -/
theorem ch_eq_chb {m t n k : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) :
    ch m t n k = chb m t ((n : ℤ) - (t - 1 : ℤ) * k) k :=
  ch_eq_chb_int hm ht n k

/-- The `n`-th `(1, t - 1)`-antidiagonal sum of `chb m t` equals the row sum of `ch m t`
(and the restricted sum over `k ≤ n / t`). -/
theorem antidiagSum_eq_sum_ch {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n : ℕ) :
    antidiagSum m t (t - 1) n = ∑ k ∈ Finset.range (n / t + 1), ch m t n k := by
  rw [antidiagSum_ofNat]
  have ht1 : (t - 1 : ℕ) + 1 = t := Nat.sub_add_cancel (by omega)
  rw [ht1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : (((t - 1 : ℕ) : ℤ)) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
  rw [hcast, ← ch_eq_chb_int hm ht n k]

/-! ### Lemma 2 (`L:bij`): Residue-Class Bijection to `m`-Tuples of `t`-Omino Boards -/

private lemma residueMap_injOn {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    Set.InjOn (fun y ↦ (y - 1) * m + i + 1) {y | 1 ≤ y} := by
  intro y₁ hy₁ y₂ hy₂ h
  dsimp only at h
  have hmul : (y₁ - 1) * m = (y₂ - 1) * m := by omega
  have hsub := Nat.eq_of_mul_eq_mul_right hm hmul
  change 1 ≤ y₁ at hy₁
  change 1 ≤ y₂ at hy₂
  omega

private lemma residueMap_tile {m j r t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (i : Fin m) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 (if i.val < r then j + 1 else j)) :
    IsCombTile 1 t J ↔
      IsCombTile m t (J.image fun y ↦ (y - 1) * m + i.val + 1) := by
  have hinjOn := residueMap_injOn hm i.val
  have hJ1 : ∀ y ∈ J, 1 ≤ y := fun y hy ↦ (Finset.mem_Icc.mp (hJ hy)).1
  have hmap_unit : ∀ a, 1 ≤ a →
      (unitComb 1 t a).image (fun y ↦ (y - 1) * m + i.val + 1) =
        unitComb m t ((a - 1) * m + i.val + 1) := by
    intro a ha
    ext x
    simp only [mem_image, mem_unitComb_iff, mul_one]
    constructor
    · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by
        have : a + q - 1 = (a - 1) + q := by omega
        rw [this, Nat.add_mul]
        omega⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨a + q, ⟨q, hq, rfl⟩, by
        have : a + q - 1 = (a - 1) + q := by omega
        rw [this, Nat.add_mul]
        omega⟩
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨(a - 1) * m + i.val + 1, by simp⟩
    · have ha : 1 ≤ a := (Finset.mem_Icc.mp (hJ (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
      exact Or.inr ⟨(a - 1) * m + i.val + 1, hmap_unit a ha⟩
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · have hcard : #J = 1 := by
        rw [← Finset.card_image_of_injOn (hinjOn.mono fun y hy ↦ hJ1 y hy), hb,
          Finset.card_singleton]
      rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
      exact Or.inl ⟨a, rfl⟩
    · have hne : J.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.image_empty] at hb
        exact (nonempty_unitComb (m := m) (a := b) (by omega)).ne_empty hb.symm
      set a := J.min' hne
      have ha_mem : a ∈ J := Finset.min'_mem J hne
      have ha1 : 1 ≤ a := hJ1 a ha_mem
      have hb_eq : b = (a - 1) * m + i.val + 1 := by
        have hmin_im : (J.image (fun y ↦ (y - 1) * m + i.val + 1)).min' (hne.image _) = b := by
          simp only [hb, min'_unitComb (by omega : 1 ≤ t)]
        rw [← hmin_im]
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha_mem)
        · simp only [Finset.le_min'_iff, Finset.mem_image, forall_exists_index, and_imp]
          rintro z y hy rfl
          have hay : a ≤ y := Finset.min'_le J y hy
          exact Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.sub_le_sub_right hay 1)) _) _
      subst hb_eq
      rw [← hmap_unit a ha1] at hb
      have hU1 : ∀ y ∈ unitComb 1 t a, 1 ≤ y := fun y hy ↦ by
        have := le_of_mem_unitComb hy
        omega
      have hJeq : J = unitComb 1 t a := by
        ext y
        constructor
        · intro hy
          have hmem : (y - 1) * m + i.val + 1 ∈
              (unitComb 1 t a).image (fun z ↦ (z - 1) * m + i.val + 1) :=
            hb ▸ Finset.mem_image_of_mem _ hy
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzEq⟩
          exact (hinjOn (hU1 z hz) (hJ1 y hy) hzEq) ▸ hz
        · intro hy
          have hmem : (y - 1) * m + i.val + 1 ∈
              J.image (fun z ↦ (z - 1) * m + i.val + 1) :=
            hb.symm ▸ Finset.mem_image_of_mem _ hy
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzEq⟩
          exact (hinjOn (hJ1 z hz) (hU1 y hy) hzEq) ▸ hz
      exact Or.inr ⟨a, hJeq⟩

private lemma residueMap_roundtrip_fwd {m : ℕ} (i : Fin m) {J : Finset ℕ}
    (hJ1 : ∀ z ∈ J, 1 ≤ z) (hJrem : ∀ z ∈ J, (z - 1) % m = i.val) :
    (J.image (fun x ↦ (x - 1) / m + 1)).image (fun y ↦ (y - 1) * m + i.val + 1) = J := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
    have hz1 : 1 ≤ z := hJ1 z hz
    have hzrem : (z - 1) % m = i.val := hJrem z hz
    have hdiv := Nat.div_add_mod (z - 1) m
    rw [Nat.add_sub_cancel, Nat.mul_comm ((z - 1) / m) m, ← hzrem, hdiv] at hzx
    have : z = x := by omega
    exact this ▸ hz
  · intro hx
    have hx1 : 1 ≤ x := hJ1 x hx
    have hxrem : (x - 1) % m = i.val := hJrem x hx
    have hdiv := Nat.div_add_mod (x - 1) m
    refine ⟨(x - 1) / m + 1, ⟨x, hx, rfl⟩, ?_⟩
    rw [Nat.add_sub_cancel, Nat.mul_comm ((x - 1) / m) m, ← hxrem, hdiv]
    omega

private lemma residueMap_roundtrip_bwd {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {K : Finset ℕ}
    (hK1 : ∀ z ∈ K, 1 ≤ z) :
    (K.image (fun y ↦ (y - 1) * m + i.val + 1)).image (fun x ↦ (x - 1) / m + 1) = K := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, hzy⟩
    have hz1 : 1 ≤ z := hK1 z hz
    have hsub : (z - 1) * m + i.val + 1 - 1 = (z - 1) * m + i.val := by omega
    have hdiv : ((z - 1) * m + i.val) / m = z - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]
    rw [hsub, hdiv] at hzy
    have : z = y := by omega
    exact this ▸ hz
  · intro hy
    have hy1 : 1 ≤ y := hK1 y hy
    refine ⟨(y - 1) * m + i.val + 1, ⟨y, hy, rfl⟩, ?_⟩
    have hsub : (y - 1) * m + i.val + 1 - 1 = (y - 1) * m + i.val := by omega
    have hdiv : ((y - 1) * m + i.val) / m = y - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]
    rw [hsub, hdiv]
    omega

/-- Residue-class bijection between `(1, m - 1; t)`-comb tilings of an `(mj + r)`-board and
ordered `m`-tuples of `t`-omino tilings of `r` `(j + 1)`-boards and `m - r` `j`-boards. -/
noncomputable def combBoardTupleEquiv {m t j r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hr : r ≤ m) :
    { P : Finpartition (Finset.Icc 1 (m * j + r)) // IsCombTiling m t (m * j + r) P } ≃
      { tup : (i : Fin m) → Finpartition (Finset.Icc 1 (if i.val < r then j + 1 else j)) //
        ∀ i, IsCombTiling 1 t (if i.val < r then j + 1 else j) (tup i) } where
  toFun P :=
    ⟨fun i ↦
      { parts := ((P.1.parts.filter fun I ↦ ∀ x ∈ I, (x - 1) % m = i.val).image
          fun I ↦ I.image fun x ↦ (x - 1) / m + 1)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro I₁ hI₁ I₂ hI₂ hne
          rw [Finset.coe_image, Set.mem_image] at hI₁ hI₂
          rcases hI₁ with ⟨J₁, hJ₁, rfl⟩
          rcases hI₂ with ⟨J₂, hJ₂, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
          have hJne : J₁ ≠ J₂ := fun h ↦ hne (congrArg _ h)
          have hdisj : Disjoint J₁ J₂ := P.1.disjoint hJ₁.1 hJ₂.1 hJne
          change Disjoint _ _
          rw [Finset.disjoint_left] at hdisj ⊢
          intro y hy₁ hy₂
          simp only [id_eq, Finset.mem_image] at hy₁ hy₂
          rcases hy₁ with ⟨x₁, hx₁, rfl⟩
          rcases hy₂ with ⟨x₂, hx₂, hxEq⟩
          have hx1_pos : 1 ≤ x₁ := (Finset.mem_Icc.mp (P.1.le hJ₁.1 hx₁)).1
          have hx2_pos : 1 ≤ x₂ := (Finset.mem_Icc.mp (P.1.le hJ₂.1 hx₂)).1
          have hrem1 : (x₁ - 1) % m = i.val := hJ₁.2 x₁ hx₁
          have hrem2 : (x₂ - 1) % m = i.val := hJ₂.2 x₂ hx₂
          have hdiv : (x₁ - 1) / m = (x₂ - 1) / m := by omega
          have hx12 : x₁ = x₂ := by
            have hd1 := Nat.div_add_mod (x₁ - 1) m
            have hd2 := Nat.div_add_mod (x₂ - 1) m
            rw [hdiv, hrem1, ← hrem2, hd2] at hd1
            omega
          exact hdisj hx₁ (hx12 ▸ hx₂)
        sup_parts := by
          ext y
          rw [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_Icc]
          constructor
          · rintro ⟨_, ha, hy_mem⟩
            rw [Finset.mem_image] at ha
            rcases ha with ⟨J, hJ, rfl⟩
            rw [Finset.mem_filter] at hJ
            change y ∈ J.image (fun x ↦ (x - 1) / m + 1) at hy_mem
            rw [Finset.mem_image] at hy_mem
            rcases hy_mem with ⟨x, hx, rfl⟩
            have hx_mem := Finset.mem_Icc.mp (P.1.le hJ.1 hx)
            have hrem := hJ.2 x hx
            have hdiv := Nat.div_add_mod (x - 1) m
            have hi : i.val < m := i.isLt
            split_ifs with hir
            · refine ⟨Nat.succ_pos _, ?_⟩
              have hmul : m * ((x - 1) / m) < m * (j + 1) := by
                rw [Nat.mul_add, mul_one]
                omega
              exact (Nat.mul_lt_mul_left hm).mp hmul
            · refine ⟨Nat.succ_pos _, ?_⟩
              have hmul : m * ((x - 1) / m) < m * j := by omega
              exact (Nat.mul_lt_mul_left hm).mp hmul
          · intro hy
            set x := (y - 1) * m + i.val + 1
            have hx_eq : x = (y - 1) * m + i.val + 1 := rfl
            have hi : i.val < m := i.isLt
            have hx_mem : x ∈ Finset.Icc 1 (m * j + r) := by
              rw [Finset.mem_Icc, hx_eq]
              split_ifs at hy with hir
              · have h1 : (y - 1) * m ≤ j * m := Nat.mul_le_mul_right m (by omega)
                rw [Nat.mul_comm j m] at h1
                omega
              · rcases Nat.eq_zero_or_pos j with rfl | hj
                · omega
                · have h1 : (y - 1) * m ≤ (j - 1) * m := Nat.mul_le_mul_right m (by omega)
                  have h2 : (j - 1) * m + m = m * j := by
                    calc (j - 1) * m + m = (j - 1 + 1) * m := by ring
                      _ = j * m := by rw [Nat.sub_add_cancel hj]
                      _ = m * j := Nat.mul_comm j m
                  omega
            rcases P.1.exists_mem hx_mem with ⟨J, hJ, hxJ⟩
            have hJrem : ∀ z ∈ J, (z - 1) % m = i.val := by
              rcases P.2 J hJ with ⟨a, rfl⟩ | ⟨a, rfl⟩
              · intro z hz
                have hzx : z = x :=
                  (Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp hxJ).symm
                have hz1 : z - 1 = i.val + (y - 1) * m := by rw [hzx, hx_eq]; omega
                rw [hz1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
              · have ha_rem : (a - 1) % m = i.val := by
                  rcases mem_unitComb_iff.mp hxJ with ⟨q, _, hqx⟩
                  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (P.1.le hJ
                    (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
                  have hxa : x - 1 = (a - 1) + q * m := by omega
                  have hremx : (x - 1) % m = i.val := by
                    have hx1 : x - 1 = i.val + (y - 1) * m := by rw [hx_eq]; omega
                    rw [hx1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
                  rw [hxa, Nat.add_mul_mod_self_right] at hremx
                  exact hremx
                intro z hz
                rcases mem_unitComb_iff.mp hz with ⟨q, _, rfl⟩
                have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (P.1.le hJ
                  (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
                have hza : a + q * m - 1 = (a - 1) + q * m := by omega
                rw [hza, Nat.add_mul_mod_self_right, ha_rem]
            refine ⟨J.image (fun z ↦ (z - 1) / m + 1),
              Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, hJrem⟩, rfl⟩,
              Finset.mem_image.mpr ⟨x, hxJ, ?_⟩⟩
            have hx1 : x - 1 = i.val + (y - 1) * m := by rw [hx_eq]; omega
            rw [hx1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi]
            omega
        bot_notMem := by
          rw [Finset.mem_image]
          rintro ⟨J, hJ, hbot⟩
          rw [Finset.mem_filter] at hJ
          rw [Finset.bot_eq_empty, Finset.image_eq_empty, ← Finset.bot_eq_empty] at hbot
          exact P.1.bot_notMem (hbot ▸ hJ.1) },
    fun i K hK ↦ by
      rw [Finset.mem_image] at hK
      rcases hK with ⟨J, hJ, rfl⟩
      rw [Finset.mem_filter] at hJ
      have hJeq := residueMap_roundtrip_fwd i (fun z hz ↦ (Finset.mem_Icc.mp (P.1.le hJ.1 hz)).1)
        hJ.2
      have hJsub : J.image (fun x ↦ (x - 1) / m + 1) ⊆
          Finset.Icc 1 (if i.val < r then j + 1 else j) := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have hx_mem := Finset.mem_Icc.mp (P.1.le hJ.1 hx)
        have hxrem := hJ.2 x hx
        have hdiv := Nat.div_add_mod (x - 1) m
        have hi : i.val < m := i.isLt
        rw [Finset.mem_Icc]
        split_ifs with hir
        · refine ⟨Nat.succ_pos _, ?_⟩
          have hmul : m * ((x - 1) / m) < m * (j + 1) := by
            rw [Nat.mul_add, mul_one]
            omega
          exact (Nat.mul_lt_mul_left hm).mp hmul
        · refine ⟨Nat.succ_pos _, ?_⟩
          have hmul : m * ((x - 1) / m) < m * j := by omega
          exact (Nat.mul_lt_mul_left hm).mp hmul
      exact (residueMap_tile hm ht i _ hJsub).mpr (hJeq.symm ▸ P.2 J hJ.1)⟩
  invFun tup :=
    ⟨{ parts := Finset.univ.biUnion fun i : Fin m ↦
          (tup.1 i).parts.image fun K ↦ K.image fun y ↦ (y - 1) * m + i.val + 1
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]
         intro I₁ hI₁ I₂ hI₂ hne
         simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
           Finset.mem_image] at hI₁ hI₂
         rcases hI₁ with ⟨i₁, K₁, hK₁, rfl⟩
         rcases hI₂ with ⟨i₂, K₂, hK₂, rfl⟩
         change Disjoint _ _
         rw [Finset.disjoint_left]
         intro x hx₁ hx₂
         simp only [id_eq, Finset.mem_image] at hx₁ hx₂
         rcases hx₁ with ⟨y₁, hy₁, rfl⟩
         rcases hx₂ with ⟨y₂, hy₂, hxEq⟩
         have hi12 : i₁ = i₂ := by
           have h1 : ((y₁ - 1) * m + i₁.val) % m = i₁.val := by
             rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i₁.isLt]
           have h2 : ((y₂ - 1) * m + i₂.val) % m = i₂.val := by
             rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i₂.isLt]
           have hsub : (y₁ - 1) * m + i₁.val = (y₂ - 1) * m + i₂.val := by omega
           rw [hsub, h2] at h1
           exact Fin.ext h1.symm
         subst hi12
         have hy1_pos : 1 ≤ y₁ := (Finset.mem_Icc.mp ((tup.1 i₁).le hK₁ hy₁)).1
         have hy2_pos : 1 ≤ y₂ := (Finset.mem_Icc.mp ((tup.1 i₁).le hK₂ hy₂)).1
         have hy12 : y₁ = y₂ := by
           have hmul : (y₁ - 1) * m = (y₂ - 1) * m := by omega
           have hsub := Nat.eq_of_mul_eq_mul_right hm hmul
           omega
         have hKne : K₁ ≠ K₂ := fun h ↦ hne (congrArg _ h)
         exact Finset.disjoint_left.mp ((tup.1 i₁).disjoint hK₁ hK₂ hKne) hy₁ (hy12 ▸ hy₂)
       sup_parts := by
         ext x
         rw [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_Icc]
         constructor
         · rintro ⟨_, ha, hx_mem⟩
           rw [Finset.mem_biUnion] at ha
           rcases ha with ⟨i, _, hK_im⟩
           rw [Finset.mem_image] at hK_im
           rcases hK_im with ⟨K, hK, rfl⟩
           change x ∈ K.image (fun y ↦ (y - 1) * m + i.val + 1) at hx_mem
           rw [Finset.mem_image] at hx_mem
           rcases hx_mem with ⟨y, hy, rfl⟩
           have hy_mem := Finset.mem_Icc.mp ((tup.1 i).le hK hy)
           have hi : i.val < m := i.isLt
           split_ifs at hy_mem with hir
           · have h1 : (y - 1) * m ≤ j * m := Nat.mul_le_mul_right m (by omega)
             rw [Nat.mul_comm j m] at h1
             omega
           · rcases Nat.eq_zero_or_pos j with rfl | hj
             · omega
             · have h1 : (y - 1) * m ≤ (j - 1) * m := Nat.mul_le_mul_right m (by omega)
               have h2 : (j - 1) * m + m = m * j := by
                 calc (j - 1) * m + m = (j - 1 + 1) * m := by ring
                   _ = j * m := by rw [Nat.sub_add_cancel hj]
                   _ = m * j := Nat.mul_comm j m
               omega
         · intro hx
           set i : Fin m := ⟨(x - 1) % m, Nat.mod_lt _ hm⟩
           have hi_val : i.val = (x - 1) % m := rfl
           set y := (x - 1) / m + 1
           have hy_eq : y = (x - 1) / m + 1 := rfl
           have hdiv := Nat.div_add_mod (x - 1) m
           have hmod : (x - 1) % m < m := Nat.mod_lt _ hm
           have hy_mem : y ∈ Finset.Icc 1 (if i.val < r then j + 1 else j) := by
             rw [Finset.mem_Icc, hy_eq, hi_val]
             split_ifs with hir
             · refine ⟨Nat.succ_pos _, ?_⟩
               have hmul : m * ((x - 1) / m) < m * (j + 1) := by
                 rw [Nat.mul_add, mul_one]
                 omega
               exact (Nat.mul_lt_mul_left hm).mp hmul
             · refine ⟨Nat.succ_pos _, ?_⟩
               have hmul : m * ((x - 1) / m) < m * j := by omega
               exact (Nat.mul_lt_mul_left hm).mp hmul
           rcases (tup.1 i).exists_mem hy_mem with ⟨K, hK, hyK⟩
           refine ⟨K.image (fun z ↦ (z - 1) * m + i.val + 1),
             Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨K, hK, rfl⟩⟩,
             Finset.mem_image.mpr ⟨y, hyK, ?_⟩⟩
           rw [hy_eq, hi_val, Nat.add_sub_cancel, Nat.mul_comm ((x - 1) / m) m, hdiv]
           omega
       bot_notMem := by
         simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
           not_exists, not_and]
         intro i K hK hbot
         rw [Finset.bot_eq_empty, Finset.image_eq_empty] at hbot
         rw [← Finset.bot_eq_empty] at hbot
         exact (tup.1 i).bot_notMem (hbot ▸ hK) },
     fun I hI ↦ by
       simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hI
       rcases hI with ⟨i, K, hK, rfl⟩
       exact (residueMap_tile hm ht i K ((tup.1 i).le hK)).mp (tup.2 i K hK)⟩
  left_inv P := by
    apply Subtype.ext
    ext I
    dsimp only
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, K, ⟨J, ⟨hJ, hJrem⟩, rfl⟩, rfl⟩
      have hJeq := residueMap_roundtrip_fwd i (fun z hz ↦ (Finset.mem_Icc.mp (P.1.le hJ hz)).1)
        hJrem
      rw [hJeq]
      exact hJ
    · intro hI
      rcases P.1.nonempty_of_mem_parts hI with ⟨x₀, hx₀⟩
      set i : Fin m := ⟨(x₀ - 1) % m, Nat.mod_lt _ hm⟩
      have hIrem : ∀ x ∈ I, (x - 1) % m = i.val := by
        rcases P.2 I hI with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · intro x hx
          rw [Finset.mem_singleton] at hx hx₀
          subst hx hx₀
          rfl
        · intro x hx
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (P.1.le hI
            (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
          rcases mem_unitComb_iff.mp hx₀ with ⟨q₀, _, rfl⟩
          rcases mem_unitComb_iff.mp hx with ⟨q, _, rfl⟩
          have h1 : a + q * m - 1 = (a - 1) + q * m := by omega
          have h0 : a + q₀ * m - 1 = (a - 1) + q₀ * m := by omega
          simp only [i]
          rw [h1, h0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
      have hIeq := residueMap_roundtrip_fwd i (fun z hz ↦ (Finset.mem_Icc.mp (P.1.le hI hz)).1)
        hIrem
      exact ⟨i, I.image (fun x ↦ (x - 1) / m + 1), ⟨I, ⟨hI, hIrem⟩, rfl⟩, hIeq⟩
  right_inv tup := by
    apply Subtype.ext
    ext i K
    dsimp only
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨J, ⟨⟨i', K', hK', rfl⟩, hrem⟩, rfl⟩
      rcases (tup.1 i').nonempty_of_mem_parts hK' with ⟨y₀, hy₀⟩
      have hii' : i = i' := by
        have h1 := hrem ((y₀ - 1) * m + i'.val + 1) (Finset.mem_image_of_mem _ hy₀)
        have h2 : ((y₀ - 1) * m + i'.val) % m = i'.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i'.isLt]
        have hsub : (y₀ - 1) * m + i'.val + 1 - 1 = (y₀ - 1) * m + i'.val := by omega
        rw [hsub, h2] at h1
        exact Fin.ext h1.symm
      subst hii'
      have hKeq := residueMap_roundtrip_bwd hm i
        (fun z hz ↦ (Finset.mem_Icc.mp ((tup.1 i).le hK' hz)).1)
      rw [hKeq]
      exact hK'
    · intro hK
      have hKeq := residueMap_roundtrip_bwd hm i
        (fun z hz ↦ (Finset.mem_Icc.mp ((tup.1 i).le hK hz)).1)
      refine ⟨K.image (fun y ↦ (y - 1) * m + i.val + 1), ⟨⟨i, K, hK, rfl⟩, ?_⟩, hKeq⟩
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨y, _, rfl⟩
      have hsub : (y - 1) * m + i.val + 1 - 1 = (y - 1) * m + i.val := by omega
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem parts_combBoardTupleEquiv_apply {m t j r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hr : r ≤ m) (P : Finpartition (Finset.Icc 1 (m * j + r)))
    (hP : IsCombTiling m t (m * j + r) P) (i : Fin m) :
    ((combBoardTupleEquiv hm ht hr ⟨P, hP⟩).1 i).parts =
      ((P.parts.filter fun I ↦ ∀ x ∈ I, (x - 1) % m = i.val).image
        fun I ↦ I.image fun x ↦ (x - 1) / m + 1) := rfl

/-- The total number of `t`-ominoes across the `m`-tuple image under `combBoardTupleEquiv`
equals the number of combs in the original tiling. -/
theorem sum_combCount_combBoardTupleEquiv {m t j r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hr : r ≤ m) (P : Finpartition (Finset.Icc 1 (m * j + r)))
    (hP : IsCombTiling m t (m * j + r) P) :
    (∑ i : Fin m, combCount t ((combBoardTupleEquiv hm ht hr ⟨P, hP⟩).1 i)) = combCount t P := by
  simp only [combCount, parts_combBoardTupleEquiv_apply]
  have hcard_i : ∀ i : Fin m,
      #(((P.parts.filter fun I ↦ ∀ x ∈ I, (x - 1) % m = i.val).image
        fun I ↦ I.image fun x ↦ (x - 1) / m + 1).filter fun K ↦ #K = t) =
      #((P.parts.filter fun I ↦ #I = t).filter fun I ↦ ∀ x ∈ I, (x - 1) % m = i.val) := by
    intro i
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · have hinner :
          (P.parts.filter fun I ↦ #(I.image fun x ↦ (x - 1) / m + 1) = t) =
            P.parts.filter fun I ↦ #I = t := by
        refine Finset.filter_congr fun I hI ↦ ?_
        have hcardEq : #(I.image fun x ↦ (x - 1) / m + 1) = #I := by
          rw [Finset.card_image_of_injOn]
          intro x₁ hx₁ x₂ hx₂ hxEq
          dsimp only at hxEq
          have hx1_pos : 1 ≤ x₁ := (Finset.mem_Icc.mp (P.le hI hx₁)).1
          have hx2_pos : 1 ≤ x₂ := (Finset.mem_Icc.mp (P.le hI hx₂)).1
          have h1 := Nat.div_add_mod (x₁ - 1) m
          have h2 := Nat.div_add_mod (x₂ - 1) m
          have hdivEq : (x₁ - 1) / m = (x₂ - 1) / m := by omega
          have hrem : (x₁ - 1) % m = (x₂ - 1) % m := by
            rcases hP I hI with ⟨a, rfl⟩ | ⟨a, rfl⟩
            · simp only [Finset.mem_coe, Finset.mem_singleton] at hx₁ hx₂
              subst hx₁ hx₂
              rfl
            · have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (P.le hI
                (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
              rcases mem_unitComb_iff.mp hx₁ with ⟨q₁, _, rfl⟩
              rcases mem_unitComb_iff.mp hx₂ with ⟨q₂, _, rfl⟩
              have haq1 : a + q₁ * m - 1 = (a - 1) + q₁ * m := by omega
              have haq2 : a + q₂ * m - 1 = (a - 1) + q₂ * m := by omega
              rw [haq1, haq2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
          rw [hdivEq, hrem, h2] at h1
          omega
        rw [hcardEq]
      rw [← hinner, Finset.filter_comm]
    · intro J₁ hJ₁ J₂ hJ₂ hImEq
      simp only [Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
      dsimp only at hImEq
      ext x
      have hx_iff : ∀ J, (∀ z ∈ J, (z - 1) % m = i.val) → J ⊆ Finset.Icc 1 (m * j + r) →
          (x ∈ J ↔ (x - 1) / m + 1 ∈ J.image (fun z ↦ (z - 1) / m + 1) ∧
            1 ≤ x ∧ (x - 1) % m = i.val) := by
        intro J hJrem hJsub
        simp only [Finset.mem_image]
        constructor
        · intro hx
          exact ⟨⟨x, hx, rfl⟩, (Finset.mem_Icc.mp (hJsub hx)).1, hJrem x hx⟩
        · rintro ⟨⟨z, hz, hzEq⟩, hx1, hxrem⟩
          have hz1 : 1 ≤ z := (Finset.mem_Icc.mp (hJsub hz)).1
          have hzrem : (z - 1) % m = i.val := hJrem z hz
          have h1 := Nat.div_add_mod (z - 1) m
          have h2 := Nat.div_add_mod (x - 1) m
          have hdivEq : (z - 1) / m = (x - 1) / m := by omega
          rw [hdivEq, hzrem, ← hxrem, h2] at h1
          have hzx : z = x := by omega
          exact hzx ▸ hz
      rw [hx_iff J₁ hJ₁.1.2 (P.le hJ₁.1.1), hx_iff J₂ hJ₂.1.2 (P.le hJ₂.1.1), hImEq]
  simp_rw [hcard_i]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card ?_
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ?_⟩
    rcases P.nonempty_of_mem_parts h1.1 with ⟨x₀, hx₀⟩
    refine ⟨⟨(x₀ - 1) % m, Nat.mod_lt _ hm⟩, h1, ?_⟩
    rcases hP I h1.1 with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx hx₀
      subst hx hx₀
      rfl
    · have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (P.le h1.1
        (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
      rcases mem_unitComb_iff.mp hx₀ with ⟨q₀, _, rfl⟩
      intro x hx
      rcases mem_unitComb_iff.mp hx with ⟨q, _, rfl⟩
      have h1' : a + q * m - 1 = (a - 1) + q * m := by omega
      have h0' : a + q₀ * m - 1 = (a - 1) + q₀ * m := by omega
      dsimp only
      rw [h1', h0', Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  · intro i₁ _ i₂ _ hi12
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    simp only [Finset.mem_filter] at hI₁ hI₂
    rcases P.nonempty_of_mem_parts hI₁.1.1 with ⟨x₀, hx₀⟩
    exact hi12 (Fin.ext ((hI₁.2 x₀ hx₀).symm.trans (hI₂.2 x₀ hx₀)))

/-- Lemma 2 (`L:bij`): For `2 ≤ t`, `1 ≤ m`, `j ≥ 0`, `r ≤ m`, and `k ≥ 0`, there is a bijection
between tilings of an `(mj + r)`-board using `k` `(1, m - 1; t)`-combs (and `mj + r - kt`
squares) and ordered `m`-tuples of tilings of `r` `(j + 1)`-boards followed by `m - r` `j`-boards
using `k` `t`-ominoes in total. -/
noncomputable def combTilingEquivTuple {m t j r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hr : r ≤ m) (k : ℕ) :
    { P : Finpartition (Finset.Icc 1 (m * j + r)) //
        IsCombTiling m t (m * j + r) P ∧ combCount t P = k } ≃
      { tup : (i : Fin m) → Finpartition (Finset.Icc 1 (if i.val < r then j + 1 else j)) //
        (∀ i, IsCombTiling 1 t (if i.val < r then j + 1 else j) (tup i)) ∧
          (∑ i : Fin m, combCount t (tup i)) = k } :=
  { toFun := fun x ↦
      ⟨((combBoardTupleEquiv hm ht hr) ⟨x.1, x.2.1⟩).1,
       ((combBoardTupleEquiv hm ht hr) ⟨x.1, x.2.1⟩).2,
       (sum_combCount_combBoardTupleEquiv hm ht hr x.1 x.2.1).trans x.2.2⟩
    invFun := fun y ↦
      ⟨((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩).1,
       ((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩).2, by
         have htup_eq :
             ((combBoardTupleEquiv hm ht hr)
               ((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩)).1 = y.1 :=
           congrArg Subtype.val ((combBoardTupleEquiv hm ht hr).apply_symm_apply ⟨y.1, y.2.1⟩)
         calc combCount t ((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩).1
             = ∑ i : Fin m, combCount t
                 (((combBoardTupleEquiv hm ht hr)
                   ((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩)).1 i) :=
               (sum_combCount_combBoardTupleEquiv hm ht hr _ _).symm
           _ = ∑ i : Fin m, combCount t (y.1 i) := by
               refine Finset.sum_congr rfl fun i _ ↦ ?_
               rw [htup_eq]
           _ = k := y.2.2⟩
    left_inv := fun x ↦ Subtype.ext <|
      show ((combBoardTupleEquiv hm ht hr).symm
        ⟨((combBoardTupleEquiv hm ht hr) ⟨x.1, x.2.1⟩).1,
         ((combBoardTupleEquiv hm ht hr) ⟨x.1, x.2.1⟩).2⟩).1 = x.1 from
        congrArg Subtype.val ((combBoardTupleEquiv hm ht hr).symm_apply_apply ⟨x.1, x.2.1⟩)
    right_inv := fun y ↦ Subtype.ext <|
      show ((combBoardTupleEquiv hm ht hr)
        ⟨((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩).1,
         ((combBoardTupleEquiv hm ht hr).symm ⟨y.1, y.2.1⟩).2⟩).1 = y.1 from
        congrArg Subtype.val ((combBoardTupleEquiv hm ht hr).apply_symm_apply ⟨y.1, y.2.1⟩) }

/-- Cardinality corollary of `combTilingEquivTuple`: `ch m t (m * j + r) k` equals the convolution
sum over `m`-tuples `(k_0, ..., k_{m-1})` summing to `k` of products of `t`-omino board counts. -/
theorem ch_eq_sum_prod_omino {m t j r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hr : r ≤ m) (k : ℕ) :
    ch m t (m * j + r) k =
      ∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
        ∏ i : Fin m, ch 1 t (if i.val < r then j + 1 else j) (f i).val := by
  classical
  rw [← Nat.cast_mul, ← Nat.cast_add, ch_ofNat]
  let S : Finset (Fin m → Fin (k + 1)) :=
    (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k)
  let B : (Fin m → Fin (k + 1)) →
      Finset (∀ i : Fin m, i ∈ (Finset.univ : Finset (Fin m)) →
        Finpartition (Finset.Icc 1 (if i.val < r then j + 1 else j))) :=
    fun f ↦ (Finset.univ : Finset (Fin m)).pi fun i ↦
      boardCombTilings 1 t (if i.val < r then j + 1 else j) (f i).val
  have hbij : #(boardCombTilings m t (m * j + r) k) = #(S.biUnion B) := by
    refine Finset.card_bij
      (fun P (hP : P ∈ boardCombTilings m t (m * j + r) k) i _ ↦
        ((combBoardTupleEquiv hm ht hr) ⟨P, (mem_boardCombTilings_iff.mp hP).1⟩).1 i)
      ?_ ?_ ?_
    · intro P hP
      obtain ⟨hPtiling, hPcount⟩ := mem_boardCombTilings_iff.mp hP
      let tup := (combBoardTupleEquiv hm ht hr) ⟨P, hPtiling⟩
      have hsum : (∑ i : Fin m, combCount t (tup.1 i)) = k :=
        (sum_combCount_combBoardTupleEquiv hm ht hr P hPtiling).trans hPcount
      let f : Fin m → Fin (k + 1) := fun i ↦ ⟨combCount t (tup.1 i), Nat.lt_succ_of_le (by
        calc combCount t (tup.1 i)
            ≤ ∑ l : Fin m, combCount t (tup.1 l) :=
              Finset.single_le_sum_of_canonicallyOrdered
                (f := fun l ↦ combCount t (tup.1 l)) (Finset.mem_univ i)
          _ = k := hsum)⟩
      refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsum⟩, ?_⟩
      exact Finset.mem_pi.mpr fun i _ ↦ mem_boardCombTilings_iff.mpr ⟨tup.2 i, rfl⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      have h1 : (combBoardTupleEquiv hm ht hr) ⟨P₁, (mem_boardCombTilings_iff.mp hP₁).1⟩ =
          (combBoardTupleEquiv hm ht hr) ⟨P₂, (mem_boardCombTilings_iff.mp hP₂).1⟩ :=
        Subtype.ext (funext fun i ↦ congr_fun (congr_fun heq i) (Finset.mem_univ i))
      exact congrArg Subtype.val ((combBoardTupleEquiv hm ht hr).injective h1)
    · intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨f, hf, hgB⟩
      have hmem := Finset.mem_pi.mp hgB
      have htup : ∀ i : Fin m, IsCombTiling 1 t (if i.val < r then j + 1 else j)
          (g i (Finset.mem_univ i)) :=
        fun i ↦ (mem_boardCombTilings_iff.mp (hmem i (Finset.mem_univ i))).1
      let P := ((combBoardTupleEquiv hm ht hr).symm ⟨fun i ↦ g i (Finset.mem_univ i), htup⟩).1
      have hPtiling : IsCombTiling m t (m * j + r) P :=
        ((combBoardTupleEquiv hm ht hr).symm ⟨fun i ↦ g i (Finset.mem_univ i), htup⟩).2
      have happly : (combBoardTupleEquiv hm ht hr) ⟨P, hPtiling⟩ =
          ⟨fun i ↦ g i (Finset.mem_univ i), htup⟩ :=
        (combBoardTupleEquiv hm ht hr).apply_symm_apply _
      have hPcount : combCount t P = k := by
        calc combCount t P
            = ∑ i : Fin m, combCount t (((combBoardTupleEquiv hm ht hr) ⟨P, hPtiling⟩).1 i) :=
              (sum_combCount_combBoardTupleEquiv hm ht hr P hPtiling).symm
          _ = ∑ i : Fin m, combCount t (g i (Finset.mem_univ i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [congrArg Subtype.val happly]
          _ = ∑ i : Fin m, (f i).val :=
              Finset.sum_congr rfl fun i _ ↦
                (mem_boardCombTilings_iff.mp (hmem i (Finset.mem_univ i))).2
          _ = k := (Finset.mem_filter.mp hf).2
      refine ⟨P, mem_boardCombTilings_iff.mpr ⟨hPtiling, hPcount⟩, ?_⟩
      funext i hi
      exact congr_fun (congrArg Subtype.val happly) i
  have hdisj : (S : Set (Fin m → Fin (k + 1))).PairwiseDisjoint B := by
    intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    apply hne
    ext i
    have hc₁ := (mem_boardCombTilings_iff.mp ((Finset.mem_pi.mp hg₁) i (Finset.mem_univ i))).2
    have hc₂ := (mem_boardCombTilings_iff.mp ((Finset.mem_pi.mp hg₂) i (Finset.mem_univ i))).2
    exact hc₁.symm.trans hc₂
  rw [hbij, Finset.card_biUnion hdisj]
  have hS : S = (Finset.univ : Finset (Fin m → Fin (k + 1))).filter
      (fun f ↦ ∑ i, (f i).val = k) := by
    ext f; simp [S]
  rw [hS]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [B, Finset.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show (if i.val < r then (j : ℤ) + 1 else (j : ℤ)) =
    ((if i.val < r then j + 1 else j : ℕ) : ℤ) by split_ifs <;> simp, ch_ofNat]

end Papers.arxiv_2209_01377
