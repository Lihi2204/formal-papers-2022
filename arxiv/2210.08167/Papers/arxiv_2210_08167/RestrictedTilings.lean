module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2210_08167.CombSetEquiv

/-!
# Restricted-Overlap Tilings, Counting Bijection, and Generating Functions (`arXiv:2210.08167`)

Formalizes restricted-overlap tilings of linear $n$-boards with unit squares and combs, the
bijection between $\mathcal{Q}$-separation-free $k$-subsets of $\{1, \dots, n\}$ and
restricted-overlap tilings of an $(n + q)$-board with $k$ combs (including the $\mathcal{Q} =
\varnothing$ square-comb case), the resulting counting identities $S_n = B_{n+q}$ and $S_{n,k} =
B_{n+q,k}$, the general generating function lemma for shifted tiling recurrences, and the
characterization of overlap-free combs via arithmetic progressions $\{m, 2m, \dots, jm\}$.

## Main declarations

- **Restricted-overlap tilings and counts**: `RestrictedOverlapTiling`,
  `RestrictedOverlapTiling.numCombs`, `RestrictedOverlapTiling.allSquares`, `validCombStarts`,
  `tilingsOfBoard`, `tilingsOfBoardWithCombs`, `tilingCount`, `tilingKCount`,
  `tilingCount_of_lt_length`.
- **Counting bijection and identities**: `sepFreeSubsetsCombEquivRestrictedOverlapTiling`,
  `sepFreeKSubsetsCombEquivRestrictedOverlapTiling`,
  `sepFreeSubsetsEquivRestrictedOverlapTiling`, `sepFreeKSubsetsEquivRestrictedOverlapTiling`,
  `sepFreeSubsetsEmptyEquivRestrictedOverlapTiling`,
  `sepFreeKSubsetsEmptyEquivRestrictedOverlapTiling`, `sepFreeCount_eq_tilingCount`,
  `sepFreeKCount_eq_tilingKCount`.
- **Generating function lemma**: `generatingFunction_mul_of_recurrence`,
  `generatingFunction_eq_mul_inv_of_recurrence`, `generatingFunction_mul_of_int_recurrence`,
  `sepFreeCount_generatingFunction_mul`, `sepFreeCount_generatingFunction_eq_mul_inv`,
  `powerSeries_mk_ite_eq_sum_Icc`, `generatingFunction_mul_of_finite_support`,
  `sepFreeCount_generatingFunction_mul_of_finite_support`.
- **Uniform comb correspondence and overlap characterization**: `arithProgressSet`,
  `combOfSet_arithProgressSet_one`, `combOfSet_arithProgressSet`,
  `disjoint_comb_cells_of_omino`, `disjoint_comb_cells_of_uniform_one`,
  `exists_overlapping_tilings_of_not_arithProgressSet`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 2, lines 186–194 (restricted-overlap tilings and non-overlapping $w$-ominoes):
  `RestrictedOverlapTiling`, `disjoint_comb_cells_of_omino`.
- Section 2, lines 209–229 (Theorem 2.1, `T:bij`): `sepFreeKSubsetsEquivRestrictedOverlapTiling`,
  `sepFreeSubsetsEquivRestrictedOverlapTiling`.
- Section 2, lines 231–236 ($\mathcal{Q} = \varnothing$ square-comb case):
  `sepFreeKSubsetsEmptyEquivRestrictedOverlapTiling`, `tilingKCount_omino_one`.
- Section 2, lines 238–248 (Theorem 2.2, `T:S=B`): `tilingCount`, `tilingKCount`,
  `sepFreeCount_eq_tilingCount`, `sepFreeKCount_eq_tilingKCount`.
- Section 2, lines 250–281 (Lemma 2.3, `L:gf`, equation `e:Sgf`):
  `generatingFunction_mul_of_recurrence`, `generatingFunction_eq_mul_inv_of_recurrence`,
  `generatingFunction_mul_of_int_recurrence`, `sepFreeCount_generatingFunction_mul`,
  `sepFreeCount_generatingFunction_eq_mul_inv`.
- Section 2, lines 283–294 (`(1, m-1; j+1)`-comb correspondence and overlap characterization):
  `arithProgressSet`, `combOfSet_arithProgressSet`, `disjoint_comb_cells_of_uniform_one`,
  `exists_overlapping_tilings_of_not_arithProgressSet`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Restricted-Overlap Tilings and Board Counts -/

section RestrictedOverlapTilings

/-- A restricted-overlap tiling of an `n`-board `{1, …, n}` with ordinary unit squares and
copies of a comb `C`. Each comb is placed at its leftmost cell `x`, no tile's leftmost cell may
overlap any cell of another tile, and every cell of `{1, …, n}` is covered. -/
@[ext]
structure RestrictedOverlapTiling (C : Comb) (n : ℕ) where
  /-- Leftmost cell positions of copies of `C` on `{1, …, n}`. -/
  combStarts : Finset ℕ
  /-- Cell positions of ordinary `1 × 1` squares on `{1, …, n}`. -/
  squares : Finset ℕ
  /-- Every comb fits within `{1, …, n}`. -/
  combStarts_subset : ∀ x ∈ combStarts, 1 ≤ x ∧ x + C.length - 1 ≤ n
  /-- Every square lies in `{1, …, n}`. -/
  squares_subset : squares ⊆ Finset.Icc 1 n
  /-- No comb's leftmost cell overlaps any cell of another comb. -/
  combStarts_sepFree : IsSepFree (setOfComb C) combStarts
  /-- No square overlaps any cell of any comb. -/
  squares_disjoint_combs : ∀ j ∈ squares, ∀ x ∈ combStarts, ∀ c ∈ C.cells, j ≠ x + c
  /-- Every cell of `{1, …, n}` is covered by a square or a comb. -/
  cover : squares ∪ combStarts.biUnion (fun x ↦ C.cells.image (· + x)) = Finset.Icc 1 n

/-- Decidable equality on `RestrictedOverlapTiling C n`. -/
instance instDecidableEqRestrictedOverlapTiling (C : Comb) (n : ℕ) :
    DecidableEq (RestrictedOverlapTiling C n) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.combStarts = T₂.combStarts ∧ T₁.squares = T₂.squares)
    RestrictedOverlapTiling.ext_iff.symm

namespace RestrictedOverlapTiling

/-- Number of combs used in a restricted-overlap tiling `T`. -/
def numCombs {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) : ℕ := #T.combStarts

/-- Definitional unfolding of `RestrictedOverlapTiling.numCombs`. -/
theorem numCombs_def {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    T.numCombs = #T.combStarts := by rfl

/-- The squares of `T` are disjoint from the union of all comb cells of `T`. -/
theorem disjoint_squares_combCells {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    Disjoint T.squares (T.combStarts.biUnion (fun x ↦ C.cells.image (· + x))) := by
  rw [Finset.disjoint_left]; intro j hj hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨x, hx, hc⟩
  rcases Finset.mem_image.mp hc with ⟨c, hcC, hEq⟩
  exact T.squares_disjoint_combs j hj x hx c hcC (by omega)

/-- The square positions of `T` equal the complement of the comb cells in `{1, …, n}`. -/
theorem squares_eq_sdiff {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    T.squares = Finset.Icc 1 n \ T.combStarts.biUnion (fun x ↦ C.cells.image (· + x)) := by
  rw [← T.cover, Finset.union_sdiff_cancel_right T.disjoint_squares_combCells]

/-- Two restricted-overlap tilings of the same board with identical `combStarts` are equal. -/
theorem ext_combStarts {C : Comb} {n : ℕ} {T₁ T₂ : RestrictedOverlapTiling C n}
    (h : T₁.combStarts = T₂.combStarts) : T₁ = T₂ := by
  ext1 <;> [exact h; rw [T₁.squares_eq_sdiff, T₂.squares_eq_sdiff, h]]

/-- Every comb start position lies in `Finset.Icc 1 n`. -/
theorem combStarts_subset_Icc {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    T.combStarts ⊆ Finset.Icc 1 n := fun x hx ↦ by
  have ⟨hx1, hxn⟩ := T.combStarts_subset x hx; have := C.length_pos
  exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩

/-- The number of combs in `T` is at most the board length `n`. -/
theorem numCombs_le {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) : T.numCombs ≤ n :=
  (Finset.card_le_card T.combStarts_subset_Icc).trans (by simp)

/-- The all-square tiling of `{1, …, n}` using zero combs and `n` unit squares. -/
def allSquares (C : Comb) (n : ℕ) : RestrictedOverlapTiling C n where
  combStarts := ∅
  squares := Finset.Icc 1 n
  combStarts_subset := by simp
  squares_subset := Subset.rfl
  combStarts_sepFree := isSepFree_empty _
  squares_disjoint_combs := by simp
  cover := by simp

@[simp] theorem combStarts_allSquares (C : Comb) (n : ℕ) :
    (allSquares C n).combStarts = ∅ := by rfl
@[simp] theorem squares_allSquares (C : Comb) (n : ℕ) :
    (allSquares C n).squares = Finset.Icc 1 n := by rfl
@[simp] theorem numCombs_allSquares (C : Comb) (n : ℕ) :
    (allSquares C n).numCombs = 0 := by simp [numCombs_def]

/-- When `n < C.length`, no comb fits on `{1, …, n}`, so every tiling equals `allSquares C n`. -/
theorem eq_allSquares_of_lt_length {C : Comb} {n : ℕ} (hn : n < C.length)
    (T : RestrictedOverlapTiling C n) : T = allSquares C n := by
  apply ext_combStarts; rw [combStarts_allSquares, Finset.eq_empty_iff_forall_notMem]
  intro x hx; have := T.combStarts_subset x hx; have := C.length_pos; omega

end RestrictedOverlapTiling

/-- Finite set of valid comb-start configurations on `{1, …, n}` for comb `C`. -/
def validCombStarts (C : Comb) (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun S ↦
    (∀ x ∈ S, x + C.length - 1 ≤ n) ∧ IsSepFree (setOfComb C) S

/-- Definitional unfolding of `validCombStarts`. -/
theorem validCombStarts_def (C : Comb) (n : ℕ) :
    validCombStarts C n = (Finset.Icc 1 n).powerset.filter fun S ↦
      (∀ x ∈ S, x + C.length - 1 ≤ n) ∧ IsSepFree (setOfComb C) S := by rfl

@[simp, grind =]
theorem mem_validCombStarts {C : Comb} {n : ℕ} {S : Finset ℕ} :
    S ∈ validCombStarts C n ↔
      S ⊆ Finset.Icc 1 n ∧ (∀ x ∈ S, x + C.length - 1 ≤ n) ∧ IsSepFree (setOfComb C) S := by
  simp only [validCombStarts, Finset.mem_filter, Finset.mem_powerset]

private def tilingOfValidCombStarts (C : Comb) (n : ℕ) (S : validCombStarts C n) :
    RestrictedOverlapTiling C n where
  combStarts := S.1
  squares := Finset.Icc 1 n \ S.1.biUnion (fun x ↦ C.cells.image (· + x))
  combStarts_subset x hx := by
    rcases mem_validCombStarts.mp S.2 with ⟨hsub, hfit, -⟩
    exact ⟨(Finset.mem_Icc.mp (hsub hx)).1, hfit x hx⟩
  squares_subset := Finset.sdiff_subset
  combStarts_sepFree := (mem_validCombStarts.mp S.2).2.2
  squares_disjoint_combs j hj x hx c hc hEq := (Finset.mem_sdiff.mp hj).2
    (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨c, hc, by omega⟩⟩)
  cover := by
    rw [Finset.sdiff_union_of_subset]; intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hc⟩
    rcases Finset.mem_image.mp hc with ⟨c, hcC, rfl⟩
    rcases mem_validCombStarts.mp S.2 with ⟨hsub, hfit, -⟩
    have := (Finset.mem_Icc.mp (hsub hx)).1; have := hfit x hx
    have := C.lt_length_of_mem_cells hcC
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Canonical bijection between `RestrictedOverlapTiling C n` and `validCombStarts C n`. -/
def restrictedOverlapTilingEquivValidCombStarts (C : Comb) (n : ℕ) :
    RestrictedOverlapTiling C n ≃ validCombStarts C n where
  toFun T := ⟨T.combStarts, mem_validCombStarts.mpr
    ⟨T.combStarts_subset_Icc, fun x hx ↦ (T.combStarts_subset x hx).2, T.combStarts_sepFree⟩⟩
  invFun := tilingOfValidCombStarts C n
  left_inv _ := RestrictedOverlapTiling.ext_combStarts rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem restrictedOverlapTilingEquivValidCombStarts_apply (C : Comb) (n : ℕ)
    (T : RestrictedOverlapTiling C n) :
    (restrictedOverlapTilingEquivValidCombStarts C n T : Finset ℕ) = T.combStarts := by rfl

@[simp] theorem restrictedOverlapTilingEquivValidCombStarts_symm_combStarts (C : Comb) (n : ℕ)
    (S : validCombStarts C n) :
    ((restrictedOverlapTilingEquivValidCombStarts C n).symm S).combStarts = S.1 := by rfl

/-- `Fintype` instance on `RestrictedOverlapTiling C n`. -/
instance instFintypeRestrictedOverlapTiling (C : Comb) (n : ℕ) :
    Fintype (RestrictedOverlapTiling C n) :=
  Fintype.ofEquiv (validCombStarts C n) (restrictedOverlapTilingEquivValidCombStarts C n).symm

/-- The finite set of all restricted-overlap tilings of `{1, …, n}` with squares and `C`-combs. -/
def tilingsOfBoard (C : Comb) (n : ℕ) : Finset (RestrictedOverlapTiling C n) := Finset.univ

/-- Definitional unfolding of `tilingsOfBoard`. -/
theorem tilingsOfBoard_def (C : Comb) (n : ℕ) : tilingsOfBoard C n = Finset.univ := by rfl

@[simp] theorem mem_tilingsOfBoard {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    T ∈ tilingsOfBoard C n := Finset.mem_univ T

@[simp] theorem card_tilingsOfBoard (C : Comb) (n : ℕ) :
    #(tilingsOfBoard C n) = Fintype.card (RestrictedOverlapTiling C n) := Finset.card_univ

/-- The finite set of restricted-overlap tilings of `{1, …, n}` with `k` copies of `C`. -/
def tilingsOfBoardWithCombs (C : Comb) (n k : ℕ) : Finset (RestrictedOverlapTiling C n) :=
  (tilingsOfBoard C n).filter (fun T ↦ T.numCombs = k)

/-- Definitional unfolding of `tilingsOfBoardWithCombs`. -/
theorem tilingsOfBoardWithCombs_def (C : Comb) (n k : ℕ) :
    tilingsOfBoardWithCombs C n k =
      (tilingsOfBoard C n).filter (fun T ↦ T.numCombs = k) := by rfl

@[simp, grind =] theorem mem_tilingsOfBoardWithCombs {C : Comb} {n k : ℕ}
    {T : RestrictedOverlapTiling C n} : T ∈ tilingsOfBoardWithCombs C n k ↔ T.numCombs = k := by
  simp [tilingsOfBoardWithCombs]

theorem card_tilingsOfBoardWithCombs (C : Comb) (n k : ℕ) :
    #(tilingsOfBoardWithCombs C n k) =
      Fintype.card {T : RestrictedOverlapTiling C n // T.numCombs = k} := by
  rw [tilingsOfBoardWithCombs_def, tilingsOfBoard_def, Fintype.card_subtype]

/-- Integer-indexed count $B_n$ of restricted-overlap tilings of `{1, …, n}` with squares and
combs `C`, extended by `0` for `n < 0`. -/
def tilingCount (C : Comb) (n : ℤ) : ℕ :=
  if 0 ≤ n then #(tilingsOfBoard C n.toNat) else 0

/-- Definitional unfolding of `tilingCount`. -/
theorem tilingCount_def (C : Comb) (n : ℤ) :
    tilingCount C n = if 0 ≤ n then #(tilingsOfBoard C n.toNat) else 0 := by rfl

@[simp, grind =] theorem tilingCount_ofNat (C : Comb) (n : ℕ) :
    tilingCount C n = #(tilingsOfBoard C n) := by simp [tilingCount]

/-- `tilingCount C n` vanishes for `n < 0`. -/
theorem tilingCount_of_neg {C : Comb} {n : ℤ} (hn : n < 0) : tilingCount C n = 0 := by
  simp [tilingCount, not_le.mpr hn]

/-- For every `n < C.length`, `tilingCount C n = 1`. -/
theorem tilingCount_of_lt_length {C : Comb} {n : ℕ} (hn : n < C.length) :
    tilingCount C n = 1 := by
  rw [tilingCount_ofNat, card_tilingsOfBoard]
  let _inst : Unique (RestrictedOverlapTiling C n) :=
    { default := RestrictedOverlapTiling.allSquares C n
      uniq := RestrictedOverlapTiling.eq_allSquares_of_lt_length hn }
  exact Fintype.card_unique

/-- For every integer `n` with `0 ≤ n < C.length`, `tilingCount C n = 1`. -/
theorem tilingCount_of_nonneg_of_lt_length {C : Comb} {n : ℤ} (hn0 : 0 ≤ n) (hn : n < C.length) :
    tilingCount C n = 1 := by
  lift n to ℕ using hn0; exact tilingCount_of_lt_length (by exact_mod_cast hn)

@[simp] theorem tilingCount_zero (C : Comb) : tilingCount C 0 = 1 :=
  tilingCount_of_lt_length C.length_pos

/-- Integer-indexed count $B_{n,k}$ of restricted-overlap tilings of `{1, …, n}` using `k` copies
of `C`, extended by `0` when `n < 0` or `k < 0`. -/
def tilingKCount (C : Comb) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then #(tilingsOfBoardWithCombs C n.toNat k.toNat) else 0

/-- Definitional unfolding of `tilingKCount`. -/
theorem tilingKCount_def (C : Comb) (n k : ℤ) : tilingKCount C n k =
    if 0 ≤ n ∧ 0 ≤ k then #(tilingsOfBoardWithCombs C n.toNat k.toNat) else 0 := by rfl

@[simp, grind =] theorem tilingKCount_ofNat (C : Comb) (n k : ℕ) :
    tilingKCount C n k = #(tilingsOfBoardWithCombs C n k) := by simp [tilingKCount]

/-- `tilingKCount C n k` vanishes when `n < 0`. -/
theorem tilingKCount_of_neg_left {C : Comb} {n k : ℤ} (hn : n < 0) :
    tilingKCount C n k = 0 := by simp [tilingKCount, not_le.mpr hn]

/-- `tilingKCount C n k` vanishes when `k < 0`. -/
theorem tilingKCount_of_neg_right {C : Comb} {n k : ℤ} (hk : k < 0) :
    tilingKCount C n k = 0 := by simp [tilingKCount, not_le.mpr hk]

/-- `tilingKCount C n k` vanishes whenever `n < k`. -/
theorem tilingKCount_of_lt {C : Comb} {n k : ℤ} (h : n < k) : tilingKCount C n k = 0 := by
  rw [tilingKCount_def]; split_ifs with hnk
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro T hT; have := T.numCombs_le; have := (mem_tilingsOfBoardWithCombs.mp hT).symm; omega
  · rfl

/-- At `(n, k) = (0, 0)`, `tilingKCount C 0 0 = 1`. -/
@[simp] theorem tilingKCount_zero_zero (C : Comb) : tilingKCount C 0 0 = 1 := by
  rw [show (0 : ℤ) = (0 : ℕ) by rfl, tilingKCount_ofNat]
  have heq : tilingsOfBoardWithCombs C 0 0 = {RestrictedOverlapTiling.allSquares C 0} := by
    ext T; simp only [mem_tilingsOfBoardWithCombs, Finset.mem_singleton]
    exact ⟨fun _ ↦ RestrictedOverlapTiling.eq_allSquares_of_lt_length C.length_pos T,
      by rintro rfl; simp⟩
  rw [heq, Finset.card_singleton]

/-- For every `n ≥ 0`, `tilingKCount C n 0 = 1`. -/
theorem tilingKCount_zero_right (C : Comb) {n : ℤ} (hn : 0 ≤ n) : tilingKCount C n 0 = 1 := by
  lift n to ℕ using hn; rw [show (0 : ℤ) = (0 : ℕ) by rfl, tilingKCount_ofNat]
  have heq : tilingsOfBoardWithCombs C n 0 = {RestrictedOverlapTiling.allSquares C n} := by
    ext T; simp only [mem_tilingsOfBoardWithCombs, Finset.mem_singleton]
    exact ⟨fun h0 ↦ RestrictedOverlapTiling.ext_combStarts (by
      rw [RestrictedOverlapTiling.combStarts_allSquares, ← Finset.card_eq_zero]; exact h0),
      by rintro rfl; simp⟩
  rw [heq, Finset.card_singleton]

/-- Total tiling count decomposed by the number of combs `0 ≤ k ≤ n`. -/
theorem tilingCount_eq_sum_tilingKCount (C : Comb) (n : ℕ) :
    tilingCount C n = ∑ k ∈ Finset.range (n + 1), tilingKCount C n k := by
  simp only [tilingCount_ofNat, tilingKCount_ofNat, tilingsOfBoardWithCombs_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext T; simp only [mem_tilingsOfBoard, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨T.numCombs, Nat.lt_succ_of_le T.numCombs_le, rfl⟩
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro T h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

end RestrictedOverlapTilings

/-! ### Bijection Between Separation-Free Subsets and Restricted-Overlap Tilings -/

section TilingBijection

private lemma mem_validCombStarts_add_length_sub_one_iff (C : Comb) (n : ℕ) (S : Finset ℕ) :
    S ∈ validCombStarts C (n + (C.length - 1)) ↔ S ∈ sepFreeSubsets (setOfComb C) n := by
  have hlen : 0 < C.length := C.length_pos
  simp only [mem_validCombStarts, mem_sepFreeSubsets]
  refine ⟨fun ⟨hsub, hfit, hsep⟩ ↦ ⟨fun x hx ↦ ?_, hsep⟩,
    fun ⟨hsub, hsep⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, hsep⟩⟩
  · have hx1 := (Finset.mem_Icc.mp (hsub hx)).1; have hxn := hfit x hx
    exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  · rcases Finset.mem_Icc.mp (hsub hx) with ⟨hx1, hxn⟩; exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  · have := (Finset.mem_Icc.mp (hsub hx)).2; omega

/-- Bijection between `(setOfComb C)`-separation-free subsets of `{1, …, n}` and
restricted-overlap tilings of `{1, …, n + C.length - 1}` with squares and `C`-combs. -/
def sepFreeSubsetsCombEquivRestrictedOverlapTiling (C : Comb) (n : ℕ) :
    sepFreeSubsets (setOfComb C) n ≃ RestrictedOverlapTiling C (n + (C.length - 1)) where
  toFun S := (restrictedOverlapTilingEquivValidCombStarts C (n + (C.length - 1))).symm
    ⟨S.1, (mem_validCombStarts_add_length_sub_one_iff C n S.1).mpr S.2⟩
  invFun T := ⟨T.combStarts, (mem_validCombStarts_add_length_sub_one_iff C n T.combStarts).mp
    (restrictedOverlapTilingEquivValidCombStarts C (n + (C.length - 1)) T).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RestrictedOverlapTiling.ext_combStarts rfl

@[simp] theorem sepFreeSubsetsCombEquivRestrictedOverlapTiling_apply_combStarts (C : Comb) (n : ℕ)
    (S : sepFreeSubsets (setOfComb C) n) :
    (sepFreeSubsetsCombEquivRestrictedOverlapTiling C n S).combStarts = S.1 := by rfl

@[simp] theorem sepFreeSubsetsCombEquivRestrictedOverlapTiling_symm_apply (C : Comb) (n : ℕ)
    (T : RestrictedOverlapTiling C (n + (C.length - 1))) :
    ((sepFreeSubsetsCombEquivRestrictedOverlapTiling C n).symm T : Finset ℕ) =
      T.combStarts := by rfl

/-- Bijection between `k`-element `(setOfComb C)`-separation-free subsets of `{1, …, n}` and
restricted-overlap tilings of `{1, …, n + C.length - 1}` using `k` copies of `C`. -/
def sepFreeKSubsetsCombEquivRestrictedOverlapTiling (C : Comb) (n k : ℕ) :
    sepFreeKSubsets (setOfComb C) n k ≃
      {T : RestrictedOverlapTiling C (n + (C.length - 1)) // T.numCombs = k} where
  toFun S := ⟨sepFreeSubsetsCombEquivRestrictedOverlapTiling C n
      ⟨S.1, mem_sepFreeSubsets.mpr
        ⟨(mem_sepFreeKSubsets.mp S.2).1, (mem_sepFreeKSubsets.mp S.2).2.2⟩⟩,
    (mem_sepFreeKSubsets.mp S.2).2.1⟩
  invFun T := ⟨T.1.combStarts, mem_sepFreeKSubsets.mpr
    ⟨(mem_sepFreeSubsets.mp ((sepFreeSubsetsCombEquivRestrictedOverlapTiling C n).symm T.1).2).1,
      T.2, T.1.combStarts_sepFree⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (RestrictedOverlapTiling.ext_combStarts rfl)

private lemma mem_validCombStarts_combOfSet_iff {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (n : ℕ) (S : Finset ℕ) :
    S ∈ validCombStarts (combOfSet Q hQ hpos) (n + maxSep Q) ↔ S ∈ sepFreeSubsets Q n := by
  have h := mem_validCombStarts_add_length_sub_one_iff (combOfSet Q hQ hpos) n S
  rwa [length_combOfSet hQ hpos, Nat.add_sub_cancel, setOfComb_combOfSet hQ hpos] at h

/-- Bijection between `Q`-separation-free subsets of `{1, …, n}` and restricted-overlap tilings
of `{1, …, n + maxSep Q}` with squares and combs corresponding to `Q`. -/
def sepFreeSubsetsEquivRestrictedOverlapTiling {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (n : ℕ) :
    sepFreeSubsets Q n ≃ RestrictedOverlapTiling (combOfSet Q hQ hpos) (n + maxSep Q) where
  toFun S :=
    (restrictedOverlapTilingEquivValidCombStarts (combOfSet Q hQ hpos) (n + maxSep Q)).symm
      ⟨S.1, (mem_validCombStarts_combOfSet_iff hQ hpos n S.1).mpr S.2⟩
  invFun T := ⟨T.combStarts, (mem_validCombStarts_combOfSet_iff hQ hpos n T.combStarts).mp
    (restrictedOverlapTilingEquivValidCombStarts (combOfSet Q hQ hpos) (n + maxSep Q) T).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RestrictedOverlapTiling.ext_combStarts rfl

@[simp] theorem sepFreeSubsetsEquivRestrictedOverlapTiling_apply_combStarts {Q : Finset ℕ}
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (n : ℕ) (S : sepFreeSubsets Q n) :
    (sepFreeSubsetsEquivRestrictedOverlapTiling hQ hpos n S).combStarts = S.1 := by rfl

@[simp] theorem sepFreeSubsetsEquivRestrictedOverlapTiling_symm_apply {Q : Finset ℕ}
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (n : ℕ)
    (T : RestrictedOverlapTiling (combOfSet Q hQ hpos) (n + maxSep Q)) :
    ((sepFreeSubsetsEquivRestrictedOverlapTiling hQ hpos n).symm T : Finset ℕ) =
      T.combStarts := by rfl

/-- Bijection between `k`-element `Q`-separation-free subsets of `{1, …, n}` and
restricted-overlap tilings of `{1, …, n + maxSep Q}` using `k` combs corresponding to `Q`. -/
def sepFreeKSubsetsEquivRestrictedOverlapTiling {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (n k : ℕ) :
    sepFreeKSubsets Q n k ≃
      {T : RestrictedOverlapTiling (combOfSet Q hQ hpos) (n + maxSep Q) // T.numCombs = k} where
  toFun S := ⟨sepFreeSubsetsEquivRestrictedOverlapTiling hQ hpos n
      ⟨S.1, mem_sepFreeSubsets.mpr
        ⟨(mem_sepFreeKSubsets.mp S.2).1, (mem_sepFreeKSubsets.mp S.2).2.2⟩⟩,
    (mem_sepFreeKSubsets.mp S.2).2.1⟩
  invFun T := ⟨T.1.combStarts, mem_sepFreeKSubsets.mpr
    ⟨(mem_sepFreeSubsets.mp
        ((sepFreeSubsetsEquivRestrictedOverlapTiling hQ hpos n).symm T.1).2).1,
      T.2, by have h := T.1.combStarts_sepFree; rwa [setOfComb_combOfSet hQ hpos] at h⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (RestrictedOverlapTiling.ext_combStarts rfl)

@[simp] theorem sepFreeKSubsetsEquivRestrictedOverlapTiling_apply_combStarts {Q : Finset ℕ}
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (n k : ℕ) (S : sepFreeKSubsets Q n k) :
    (sepFreeKSubsetsEquivRestrictedOverlapTiling hQ hpos n k S).1.combStarts = S.1 := by rfl

@[simp] theorem sepFreeKSubsetsEquivRestrictedOverlapTiling_symm_apply {Q : Finset ℕ}
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (n k : ℕ)
    (T : {T : RestrictedOverlapTiling (combOfSet Q hQ hpos) (n + maxSep Q) // T.numCombs = k}) :
    ((sepFreeKSubsetsEquivRestrictedOverlapTiling hQ hpos n k).symm T : Finset ℕ) =
      T.1.combStarts := by rfl

@[simp] private lemma setOfComb_omino_one : setOfComb (Comb.omino 1 Nat.one_pos) = ∅ := by
  ext x; simp [setOfComb_def, Comb.cells_omino]

private lemma validCombStarts_omino_one_iff (n : ℕ) (S : Finset ℕ) :
    S ∈ validCombStarts (Comb.omino 1 Nat.one_pos) n ↔ S ∈ sepFreeSubsets ∅ n := by
  simp only [mem_validCombStarts, mem_sepFreeSubsets, setOfComb_omino_one, Comb.omino_length]
  exact ⟨fun ⟨hsub, _, _⟩ ↦ ⟨hsub, isSepFree_empty_left _⟩, fun ⟨hsub, _⟩ ↦
    ⟨hsub, fun x hx ↦ by have := (Finset.mem_Icc.mp (hsub hx)).2; omega, isSepFree_empty_left _⟩⟩

/-- Bijection between subsets of `{1, …, n}` (the `Q = ∅` case) and restricted-overlap tilings
of `{1, …, n}` with ordinary squares and square combs `Comb.omino 1`. -/
def sepFreeSubsetsEmptyEquivRestrictedOverlapTiling (n : ℕ) :
    sepFreeSubsets ∅ n ≃ RestrictedOverlapTiling (Comb.omino 1 Nat.one_pos) n where
  toFun S := (restrictedOverlapTilingEquivValidCombStarts (Comb.omino 1 Nat.one_pos) n).symm
    ⟨S.1, (validCombStarts_omino_one_iff n S.1).mpr S.2⟩
  invFun T := ⟨T.combStarts, (validCombStarts_omino_one_iff n T.combStarts).mp
    (restrictedOverlapTilingEquivValidCombStarts (Comb.omino 1 Nat.one_pos) n T).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RestrictedOverlapTiling.ext_combStarts rfl

/-- Bijection between `k`-subsets of `{1, …, n}` (the `Q = ∅` case) and restricted-overlap
tilings of `{1, …, n}` using `k` square combs `Comb.omino 1`. -/
def sepFreeKSubsetsEmptyEquivRestrictedOverlapTiling (n k : ℕ) :
    sepFreeKSubsets ∅ n k ≃
      {T : RestrictedOverlapTiling (Comb.omino 1 Nat.one_pos) n // T.numCombs = k} where
  toFun S := ⟨sepFreeSubsetsEmptyEquivRestrictedOverlapTiling n
      ⟨S.1, mem_sepFreeSubsets.mpr ⟨(mem_sepFreeKSubsets.mp S.2).1, isSepFree_empty_left _⟩⟩,
    by simp [sepFreeSubsetsEmptyEquivRestrictedOverlapTiling,
      RestrictedOverlapTiling.numCombs_def, (mem_sepFreeKSubsets.mp S.2).2.1]⟩
  invFun T := ⟨T.1.combStarts, mem_sepFreeKSubsets.mpr
    ⟨(mem_sepFreeSubsets.mp ((sepFreeSubsetsEmptyEquivRestrictedOverlapTiling n).symm T.1).2).1,
      T.2, isSepFree_empty_left _⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (RestrictedOverlapTiling.ext_combStarts rfl)

/-- Equality of total counts $S_n = B_{n+q}$ for any nonempty positive disallowed set `Q`. -/
theorem sepFreeCount_eq_tilingCount {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (n : ℕ) : sepFreeCount Q n = tilingCount (combOfSet Q hQ hpos) (n + maxSep Q) := by
  rw [sepFreeCount_ofNat, show (n : ℤ) + (maxSep Q : ℤ) = ((n + maxSep Q : ℕ) : ℤ) by norm_cast,
    tilingCount_ofNat, card_tilingsOfBoard]
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (sepFreeSubsetsEquivRestrictedOverlapTiling hQ hpos n)

/-- Equality of size-refined counts $S_{n,k} = B_{n+q,k}$ for any nonempty positive `Q`. -/
theorem sepFreeKCount_eq_tilingKCount {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (n : ℕ) (k : ℤ) :
    sepFreeKCount Q n k = tilingKCount (combOfSet Q hQ hpos) (n + maxSep Q) k := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hcast : (n : ℤ) + maxSep Q = ((n + maxSep Q : ℕ) : ℤ) := by norm_cast
    rw [sepFreeKCount_ofNat, hcast, tilingKCount_ofNat, card_tilingsOfBoardWithCombs]
    simpa only [Fintype.card_coe] using
      Fintype.card_congr (sepFreeKSubsetsEquivRestrictedOverlapTiling hQ hpos n k)
  · push Not at hk; rw [sepFreeKCount_of_neg_right hk, tilingKCount_of_neg_right hk]

/-- For `Q = ∅`, `tilingKCount (Comb.omino 1 _) n k = n.choose k` for all `n, k : ℕ`. -/
theorem tilingKCount_omino_one (n k : ℕ) :
    tilingKCount (Comb.omino 1 Nat.one_pos) n k = n.choose k := by
  rw [tilingKCount_ofNat, card_tilingsOfBoardWithCombs]
  have hcard := Fintype.card_congr (sepFreeKSubsetsEmptyEquivRestrictedOverlapTiling n k)
  rwa [Fintype.card_coe, card_sepFreeKSubsets_empty, eq_comm] at hcard

/-- For `Q = ∅`, `tilingCount (Comb.omino 1 _) n = 2 ^ n` for all `n : ℕ`. -/
theorem tilingCount_omino_one (n : ℕ) : tilingCount (Comb.omino 1 Nat.one_pos) n = 2 ^ n := by
  rw [tilingCount_ofNat, card_tilingsOfBoard]
  have hcard := Fintype.card_congr (sepFreeSubsetsEmptyEquivRestrictedOverlapTiling n)
  have heq : sepFreeSubsets ∅ n = (Finset.Icc 1 n).powerset := by ext S; simp
  rwa [Fintype.card_coe, heq, Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel,
    eq_comm] at hcard

/-- For `n ≤ maxSep Q`, there is a unique restricted-overlap tiling of `{1, …, n}` with squares
and `combOfSet Q hQ hpos`, so `tilingCount (combOfSet Q hQ hpos) n = 1`. -/
theorem tilingCount_combOfSet_of_le_maxSep {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {n : ℕ} (hn : n ≤ maxSep Q) :
    tilingCount (combOfSet Q hQ hpos) n = 1 :=
  tilingCount_of_lt_length (by rw [length_combOfSet hQ hpos]; omega)

end TilingBijection

/-! ### Generating Function Lemma for Shifted Tiling Recurrences -/

section GeneratingFunction

private lemma coeff_mul_one_sub_mk {R : Type*} [CommRing R] (f β : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k
        (PowerSeries.mk f * (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m))) =
      f k - ∑ m ∈ Finset.Icc 1 k, β m * f (k - m) := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, mul_comm (PowerSeries.mk f),
    PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    PowerSeries.coeff a (PowerSeries.mk fun m ↦ if m = 0 then (0 : R) else β m) *
      PowerSeries.coeff b (PowerSeries.mk f))]
  congr 1
  simp only [PowerSeries.coeff_mk, Nat.succ_eq_add_one, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), ↓reduceIte, zero_mul, zero_add]
  rw [show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  simp [hm0]

private lemma constantCoeff_one_sub_mk {R : Type*} [CommRing R] (β : ℕ → R) :
    PowerSeries.constantCoeff
      (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m)) = 1 := by
  rw [map_sub, map_one, PowerSeries.constantCoeff_mk]; simp

/-- General generating function identity (Lemma 2.3, `e:Sgf`) for arbitrary coefficient
sequences `α β : ℕ → R` over any commutative ring `R`, without finite-support assumptions. -/
theorem generatingFunction_mul_of_recurrence {R : Type*} [CommRing R]
    (q : ℕ) (B α β : ℕ → R) (hBq : ∀ n ≤ q, B n = 1)
    (hrec : ∀ n : ℕ, B n = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n, (α m * (if n = m then 1 else 0) + β m * B (n - m))) :
    PowerSeries.mk (fun n ↦ B (n + q)) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m)) =
      1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
        α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j)) := by
  ext k
  rw [coeff_mul_one_sub_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  cases k with
  | zero =>
    simp [hBq q le_rfl]
  | succ k' =>
    set k := k' + 1
    have hneq : k ≠ 0 := Nat.succ_ne_zero k'
    rw [ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim), zero_add,
      ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim), hrec (k + q),
      ite_eq_right_iff.mpr (by omega), zero_add, Finset.sum_add_distrib]
    have hα : ∑ m ∈ Finset.Icc 1 (k + q), α m * (if k + q = m then 1 else 0) = α (k + q) := by
      rw [Finset.sum_eq_single (k + q)
        (fun m _ hm ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hm h.symm).elim), mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]
      simp
    have hsplit : ∑ m ∈ Finset.Icc 1 (k + q), β m * B (k + q - m) =
        (∑ m ∈ Finset.Icc 1 k, β m * B (k - m + q)) + ∑ j ∈ Finset.Icc 1 q, β (k + j) := by
      rw [show Finset.Icc 1 (k + q) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (k + q) from by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega)]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        rw [show k + q - m = k - m + q by omega]
      · refine Finset.sum_bij' (fun m _ ↦ m - k) (fun j _ ↦ k + j)
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
            by have := (Finset.mem_Icc.mp hm).2; omega⟩)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega)
          (fun _ _ ↦ by omega)
          (fun m hm ↦ by
            have h1 := (Finset.mem_Icc.mp hm).1; have h2 := (Finset.mem_Icc.mp hm).2
            rw [show k + (m - k) = m by omega, hBq _ (by omega), mul_one])
    rw [hα, hsplit]; ring

/-- Quotient form of Lemma 2.3 (`e:Sgf`) in `PowerSeries K` for an arbitrary field `K` and
arbitrary sequences `α β : ℕ → K`. -/
theorem generatingFunction_eq_mul_inv_of_recurrence {K : Type*} [Field K]
    (q : ℕ) (B α β : ℕ → K) (hBq : ∀ n ≤ q, B n = 1)
    (hrec : ∀ n : ℕ, B n = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n, (α m * (if n = m then 1 else 0) + β m * B (n - m))) :
    PowerSeries.mk (fun n ↦ B (n + q)) =
      (1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else
        α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j))) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else β m))⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else β m)) ≠ 0 := by
    rw [constantCoeff_one_sub_mk]; exact one_ne_zero
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
    (generatingFunction_mul_of_recurrence q B α β hBq hrec)

/-- Integer-indexed form of `generatingFunction_mul_of_recurrence` for arbitrary `α β : ℕ → R`
and sequences `B : ℤ → R` satisfying the bounded recurrence up to `n.toNat` (`B (n < 0) = 0`) and
`B n = 1` on `0 ≤ n ≤ q`. -/
theorem generatingFunction_mul_of_int_recurrence {R : Type*} [CommRing R]
    (q : ℕ) (B : ℤ → R) (α β : ℕ → R) (hBq : ∀ n : ℕ, n ≤ q → B n = 1)
    (hrec : ∀ n : ℤ, B n = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n.toNat, (α m * (if n = m then 1 else 0) + β m * B (n - m))) :
    PowerSeries.mk (fun n : ℕ ↦ B ((n + q : ℕ) : ℤ)) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m)) =
      1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
        α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j)) := by
  refine generatingFunction_mul_of_recurrence q (fun n : ℕ ↦ B n) α β hBq fun n ↦ ?_
  rw [hrec (n : ℤ), Int.toNat_natCast]; congr 1
  · split_ifs with h1 h2 h2 <;> first | rfl | omega
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    congr 1
    · split_ifs with h1 h2 h2 <;> first | rfl | omega
    · rw [show ((n : ℤ) - (m : ℤ)) = ((n - m : ℕ) : ℤ) by omega]

/-- General generating function identity (Lemma 2.3, `e:Sgf`) for `sepFreeCount Q` and
`tilingCount (combOfSet Q hQ hpos)` over any commutative ring `R`, without finite-support
restrictions on `α β : ℕ → R`. -/
theorem sepFreeCount_generatingFunction_mul {R : Type*} [CommRing R]
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (α β : ℕ → R)
    (hrec : ∀ n : ℤ, (tilingCount (combOfSet Q hQ hpos) n : R) = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n.toNat, (α m * (if n = m then 1 else 0) +
        β m * (tilingCount (combOfSet Q hQ hpos) (n - m) : R))) :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : R)) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m)) =
      1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
        α (m + maxSep Q) + ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j)) := by
  have hmk : PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : R)) = PowerSeries.mk (fun n : ℕ ↦
      (tilingCount (combOfSet Q hQ hpos) ((n + maxSep Q : ℕ) : ℤ) : R)) := by
    ext n; simp only [PowerSeries.coeff_mk, sepFreeCount_eq_tilingCount hQ hpos n, Nat.cast_add]
  rw [hmk]
  exact generatingFunction_mul_of_int_recurrence (maxSep Q)
    (fun n : ℤ ↦ (tilingCount (combOfSet Q hQ hpos) n : R)) α β
    (fun n hn ↦ by rw [tilingCount_combOfSet_of_le_maxSep hQ hpos hn, Nat.cast_one]) hrec

/-- Quotient form of Lemma 2.3 (`e:Sgf`) for `sepFreeCount Q` in `PowerSeries K` over any field
`K`, for arbitrary coefficient sequences `α β : ℕ → K`. -/
theorem sepFreeCount_generatingFunction_eq_mul_inv {K : Type*} [Field K]
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (α β : ℕ → K)
    (hrec : ∀ n : ℤ, (tilingCount (combOfSet Q hQ hpos) n : K) = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n.toNat, (α m * (if n = m then 1 else 0) +
        β m * (tilingCount (combOfSet Q hQ hpos) (n - m) : K))) :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : K)) =
      (1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else
        α (m + maxSep Q) + ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j))) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else β m))⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else β m)) ≠ 0 := by
    rw [constantCoeff_one_sub_mk]; exact one_ne_zero
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
    (sepFreeCount_generatingFunction_mul hQ hpos α β hrec)

/-- Converts a formal power series supported on `1 ≤ m ≤ M` to a finite polynomial sum over
`Finset.Icc 1 M`. -/
theorem powerSeries_mk_ite_eq_sum_Icc {R : Type*} [CommRing R] (M : ℕ) (c : ℕ → R)
    (hc : ∀ m > M, c m = 0) :
    PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else c m) =
      ∑ m ∈ Finset.Icc 1 M, PowerSeries.C (c m) * PowerSeries.X ^ m := by
  ext k; rw [PowerSeries.coeff_mk, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  cases k with
  | zero =>
    simp only [↓reduceIte]
    exact (Finset.sum_eq_zero fun m hm ↦
      ite_eq_right_iff.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)).symm
  | succ k' =>
    set k := k' + 1; rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k' h).elim)]
    by_cases hkM : k ≤ M
    · rw [Finset.sum_eq_single k
        (fun m _ hm ↦ ite_eq_right_iff.mpr (fun h ↦ (hm h.symm).elim))
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨Nat.succ_pos k', hkM⟩)).elim)]
      simp
    · rw [hc k (by omega), eq_comm]
      exact Finset.sum_eq_zero fun m hm ↦
        ite_eq_right_iff.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)

/-- Finite-support polynomial specialization derived from `generatingFunction_mul_of_recurrence`.
-/
theorem generatingFunction_mul_of_finite_support {R : Type*} [CommRing R]
    (q M N : ℕ) (hMN : M ≤ N + min 1 q) (B α β : ℕ → R) (hBq : ∀ n ≤ q, B n = 1)
    (hsupp : ∀ m > M, α m = 0 ∧ β m = 0)
    (hrec : ∀ n : ℕ, B n = (if n = 0 then 1 else 0) + ∑ m ∈ Finset.Icc 1 M,
        (α m * (if n = m then 1 else 0) + β m * (if m ≤ n then B (n - m) else 0))) :
    PowerSeries.mk (fun n ↦ B (n + q)) *
        (1 - ∑ m ∈ Finset.Icc 1 M, PowerSeries.C (β m) * PowerSeries.X ^ m) =
      1 + ∑ m ∈ Finset.Icc 1 N,
        PowerSeries.C (α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j)) * PowerSeries.X ^ m := by
  have hrec' : ∀ n : ℕ, B n = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n, (α m * (if n = m then 1 else 0) + β m * B (n - m)) := by
    intro n; rw [hrec n]; congr 1
    refine Eq.trans (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left M n)) ?_)
      ((Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right M n)) ?_).symm.trans ?_)
    · intro m hm hnot
      have hmM : M < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [(hsupp m hmM).1, (hsupp m hmM).2, zero_mul, zero_mul, add_zero]
    · intro m hm hnot
      have hmn : n < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        mul_zero, mul_zero, add_zero]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_Icc.mp hm).2).elim)]
  have hgf := generatingFunction_mul_of_recurrence q B α β hBq hrec'
  have hβ : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m) =
      ∑ m ∈ Finset.Icc 1 M, PowerSeries.C (β m) * PowerSeries.X ^ m :=
    powerSeries_mk_ite_eq_sum_Icc M β fun m hm ↦ (hsupp m hm).2
  have hnum : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
      α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j)) =
      ∑ m ∈ Finset.Icc 1 N,
        PowerSeries.C (α (m + q) + ∑ j ∈ Finset.Icc 1 q, β (m + j)) * PowerSeries.X ^ m := by
    refine powerSeries_mk_ite_eq_sum_Icc N _ fun m hm ↦ ?_
    have hα0 : α (m + q) = 0 := (hsupp (m + q) (by omega)).1
    have hβ0 : ∑ j ∈ Finset.Icc 1 q, β (m + j) = 0 := Finset.sum_eq_zero fun j hj ↦
      (hsupp (m + j) (by have := (Finset.mem_Icc.mp hj).1; omega)).2
    rw [hα0, hβ0, add_zero]
  rwa [hβ, hnum] at hgf

/-- Finite-support polynomial specialization derived from
`sepFreeCount_generatingFunction_mul`. -/
theorem sepFreeCount_generatingFunction_mul_of_finite_support {R : Type*} [CommRing R]
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (M N : ℕ) (hMN : M ≤ N + 1) (α β : ℕ → R) (hsupp : ∀ m > M, α m = 0 ∧ β m = 0)
    (hrec : ∀ n : ℤ, (tilingCount (combOfSet Q hQ hpos) n : R) = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 M, (α m * (if n = m then 1 else 0) +
        β m * (tilingCount (combOfSet Q hQ hpos) (n - m) : R))) :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : R)) *
        (1 - ∑ m ∈ Finset.Icc 1 M, PowerSeries.C (β m) * PowerSeries.X ^ m) =
      1 + ∑ m ∈ Finset.Icc 1 N,
        PowerSeries.C (α (m + maxSep Q) + ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j)) *
          PowerSeries.X ^ m := by
  have hq : 1 ≤ maxSep Q := maxSep_pos hQ hpos
  have hrec' : ∀ n : ℤ, (tilingCount (combOfSet Q hQ hpos) n : R) = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n.toNat, (α m * (if n = m then 1 else 0) +
        β m * (tilingCount (combOfSet Q hQ hpos) (n - m) : R)) := by
    intro n; rw [hrec n]; congr 1
    refine Eq.trans (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left M n.toNat)) ?_)
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right M n.toNat)) ?_).symm
    · intro m hm hnot
      have hmM : M < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [(hsupp m hmM).1, (hsupp m hmM).2, zero_mul, zero_mul, add_zero]
    · intro m hm hnot
      have hmn : n.toNat < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_add,
        tilingCount_of_neg (by omega : n - (m : ℤ) < 0), Nat.cast_zero, mul_zero]
  have hgf := sepFreeCount_generatingFunction_mul hQ hpos α β hrec'
  have hβ : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else β m) =
      ∑ m ∈ Finset.Icc 1 M, PowerSeries.C (β m) * PowerSeries.X ^ m :=
    powerSeries_mk_ite_eq_sum_Icc M β fun m hm ↦ (hsupp m hm).2
  have hnum : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
      α (m + maxSep Q) + ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j)) =
      ∑ m ∈ Finset.Icc 1 N,
        PowerSeries.C (α (m + maxSep Q) + ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j)) *
          PowerSeries.X ^ m := by
    refine powerSeries_mk_ite_eq_sum_Icc N _ fun m hm ↦ ?_
    have hα0 : α (m + maxSep Q) = 0 := (hsupp (m + maxSep Q) (by omega)).1
    have hβ0 : ∑ j ∈ Finset.Icc 1 (maxSep Q), β (m + j) = 0 := Finset.sum_eq_zero fun j hj ↦
      (hsupp (m + j) (by have := (Finset.mem_Icc.mp hj).1; omega)).2
    rw [hα0, hβ0, add_zero]
  rwa [hβ, hnum] at hgf

end GeneratingFunction

/-! ### Uniform `(1, m - 1; j + 1)`-Combs and Overlap-Free Characterization -/

section UniformCombs

/-- Arithmetic progression `{m, 2m, …, jm}` of `j` consecutive positive multiples of `m`. -/
def arithProgressSet (j m : ℕ) : Finset ℕ := (Finset.Icc 1 j).image (· * m)

/-- Definitional unfolding of `arithProgressSet`. -/
theorem arithProgressSet_def (j m : ℕ) :
    arithProgressSet j m = (Finset.Icc 1 j).image (· * m) := by rfl

@[simp, grind =] theorem mem_arithProgressSet {j m x : ℕ} :
    x ∈ arithProgressSet j m ↔ ∃ i ∈ Finset.Icc 1 j, i * m = x := by simp [arithProgressSet]

/-- When `1 ≤ j` and `1 ≤ m`, `arithProgressSet j m` is nonempty and positive. -/
theorem arithProgressSet_nonempty_and_pos {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) :
    (arithProgressSet j m).Nonempty ∧ ∀ x ∈ arithProgressSet j m, 1 ≤ x :=
  ⟨⟨m, mem_arithProgressSet.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, one_mul m⟩⟩, fun _ hx ↦ by
    rcases mem_arithProgressSet.mp hx with ⟨i, hi, rfl⟩
    exact Nat.succ_le_of_lt (Nat.mul_pos (Finset.mem_Icc.mp hi).1 hm)⟩

/-- For `m = 1` and `1 ≤ j`, `arithProgressSet j 1` corresponds to `Comb.omino (j + 1) _`. -/
theorem combOfSet_arithProgressSet_one {j : ℕ} (hj : 1 ≤ j) :
    combOfSet (arithProgressSet j 1) (arithProgressSet_nonempty_and_pos hj le_rfl).1
        (arithProgressSet_nonempty_and_pos hj le_rfl).2 =
      Comb.omino (j + 1) (Nat.succ_pos j) := by
  apply Comb.cells_injective; rw [cells_combOfSet, combCells_def, Comb.cells_omino]; ext x
  simp only [Finset.mem_insert, mem_arithProgressSet, Finset.mem_Icc, mul_one, Finset.mem_range]
  exact ⟨by rintro (rfl | ⟨i, ⟨_, hij⟩, rfl⟩) <;> omega, fun hx ↦ by
    cases x with
    | zero => exact Or.inl rfl
    | succ x' => exact Or.inr ⟨x' + 1, ⟨by omega, by omega⟩, rfl⟩⟩

private lemma cells_uniform_one (g t : ℕ) (hg : 0 < g) (ht : 0 < t) :
    (Comb.uniform 1 g t Nat.one_pos hg ht).cells = (Finset.range t).image (· * (g + 1)) := by
  induction t with
  | zero => omega
  | succ t' ih => cases t' with
    | zero =>
      have hu : Comb.uniform 1 g 1 Nat.one_pos hg ht = Comb.omino 1 Nat.one_pos := by ext <;> simp
      rw [hu, Comb.cells_omino]; ext x; simp
    | succ t'' =>
      have ht' : 0 < t'' + 1 := Nat.succ_pos t''
      have hu : Comb.uniform 1 g (t'' + 2) Nat.one_pos hg ht =
          Comb.cons 1 g Nat.one_pos hg (Comb.uniform 1 g (t'' + 1) Nat.one_pos hg ht') := by
        ext <;> simp [List.replicate_succ]
      rw [hu, Comb.cells_cons, ih ht']; ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      refine ⟨?_, fun ⟨i, hi, hEq⟩ ↦ ?_⟩
      · rintro (hx1 | ⟨y, ⟨i, hi, rfl⟩, rfl⟩)
        · have : x = 0 := by omega
          subst this; exact ⟨0, Nat.succ_pos _, by simp⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, by ring⟩
      · subst hEq; cases i with
        | zero => exact Or.inl (by simp)
        | succ i' => exact Or.inr ⟨_, ⟨i', Nat.lt_of_succ_lt_succ hi, rfl⟩, by ring⟩

/-- For `2 ≤ m` and `1 ≤ j`, the disallowed set `Q = {m, 2m, …, jm}` corresponds to the
uniform `(1, m - 1; j + 1)`-comb `Comb.uniform 1 (m - 1) (j + 1) _ _ _`. -/
theorem combOfSet_arithProgressSet {j m : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) :
    combOfSet (arithProgressSet j m)
        (arithProgressSet_nonempty_and_pos hj (by omega)).1
        (arithProgressSet_nonempty_and_pos hj (by omega)).2 =
      Comb.uniform 1 (m - 1) (j + 1) Nat.one_pos (by omega) (Nat.succ_pos j) := by
  apply Comb.cells_injective; rw [cells_combOfSet, combCells_def, cells_uniform_one]; ext x
  simp only [Finset.mem_insert, mem_arithProgressSet, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, show m - 1 + 1 = m by omega]
  refine ⟨?_, fun ⟨i, hi, hEq⟩ ↦ by subst hEq; cases i with
    | zero => exact Or.inl (by simp)
    | succ i' => exact Or.inr ⟨i' + 1, ⟨by omega, by omega⟩, rfl⟩⟩
  rintro (rfl | ⟨i, ⟨_, hij⟩, rfl⟩)
  · exact ⟨0, Nat.succ_pos j, by simp⟩
  · exact ⟨i, by omega, rfl⟩

/-- No two distinct gapless `w`-ominoes can overlap in any restricted-overlap tiling. -/
theorem disjoint_comb_cells_of_omino {w : ℕ} (hw : 0 < w) {n : ℕ}
    (T : RestrictedOverlapTiling (Comb.omino w hw) n) {x y : ℕ}
    (hx : x ∈ T.combStarts) (hy : y ∈ T.combStarts) (hxy : x ≠ y) :
    Disjoint ((Comb.omino w hw).cells.image (· + x)) ((Comb.omino w hw).cells.image (· + y)) := by
  rw [Finset.disjoint_left]; intro z hzx hzy
  rcases Finset.mem_image.mp hzx with ⟨cx, hcx, rfl⟩
  rcases Finset.mem_image.mp hzy with ⟨cy, hcy, hEq⟩
  rw [Comb.cells_omino, Finset.mem_range] at hcx hcy
  have hsep := isSepFree_iff.mp T.combStarts_sepFree x hx y hy hxy
  rw [mem_setOfComb, Comb.cells_omino, Finset.mem_range] at hsep; push Not at hsep
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have := (show Int.natAbs ((x : ℤ) - y) = y - x by omega) ▸ hsep (by omega); omega
  · have := (show Int.natAbs ((x : ℤ) - y) = x - y by omega) ▸ hsep (by omega); omega

/-- In any restricted-overlap tiling using squares and a uniform `(1, g; t)`-comb, no two
distinct combs ever share a cell (no overlap occurs). -/
theorem disjoint_comb_cells_of_uniform_one {g t : ℕ} (hg : 0 < g) (ht : 0 < t) {n : ℕ}
    (T : RestrictedOverlapTiling (Comb.uniform 1 g t Nat.one_pos hg ht) n)
    {x y : ℕ} (hx : x ∈ T.combStarts) (hy : y ∈ T.combStarts) (hxy : x ≠ y) :
    Disjoint ((Comb.uniform 1 g t Nat.one_pos hg ht).cells.image (· + x))
      ((Comb.uniform 1 g t Nat.one_pos hg ht).cells.image (· + y)) := by
  rw [Finset.disjoint_left]; intro z hzx hzy
  rcases Finset.mem_image.mp hzx with ⟨_, hcx, rfl⟩
  rcases Finset.mem_image.mp hzy with ⟨_, hcy, hEq⟩
  rw [cells_uniform_one g t hg ht, Finset.mem_image] at hcx hcy
  rcases hcx with ⟨ix, hix, rfl⟩; rcases hcy with ⟨iy, hiy, rfl⟩
  rw [Finset.mem_range] at hix hiy
  have hsep := isSepFree_iff.mp T.combStarts_sepFree x hx y hy hxy
  rw [mem_setOfComb, cells_uniform_one g t hg ht, Finset.mem_image] at hsep; push Not at hsep
  have haux : ∀ {a b xa xb : ℕ}, xa ∈ T.combStarts → xb ∈ T.combStarts → xa ≠ xb →
      a < b → b < t → b * (g + 1) + xb = a * (g + 1) + xa → False := by
    intro a b xa xb hxa hxb hne hab hbt hsum
    have hs := isSepFree_iff.mp T.combStarts_sepFree xa hxa xb hxb hne
    rw [mem_setOfComb, cells_uniform_one g t hg ht, Finset.mem_image] at hs; push Not at hs
    have hltp : a * (g + 1) < b * (g + 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
    have hposd : 0 < (b - a) * (g + 1) := Nat.mul_pos (by omega) (by omega)
    have hdiff : Int.natAbs ((xa : ℤ) - xb) = (b - a) * (g + 1) := by
      have : xa - xb = b * (g + 1) - a * (g + 1) := by omega
      rw [show Int.natAbs ((xa : ℤ) - xb) = xa - xb by omega, this, ← Nat.sub_mul]
    rw [hdiff] at hs; exact hs (by omega) (b - a) (Finset.mem_range.mpr (by omega)) rfl
  rcases lt_or_gt_of_ne (show ix ≠ iy by intro h; subst h; omega) with hlt | hgt
  · exact haux hx hy hxy hlt hiy hEq
  · exact haux hy hx hxy.symm hgt hix hEq.symm

private lemma exists_overlap_pair_of_not_arithProgressSet {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hnot : ¬ ∃ j m, 1 ≤ j ∧ 1 ≤ m ∧ Q = arithProgressSet j m) :
    ∃ a ∈ Q, ∃ d : ℕ, 1 ≤ d ∧ d ∉ Q ∧ a + d ∈ Q := by
  by_contra hnone; push Not at hnone
  let m := Q.min' hQ; have hm_mem : m ∈ Q := Finset.min'_mem Q hQ
  have hm1 : 1 ≤ m := hpos m hm_mem
  have hdiv : ∀ x ∈ Q, m ∣ x := fun x hx ↦ by
    by_contra hndiv
    have hr_pos : 1 ≤ x % m := Nat.pos_of_ne_zero fun h0 ↦ hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hr_lt : x % m < m := Nat.mod_lt x hm1
    have hr_notQ : x % m ∉ Q := fun hrQ ↦ by
      have : m ≤ x % m := Finset.min'_le Q _ hrQ; omega
    have hrec : ∀ t y : ℕ, y ∈ Q → 1 ≤ y % m → y % m ∉ Q → y / m ≤ t → False := fun t ↦ by
      induction t with
      | zero =>
        intro y hy _ _ hle
        have hmy : m ≤ y := Finset.min'_le Q y hy
        have hdp : 1 ≤ y / m := Nat.div_pos hmy hm1
        omega
      | succ t' ih =>
        intro y hy hyr_pos hyr_not hle
        have hmy : m ≤ y := Finset.min'_le Q y hy
        have hdiv_pos : 1 ≤ y / m := Nat.div_pos hmy hm1
        by_cases hy1 : y / m = 1
        · have hy_eq : m + y % m = y := by
            have := Nat.div_add_mod y m; rw [hy1, mul_one] at this; exact this
          exact hnone m hm_mem (y % m) hyr_pos hyr_not (by rw [hy_eq]; exact hy)
        · have hy_ge : 2 * m ≤ y := by
            have hdm := Nat.div_add_mod y m
            have h2d : 2 ≤ y / m := by omega
            have hmul : m * 2 ≤ m * (y / m) := Nat.mul_le_mul_left m h2d
            omega
          by_cases hsub_mem : y - m ∈ Q
          · have hsub_div : (y - m) / m = y / m - 1 := by
              have h1 := Nat.add_div_right (y - m) hm1
              rw [show y - m + m = y by omega] at h1; omega
            have hsub_mod : (y - m) % m = y % m := by
              conv_rhs => rw [show y = (y - m) + m by omega, Nat.add_mod_right]
            exact ih (y - m) hsub_mem (hsub_mod ▸ hyr_pos) (hsub_mod ▸ hyr_not) (by omega)
          · exact hnone m hm_mem (y - m) (by omega) hsub_mem
              (by rw [show m + (y - m) = y by omega]; exact hy)
    exact hrec (x / m) x hx hr_pos hr_notQ le_rfl
  let j := maxSep Q / m; have hmax_mem : maxSep Q ∈ Q := maxSep_mem hQ
  have hj1 : 1 ≤ j := Nat.div_pos (Finset.min'_le Q (maxSep Q) hmax_mem) hm1
  have hj_mul : j * m = maxSep Q := Nat.div_mul_cancel (hdiv (maxSep Q) hmax_mem)
  have hQ_sub : Q ⊆ arithProgressSet j m := fun x hx ↦ by
    rcases hdiv x hx with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by
      have hx1 := hpos (m * k) hx; by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hx1
    have hkm : k * m ≤ j * m := by rw [mul_comm k m, hj_mul]; exact le_maxSep_of_mem hx
    exact mem_arithProgressSet.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_mul_le_mul_right hkm hm1⟩, mul_comm k m⟩
  have hIcc_sub : arithProgressSet j m ⊆ Q := fun x hx ↦ by
    rcases mem_arithProgressSet.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hij⟩
    have hdown : ∀ t : ℕ, t ≤ j → 1 ≤ j - t → (j - t) * m ∈ Q := fun t ↦ by
      induction t with
      | zero => intro _ _; simpa [hj_mul] using hmax_mem
      | succ t' ih =>
        intro htle hpos'; have ih' := ih (by omega) (by omega); by_contra hnot_mem
        have hstep : (j - (t' + 1)) * m + m = (j - t') * m := by
          have : j - (t' + 1) + 1 = j - t' := by omega
          calc (j - (t' + 1)) * m + m = (j - (t' + 1) + 1) * m := by ring
            _ = (j - t') * m := by rw [this]
        exact hnone m hm_mem ((j - (t' + 1)) * m) (Nat.succ_le_of_lt (Nat.mul_pos hpos' hm1))
          hnot_mem (by rw [add_comm, hstep]; exact ih')
    simpa [Nat.sub_sub_self hij] using hdown (j - i) (Nat.sub_le j i) (by omega)
  exact hnot ⟨j, m, hj1, hm1, Finset.Subset.antisymm hQ_sub hIcc_sub⟩

/-- Whenever a nonempty positive disallowed-separation set `Q` is not of the arithmetic
progression form `{m, 2m, …, jm}`, there exists a restricted-overlap tiling in which two
distinct copies of `combOfSet Q hQ hpos` share at least one occupied cell. -/
theorem exists_overlapping_tilings_of_not_arithProgressSet {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hnot : ¬ ∃ j m, 1 ≤ j ∧ 1 ≤ m ∧ Q = arithProgressSet j m) :
    ∃ (n : ℕ) (T : RestrictedOverlapTiling (combOfSet Q hQ hpos) n) (x y : ℕ),
      x ∈ T.combStarts ∧ y ∈ T.combStarts ∧ x ≠ y ∧
        ¬ Disjoint ((combOfSet Q hQ hpos).cells.image (· + x))
          ((combOfSet Q hQ hpos).cells.image (· + y)) := by
  rcases exists_overlap_pair_of_not_arithProgressSet hQ hpos hnot with ⟨a, haQ, d, hd1, hdQ, hadQ⟩
  set C := combOfSet Q hQ hpos; set n := d + C.length
  have hsep : IsSepFree (setOfComb C) {1, 1 + d} := by
    rw [setOfComb_combOfSet hQ hpos, isSepFree_iff_forall_lt]; intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | omega |
      simpa [Nat.add_sub_cancel_left] using hdQ
  have hvalid : ({1, 1 + d} : Finset ℕ) ∈ validCombStarts C n := by
    refine mem_validCombStarts.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, hsep⟩ <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have := C.length_pos
      rcases hx with rfl | rfl <;> first | exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩ | omega
  let T : RestrictedOverlapTiling C n :=
    (restrictedOverlapTilingEquivValidCombStarts C n).symm ⟨{1, 1 + d}, hvalid⟩
  refine ⟨n, T, 1, 1 + d, by simp [T], by simp [T], by omega, Finset.not_disjoint_iff.mpr
    ⟨1 + a + d, Finset.mem_image.mpr
        ⟨a + d, by rw [cells_combOfSet hQ hpos, mem_combCells]; exact Or.inr hadQ, by omega⟩,
      Finset.mem_image.mpr
        ⟨a, by rw [cells_combOfSet hQ hpos, mem_combCells]; exact Or.inr haQ, by omega⟩⟩⟩

end UniformCombs

end Papers.arxiv_2210_08167
