module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Feller, Robert Hochberg,
   "T-Tetrominos in Arithmetic Progression", arXiv:2207.00533 (v1),
   https://arxiv.org/abs/2207.00533, DOI:
   https://doi.org/10.1016/j.disc.2024.113922. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.TetrominoWalkup
public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

import Mathlib.Data.Fintype.Prod

/-!
# Core Definitions and APIs for T-Tetromino Arithmetic Progressions

Core definitions, monotonicity properties, symmetry equivalences, and extremal threshold APIs for
arithmetic progressions of T-tetrominos in exact rectangular and boundary tilings, as well as
two-dimensional monochromatic arithmetic progressions on rectangular grids.

## Main declarations

- `Papers.arxiv_2207_00533.IsTileArithProg`, `Papers.arxiv_2207_00533.HasTileArithProg`,
  `Papers.arxiv_2207_00533.HasTileArithProgOfDir`,
  `Papers.arxiv_2207_00533.HasTileArithProgD1`: arithmetic progressions of T-tetrominos in a
  `Finpartition`, directional variants, and `d1`-row-`0` horizontal progressions.
- `Papers.arxiv_2207_00533.swapRectFinpartition`,
  `Papers.arxiv_2207_00533.hasTileArithProg_swap_iff`: coordinate transposition of rectangular
  tilings and invariance of arithmetic progressions.
- `Papers.arxiv_2207_00533.TetrominoArrows`, `Papers.arxiv_2207_00533.tetrominoRamsey`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP`: the arrow relation `(h, w) → l`, the minimum forced
  height/length `T_w(l)`, and the maximum forced progression length `L(h, w)`.
- `Papers.arxiv_2207_00533.IsBoundaryTiling`: T-tetromino coverings of `B` consecutive boundary
  squares along `y = 0` in the upper half-plane `y ≥ 0`.
- `Papers.arxiv_2207_00533.HasGridMonoAP`, `Papers.arxiv_2207_00533.GridMonoArrows`,
  `Papers.arxiv_2207_00533.gridVanDerWaerdenMax`: monochromatic arithmetic progressions in
  2-colored `h × w` grids and the 2D van der Waerden threshold `L_{vdW}(h, w)`.

## Source correspondence

Formalizes the definitions from `TileRamseyNumbers.tex`
(`arXiv:2207.00533v1`):
- Section 1 (`\ref{sec-basic}` setup): tile arithmetic progressions, `(h, w) → l`, and `T_w(l)`.
- Section 2: boundary tilings.
- Section 5: `L(h, w)` and `L_{vdW}(h, w)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00533

open Combinatorics.Grid Finset

/-! ### 1. Arithmetic Progressions of T-Tetrominos -/

section TileArithProg

/-- A `Finpartition B` contains an `l`-term arithmetic progression of T-tetrominos starting at
`t₀` with nonzero step vector `v : ℤ × ℤ` if every translate `t₀.translate (i • v)` for `i < l`
belongs to `P.parts`. -/
def IsTileArithProg {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) (t₀ : Tetromino)
    (v : ℤ × ℤ) : Prop :=
  v ≠ (0, 0) ∧ ∀ i : ℕ, i < l → (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).cells ∈ P.parts

/-- Definitional unfolding of `IsTileArithProg`. -/
theorem isTileArithProg_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) (t₀ : Tetromino)
    (v : ℤ × ℤ) :
    IsTileArithProg P l t₀ v =
      (v ≠ (0, 0) ∧
        ∀ i : ℕ, i < l → (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).cells ∈ P.parts) := by
  rfl

/-- Equivalence characterization of `IsTileArithProg`. -/
theorem isTileArithProg_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ} {t₀ : Tetromino}
    {v : ℤ × ℤ} :
    IsTileArithProg P l t₀ v ↔
      v ≠ (0, 0) ∧
        ∀ i : ℕ, i < l → (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).cells ∈ P.parts := by
  rfl

/-- A `Finpartition B` contains an `l`-term arithmetic progression of T-tetrominos. -/
def HasTileArithProg {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) : Prop :=
  ∃ (t₀ : Tetromino) (v : ℤ × ℤ), IsTileArithProg P l t₀ v

/-- Definitional unfolding of `HasTileArithProg`. -/
theorem hasTileArithProg_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) :
    HasTileArithProg P l = ∃ (t₀ : Tetromino) (v : ℤ × ℤ), IsTileArithProg P l t₀ v := by
  rfl

@[simp]
theorem hasTileArithProg_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ} :
    HasTileArithProg P l ↔ ∃ (t₀ : Tetromino) (v : ℤ × ℤ), IsTileArithProg P l t₀ v := by
  rfl

/-- A `Finpartition B` contains an `l`-term arithmetic progression of T-tetrominos all having
orientation `dir`. -/
def HasTileArithProgOfDir {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ)
    (dir : TetrominoDir) : Prop :=
  ∃ (t₀ : Tetromino) (v : ℤ × ℤ), t₀.dir = dir ∧ IsTileArithProg P l t₀ v

/-- Definitional unfolding of `HasTileArithProgOfDir`. -/
theorem hasTileArithProgOfDir_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ)
    (dir : TetrominoDir) :
    HasTileArithProgOfDir P l dir =
      ∃ (t₀ : Tetromino) (v : ℤ × ℤ), t₀.dir = dir ∧ IsTileArithProg P l t₀ v := by
  rfl

@[simp]
theorem hasTileArithProgOfDir_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ}
    {dir : TetrominoDir} :
    HasTileArithProgOfDir P l dir ↔
      ∃ (t₀ : Tetromino) (v : ℤ × ℤ), t₀.dir = dir ∧ IsTileArithProg P l t₀ v := by
  rfl

/-- A `Finpartition B` contains an `l`-term horizontal arithmetic progression of downward
T-tetrominos anchored in row `y = 0` (type `d1`). -/
def HasTileArithProgD1 {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) : Prop :=
  ∃ (t₀ : Tetromino) (v : ℤ × ℤ),
    t₀.dir = .d ∧ t₀.anchor.2 = 0 ∧ v.2 = 0 ∧ IsTileArithProg P l t₀ v

/-- Definitional unfolding of `HasTileArithProgD1`. -/
theorem hasTileArithProgD1_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) (l : ℕ) :
    HasTileArithProgD1 P l =
      ∃ (t₀ : Tetromino) (v : ℤ × ℤ),
        t₀.dir = .d ∧ t₀.anchor.2 = 0 ∧ v.2 = 0 ∧ IsTileArithProg P l t₀ v := by
  rfl

@[simp]
theorem hasTileArithProgD1_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ} :
    HasTileArithProgD1 P l ↔
      ∃ (t₀ : Tetromino) (v : ℤ × ℤ),
        t₀.dir = .d ∧ t₀.anchor.2 = 0 ∧ v.2 = 0 ∧ IsTileArithProg P l t₀ v := by
  rfl

/-- The translation step of an `IsTileArithProg` is nonzero. -/
theorem IsTileArithProg.ne_zero {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ}
    {t₀ : Tetromino} {v : ℤ × ℤ} (h : IsTileArithProg P l t₀ v) : v ≠ (0, 0) :=
  h.1

/-- Each term `i < l` of an `IsTileArithProg` belongs to `P.parts`. -/
theorem IsTileArithProg.mem_parts {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ}
    {t₀ : Tetromino} {v : ℤ × ℤ} (h : IsTileArithProg P l t₀ v) {i : ℕ} (hi : i < l) :
    (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).cells ∈ P.parts :=
  h.2 i hi

/-- Truncating progression length preserves `IsTileArithProg`. -/
theorem IsTileArithProg.mono {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) {t₀ : Tetromino} {v : ℤ × ℤ} (h : IsTileArithProg P l₂ t₀ v) :
    IsTileArithProg P l₁ t₀ v :=
  ⟨h.1, fun i hi ↦ h.2 i (lt_of_lt_of_le hi hl)⟩

/-- Truncating progression length preserves `HasTileArithProg`. -/
theorem HasTileArithProg.mono {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : HasTileArithProg P l₂) : HasTileArithProg P l₁ :=
  let ⟨t₀, v, hv⟩ := h
  ⟨t₀, v, hv.mono hl⟩

/-- Truncating progression length preserves `HasTileArithProgOfDir`. -/
theorem HasTileArithProgOfDir.mono {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l₁ l₂ : ℕ}
    {dir : TetrominoDir} (hl : l₁ ≤ l₂) (h : HasTileArithProgOfDir P l₂ dir) :
    HasTileArithProgOfDir P l₁ dir :=
  let ⟨t₀, v, hd, hv⟩ := h
  ⟨t₀, v, hd, hv.mono hl⟩

/-- Truncating progression length preserves `HasTileArithProgD1`. -/
theorem HasTileArithProgD1.mono {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : HasTileArithProgD1 P l₂) : HasTileArithProgD1 P l₁ :=
  let ⟨t₀, v, hd, hy, hvy, hv⟩ := h
  ⟨t₀, v, hd, hy, hvy, hv.mono hl⟩

/-- Every `d1` arithmetic progression is an arithmetic progression of orientation `.d`. -/
theorem HasTileArithProgD1.hasTileArithProgOfDir {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    {l : ℕ} (h : HasTileArithProgD1 P l) : HasTileArithProgOfDir P l .d :=
  let ⟨t₀, v, hd, _, _, hv⟩ := h
  ⟨t₀, v, hd, hv⟩

/-- Every directional arithmetic progression is a tile arithmetic progression. -/
theorem HasTileArithProgOfDir.hasTileArithProg {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    {l : ℕ} {dir : TetrominoDir} (h : HasTileArithProgOfDir P l dir) : HasTileArithProg P l :=
  let ⟨t₀, v, _, hv⟩ := h
  ⟨t₀, v, hv⟩

/-- Every `d1` arithmetic progression is a tile arithmetic progression. -/
theorem HasTileArithProgD1.hasTileArithProg {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ}
    (h : HasTileArithProgD1 P l) : HasTileArithProg P l :=
  h.hasTileArithProgOfDir.hasTileArithProg

/-- Any `Finpartition` vacuously contains a `0`-term arithmetic progression of T-tetrominos. -/
theorem hasTileArithProg_zero {B : Finset (ℤ × ℤ)} (P : Finpartition B) : HasTileArithProg P 0 :=
  ⟨⟨.d, (0, 0)⟩, (1, 0), by decide, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Any T-tetromino tiling of a nonempty board contains a `1`-term arithmetic progression. -/
theorem hasTileArithProg_one_of_nonempty {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    (hP : P.IsTetrominoTiling) (hB : B.Nonempty) : HasTileArithProg P 1 := by
  rcases hB with ⟨p, hp⟩
  rcases P.exists_mem hp with ⟨part, hpart, _⟩
  rcases hP part hpart with ⟨t₀, rfl⟩
  refine ⟨t₀, (1, 0), by decide, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have hzero : t₀.translate ((0 : ℤ) * 1, (0 : ℤ) * 0) = t₀ := by ext <;> simp
  simpa [hzero] using hpart

/-- The length of any T-tetromino arithmetic progression in `P` is bounded by `#P.parts`. -/
theorem HasTileArithProg.card_parts_ge {B : Finset (ℤ × ℤ)} {P : Finpartition B} {l : ℕ}
    (h : HasTileArithProg P l) : l ≤ #P.parts := by
  rcases h with ⟨t₀, v, hv, hmem⟩
  let f : ℕ → Finset (ℤ × ℤ) := fun i ↦ (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).cells
  have hinj : Set.InjOn f (Finset.range l) := by
    intro i _ j _ hEq
    have ht : t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2) =
        t₀.translate ((j : ℤ) * v.1, (j : ℤ) * v.2) := Tetromino.cells_injective hEq
    have hanc := congrArg Tetromino.anchor ht
    simp only [Tetromino.translate_anchor, Prod.mk.injEq, add_right_inj] at hanc
    have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (Prod.ext h0.1 h0.2)
    rcases hv' with hv1 | hv2
    · have hi : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ hv1 hanc.1
      omega
    · have hi : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ hv2 hanc.2
      omega
  have hsub : (Finset.range l).image f ⊆ P.parts := by
    intro part hpart
    rcases Finset.mem_image.mp hpart with ⟨i, hi, rfl⟩
    exact hmem i (Finset.mem_range.mp hi)
  calc
    l = #(Finset.range l) := (Finset.card_range l).symm
    _ = #((Finset.range l).image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #P.parts := Finset.card_le_card hsub

/-- Any T-tetromino tiling `P` of `B` satisfies `#P.parts * 4 = #B`. -/
theorem card_parts_mul_four_of_isTetrominoTiling {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    (hP : P.IsTetrominoTiling) : #P.parts * 4 = #B := by
  have hsup : #(P.parts.biUnion id) = #B :=
    congrArg Finset.card ((Finset.sup_eq_biUnion P.parts id).symm.trans P.sup_parts)
  rw [← hsup, Finset.card_biUnion]
  · calc
      #P.parts * 4 = ∑ _part ∈ P.parts, 4 := by simp
      _ = ∑ part ∈ P.parts, #part := by
        refine Finset.sum_congr rfl fun part hpart ↦ ?_
        rcases hP part hpart with ⟨t, rfl⟩
        exact t.card_cells.symm
  · intro a ha b hb hab
    exact P.supIndep.pairwiseDisjoint ha hb hab

/-- Coordinate transposition of a `Finpartition (rectBoard W H)` to `rectBoard H W`. -/
def swapRectFinpartition {W H : ℕ} (P : Finpartition (rectBoard W H)) :
    Finpartition (rectBoard H W) where
  parts := P.parts.image (Finset.image Prod.swap)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    change Disjoint (A₀.image Prod.swap) (C₀.image Prod.swap)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hEq⟩
    exact hAC (by rw [P.eq_of_mem_parts hA₀ hC₀ hq₁ (Prod.swap_injective hEq.symm ▸ hq₂)])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, id_eq, mem_rectBoard]
    refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
    · rintro ⟨B', hB', hpB'⟩
      rcases Finset.mem_image.mp hB' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hpB' with ⟨⟨a, b⟩, hq, hEq⟩
      have hmem := mem_rectBoard.mp (P.subset hA hq)
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1⟩
    · have hyx : (y, x) ∈ rectBoard W H := mem_rectBoard.mpr ⟨h3, h4, h1, h2⟩
      rcases P.exists_mem hyx with ⟨A, hA, hqA⟩
      exact ⟨A.image Prod.swap, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
        Finset.mem_image.mpr ⟨(y, x), hqA, rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hAempty⟩
    exact ((P.nonempty_of_mem_parts hA).image Prod.swap).ne_empty hAempty

/-- Definitional unfolding of `swapRectFinpartition` parts. -/
theorem parts_swapRectFinpartition_def {W H : ℕ} (P : Finpartition (rectBoard W H)) :
    (swapRectFinpartition P).parts = P.parts.image (Finset.image Prod.swap) := by
  rfl

@[simp]
theorem parts_swapRectFinpartition {W H : ℕ} (P : Finpartition (rectBoard W H)) :
    (swapRectFinpartition P).parts = P.parts.image (Finset.image Prod.swap) := by
  rfl

/-- Coordinate transposition preserves T-tetromino tilings of rectangular boards. -/
theorem isTetrominoTiling_swapRectFinpartition {W H : ℕ} {P : Finpartition (rectBoard W H)}
    (hP : P.IsTetrominoTiling) : (swapRectFinpartition P).IsTetrominoTiling := by
  intro part hpart
  rw [parts_swapRectFinpartition] at hpart
  rcases Finset.mem_image.mp hpart with ⟨part₀, hpart₀, rfl⟩
  rcases hP part₀ hpart₀ with ⟨t, rfl⟩
  exact ⟨t.swap, t.cells_swap.symm⟩

/-- Membership characterization for transposed rectangular T-tetromino tilings. -/
theorem mem_swapRectFinpartition_iff {W H : ℕ} {P : Finpartition (rectBoard W H)}
    (hP : P.IsTetrominoTiling) (t : Tetromino) :
    t.swap.cells ∈ (swapRectFinpartition P).parts ↔ t.cells ∈ P.parts := by
  rw [parts_swapRectFinpartition]
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image.mpr ⟨t.cells, h, t.cells_swap.symm⟩⟩
  rcases Finset.mem_image.mp h with ⟨part₀, hpart₀, hEq⟩
  rcases hP part₀ hpart₀ with ⟨s, rfl⟩
  have hts : t.swap = s.swap := Tetromino.cells_injective (hEq.symm.trans s.cells_swap.symm)
  have hts' : t = s := by
    have := congrArg Tetromino.swap hts
    simpa using this
  rwa [hts']

/-- Transposing a rectangular `Finpartition` twice recovers the original partition. -/
@[simp]
theorem swapRectFinpartition_swapRectFinpartition {W H : ℕ}
    (P : Finpartition (rectBoard W H)) :
    swapRectFinpartition (swapRectFinpartition P) = P := by
  ext part
  simp only [parts_swapRectFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨part₁, ⟨part₀, hpart₀, rfl⟩, rfl⟩
    have himg : (part₀.image Prod.swap).image Prod.swap = part₀ := by
      ext ⟨x, y⟩
      simp
    rwa [himg]
  · intro hpart
    refine ⟨part.image Prod.swap, ⟨part, hpart, rfl⟩, ?_⟩
    ext ⟨x, y⟩
    simp

private lemma tetromino_translate_swap (t : Tetromino) (v : ℤ × ℤ) :
    (t.translate v).swap = t.swap.translate v.swap := by
  ext <;> simp

/-- Transposing a rectangular T-tetromino tiling preserves `IsTileArithProg` via `swap`. -/
theorem isTileArithProg_swapRectFinpartition_iff {w h l : ℕ} {P : Finpartition (rectBoard w h)}
    (hP : P.IsTetrominoTiling) {t₀ : Tetromino} {v : ℤ × ℤ} :
    IsTileArithProg (swapRectFinpartition P) l t₀.swap v.swap ↔ IsTileArithProg P l t₀ v := by
  have hv_iff : v.swap ≠ (0, 0) ↔ v ≠ (0, 0) := by
    constructor <;> intro h h0 <;> apply h
    · simp [h0]
    · ext
      · exact congrArg Prod.snd h0
      · exact congrArg Prod.fst h0
  rw [isTileArithProg_iff, isTileArithProg_iff, hv_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  have hstep : t₀.swap.translate ((i : ℤ) * v.swap.1, (i : ℤ) * v.swap.2) =
      (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).swap := by
    simpa [Prod.swap] using (tetromino_translate_swap t₀ ((i : ℤ) * v.1, (i : ℤ) * v.2)).symm
  rw [hstep, mem_swapRectFinpartition_iff hP]

/-- Coordinate transposition of a rectangular T-tetromino tiling preserves `HasTileArithProg`. -/
theorem hasTileArithProg_swap_iff {w h l : ℕ} {P : Finpartition (rectBoard w h)}
    (hP : P.IsTetrominoTiling) :
    HasTileArithProg (swapRectFinpartition P) l ↔ HasTileArithProg P l := by
  constructor
  · rintro ⟨t₀, v, hv⟩
    refine ⟨t₀.swap, v.swap, ?_⟩
    rw [← isTileArithProg_swapRectFinpartition_iff hP]
    simpa using hv
  · rintro ⟨t₀, v, hv⟩
    exact ⟨t₀.swap, v.swap, (isTileArithProg_swapRectFinpartition_iff hP).mpr hv⟩

end TileArithProg

/-! ### 2. Ramsey Arrows, `T_w(l)`, and `L(h, w)` -/

section TetrominoRamsey

/-- The Ramsey arrow `(h, w) → l`: every T-tetromino tiling of an `h × w` rectangle (width `w`,
height `h`, modeled by `rectBoard w h`) contains an `l`-term arithmetic progression of
T-tetrominos. -/
def TetrominoArrows (h w l : ℕ) : Prop :=
  ∀ P : Finpartition (rectBoard w h), P.IsTetrominoTiling → HasTileArithProg P l

/-- Definitional unfolding of `TetrominoArrows`. -/
theorem tetrominoArrows_def (h w l : ℕ) :
    TetrominoArrows h w l =
      ∀ P : Finpartition (rectBoard w h), P.IsTetrominoTiling → HasTileArithProg P l := by
  rfl

/-- Equivalence characterization of `TetrominoArrows`. -/
theorem tetrominoArrows_iff {h w l : ℕ} :
    TetrominoArrows h w l ↔
      ∀ P : Finpartition (rectBoard w h), P.IsTetrominoTiling → HasTileArithProg P l := by
  rfl

private lemma tetrominoArrows_swap_of {h w l : ℕ} (harr : TetrominoArrows h w l) :
    TetrominoArrows w h l := by
  intro P hP
  exact (hasTileArithProg_swap_iff hP).mp
    (harr (swapRectFinpartition P) (isTetrominoTiling_swapRectFinpartition hP))

/-- Symmetry of the Ramsey arrow `(h, w) → l ↔ (w, h) → l`. -/
theorem tetrominoArrows_swap_iff {h w l : ℕ} :
    TetrominoArrows h w l ↔ TetrominoArrows w h l :=
  ⟨tetrominoArrows_swap_of, tetrominoArrows_swap_of⟩

/-- Downward monotonicity of `TetrominoArrows` in the progression length `l`. -/
theorem TetrominoArrows.mono_length {h w l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (harr : TetrominoArrows h w l₂) : TetrominoArrows h w l₁ :=
  fun P hP ↦ (harr P hP).mono hl

/-- Every rectangular board vacuously forces a `0`-term arithmetic progression. -/
@[simp]
theorem tetrominoArrows_zero (h w : ℕ) : TetrominoArrows h w 0 :=
  fun P _ ↦ hasTileArithProg_zero P

/-- Every nonempty rectangular board forces a `1`-term arithmetic progression in any tiling. -/
theorem tetrominoArrows_one {h w : ℕ} (hh : 0 < h) (hw : 0 < w) : TetrominoArrows h w 1 := by
  intro P hP
  have hne : (rectBoard w h).Nonempty :=
    ⟨(0, 0), mem_rectBoard.mpr ⟨le_rfl, Int.natCast_pos.mpr hw, le_rfl, Int.natCast_pos.mpr hh⟩⟩
  exact hasTileArithProg_one_of_nonempty hP hne

/-- The tile Ramsey number `T_w(l)`: the least positive multiple `T` of `4` such that
`(w, T) → l`. -/
noncomputable def tetrominoRamsey (w l : ℕ) : ℕ :=
  sInf {T : ℕ | 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l}

/-- Definitional unfolding of `tetrominoRamsey`. -/
theorem tetrominoRamsey_def (w l : ℕ) :
    tetrominoRamsey w l = sInf {T : ℕ | 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l} := by
  rfl

/-- Any positive multiple `T` of `4` satisfying `(w, T) → l` upper-bounds `T_w(l)`. -/
theorem tetrominoRamsey_le {w l T : ℕ} (hT : 0 < T) (h4 : 4 ∣ T) (harr : TetrominoArrows w T l) :
    tetrominoRamsey w l ≤ T :=
  Nat.sInf_le ⟨hT, h4, harr⟩

/-- When the set of admissible thresholds for `(w, l)` is nonempty, `T_w(l)` realizes a positive
multiple of `4` with `(w, T_w(l)) → l`. -/
theorem tetrominoRamsey_spec {w l : ℕ}
    (hne : ∃ T : ℕ, 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l) :
    0 < tetrominoRamsey w l ∧ 4 ∣ tetrominoRamsey w l ∧
      TetrominoArrows w (tetrominoRamsey w l) l :=
  Nat.sInf_mem (show {T : ℕ | 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l}.Nonempty from hne)

/-- If every positive multiple `T < N` of `4` fails `(w, T) → l` and some threshold exists, then
`N ≤ T_w(l)`. -/
theorem le_tetrominoRamsey {w l N : ℕ}
    (hne : ∃ T : ℕ, 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l)
    (hno : ∀ T : ℕ, 0 < T → 4 ∣ T → T < N → ¬ TetrominoArrows w T l) :
    N ≤ tetrominoRamsey w l := by
  by_contra! hlt
  obtain ⟨hpos, h4, harr⟩ := tetrominoRamsey_spec hne
  exact hno _ hpos h4 hlt harr

/-- The extremal progression length `L(h, w)`: the supremum of `l` such that `(h, w) → l`. -/
noncomputable def tetrominoMaxAP (h w : ℕ) : ℕ :=
  sSup {l : ℕ | TetrominoArrows h w l}

/-- Definitional unfolding of `tetrominoMaxAP`. -/
theorem tetrominoMaxAP_def (h w : ℕ) :
    tetrominoMaxAP h w = sSup {l : ℕ | TetrominoArrows h w l} := by
  rfl

/-- Symmetry of the extremal length `L(h, w) = L(w, h)`. -/
theorem tetrominoMaxAP_swap (h w : ℕ) : tetrominoMaxAP h w = tetrominoMaxAP w h := by
  have hset : {l : ℕ | TetrominoArrows h w l} = {l : ℕ | TetrominoArrows w h l} :=
    Set.ext fun _ ↦ tetrominoArrows_swap_iff
  rw [tetrominoMaxAP_def, tetrominoMaxAP_def, hset]

/-- For every tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`), any forced progression length `l`
satisfies `l ≤ (h * w) / 4`. -/
theorem tetrominoArrows_le_div_four {h w l : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w)
    (harr : TetrominoArrows h w l) : l ≤ (h * w) / 4 := by
  rcases isTileableByTetromino_rectBoard_of_dvd w4 h4 with ⟨P, hP⟩
  have hle : l ≤ #P.parts := (harr P hP).card_parts_ge
  have hcard : #P.parts * 4 = w * h := by
    simpa [card_rectBoard] using card_parts_mul_four_of_isTetrominoTiling hP
  have hdiv : #P.parts = (h * w) / 4 := by
    have : #P.parts * 4 = h * w := by rw [hcard, Nat.mul_comm]
    omega
  exact hdiv ▸ hle

/-- For every tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`), `{l : ℕ | TetrominoArrows h w l}` is
bounded above by `(h * w) / 4`. -/
theorem bddAbove_tetrominoArrows {h w : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w) :
    BddAbove {l : ℕ | TetrominoArrows h w l} :=
  ⟨(h * w) / 4, fun _ hl ↦ tetrominoArrows_le_div_four h4 w4 hl⟩

/-- For every tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`), `L(h, w) ≤ (h * w) / 4`. -/
theorem tetrominoMaxAP_le_div_four {h w : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w) :
    tetrominoMaxAP h w ≤ (h * w) / 4 :=
  csSup_le ⟨0, tetrominoArrows_zero h w⟩ fun _ hl ↦ tetrominoArrows_le_div_four h4 w4 hl

/-- On a degenerate `0 × w` rectangle with `4 ∣ w`, `L(0, w) = 0`. -/
@[simp]
theorem tetrominoMaxAP_zero_left {w : ℕ} (w4 : 4 ∣ w) : tetrominoMaxAP 0 w = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using tetrominoMaxAP_le_div_four (dvd_zero 4) w4)

/-- On a degenerate `h × 0` rectangle with `4 ∣ h`, `L(h, 0) = 0`. -/
@[simp]
theorem tetrominoMaxAP_zero_right {h : ℕ} (h4 : 4 ∣ h) : tetrominoMaxAP h 0 = 0 := by
  rw [tetrominoMaxAP_swap]
  exact tetrominoMaxAP_zero_left h4

/-- On every tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`), `(h, w) → L(h, w)`. -/
theorem tetrominoArrows_tetrominoMaxAP {h w : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w) :
    TetrominoArrows h w (tetrominoMaxAP h w) :=
  Nat.sSup_mem ⟨0, tetrominoArrows_zero h w⟩ (bddAbove_tetrominoArrows h4 w4)

/-- Any forced progression length `l` on a tileable `h × w` rectangle satisfies `l ≤ L(h, w)`. -/
theorem le_tetrominoMaxAP_of_arrows {h w l : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w)
    (harr : TetrominoArrows h w l) : l ≤ tetrominoMaxAP h w :=
  le_csSup (bddAbove_tetrominoArrows h4 w4) harr

/-- On a tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`), `(h, w) → l` iff `l ≤ L(h, w)`. -/
theorem tetrominoArrows_le_tetrominoMaxAP {h w l : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w) :
    TetrominoArrows h w l ↔ l ≤ tetrominoMaxAP h w :=
  ⟨le_tetrominoMaxAP_of_arrows h4 w4,
    fun hl ↦ (tetrominoArrows_tetrominoMaxAP h4 w4).mono_length hl⟩

/-- If `¬ ((h, w) → l + 1)`, then `L(h, w) ≤ l`. -/
theorem tetrominoMaxAP_le_of_not_arrows {h w l : ℕ} (hn : ¬ TetrominoArrows h w (l + 1)) :
    tetrominoMaxAP h w ≤ l := by
  refine csSup_le ⟨0, tetrominoArrows_zero h w⟩ fun m hm ↦ ?_
  by_contra! hgt
  exact hn (hm.mono_length hgt)

/-- Exact characterization of `L(h, w)` on a tileable `h × w` rectangle (`4 ∣ h, 4 ∣ w`):
`L(h, w) = l ↔ (h, w) → l ∧ ¬ ((h, w) → l + 1)`. -/
theorem tetrominoMaxAP_eq_iff {h w l : ℕ} (h4 : 4 ∣ h) (w4 : 4 ∣ w) :
    tetrominoMaxAP h w = l ↔ TetrominoArrows h w l ∧ ¬ TetrominoArrows h w (l + 1) := by
  constructor
  · rintro rfl
    refine ⟨tetrominoArrows_tetrominoMaxAP h4 w4, fun hsucc ↦ ?_⟩
    have hle := le_tetrominoMaxAP_of_arrows h4 w4 hsucc
    omega
  · rintro ⟨hl, hnl⟩
    exact le_antisymm (tetrominoMaxAP_le_of_not_arrows hnl)
      (le_tetrominoMaxAP_of_arrows h4 w4 hl)

end TetrominoRamsey

/-! ### 3. Boundary Tilings -/

section BoundaryTilings

/-- A `Finpartition S` is a boundary tiling of length `B` if it is a T-tetromino tiling supported
in the half-plane `y ≥ 0` and covering all `B` consecutive boundary squares
`(0, 0), ..., (B - 1, 0)` along the boundary line `y = 0`. -/
def IsBoundaryTiling (B : ℕ) {S : Finset (ℤ × ℤ)} (P : Finpartition S) : Prop :=
  P.IsTetrominoTiling ∧ (∀ p ∈ S, 0 ≤ p.2) ∧ (∀ i : Fin B, ((i : ℤ), 0) ∈ S)

/-- Definitional unfolding of `IsBoundaryTiling`. -/
theorem isBoundaryTiling_def (B : ℕ) {S : Finset (ℤ × ℤ)} (P : Finpartition S) :
    IsBoundaryTiling B P =
      (P.IsTetrominoTiling ∧ (∀ p ∈ S, 0 ≤ p.2) ∧ (∀ i : Fin B, ((i : ℤ), 0) ∈ S)) := by
  rfl

/-- Equivalence characterization of `IsBoundaryTiling`. -/
theorem isBoundaryTiling_iff {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S} :
    IsBoundaryTiling B P ↔
      P.IsTetrominoTiling ∧ (∀ p ∈ S, 0 ≤ p.2) ∧ (∀ i : Fin B, ((i : ℤ), 0) ∈ S) := by
  rfl

/-- Every boundary tiling is an exact T-tetromino tiling. -/
theorem IsBoundaryTiling.isTetrominoTiling {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (h : IsBoundaryTiling B P) : P.IsTetrominoTiling :=
  h.1

/-- Every cell covered by a boundary tiling lies in the upper half-plane `0 ≤ p.2`. -/
theorem IsBoundaryTiling.nonneg_snd {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (h : IsBoundaryTiling B P) {p : ℤ × ℤ} (hp : p ∈ S) : 0 ≤ p.2 :=
  h.2.1 p hp

/-- Every boundary square `(i, 0)` for `i : Fin B` lies in the covered region of a boundary
tiling of length `B`. -/
theorem IsBoundaryTiling.mem_boundary {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (h : IsBoundaryTiling B P) (i : Fin B) : ((i : ℤ), 0) ∈ S :=
  h.2.2 i

/-- Monotonicity of boundary tilings in the covered boundary length `B`. -/
theorem isBoundaryTiling_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {S : Finset (ℤ × ℤ)}
    {P : Finpartition S} (h : IsBoundaryTiling B₂ P) : IsBoundaryTiling B₁ P :=
  ⟨h.1, h.2.1, fun i ↦ h.2.2 (Fin.castLE hB i)⟩

/-- Any T-tetromino tiling of `rectBoard W H` with `B ≤ W` and `1 ≤ H` restricts to a boundary
tiling of `[0, B) × {0}`. -/
theorem IsTetrominoTiling.isBoundaryTiling {B W H : ℕ} (hBW : B ≤ W) (hH : 1 ≤ H)
    {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling) : IsBoundaryTiling B P := by
  refine ⟨hP, fun p hp ↦ (mem_rectBoard.mp hp).2.2.1, fun i ↦ ?_⟩
  exact mem_rectBoard.mpr ⟨Int.natCast_nonneg i, by omega, le_rfl, by omega⟩

end BoundaryTilings

/-! ### 4. Two-Dimensional Grid Monochromatic APs and `L_{vdW}(h, w)` -/

section GridVanDerWaerden

/-- A 2-coloring `c : Fin h × Fin w → Fin 2` of an `h × w` rectangular grid contains a
monochromatic `l`-term arithmetic progression if there exist a color `col : Fin 2`, starting
coordinates `(x₀, y₀) : ℤ × ℤ`, and nonzero step `(dx, dy) ≠ (0, 0)` such that all `l` points
`(x₀ + i * dx, y₀ + i * dy)` (`i < l`) lie in `[0, h) × [0, w)` and have color `col`. -/
def HasGridMonoAP (h w l : ℕ) (c : Fin h × Fin w → Fin 2) : Prop :=
  ∃ (col : Fin 2) (x₀ y₀ dx dy : ℤ), (dx, dy) ≠ (0, 0) ∧
    ∀ i : ℕ, i < l →
      ∃ (hx : 0 ≤ x₀ + (i : ℤ) * dx ∧ x₀ + (i : ℤ) * dx < h)
        (hy : 0 ≤ y₀ + (i : ℤ) * dy ∧ y₀ + (i : ℤ) * dy < w),
        c (⟨(x₀ + (i : ℤ) * dx).toNat, by omega⟩,
           ⟨(y₀ + (i : ℤ) * dy).toNat, by omega⟩) = col

/-- Definitional unfolding of `HasGridMonoAP`. -/
theorem hasGridMonoAP_def (h w l : ℕ) (c : Fin h × Fin w → Fin 2) :
    HasGridMonoAP h w l c =
      ∃ (col : Fin 2) (x₀ y₀ dx dy : ℤ), (dx, dy) ≠ (0, 0) ∧
        ∀ i : ℕ, i < l →
          ∃ (hx : 0 ≤ x₀ + (i : ℤ) * dx ∧ x₀ + (i : ℤ) * dx < h)
            (hy : 0 ≤ y₀ + (i : ℤ) * dy ∧ y₀ + (i : ℤ) * dy < w),
            c (⟨(x₀ + (i : ℤ) * dx).toNat, by omega⟩,
               ⟨(y₀ + (i : ℤ) * dy).toNat, by omega⟩) = col := by
  rfl

/-- Equivalence characterization of `HasGridMonoAP`. -/
theorem hasGridMonoAP_iff {h w l : ℕ} {c : Fin h × Fin w → Fin 2} :
    HasGridMonoAP h w l c ↔
      ∃ (col : Fin 2) (x₀ y₀ dx dy : ℤ), (dx, dy) ≠ (0, 0) ∧
        ∀ i : ℕ, i < l →
          ∃ (hx : 0 ≤ x₀ + (i : ℤ) * dx ∧ x₀ + (i : ℤ) * dx < h)
            (hy : 0 ≤ y₀ + (i : ℤ) * dy ∧ y₀ + (i : ℤ) * dy < w),
            c (⟨(x₀ + (i : ℤ) * dx).toNat, by omega⟩,
               ⟨(y₀ + (i : ℤ) * dy).toNat, by omega⟩) = col := by
  rfl

/-- Every 2-coloring of an `h × w` grid contains a monochromatic `l`-term arithmetic
progression. -/
def GridMonoArrows (h w l : ℕ) : Prop :=
  ∀ c : Fin h × Fin w → Fin 2, HasGridMonoAP h w l c

/-- Definitional unfolding of `GridMonoArrows`. -/
theorem gridMonoArrows_def (h w l : ℕ) :
    GridMonoArrows h w l = ∀ c : Fin h × Fin w → Fin 2, HasGridMonoAP h w l c := by
  rfl

@[simp]
theorem gridMonoArrows_iff {h w l : ℕ} :
    GridMonoArrows h w l ↔ ∀ c : Fin h × Fin w → Fin 2, HasGridMonoAP h w l c := by
  rfl

/-- The 2D grid van der Waerden threshold `L_{vdW}(h, w)`: the greatest `l` such that every
2-coloring of an `h × w` grid contains a monochromatic `l`-term arithmetic progression. -/
noncomputable def gridVanDerWaerdenMax (h w : ℕ) : ℕ :=
  sSup {l : ℕ | GridMonoArrows h w l}

/-- Definitional unfolding of `gridVanDerWaerdenMax`. -/
theorem gridVanDerWaerdenMax_def (h w : ℕ) :
    gridVanDerWaerdenMax h w = sSup {l : ℕ | GridMonoArrows h w l} := by
  rfl

/-- Downward monotonicity of `HasGridMonoAP` in the progression length `l`. -/
theorem HasGridMonoAP.mono_length {h w l₁ l₂ : ℕ} {c : Fin h × Fin w → Fin 2}
    (hl : l₁ ≤ l₂) (hAP : HasGridMonoAP h w l₂ c) : HasGridMonoAP h w l₁ c :=
  let ⟨col, x₀, y₀, dx, dy, hne, hmem⟩ := hAP
  ⟨col, x₀, y₀, dx, dy, hne, fun i hi ↦ hmem i (lt_of_lt_of_le hi hl)⟩

/-- Downward monotonicity of `GridMonoArrows` in the progression length `l`. -/
theorem GridMonoArrows.mono_length {h w l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (harr : GridMonoArrows h w l₂) : GridMonoArrows h w l₁ :=
  fun c ↦ (harr c).mono_length hl

/-- Every 2-coloring of an `h × w` grid vacuously contains a `0`-term monochromatic AP. -/
@[simp]
theorem hasGridMonoAP_zero (h w : ℕ) (c : Fin h × Fin w → Fin 2) : HasGridMonoAP h w 0 c :=
  ⟨0, 0, 0, 1, 0, by decide, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Every `h × w` grid coloring vacuously contains a `0`-term monochromatic AP. -/
theorem gridMonoArrows_zero (h w : ℕ) : GridMonoArrows h w 0 :=
  hasGridMonoAP_zero h w

/-- Every nonempty `h × w` grid coloring contains a `1`-term monochromatic AP. -/
theorem gridMonoArrows_one {h w : ℕ} (hh : 0 < h) (hw : 0 < w) : GridMonoArrows h w 1 := by
  intro c
  refine ⟨c (⟨0, hh⟩, ⟨0, hw⟩), 0, 0, 1, 0, by decide, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  refine ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩, ?_⟩
  simp

/-- The length of any monochromatic AP in an `h × w` grid is bounded by `h * w`. -/
theorem HasGridMonoAP.le_mul {h w l : ℕ} {c : Fin h × Fin w → Fin 2}
    (hAP : HasGridMonoAP h w l c) : l ≤ h * w := by
  rcases hAP with ⟨_, x₀, y₀, dx, dy, hne, hmem⟩
  let g : Fin l → Fin h × Fin w := fun i ↦
    (⟨(x₀ + (i.1 : ℤ) * dx).toNat, by have := (hmem i.1 i.2).choose; omega⟩,
     ⟨(y₀ + (i.1 : ℤ) * dy).toNat, by have := (hmem i.1 i.2).choose_spec.choose; omega⟩)
  have hg : Function.Injective g := by
    intro i j hEq
    have hx₁ := (hmem i.1 i.2).choose
    have hy₁ := (hmem i.1 i.2).choose_spec.choose
    have hx₂ := (hmem j.1 j.2).choose
    have hy₂ := (hmem j.1 j.2).choose_spec.choose
    have hfst := congrArg (fun p : Fin h × Fin w ↦ (p.1.1 : ℤ)) hEq
    have hsnd := congrArg (fun p : Fin h × Fin w ↦ (p.2.1 : ℤ)) hEq
    dsimp [g] at hfst hsnd
    rw [Int.toNat_of_nonneg hx₁.1, Int.toNat_of_nonneg hx₂.1] at hfst
    rw [Int.toNat_of_nonneg hy₁.1, Int.toNat_of_nonneg hy₂.1] at hsnd
    have hdx : (i.1 : ℤ) * dx = (j.1 : ℤ) * dx := by omega
    have hdy : (i.1 : ℤ) * dy = (j.1 : ℤ) * dy := by omega
    have hne' : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (Prod.ext h0.1 h0.2)
    rcases hne' with hdx0 | hdy0
    · exact Fin.ext (by have := mul_right_cancel₀ hdx0 hdx; omega)
    · exact Fin.ext (by have := mul_right_cancel₀ hdy0 hdy; omega)
  simpa using Fintype.card_le_of_injective g hg

/-- Any forced grid AP length on `h × w` is bounded above by `h * w`. -/
theorem GridMonoArrows.le_mul {h w l : ℕ} (harr : GridMonoArrows h w l) : l ≤ h * w :=
  (harr fun _ ↦ 0).le_mul

private lemma hasGridMonoAP_swap_of {h w l : ℕ} {c : Fin w × Fin h → Fin 2}
    (hAP : HasGridMonoAP h w l (c ∘ Prod.swap)) : HasGridMonoAP w h l c := by
  rcases hAP with ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  have hne' : (dy, dx) ≠ (0, 0) := by
    intro h0
    exact hne (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
  refine ⟨col, y₀, x₀, dy, dx, hne', fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hc⟩ := hmem i hi
  exact ⟨hy, hx, hc⟩

/-- Coordinate transposition preserves monochromatic APs in 2-colored grids. -/
theorem hasGridMonoAP_swap_iff {h w l : ℕ} {c : Fin w × Fin h → Fin 2} :
    HasGridMonoAP h w l (c ∘ Prod.swap) ↔ HasGridMonoAP w h l c := by
  refine ⟨hasGridMonoAP_swap_of, fun hAP ↦ hasGridMonoAP_swap_of ?_⟩
  have hcomp : (c ∘ Prod.swap) ∘ Prod.swap = c := by ext ⟨x, y⟩; rfl
  rwa [hcomp]

/-- Symmetry of the 2D grid Ramsey arrow: `GridMonoArrows h w l ↔ GridMonoArrows w h l`. -/
theorem gridMonoArrows_swap_iff {h w l : ℕ} :
    GridMonoArrows h w l ↔ GridMonoArrows w h l :=
  ⟨fun h c ↦ hasGridMonoAP_swap_iff.mp (h (c ∘ Prod.swap)),
    fun h c ↦ hasGridMonoAP_swap_iff.mp (h (c ∘ Prod.swap))⟩

/-- Grid-size monotonicity of `GridMonoArrows`. -/
theorem gridMonoArrows_mono_grid {h₁ w₁ h₂ w₂ l : ℕ} (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂)
    (harr : GridMonoArrows h₁ w₁ l) : GridMonoArrows h₂ w₂ l := by
  intro c
  rcases harr (fun p ↦ c (Fin.castLE hh p.1, Fin.castLE hw p.2)) with
    ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  refine ⟨col, x₀, y₀, dx, dy, hne, fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hc⟩ := hmem i hi
  exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 (by exact_mod_cast hh)⟩,
    ⟨hy.1, lt_of_lt_of_le hy.2 (by exact_mod_cast hw)⟩, hc⟩

/-- Symmetry of `L_{vdW}(h, w) = L_{vdW}(w, h)`. -/
theorem gridVanDerWaerdenMax_swap (h w : ℕ) :
    gridVanDerWaerdenMax h w = gridVanDerWaerdenMax w h := by
  have hset : {l : ℕ | GridMonoArrows h w l} = {l : ℕ | GridMonoArrows w h l} :=
    Set.ext fun _ ↦ gridMonoArrows_swap_iff
  rw [gridVanDerWaerdenMax_def, gridVanDerWaerdenMax_def, hset]

/-- The set `{l : ℕ | GridMonoArrows h w l}` is bounded above by `h * w`. -/
theorem bddAbove_gridMonoArrows (h w : ℕ) : BddAbove {l : ℕ | GridMonoArrows h w l} :=
  ⟨h * w, fun _ hl ↦ hl.le_mul⟩

/-- On any `h × w` grid, `L_{vdW}(h, w) ≤ h * w`. -/
theorem gridVanDerWaerdenMax_le_mul (h w : ℕ) : gridVanDerWaerdenMax h w ≤ h * w :=
  csSup_le ⟨0, gridMonoArrows_zero h w⟩ fun _ hl ↦ hl.le_mul

/-- Attainment of `L_{vdW}(h, w)`: every 2-coloring of an `h × w` grid contains a monochromatic AP
of length `L_{vdW}(h, w)`. -/
theorem gridMonoArrows_gridVanDerWaerdenMax (h w : ℕ) :
    GridMonoArrows h w (gridVanDerWaerdenMax h w) :=
  Nat.sSup_mem ⟨0, gridMonoArrows_zero h w⟩ (bddAbove_gridMonoArrows h w)

/-- Any forced grid AP length `l` upper-bounds `L_{vdW}(h, w)` from below (`l ≤ L_{vdW}(h, w)`). -/
theorem le_gridVanDerWaerdenMax_of_arrows {h w l : ℕ} (harr : GridMonoArrows h w l) :
    l ≤ gridVanDerWaerdenMax h w :=
  le_csSup (bddAbove_gridMonoArrows h w) harr

/-- If some 2-coloring of `h × w` avoids monochromatic `(l + 1)`-term APs, then
`L_{vdW}(h, w) ≤ l`. -/
theorem gridVanDerWaerdenMax_le_of_not_arrows {h w l : ℕ} (hn : ¬ GridMonoArrows h w (l + 1)) :
    gridVanDerWaerdenMax h w ≤ l := by
  refine csSup_le ⟨0, gridMonoArrows_zero h w⟩ fun m hm ↦ ?_
  by_contra! hgt
  exact hn (hm.mono_length hgt)

/-- Grid-size monotonicity of `L_{vdW}(h, w)`: if `h₁ ≤ h₂` and `w₁ ≤ w₂`, then
`L_{vdW}(h₁, w₁) ≤ L_{vdW}(h₂, w₂)`. -/
theorem gridVanDerWaerdenMax_mono {h₁ w₁ h₂ w₂ : ℕ} (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂) :
    gridVanDerWaerdenMax h₁ w₁ ≤ gridVanDerWaerdenMax h₂ w₂ :=
  le_gridVanDerWaerdenMax_of_arrows
    (gridMonoArrows_mono_grid hh hw (gridMonoArrows_gridVanDerWaerdenMax h₁ w₁))

/-- Exact characterization of `L_{vdW}(h, w)`:
`L_{vdW}(h, w) = l ↔ GridMonoArrows h w l ∧ ¬ GridMonoArrows h w (l + 1)`. -/
theorem gridVanDerWaerdenMax_eq_iff {h w l : ℕ} :
    gridVanDerWaerdenMax h w = l ↔ GridMonoArrows h w l ∧ ¬ GridMonoArrows h w (l + 1) := by
  constructor
  · rintro rfl
    refine ⟨gridMonoArrows_gridVanDerWaerdenMax h w, fun hsucc ↦ ?_⟩
    have hle := le_gridVanDerWaerdenMax_of_arrows hsucc
    omega
  · rintro ⟨hl, hnl⟩
    exact le_antisymm (gridVanDerWaerdenMax_le_of_not_arrows hnl)
      (le_gridVanDerWaerdenMax_of_arrows hl)

end GridVanDerWaerden

/-! ### 5. Non-Vacuity Sanity Witnesses -/

section SanityWitnesses

/-- Concrete T-tetromino tiling of `rectBoard 4 4` witnessing boundary tiling of length `4`, a
`1`-term tile arithmetic progression, and a `1`-term `d1` arithmetic progression. -/
theorem exists_isBoundaryTiling_four_four :
    ∃ P : Finpartition (rectBoard 4 4),
      IsBoundaryTiling 4 P ∧ HasTileArithProg P 1 ∧ HasTileArithProgD1 P 1 := by
  let tD : Tetromino := ⟨.d, (1, 0)⟩
  let P : Finpartition (rectBoard 4 4) := {
    parts := {(⟨.r, (0, 0)⟩ : Tetromino).cells, tD.cells,
      (⟨.u, (0, 2)⟩ : Tetromino).cells, (⟨.l, (2, 1)⟩ : Tetromino).cells}
    supIndep := by decide
    sup_parts := by decide
    bot_notMem := by decide
  }
  have hP : P.IsTetrominoTiling := by
    intro part hpart
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hpart
    rcases hpart with rfl | rfl | rfl | rfl
    · exact ⟨⟨.r, (0, 0)⟩, rfl⟩
    · exact ⟨tD, rfl⟩
    · exact ⟨⟨.u, (0, 2)⟩, rfl⟩
    · exact ⟨⟨.l, (2, 1)⟩, rfl⟩
  have hD1 : HasTileArithProgD1 P 1 := by
    refine ⟨tD, (1, 0), rfl, rfl, rfl, by decide, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have hzero : tD.translate (0, 0) = tD := by ext <;> simp
    simp only [Nat.cast_zero, zero_mul, hzero]
    simp [P]
  exact ⟨P, IsTetrominoTiling.isBoundaryTiling le_rfl (by omega) hP, hD1.hasTileArithProg, hD1⟩

/-- Every `4 × 4` tiling has at least a `1`-term tile arithmetic progression (`1 ≤ L(4, 4)`). -/
theorem one_le_tetrominoMaxAP_four_four : 1 ≤ tetrominoMaxAP 4 4 :=
  le_tetrominoMaxAP_of_arrows (by decide) (by decide) (tetrominoArrows_one (by omega) (by omega))

/-- Every nonempty `h × w` grid satisfies `1 ≤ L_{vdW}(h, w)`. -/
theorem one_le_gridVanDerWaerdenMax {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    1 ≤ gridVanDerWaerdenMax h w :=
  le_gridVanDerWaerdenMax_of_arrows (gridMonoArrows_one hh hw)

end SanityWitnesses

end Papers.arxiv_2207_00533
