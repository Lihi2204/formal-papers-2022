module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Feller, Robert Hochberg,
   "T-Tetrominos in Arithmetic Progression", arXiv:2207.00533 (v2),
   https://arxiv.org/abs/2207.00533, DOI:
   https://doi.org/10.1016/j.disc.2024.113922. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00533.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-4 T-Tetromino Tilings, Reduction to A/B Units, and `T_4(l) = 4 W(2, l)`

Formalization of Section 3 (`\ref{sec-w4}`) of *T-Tetrominos in Arithmetic Progression* under
standard Lean axioms:

1. **Mod 4 lemma**: any arithmetic progression of length at least `3` whose terms lie in two
   consecutive residue classes `{r mod 4, (r + 1) mod 4}` has step divisible by `4` and constant
   residue modulo `4`.
2. **Width-4 3-state automaton and Feller-unit decomposition**: every exact T-tetromino tiling `P`
   of a `4 × (4 * k)` rectangle (`rectBoard (4 * k) 4`) decomposes along vertical cuts `x = 4 * j`
   in three states into Type I (`A`-type) and Type II (`B`-type) `4`-column blocks, restricting all
   tiles to the eight types `d1, d3, u1, u3, r1, r2, l1, l2` and pairing every tile with a unique
   `d1` tile.
3. **`d1` lemma**: for `l ≥ 3`, `P` contains an `l`-term tile arithmetic progression iff it contains
   an `l`-term horizontal progression of `d1` tiles.
4. **A/B unit tiling and `AB` lemma**: replacing each Type I / Type II block by an `A` / `B` unit
   yields `abTiling P` preserving `l`-term tile arithmetic progressions for all `l : ℕ`, and
   equating `l`-term tile progressions in `abTilingOfColoring c` (for `l ≥ 3`) with monochromatic
   `l`-term progressions in the 2-coloring `c : Fin k → Fin 2`.
5. **Width-4 Ramsey number**: `tetrominoRamsey 4 l = 4 * Nat.vanDerWaerden 2 l` for all `l ≥ 3`,
   and `tetrominoMaxAP 4 4 = 1`.

## Main declarations

- `Papers.arxiv_2207_00533.mod_four_step_eq_zero_of_arithProg`,
  `Papers.arxiv_2207_00533.mod_four_eq_of_arithProg`,
  `Papers.arxiv_2207_00533.mod_four_eq_mod_four_of_arithProg`: the mod 4 lemma.
- `Papers.arxiv_2207_00533.widthFourBlockColor`,
  `Papers.arxiv_2207_00533.widthFour_cut_automaton`,
  `Papers.arxiv_2207_00533.widthFour_block_structure`: the 3-state cut automaton and Feller-unit
  block structure.
- `Papers.arxiv_2207_00533.hasTileArithProg_iff_hasTileArithProgD1_widthFour`: the `d1` lemma.
- `Papers.arxiv_2207_00533.abTilingOfColoring`, `Papers.arxiv_2207_00533.abTiling`,
  `Papers.arxiv_2207_00533.hasTileArithProg_iff_abTiling`,
  `Papers.arxiv_2207_00533.hasTileArithProg_abTilingOfColoring_iff`: the `AB` lemma and
  equivalence with 2-colored arithmetic progressions.
- `Papers.arxiv_2207_00533.tetrominoRamsey_four_eq`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_four_four`: `T_4(l) = 4 W(2, l)` for `l ≥ 3` and
  `L(4, 4) = 1`.

## Source correspondence

Formalizes Section 3 (`\ref{sec-w4}`) of `TileRamseyNumbers.tex`
(`arXiv:2207.00533v2`):
- `\label{lemma-mod4}`: `mod_four_step_eq_zero_of_arithProg`, `mod_four_eq_of_arithProg`.
- `\label{fig-FellerUnits}`, `\label{fig-tetTypes}`: `widthFourBlockColor`,
  `widthFour_cut_automaton`, `widthFour_block_structure`, paired-`d1` characterizations.
- `\label{lemma-d1}`: `hasTileArithProg_iff_hasTileArithProgD1_widthFour`.
- `\label{lemma-AB}`: `abTilingOfColoring`, `abTiling`, `hasTileArithProg_iff_abTiling`.
- `\label{thm-4812}` (width 4): `tetrominoRamsey_four_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00533

open Combinatorics.Grid Finset

/-! ### 1. The Mod 4 Lemma -/

section ModFourLemma

/-- The mod 4 lemma (step form): if an arithmetic progression of length at least `3` takes values
congruent only to `r` or `r + 1` modulo `4`, then its common difference is divisible by `4`. -/
theorem mod_four_step_eq_zero_of_arithProg {l : ℕ} (hl : 3 ≤ l) {a d r : ℤ}
    (h : ∀ i : ℕ, i < l →
      (a + (i : ℤ) * d) % 4 = r % 4 ∨ (a + (i : ℤ) * d) % 4 = (r + 1) % 4) :
    d % 4 = 0 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h0 h1 h2
  omega

/-- The mod 4 lemma: if an arithmetic progression of length at least `3` takes values congruent only
to `r` or `r + 1` modulo `4`, then every term is congruent to the initial term modulo `4`. -/
theorem mod_four_eq_of_arithProg {l : ℕ} (hl : 3 ≤ l) {a d r : ℤ}
    (h : ∀ i : ℕ, i < l →
      (a + (i : ℤ) * d) % 4 = r % 4 ∨ (a + (i : ℤ) * d) % 4 = (r + 1) % 4) :
    ∀ i : ℕ, i < l → (a + (i : ℤ) * d) % 4 = a % 4 := by
  have hd : d % 4 = 0 := mod_four_step_eq_zero_of_arithProg hl h
  obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q := ⟨d / 4, by omega⟩
  intro i _
  subst hq
  rw [← mul_assoc, mul_comm (i : ℤ) 4, mul_assoc]
  omega

/-- Any two terms of an arithmetic progression of length at least `3` taking values in
`{r mod 4, (r + 1) mod 4}` are congruent modulo `4`. -/
theorem mod_four_eq_mod_four_of_arithProg {l : ℕ} (hl : 3 ≤ l) {a d r : ℤ}
    (h : ∀ i : ℕ, i < l →
      (a + (i : ℤ) * d) % 4 = r % 4 ∨ (a + (i : ℤ) * d) % 4 = (r + 1) % 4)
    {i j : ℕ} (hi : i < l) (hj : j < l) :
    (a + (i : ℤ) * d) % 4 = (a + (j : ℤ) * d) % 4 :=
  (mod_four_eq_of_arithProg hl h i hi).trans (mod_four_eq_of_arithProg hl h j hj).symm

end ModFourLemma

/-! ### 2. Width-4 Cut Automaton and Feller-Unit Block Structure -/

section WidthFourAutomaton

open Tetromino (mem_cells_d mem_cells_u mem_cells_r mem_cells_l)

private lemma tet_eq {d₁ d₂ : TetrominoDir} {x₁ y₁ x₂ y₂ : ℤ}
    (hd : d₁ = d₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (⟨d₁, (x₁, y₁)⟩ : Tetromino) = ⟨d₂, (x₂, y₂)⟩ := by
  subst hd hx hy
  rfl

private lemma eq_of_mem_tetromino_parts {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    {t₁ t₂ : Tetromino} (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts)
    {p : ℤ × ℤ} (hp₁ : p ∈ t₁.cells) (hp₂ : p ∈ t₂.cells) : t₁ = t₂ :=
  Tetromino.cells_injective (P.eq_of_mem_parts ht₁ ht₂ hp₁ hp₂)

private lemma abs_dir {B : Finset (ℤ × ℤ)} {P : Finpartition B} {t₁ t₂ : Tetromino}
    (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts) (p : ℤ × ℤ)
    (hdir : t₁.dir ≠ t₂.dir := by simp)
    (hp₁ : p ∈ t₁.cells := by
      simp [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l]; try omega)
    (hp₂ : p ∈ t₂.cells := by
      simp [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l]; try omega) :
    False :=
  hdir (congrArg Tetromino.dir (eq_of_mem_tetromino_parts ht₁ ht₂ hp₁ hp₂))

private lemma abs_anc {B : Finset (ℤ × ℤ)} {P : Finpartition B} {t₁ t₂ : Tetromino}
    (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts) (p : ℤ × ℤ)
    (hanc : t₁.anchor ≠ t₂.anchor := by
      intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      try dsimp at h1 h2; omega)
    (hp₁ : p ∈ t₁.cells := by
      simp [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l]; try omega)
    (hp₂ : p ∈ t₂.cells := by
      simp [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l]; try omega) :
    False :=
  hanc (congrArg Tetromino.anchor (eq_of_mem_tetromino_parts ht₁ ht₂ hp₁ hp₂))

private lemma exists_tetromino_covering {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    (hP : P.IsTetrominoTiling) {p : ℤ × ℤ} (hp : p ∈ B) :
    ∃ t : Tetromino, t.cells ∈ P.parts ∧ p ∈ t.cells := by
  rcases P.exists_mem hp with ⟨part, hpart, hppart⟩
  rcases hP part hpart with ⟨t, rfl⟩
  exact ⟨t, hpart, hppart⟩

private def widthFourUnitTiles : List Tetromino :=
  [⟨.d, (0, 0)⟩, ⟨.d, (1, 0)⟩, ⟨.d, (2, 2)⟩, ⟨.d, (3, 2)⟩,
   ⟨.u, (2, 0)⟩, ⟨.u, (3, 0)⟩, ⟨.u, (0, 2)⟩, ⟨.u, (1, 2)⟩,
   ⟨.r, (0, 0)⟩, ⟨.r, (0, 1)⟩, ⟨.l, (2, 0)⟩, ⟨.l, (2, 1)⟩]

private def widthFourBlockZeroTiles : List Tetromino :=
  [⟨.u, (-1, 0)⟩, ⟨.d, (-2, 2)⟩, ⟨.u, (-2, 0)⟩, ⟨.d, (-1, 2)⟩] ++ widthFourUnitTiles

private lemma shift_mem_widthFourUnitTiles {W : ℕ} {P : Finpartition (rectBoard W 4)}
    (hP : P.IsTetrominoTiling) {t : Tetromino} (ht : t.cells ∈ P.parts) :
    0 ≤ t.anchor.1 ∧ t.anchor.1 < W ∧
      t.translate (-(4 * (t.anchor.1 / 4)), 0) ∈ widthFourUnitTiles := by
  have hv := hP.walkupValid ht
  have hb := fun {p : ℤ × ℤ} (hm : p ∈ t.cells) ↦ mem_rectBoard.mp (P.subset ht hm)
  rcases t with ⟨dir, ⟨ax, ay⟩⟩
  dsimp only
  rw [Tetromino.isWalkupValid_def] at hv
  dsimp only at hv
  have hloc : 0 ≤ ax ∧ ax < W ∧ 0 ≤ ay ∧
      (match dir with | .d => ay ≤ 2 | .u => ay ≤ 2 | .r => ay ≤ 1 | .l => ay ≤ 1) := by
    cases dir
    · have h0 := hb (p := (ax, ay)) (by simp)
      have h1 := hb (p := (ax + 1, ay + 1)) (by simp); omega
    · have h0 := hb (p := (ax + 1, ay)) (by simp)
      have h1 := hb (p := (ax, ay + 1)) (by simp); omega
    · have h0 := hb (p := (ax, ay)) (by simp)
      have h2 := hb (p := (ax, ay + 2)) (by simp); omega
    · have h0 := hb (p := (ax + 1, ay)) (by simp)
      have h1 := hb (p := (ax, ay + 1)) (by simp)
      have h2 := hb (p := (ax + 1, ay + 2)) (by simp); omega
  refine ⟨hloc.1, hloc.2.1, ?_⟩
  cases dir <;> (
    simp only [Tetromino.translate_def, add_zero, widthFourUnitTiles, List.mem_cons,
      List.not_mem_nil, or_false, Tetromino.mk.injEq, Prod.mk.injEq, true_and, false_and,
      reduceCtorEq]
    omega)

private lemma translate_neg_add_eq (t : Tetromino) (j : ℤ) :
    (t.translate (-(4 * j), 0)).translate (4 * j, 0) = t := by
  ext <;> simp

private lemma mem_translate_neg_four_iff {t : Tetromino} {j cx cy : ℤ} :
    (4 * j + cx, cy) ∈ t.cells ↔ (cx, cy) ∈ (t.translate (-(4 * j), 0)).cells := by
  rw [Tetromino.cells_translate, Finset.mem_image]
  refine ⟨fun h ↦ ⟨_, h, Prod.ext (by simp) (by simp)⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  simp only [add_zero] at hab ⊢
  have h1 : 4 * j + (a + -(4 * j)) = a := by omega
  rwa [h1]

private lemma unit_bounds :
    ∀ u ∈ widthFourUnitTiles, ∀ p ∈ u.cells, 0 ≤ p.1 ∧ p.1 ≤ 5 := by decide

private lemma shift_mem_widthFourBlockZeroTiles {W : ℕ} {P : Finpartition (rectBoard W 4)}
    (hP : P.IsTetrominoTiling) {t : Tetromino} (ht : t.cells ∈ P.parts)
    {j : ℤ} {p : ℤ × ℤ} (hp : p ∈ t.cells) (hpx0 : 4 * j ≤ p.1) (hpx1 : p.1 < 4 * j + 4) :
    t.translate (-(4 * j), 0) ∈ widthFourBlockZeroTiles := by
  obtain ⟨_, _, hu⟩ := shift_mem_widthFourUnitTiles hP ht
  set q := t.anchor.1 / 4
  have htr : t = (t.translate (-(4 * q), 0)).translate (4 * q, 0) :=
    (translate_neg_add_eq t q).symm
  rw [htr, Tetromino.cells_translate, Finset.mem_image] at hp
  rcases hp with ⟨r, hr, hreq⟩
  obtain ⟨hr0, hr5⟩ := unit_bounds _ hu r hr
  have hp1 : r.1 + 4 * q = p.1 := by simpa using congrArg Prod.fst hreq
  have hq : q = j ∨ q = j - 1 := by omega
  rcases hq with hq | hq
  · rw [← hq]
    exact List.mem_append_right _ hu
  · have htr' :
        t.translate (-(4 * j), 0) = (t.translate (-(4 * q), 0)).translate (-4, 0) := by
      ext <;> simp; omega
    rw [htr']
    have hshift4 : ∀ u ∈ widthFourUnitTiles, (∃ r ∈ u.cells, 4 ≤ r.1) →
        u.translate (-4, 0) ∈ widthFourBlockZeroTiles := by decide
    exact hshift4 _ hu ⟨r, hr, by omega⟩

private lemma block_tile_at {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {j : ℕ} (hj : j < k) (cx cy : ℤ)
    (hcx0 : 0 ≤ cx) (hcx4 : cx < 4) (hcy0 : 0 ≤ cy) (hcy4 : cy < 4) :
    ∃ s ∈ widthFourBlockZeroTiles, (cx, cy) ∈ s.cells ∧
      (⟨s.dir, (4 * (j : ℤ) + s.anchor.1, s.anchor.2)⟩ : Tetromino).cells ∈ P.parts := by
  have hmem : (4 * (j : ℤ) + cx, cy) ∈ rectBoard (4 * k) 4 :=
    mem_rectBoard.mpr ⟨by omega, by omega, hcy0, hcy4⟩
  rcases exists_tetromino_covering hP hmem with ⟨t, ht, hp⟩
  refine ⟨t.translate (-(4 * (j : ℤ)), 0),
    shift_mem_widthFourBlockZeroTiles hP ht hp (by omega) (by omega),
    mem_translate_neg_four_iff.mp hp, ?_⟩
  have htr : (⟨(t.translate (-(4 * (j : ℤ)), 0)).dir,
      (4 * (j : ℤ) + (t.translate (-(4 * (j : ℤ)), 0)).anchor.1,
       (t.translate (-(4 * (j : ℤ)), 0)).anchor.2)⟩ : Tetromino) = t := by
    ext <;> simp
  rwa [htr]

private lemma shift_cases_00 : ∀ s ∈ widthFourBlockZeroTiles, (0, 0) ∈ s.cells →
    s = ⟨.u, (-1, 0)⟩ ∨ s = ⟨.d, (0, 0)⟩ ∨ s = ⟨.r, (0, 0)⟩ := by decide
private lemma shift_cases_10 : ∀ s ∈ widthFourBlockZeroTiles, (1, 0) ∈ s.cells →
    s = ⟨.d, (0, 0)⟩ ∨ s = ⟨.d, (1, 0)⟩ := by decide
private lemma shift_cases_03 : ∀ s ∈ widthFourBlockZeroTiles, (0, 3) ∈ s.cells →
    s = ⟨.d, (-1, 2)⟩ ∨ s = ⟨.u, (0, 2)⟩ ∨ s = ⟨.r, (0, 1)⟩ := by decide
private lemma shift_cases_31 : ∀ s ∈ widthFourBlockZeroTiles, (3, 1) ∈ s.cells →
    s = ⟨.u, (2, 0)⟩ ∨ s = ⟨.u, (3, 0)⟩ ∨ s = ⟨.l, (2, 0)⟩ ∨ s = ⟨.l, (2, 1)⟩ := by decide
private lemma shift_cases_22 : ∀ s ∈ widthFourBlockZeroTiles, (2, 2) ∈ s.cells →
    s = ⟨.d, (2, 2)⟩ ∨ s = ⟨.u, (1, 2)⟩ ∨ s = ⟨.l, (2, 1)⟩ := by decide
private lemma shift_cases_01 : ∀ s ∈ widthFourBlockZeroTiles, (0, 1) ∈ s.cells →
    s = ⟨.u, (-1, 0)⟩ ∨ s = ⟨.u, (-2, 0)⟩ ∨ s = ⟨.r, (0, 0)⟩ ∨ s = ⟨.r, (0, 1)⟩ := by decide
private lemma shift_cases_13 : ∀ s ∈ widthFourBlockZeroTiles, (1, 3) ∈ s.cells →
    s = ⟨.u, (0, 2)⟩ ∨ s = ⟨.u, (1, 2)⟩ := by decide
private lemma shift_cases_30 : ∀ s ∈ widthFourBlockZeroTiles, (3, 0) ∈ s.cells →
    s = ⟨.d, (1, 0)⟩ ∨ s = ⟨.u, (2, 0)⟩ ∨ s = ⟨.l, (2, 0)⟩ := by decide
private lemma shift_cases_32 : ∀ s ∈ widthFourBlockZeroTiles, (3, 2) ∈ s.cells →
    s = ⟨.d, (2, 2)⟩ ∨ s = ⟨.d, (3, 2)⟩ ∨ s = ⟨.l, (2, 0)⟩ ∨ s = ⟨.l, (2, 1)⟩ := by decide

private def Cut0 {W : ℕ} (P : Finpartition (rectBoard W 4)) (j : ℕ) : Prop :=
  (⟨.u, (4 * (j : ℤ) - 1, 0)⟩ : Tetromino).cells ∉ P.parts ∧
  (⟨.d, (4 * (j : ℤ) - 2, 2)⟩ : Tetromino).cells ∉ P.parts ∧
  (⟨.u, (4 * (j : ℤ) - 2, 0)⟩ : Tetromino).cells ∉ P.parts ∧
  (⟨.d, (4 * (j : ℤ) - 1, 2)⟩ : Tetromino).cells ∉ P.parts

private def Cut1 {W : ℕ} (P : Finpartition (rectBoard W 4)) (j : ℕ) : Prop :=
  (⟨.u, (4 * (j : ℤ) - 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
  (⟨.d, (4 * (j : ℤ) - 2, 2)⟩ : Tetromino).cells ∈ P.parts

private def Cut2 {W : ℕ} (P : Finpartition (rectBoard W 4)) (j : ℕ) : Prop :=
  (⟨.u, (4 * (j : ℤ) - 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧
  (⟨.d, (4 * (j : ℤ) - 1, 2)⟩ : Tetromino).cells ∈ P.parts

private lemma cut1_succ_iff {W : ℕ} {P : Finpartition (rectBoard W 4)} {j : ℕ} :
    Cut1 P (j + 1) ↔
      (⟨.u, (4 * (j : ℤ) + 3, 0)⟩ : Tetromino).cells ∈ P.parts ∧
      (⟨.d, (4 * (j : ℤ) + 2, 2)⟩ : Tetromino).cells ∈ P.parts := by
  have hx1 : 4 * ((j + 1 : ℕ) : ℤ) - 1 = 4 * (j : ℤ) + 3 := by omega
  have hx2 : 4 * ((j + 1 : ℕ) : ℤ) - 2 = 4 * (j : ℤ) + 2 := by omega
  simp only [Cut1, hx1, hx2]

private lemma cut2_succ_iff {W : ℕ} {P : Finpartition (rectBoard W 4)} {j : ℕ} :
    Cut2 P (j + 1) ↔
      (⟨.u, (4 * (j : ℤ) + 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧
      (⟨.d, (4 * (j : ℤ) + 3, 2)⟩ : Tetromino).cells ∈ P.parts := by
  have hx1 : 4 * ((j + 1 : ℕ) : ℤ) - 1 = 4 * (j : ℤ) + 3 := by omega
  have hx2 : 4 * ((j + 1 : ℕ) : ℤ) - 2 = 4 * (j : ℤ) + 2 := by omega
  simp only [Cut2, hx1, hx2]

private lemma cut0_zero {W : ℕ} (P : Finpartition (rectBoard W 4)) : Cut0 P 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;> have hsub := P.subset hm
  · have := mem_rectBoard.mp (hsub (by simp :
      (-1, 1) ∈ (⟨.u, (4 * (0 : ℕ) - 1, 0)⟩ : Tetromino).cells)); omega
  · have := mem_rectBoard.mp (hsub (by simp :
      (-2, 2) ∈ (⟨.d, (4 * (0 : ℕ) - 2, 2)⟩ : Tetromino).cells)); omega
  · have := mem_rectBoard.mp (hsub (by simp :
      (-2, 1) ∈ (⟨.u, (4 * (0 : ℕ) - 2, 0)⟩ : Tetromino).cells)); omega
  · have := mem_rectBoard.mp (hsub (by simp :
      (-1, 2) ∈ (⟨.d, (4 * (0 : ℕ) - 1, 2)⟩ : Tetromino).cells)); omega

private lemma cut0_of_l2 {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)} {j : ℕ}
    (hl2 : (⟨.l, (4 * (j : ℤ) + 2, 1)⟩ : Tetromino).cells ∈ P.parts)
    (hd1 : (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts) :
    Cut0 P (j + 1) := by
  have hx1 : 4 * ((j + 1 : ℕ) : ℤ) - 1 = 4 * (j : ℤ) + 3 := by omega
  have hx2 : 4 * ((j + 1 : ℕ) : ℤ) - 2 = 4 * (j : ℤ) + 2 := by omega
  simp only [Cut0, hx1, hx2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm
  · exact abs_dir hm hl2 (4 * (j : ℤ) + 3, 1)
  · exact abs_dir hm hl2 (4 * (j : ℤ) + 2, 2)
  · exact abs_dir hm hd1 (4 * (j : ℤ) + 3, 0)
  · exact abs_dir hm hl2 (4 * (j : ℤ) + 3, 2)

private lemma cut0_of_l1 {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)} {j : ℕ}
    (hl1 : (⟨.l, (4 * (j : ℤ) + 2, 0)⟩ : Tetromino).cells ∈ P.parts) :
    Cut0 P (j + 1) := by
  have hx1 : 4 * ((j + 1 : ℕ) : ℤ) - 1 = 4 * (j : ℤ) + 3 := by omega
  have hx2 : 4 * ((j + 1 : ℕ) : ℤ) - 2 = 4 * (j : ℤ) + 2 := by omega
  simp only [Cut0, hx1, hx2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm
  · exact abs_dir hm hl1 (4 * (j : ℤ) + 3, 1)
  · exact abs_dir hm hl1 (4 * (j : ℤ) + 3, 2)
  · exact abs_dir hm hl1 (4 * (j : ℤ) + 3, 0)
  · exact abs_dir hm hl1 (4 * (j : ℤ) + 3, 2)

private lemma widthFour_typeI_step {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {j : ℕ} (hj : j < k)
    (hEntry : (⟨.r, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts ∨ Cut1 P j)
    (hNoD3 : (⟨.d, (4 * (j : ℤ) - 1, 2)⟩ : Tetromino).cells ∉ P.parts) :
    (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
    (⟨.u, (4 * (j : ℤ), 2)⟩ : Tetromino).cells ∈ P.parts ∧
    (((⟨.l, (4 * (j : ℤ) + 2, 1)⟩ : Tetromino).cells ∈ P.parts ∧ Cut0 P (j + 1)) ∨
      Cut1 P (j + 1)) := by
  have hd1 : (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
    obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 1 0 (by omega) (by omega) (by omega) (by omega)
    rcases shift_cases_10 s hs hsc with rfl | rfl
    · simp only [add_zero] at hsp
      rcases hEntry with hr1 | ⟨hu1, _⟩
      · exact False.elim (abs_dir hsp hr1 (4 * (j : ℤ), 0))
      · exact False.elim (abs_dir hsp hu1 (4 * (j : ℤ), 0))
    · exact hsp
  have hu3 : (⟨.u, (4 * (j : ℤ), 2)⟩ : Tetromino).cells ∈ P.parts := by
    obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 0 3 (by omega) (by omega) (by omega) (by omega)
    rcases shift_cases_03 s hs hsc with rfl | rfl | rfl
    · exact absurd (by simpa [sub_eq_add_neg] using hsp) hNoD3
    · simpa using hsp
    · simp only [add_zero] at hsp
      rcases hEntry with hr1 | ⟨hu1, _⟩
      · exact False.elim (abs_anc hsp hr1 (4 * (j : ℤ), 1))
      · exact False.elim (abs_dir hsp hu1 (4 * (j : ℤ), 1))
  refine ⟨hd1, hu3, ?_⟩
  obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 3 1 (by omega) (by omega) (by omega) (by omega)
  rcases shift_cases_31 s hs hsc with rfl | rfl | rfl | rfl
  · exact False.elim (abs_dir hsp hd1 (4 * (j : ℤ) + 3, 0))
  · have hd3 : (⟨.d, (4 * (j : ℤ) + 2, 2)⟩ : Tetromino).cells ∈ P.parts := by
      obtain ⟨s', hs', hsc', hsp'⟩ :=
        block_tile_at hP hj 2 2 (by omega) (by omega) (by omega) (by omega)
      rcases shift_cases_22 s' hs' hsc' with rfl | rfl | rfl
      · exact hsp'
      · exact False.elim (abs_anc hsp' hu3 (4 * (j : ℤ) + 1, 3))
      · exact False.elim (abs_dir hsp' hsp (4 * (j : ℤ) + 3, 1))
    exact Or.inr (cut1_succ_iff.mpr ⟨hsp, hd3⟩)
  · exact False.elim (abs_dir hsp hd1 (4 * (j : ℤ) + 3, 0))
  · exact Or.inl ⟨hsp, cut0_of_l2 hsp hd1⟩

private lemma widthFour_typeII_step {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {j : ℕ} (hj : j < k)
    (hd1 : (⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts)
    (hEntry : (⟨.r, (4 * (j : ℤ), 1)⟩ : Tetromino).cells ∈ P.parts ∨ Cut2 P j) :
    (⟨.u, (4 * (j : ℤ) + 1, 2)⟩ : Tetromino).cells ∈ P.parts ∧
    (((⟨.l, (4 * (j : ℤ) + 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧ Cut0 P (j + 1)) ∨
      Cut2 P (j + 1)) := by
  have hu3 : (⟨.u, (4 * (j : ℤ) + 1, 2)⟩ : Tetromino).cells ∈ P.parts := by
    obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 1 3 (by omega) (by omega) (by omega) (by omega)
    rcases shift_cases_13 s hs hsc with rfl | rfl
    · simp only [add_zero] at hsp
      rcases hEntry with hr2 | ⟨_, hd3⟩
      · exact False.elim (abs_dir hsp hr2 (4 * (j : ℤ) + 1, 2))
      · exact False.elim (abs_dir hsp hd3 (4 * (j : ℤ) + 1, 2))
    · exact hsp
  refine ⟨hu3, ?_⟩
  obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 3 0 (by omega) (by omega) (by omega) (by omega)
  rcases shift_cases_30 s hs hsc with rfl | rfl | rfl
  · exact False.elim (abs_anc hsp hd1 (4 * (j : ℤ) + 1, 0))
  · have hd3 : (⟨.d, (4 * (j : ℤ) + 3, 2)⟩ : Tetromino).cells ∈ P.parts := by
      obtain ⟨s', hs', hsc', hsp'⟩ :=
        block_tile_at hP hj 3 2 (by omega) (by omega) (by omega) (by omega)
      rcases shift_cases_32 s' hs' hsc' with rfl | rfl | rfl | rfl
      · exact False.elim (abs_dir hsp' hu3 (4 * (j : ℤ) + 2, 2))
      · exact hsp'
      · exact False.elim (abs_dir hsp' hsp (4 * (j : ℤ) + 3, 0))
      · exact False.elim (abs_dir hsp' hsp (4 * (j : ℤ) + 3, 1))
    exact Or.inr (cut2_succ_iff.mpr ⟨hsp, hd3⟩)
  · exact Or.inl ⟨hsp, cut0_of_l1 hsp⟩

private lemma cut_state_step {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {j : ℕ} (hj : j < k)
    (hCut : Cut0 P j ∨ Cut1 P j ∨ Cut2 P j) :
    (Cut0 P (j + 1) ∨ Cut1 P (j + 1) ∨ Cut2 P (j + 1)) ∧
    (((⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
        (⟨.u, (4 * (j : ℤ), 2)⟩ : Tetromino).cells ∈ P.parts ∧
        ((⟨.r, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts ∨ Cut1 P j) ∧
        ((⟨.l, (4 * (j : ℤ) + 2, 1)⟩ : Tetromino).cells ∈ P.parts ∨ Cut1 P (j + 1))) ∨
     ((⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts ∧
        (⟨.u, (4 * (j : ℤ) + 1, 2)⟩ : Tetromino).cells ∈ P.parts ∧
        ((⟨.r, (4 * (j : ℤ), 1)⟩ : Tetromino).cells ∈ P.parts ∨ Cut2 P j) ∧
        ((⟨.l, (4 * (j : ℤ) + 2, 0)⟩ : Tetromino).cells ∈ P.parts ∨ Cut2 P (j + 1)))) := by
  rcases hCut with ⟨hnoU1a, _, hnoU1b, hnoD3b⟩ | h1 | h2
  · obtain ⟨s, hs, hsc, hsp⟩ := block_tile_at hP hj 0 0 (by omega) (by omega) (by omega) (by omega)
    rcases shift_cases_00 s hs hsc with rfl | rfl | rfl
    · exact absurd (by simpa [sub_eq_add_neg] using hsp) hnoU1a
    · simp only [add_zero] at hsp
      have hr2 : (⟨.r, (4 * (j : ℤ), 1)⟩ : Tetromino).cells ∈ P.parts := by
        obtain ⟨s', hs', hsc', hsp'⟩ :=
          block_tile_at hP hj 0 1 (by omega) (by omega) (by omega) (by omega)
        rcases shift_cases_01 s' hs' hsc' with rfl | rfl | rfl | rfl
        · exact absurd (by simpa [sub_eq_add_neg] using hsp') hnoU1a
        · exact absurd (by simpa [sub_eq_add_neg] using hsp') hnoU1b
        · exact False.elim (abs_dir hsp' hsp (4 * (j : ℤ), 0))
        · simpa using hsp'
      obtain ⟨hu3, ⟨hl1, h0'⟩ | h2'⟩ := widthFour_typeII_step hP hj hsp (Or.inl hr2)
      · exact ⟨Or.inl h0', Or.inr ⟨hsp, hu3, Or.inl hr2, Or.inl hl1⟩⟩
      · exact ⟨Or.inr (Or.inr h2'), Or.inr ⟨hsp, hu3, Or.inl hr2, Or.inr h2'⟩⟩
    · simp only [add_zero] at hsp
      obtain ⟨hd1, hu3, ⟨hl2, h0'⟩ | h1'⟩ := widthFour_typeI_step hP hj (Or.inl hsp) hnoD3b
      · exact ⟨Or.inl h0', Or.inl ⟨hd1, hu3, Or.inl hsp, Or.inl hl2⟩⟩
      · exact ⟨Or.inr (Or.inl h1'), Or.inl ⟨hd1, hu3, Or.inl hsp, Or.inr h1'⟩⟩
  · have hnoD3b : (⟨.d, (4 * (j : ℤ) - 1, 2)⟩ : Tetromino).cells ∉ P.parts := fun hm ↦
      abs_anc hm h1.2 (4 * (j : ℤ), 2)
    obtain ⟨hd1, hu3, ⟨hl2, h0'⟩ | h1'⟩ := widthFour_typeI_step hP hj (Or.inr h1) hnoD3b
    · exact ⟨Or.inl h0', Or.inl ⟨hd1, hu3, Or.inr h1, Or.inl hl2⟩⟩
    · exact ⟨Or.inr (Or.inl h1'), Or.inl ⟨hd1, hu3, Or.inr h1, Or.inr h1'⟩⟩
  · have hd1 : (⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts := by
      obtain ⟨s, hs, hsc, hsp⟩ :=
        block_tile_at hP hj 0 0 (by omega) (by omega) (by omega) (by omega)
      rcases shift_cases_00 s hs hsc with rfl | rfl | rfl
      · exact False.elim (abs_anc hsp h2.1 (4 * (j : ℤ), 1))
      · simpa using hsp
      · exact False.elim (abs_dir hsp h2.1 (4 * (j : ℤ), 1))
    obtain ⟨hu3, ⟨hl1, h0'⟩ | h2'⟩ := widthFour_typeII_step hP hj hd1 (Or.inr h2)
    · exact ⟨Or.inl h0', Or.inr ⟨hd1, hu3, Or.inr h2, Or.inl hl1⟩⟩
    · exact ⟨Or.inr (Or.inr h2'), Or.inr ⟨hd1, hu3, Or.inr h2, Or.inr h2'⟩⟩

private lemma cut_state_all {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) :
    ∀ j : ℕ, j ≤ k → Cut0 P j ∨ Cut1 P j ∨ Cut2 P j
  | 0, _ => Or.inl (cut0_zero P)
  | j + 1, hj => (cut_state_step hP (by omega) (cut_state_all hP j (by omega))).1

/-- The canonical block-type `2`-coloring of a `4 × (4 * k)` tiling: block `j : Fin k` receives
color `0` (Type I) if `d1@(4 * j + 1, 0)` belongs to `P.parts`, and color `1` (Type II)
otherwise. -/
def widthFourBlockColor {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) : Fin k → Fin 2 :=
  fun j ↦ if (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts then 0 else 1

/-- Definitional unfolding of `widthFourBlockColor`. -/
theorem widthFourBlockColor_def {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) :
    widthFourBlockColor P = fun j : Fin k ↦
      if (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts then 0 else 1 := by rfl

/-- Pointwise evaluation of `widthFourBlockColor`. -/
@[simp]
theorem widthFourBlockColor_apply {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) (j : Fin k) :
    widthFourBlockColor P j =
      if (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts then 0 else 1 := by rfl

/-- In any T-tetromino tiling of `rectBoard (4 * k) 4`, block `j` cannot contain both a Type I
and a Type II `d1` tile. -/
theorem not_d1_mem_both_widthFour {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) (j : Fin k) :
    ¬ ((⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
       (⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts) :=
  fun ⟨hI, hII⟩ ↦ abs_anc hI hII (4 * (j : ℤ) + 1, 0)

/-- In any T-tetromino tiling of `rectBoard (4 * k) 4`, every block `j : Fin k` has either the
Type I `d1` tile at `(4 * j + 1, 0)` or the Type II `d1` tile at `(4 * j, 0)`. -/
theorem d1_mem_or_d1_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) (j : Fin k) :
    (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∨
    (⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts := by
  rcases (cut_state_step hP j.2 (cut_state_all hP j.1 (le_of_lt j.2))).2 with
    ⟨hd1, _⟩ | ⟨hd1, _⟩
  · exact Or.inl hd1
  · exact Or.inr hd1

/-- A block `j` has `widthFourBlockColor P j = 0` iff its Type I `d1` tile is in `P.parts`. -/
theorem widthFourBlockColor_eq_zero_iff {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4))
    (j : Fin k) :
    widthFourBlockColor P j = 0 ↔
      (⟨.d, (4 * (j : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  rw [widthFourBlockColor_apply]; split_ifs with h <;> simp [h]

/-- A block `j` has `widthFourBlockColor P j = 1` iff its Type II `d1` tile is in `P.parts`. -/
theorem widthFourBlockColor_eq_one_iff {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) (j : Fin k) :
    widthFourBlockColor P j = 1 ↔
      (⟨.d, (4 * (j : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts := by
  rw [widthFourBlockColor_apply]
  split_ifs with hI
  · exact ⟨fun h ↦ absurd h (by decide),
      fun hII ↦ absurd ⟨hI, hII⟩ (not_d1_mem_both_widthFour P j)⟩
  · exact ⟨fun _ ↦ (d1_mem_or_d1_mem_widthFour hP j).resolve_left hI, fun _ ↦ rfl⟩

/-- Every `4`-column block `j : Fin k` in a `4 × (4 * k)` tiling is either a complete Type I
block (`widthFourBlockColor P j = 0`) or a complete Type II block
(`widthFourBlockColor P j = 1`). -/
theorem widthFour_block_structure {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) (j : Fin k) :
    let x₀ : ℤ := 4 * (j : ℤ)
    (widthFourBlockColor P j = 0 ∧
      (⟨.d, (x₀ + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
      (⟨.u, (x₀, 2)⟩ : Tetromino).cells ∈ P.parts ∧
      ((⟨.r, (x₀, 0)⟩ : Tetromino).cells ∈ P.parts ∨
        ((⟨.u, (x₀ - 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
         (⟨.d, (x₀ - 2, 2)⟩ : Tetromino).cells ∈ P.parts)) ∧
      ((⟨.l, (x₀ + 2, 1)⟩ : Tetromino).cells ∈ P.parts ∨
        ((⟨.u, (x₀ + 3, 0)⟩ : Tetromino).cells ∈ P.parts ∧
         (⟨.d, (x₀ + 2, 2)⟩ : Tetromino).cells ∈ P.parts))) ∨
    (widthFourBlockColor P j = 1 ∧
      (⟨.d, (x₀, 0)⟩ : Tetromino).cells ∈ P.parts ∧
      (⟨.u, (x₀ + 1, 2)⟩ : Tetromino).cells ∈ P.parts ∧
      ((⟨.r, (x₀, 1)⟩ : Tetromino).cells ∈ P.parts ∨
        ((⟨.u, (x₀ - 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧
         (⟨.d, (x₀ - 1, 2)⟩ : Tetromino).cells ∈ P.parts)) ∧
      ((⟨.l, (x₀ + 2, 0)⟩ : Tetromino).cells ∈ P.parts ∨
        ((⟨.u, (x₀ + 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧
         (⟨.d, (x₀ + 3, 2)⟩ : Tetromino).cells ∈ P.parts))) := by
  rcases (cut_state_step hP j.2 (cut_state_all hP j.1 (le_of_lt j.2))).2 with
    ⟨hd1, hu3, hL, hR⟩ | ⟨hd1, hu3, hL, hR⟩
  · dsimp only [Cut1] at hL; rw [cut1_succ_iff] at hR
    exact Or.inl ⟨(widthFourBlockColor_eq_zero_iff P j).mpr hd1, hd1, hu3, hL, hR⟩
  · dsimp only [Cut2] at hL; rw [cut2_succ_iff] at hR
    exact Or.inr ⟨(widthFourBlockColor_eq_one_iff hP j).mpr hd1, hd1, hu3, hL, hR⟩

private lemma straddle_unit_mem : ∀ u ∈ widthFourUnitTiles, (∃ q ∈ u.cells, 4 ≤ q.1) →
    u.translate (-4, 0) = ⟨.u, (-1, 0)⟩ ∨ u.translate (-4, 0) = ⟨.d, (-2, 2)⟩ ∨
    u.translate (-4, 0) = ⟨.u, (-2, 0)⟩ ∨ u.translate (-4, 0) = ⟨.d, (-1, 2)⟩ := by
  decide

/-- The 3-state vertical-cut automaton at every vertical cut `x = 4 * j` (`j ≤ k`): either no
tile crosses `x = 4 * j` (state `0`), or the crossing tiles are `u1@(4j - 1, 0)` and
`d3@(4j - 2, 2)` covering `{(4j, 0), (4j, 1), (4j + 1, 1), (4j, 2)}` in `x ≥ 4j` (state `1`),
or `u1@(4j - 2, 0)` and `d3@(4j - 1, 2)` covering `{(4j, 1), (4j, 2), (4j + 1, 2), (4j, 3)}`
in `x ≥ 4j` (state `2`). -/
theorem widthFour_cut_automaton {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {j : ℕ} (hj : j ≤ k) :
    let x₀ : ℤ := 4 * (j : ℤ)
    (∀ t : Tetromino, t.cells ∈ P.parts →
      ¬ ((∃ p ∈ t.cells, p.1 < x₀) ∧ (∃ q ∈ t.cells, x₀ ≤ q.1))) ∨
    ((⟨.u, (x₀ - 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
     (⟨.d, (x₀ - 2, 2)⟩ : Tetromino).cells ∈ P.parts ∧
     ∀ t : Tetromino, t.cells ∈ P.parts →
      (∃ p ∈ t.cells, p.1 < x₀) → (∃ q ∈ t.cells, x₀ ≤ q.1) →
        t = ⟨.u, (x₀ - 1, 0)⟩ ∨ t = ⟨.d, (x₀ - 2, 2)⟩) ∨
    ((⟨.u, (x₀ - 2, 0)⟩ : Tetromino).cells ∈ P.parts ∧
     (⟨.d, (x₀ - 1, 2)⟩ : Tetromino).cells ∈ P.parts ∧
     ∀ t : Tetromino, t.cells ∈ P.parts →
      (∃ p ∈ t.cells, p.1 < x₀) → (∃ q ∈ t.cells, x₀ ≤ q.1) →
        t = ⟨.u, (x₀ - 2, 0)⟩ ∨ t = ⟨.d, (x₀ - 1, 2)⟩) := by
  have hstraddle : ∀ t : Tetromino, t.cells ∈ P.parts →
      (∃ p ∈ t.cells, p.1 < 4 * (j : ℤ)) → (∃ q ∈ t.cells, 4 * (j : ℤ) ≤ q.1) →
      t = ⟨.u, (4 * (j : ℤ) - 1, 0)⟩ ∨ t = ⟨.d, (4 * (j : ℤ) - 2, 2)⟩ ∨
      t = ⟨.u, (4 * (j : ℤ) - 2, 0)⟩ ∨ t = ⟨.d, (4 * (j : ℤ) - 1, 2)⟩ := by
    intro t ht ⟨p, hp, hplt⟩ ⟨q, hq, hqge⟩
    obtain ⟨_, _, hu⟩ := shift_mem_widthFourUnitTiles hP ht
    set r := t.anchor.1 / 4
    have htr : t = (t.translate (-(4 * r), 0)).translate (4 * r, 0) :=
      (translate_neg_add_eq t r).symm
    rw [htr, Tetromino.cells_translate, Finset.mem_image] at hp hq
    rcases hp with ⟨p', hp', hpeq⟩; rcases hq with ⟨q', hq', hqeq⟩
    obtain ⟨hp0, _⟩ := unit_bounds _ hu p' hp'
    obtain ⟨_, hq5⟩ := unit_bounds _ hu q' hq'
    have hp1 : p'.1 + 4 * r = p.1 := by simpa using congrArg Prod.fst hpeq
    have hq1 : q'.1 + 4 * r = q.1 := by simpa using congrArg Prod.fst hqeq
    have hr : r = (j : ℤ) - 1 := by omega
    have htr' :
        t = ((t.translate (-(4 * r), 0)).translate (-4, 0)).translate (4 * (j : ℤ), 0) := by
      ext <;> simp; omega
    rcases straddle_unit_mem _ hu ⟨q', hq', by omega⟩ with h | h | h | h <;>
      rw [htr', h] <;> simp only [Tetromino.translate_def, add_zero]
    · exact Or.inl (tet_eq rfl (by omega) rfl)
    · exact Or.inr (Or.inl (tet_eq rfl (by omega) rfl))
    · exact Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl)))
    · exact Or.inr (Or.inr (Or.inr (tet_eq rfl (by omega) rfl)))
  rcases cut_state_all hP j hj with h0 | h1 | h2
  · left; rintro t ht ⟨hp, hq⟩
    rcases hstraddle t ht hp hq with rfl | rfl | rfl | rfl
    · exact h0.1 ht
    · exact h0.2.1 ht
    · exact h0.2.2.1 ht
    · exact h0.2.2.2 ht
  · right; left; refine ⟨h1.1, h1.2, fun t ht hp hq ↦ ?_⟩
    rcases hstraddle t ht hp hq with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (abs_anc ht h1.1 (4 * (j : ℤ), 1))
    · exact False.elim (abs_anc ht h1.2 (4 * (j : ℤ), 2))
  · right; right; refine ⟨h2.1, h2.2, fun t ht hp hq ↦ ?_⟩
    rcases hstraddle t ht hp hq with rfl | rfl | rfl | rfl
    · exact False.elim (abs_anc ht h2.1 (4 * (j : ℤ), 1))
    · exact False.elim (abs_anc ht h2.2 (4 * (j : ℤ), 2))
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma widthFour_tile_classification {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {t : Tetromino} (ht : t.cells ∈ P.parts) :
    ∃ j : Fin k,
      let x₀ : ℤ := 4 * (j : ℤ)
      (widthFourBlockColor P j = 0 ∧
        (⟨.d, (x₀ + 1, 0)⟩ : Tetromino).cells ∈ P.parts ∧
        (t = ⟨.r, (x₀, 0)⟩ ∨ t = ⟨.d, (x₀ + 1, 0)⟩ ∨ t = ⟨.u, (x₀, 2)⟩ ∨
         t = ⟨.l, (x₀ + 2, 1)⟩ ∨ t = ⟨.u, (x₀ + 3, 0)⟩ ∨ t = ⟨.d, (x₀ + 2, 2)⟩)) ∨
      (widthFourBlockColor P j = 1 ∧
        (⟨.d, (x₀, 0)⟩ : Tetromino).cells ∈ P.parts ∧
        (t = ⟨.d, (x₀, 0)⟩ ∨ t = ⟨.r, (x₀, 1)⟩ ∨ t = ⟨.u, (x₀ + 1, 2)⟩ ∨
         t = ⟨.l, (x₀ + 2, 0)⟩ ∨ t = ⟨.u, (x₀ + 2, 0)⟩ ∨ t = ⟨.d, (x₀ + 3, 2)⟩)) := by
  obtain ⟨hx0, hxk, hu⟩ := shift_mem_widthFourUnitTiles hP ht
  let j : Fin k := ⟨(t.anchor.1 / 4).toNat, by omega⟩
  have hq : t.anchor.1 / 4 = (j : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have htr : t = (t.translate (-(4 * (j : ℤ)), 0)).translate (4 * (j : ℤ), 0) :=
    (translate_neg_add_eq t _).symm
  rw [← hq] at htr
  simp only [widthFourUnitTiles, List.mem_cons, List.not_mem_nil, or_false] at hu
  refine ⟨j, ?_⟩
  rcases widthFour_block_structure hP j with
    ⟨hc0, hd1, hu3, hL, hR⟩ | ⟨hc1, hd1, hu3, hL, hR⟩
  · left; refine ⟨hc0, hd1, ?_⟩
    set x₀ : ℤ := 4 * (j : ℤ)
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at htr <;> simp only [Tetromino.translate_def, hq, add_zero] at htr <;>
      rw [htr] at ht ⊢
    · exact False.elim (abs_anc ht hd1 (x₀ + 1, 0))
    · exact Or.inr (Or.inl (tet_eq rfl (by omega) rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tet_eq rfl (by omega) rfl)))))
    · exfalso; rcases hR with hl2 | ⟨_, hd3⟩
      · exact abs_dir ht hl2 (x₀ + 3, 2)
      · exact abs_anc ht hd3 (x₀ + 3, 2)
    · exact False.elim (abs_dir ht hd1 (x₀ + 3, 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl)))))
    · exact Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl)))
    · exact False.elim (abs_anc ht hu3 (x₀ + 1, 3))
    · exact Or.inl (tet_eq rfl (by omega) rfl)
    · exfalso; rcases hL with hr1 | ⟨hu1, _⟩
      · exact abs_anc ht hr1 (x₀, 1)
      · exact abs_dir ht hu1 (x₀, 1)
    · exact False.elim (abs_dir ht hd1 (x₀ + 3, 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl))))
  · right; refine ⟨hc1, hd1, ?_⟩
    set x₀ : ℤ := 4 * (j : ℤ)
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at htr <;> simp only [Tetromino.translate_def, hq, add_zero] at htr <;>
      rw [htr] at ht ⊢
    · exact Or.inl (tet_eq rfl (by omega) rfl)
    · exact False.elim (abs_anc ht hd1 (x₀ + 1, 0))
    · exact False.elim (abs_dir ht hu3 (x₀ + 2, 2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tet_eq rfl (by omega) rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl)))))
    · exfalso; rcases hR with hl1 | ⟨hu1, _⟩
      · exact abs_dir ht hl1 (x₀ + 3, 1)
      · exact abs_anc ht hu1 (x₀ + 3, 1)
    · exfalso; rcases hL with hr2 | ⟨_, hd3⟩
      · exact abs_dir ht hr2 (x₀ + 1, 2)
      · exact abs_dir ht hd3 (x₀ + 1, 2)
    · exact Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl)))
    · exact False.elim (abs_dir ht hd1 (x₀, 0))
    · exact Or.inr (Or.inl (tet_eq rfl (by omega) rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (tet_eq rfl (by omega) rfl))))
    · exfalso; rcases hR with hl1 | ⟨hu1, _⟩
      · exact abs_anc ht hl1 (x₀ + 3, 1)
      · exact abs_dir ht hu1 (x₀ + 3, 1)

/-- Every tile in a `4 × (4 * k)` tiling has anchor row `y ∈ {0, 1, 2}`, and more specifically
`{0, 2}` for `.d`/`.u` and `{0, 1}` for `.r`/`.l`. -/
theorem anchor_snd_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {t : Tetromino} (ht : t.cells ∈ P.parts) :
    (t.anchor.2 = 0 ∨ t.anchor.2 = 1 ∨ t.anchor.2 = 2) ∧
    ((t.dir = .d ∨ t.dir = .u) → (t.anchor.2 = 0 ∨ t.anchor.2 = 2)) ∧
    ((t.dir = .r ∨ t.dir = .l) → (t.anchor.2 = 0 ∨ t.anchor.2 = 1)) := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP ht
  all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Characterization of all `d1` tiles in a `4 × (4 * k)` tiling via `widthFourBlockColor`. -/
theorem d1_mem_parts_iff_widthFourBlockColor {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) (x : ℤ) :
    (⟨.d, (x, 0)⟩ : Tetromino).cells ∈ P.parts ↔
      ∃ j : Fin k, x = 4 * (j : ℤ) + (if widthFourBlockColor P j = 0 then 1 else 0) := by
  constructor
  · intro ht
    obtain ⟨j, ⟨hc0, _, hI⟩ | ⟨hc1, _, hII⟩⟩ := widthFour_tile_classification hP ht
    · refine ⟨j, ?_⟩
      simp only [hc0, ↓reduceIte]
      rcases hI with h | h | h | h | h | h <;> cases h; rfl
    · refine ⟨j, ?_⟩
      simp only [hc1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, add_zero]
      rcases hII with h | h | h | h | h | h <;> cases h; rfl
  · rintro ⟨j, rfl⟩
    rcases widthFour_block_structure hP j with ⟨hc0, hd1, _⟩ | ⟨hc1, hd1, _⟩
    · simp only [hc0, ↓reduceIte]; exact hd1
    · simp only [hc1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, add_zero]; exact hd1

/-- Every `r1` tile at `(x, 0)` in a `4 × (4 * k)` tiling is paired with `d1` at `(x + 1, 0)`. -/
theorem d1_mem_of_r1_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.r, (x, 0)⟩ : Tetromino).cells ∈ P.parts) :
    (⟨.d, (x + 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, hd1, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  exact hd1

/-- Every `r2` tile at `(x, 1)` in a `4 × (4 * k)` tiling is paired with `d1` at `(x, 0)`. -/
theorem d1_mem_of_r2_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.r, (x, 1)⟩ : Tetromino).cells ∈ P.parts) :
    (⟨.d, (x, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, hd1, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  exact hd1

/-- Every `l2` tile at `(x, 1)` in a `4 × (4 * k)` tiling is paired with `d1` at `(x - 1, 0)`. -/
theorem d1_mem_of_l2_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.l, (x, 1)⟩ : Tetromino).cells ∈ P.parts) :
    (⟨.d, (x - 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, hd1, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  simpa [show 4 * (j : ℤ) + 2 - 1 = 4 * (j : ℤ) + 1 by omega] using hd1

/-- Every `l1` tile at `(x, 0)` in a `4 × (4 * k)` tiling is paired with `d1` at `(x - 2, 0)`. -/
theorem d1_mem_of_l1_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.l, (x, 0)⟩ : Tetromino).cells ∈ P.parts) :
    (⟨.d, (x - 2, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, hd1, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  simpa [add_sub_cancel_right] using hd1

/-- Every `u1` tile at `(x, 0)` in a `4 × (4 * k)` tiling is paired with `d1` at `(x - 2, 0)`. -/
theorem d1_mem_of_u1_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.u, (x, 0)⟩ : Tetromino).cells ∈ P.parts) :
    (⟨.d, (x - 2, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, hd1, hc⟩ | ⟨_, hd1, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · simpa [show 4 * (j : ℤ) + 3 - 2 = 4 * (j : ℤ) + 1 by omega] using hd1
  · simpa [add_sub_cancel_right] using hd1

/-- Every `u3` tile at `(x, 2)` in a `4 × (4 * k)` tiling has `x % 4 = 0 ∨ x % 4 = 1`. -/
theorem mod_four_of_u3_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.u, (x, 2)⟩ : Tetromino).cells ∈ P.parts) :
    x % 4 = 0 ∨ x % 4 = 1 := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · left; omega
  · right; omega

/-- Every `u3` tile at `(x, 2)` with `x % 4 = 0` in a `4 × (4 * k)` tiling is paired with `d1` at
`(x + 1, 0)`. -/
theorem d1_mem_of_u3_mem_mod_zero_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.u, (x, 2)⟩ : Tetromino).cells ∈ P.parts) (hmod : x % 4 = 0) :
    (⟨.d, (x + 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, hd1, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · exact hd1
  · omega

/-- Every `u3` tile at `(x, 2)` with `x % 4 = 1` in a `4 × (4 * k)` tiling is paired with `d1` at
`(x - 1, 0)`. -/
theorem d1_mem_of_u3_mem_mod_one_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.u, (x, 2)⟩ : Tetromino).cells ∈ P.parts) (hmod : x % 4 = 1) :
    (⟨.d, (x - 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, hd1, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · omega
  · simpa [add_sub_cancel_right] using hd1

/-- Every `d3` tile at `(x, 2)` in a `4 × (4 * k)` tiling has `x % 4 = 2 ∨ x % 4 = 3`. -/
theorem mod_four_of_d3_mem_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.d, (x, 2)⟩ : Tetromino).cells ∈ P.parts) :
    x % 4 = 2 ∨ x % 4 = 3 := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · left; omega
  · right; omega

/-- Every `d3` tile at `(x, 2)` with `x % 4 = 2` in a `4 × (4 * k)` tiling is paired with `d1` at
`(x - 1, 0)`. -/
theorem d1_mem_of_d3_mem_mod_two_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.d, (x, 2)⟩ : Tetromino).cells ∈ P.parts) (hmod : x % 4 = 2) :
    (⟨.d, (x - 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, hd1, hc⟩ | ⟨_, _, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · simpa [show 4 * (j : ℤ) + 2 - 1 = 4 * (j : ℤ) + 1 by omega] using hd1
  · omega

/-- Every `d3` tile at `(x, 2)` with `x % 4 = 3` in a `4 × (4 * k)` tiling is paired with `d1` at
`(x - 3, 0)`. -/
theorem d1_mem_of_d3_mem_mod_three_widthFour {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) {x : ℤ}
    (hx : (⟨.d, (x, 2)⟩ : Tetromino).cells ∈ P.parts) (hmod : x % 4 = 3) :
    (⟨.d, (x - 3, 0)⟩ : Tetromino).cells ∈ P.parts := by
  obtain ⟨j, ⟨_, _, hc⟩ | ⟨_, hd1, hc⟩⟩ := widthFour_tile_classification hP hx <;>
    rcases hc with h | h | h | h | h | h <;> cases h
  · omega
  · simpa [add_sub_cancel_right] using hd1

end WidthFourAutomaton

/-! ### 3. The `d1` Lemma -/

section D1Lemma

private lemma d1_ap_of_shifted {k l : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (x₀ dx : ℤ) (hdx : dx ≠ 0)
    (hmem : ∀ i : ℕ, i < l → (⟨.d, (x₀ + (i : ℤ) * dx, 0)⟩ : Tetromino).cells ∈ P.parts) :
    HasTileArithProgD1 P l := by
  refine hasTileArithProgD1_iff.mpr ⟨⟨.d, (x₀, 0)⟩, (dx, 0), rfl, rfl, rfl, ?_⟩
  refine isTileArithProg_iff.mpr ⟨fun h0 ↦ hdx (congrArg Prod.fst h0), fun i hi ↦ ?_⟩
  simpa [Tetromino.translate_def] using hmem i hi

/-- The `d1` lemma: for `l ≥ 3`, an exact T-tetromino tiling of a `4 × (4 * k)` rectangle contains
an `l`-term arithmetic progression of T-tetrominos iff it contains an `l`-term horizontal
arithmetic progression of `d1` tiles. -/
theorem hasTileArithProg_iff_hasTileArithProgD1_widthFour {k l : ℕ} (hl : 3 ≤ l)
    {P : Finpartition (rectBoard (4 * k) 4)} (hP : P.IsTetrominoTiling) :
    HasTileArithProg P l ↔ HasTileArithProgD1 P l := by
  refine ⟨fun h ↦ ?_, HasTileArithProgD1.hasTileArithProg⟩
  obtain ⟨t₀, ⟨vx, vy⟩, hvap⟩ := hasTileArithProg_iff.mp h
  obtain ⟨hv, hmem⟩ := isTileArithProg_iff.mp hvap
  have hvy : vy = 0 := by
    have ha0 := (anchor_snd_mem_widthFour hP (hmem 0 (by omega))).2
    have ha1 := (anchor_snd_mem_widthFour hP (hmem 1 (by omega))).2
    have ha2 := (anchor_snd_mem_widthFour hP (hmem 2 (by omega))).2
    simp only [Tetromino.translate_dir, Tetromino.translate_anchor, Nat.cast_zero, zero_mul,
      add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at ha0 ha1 ha2
    cases hdir : t₀.dir <;>
      simp only [hdir, true_or, or_true, forall_true_left, reduceCtorEq, or_self,
        IsEmpty.forall_iff] at ha0 ha1 ha2 <;>
      omega
  subst hvy
  have hvx : vx ≠ 0 := fun h0 ↦ hv (Prod.ext h0 rfl)
  have hrow := (anchor_snd_mem_widthFour hP (hmem 0 (by omega))).2
  simp only [Tetromino.translate_dir, Tetromino.translate_anchor, Nat.cast_zero, zero_mul,
    add_zero] at hrow
  rcases t₀ with ⟨dir, ⟨ax, ay⟩⟩
  have hmem' : ∀ i : ℕ, i < l →
      (⟨dir, (ax + (i : ℤ) * vx, ay)⟩ : Tetromino).cells ∈ P.parts := fun i hi ↦ by
    simpa [Tetromino.translate_def] using hmem i hi
  cases dir
  · rcases hrow.1 (Or.inl rfl) with rfl | rfl
    · exact d1_ap_of_shifted ax vx hvx hmem'
    · have hmod : ∀ i : ℕ, i < l → (ax + (i : ℤ) * vx) % 4 = (2 : ℤ) % 4 ∨
          (ax + (i : ℤ) * vx) % 4 = ((2 : ℤ) + 1) % 4 := fun i hi ↦ by
        simpa using mod_four_of_d3_mem_widthFour hP (hmem' i hi)
      have hconst := mod_four_eq_of_arithProg hl hmod
      rcases mod_four_of_d3_mem_widthFour hP (hmem' 0 (by omega)) with ha2 | ha3
      · simp only [Nat.cast_zero, zero_mul, add_zero] at ha2
        refine d1_ap_of_shifted (ax - 1) vx hvx fun i hi ↦ ?_
        have hstep := d1_mem_of_d3_mem_mod_two_widthFour hP (hmem' i hi) ((hconst i hi).trans ha2)
        have heq : ax - 1 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 1 := by omega
        rwa [heq]
      · simp only [Nat.cast_zero, zero_mul, add_zero] at ha3
        refine d1_ap_of_shifted (ax - 3) vx hvx fun i hi ↦ ?_
        have hstep := d1_mem_of_d3_mem_mod_three_widthFour hP (hmem' i hi) ((hconst i hi).trans ha3)
        have heq : ax - 3 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 3 := by omega
        rwa [heq]
  · rcases hrow.1 (Or.inr rfl) with rfl | rfl
    · refine d1_ap_of_shifted (ax - 2) vx hvx fun i hi ↦ ?_
      have heq : ax - 2 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 2 := by omega
      rw [heq]; exact d1_mem_of_u1_mem_widthFour hP (hmem' i hi)
    · have hmod : ∀ i : ℕ, i < l → (ax + (i : ℤ) * vx) % 4 = (0 : ℤ) % 4 ∨
          (ax + (i : ℤ) * vx) % 4 = ((0 : ℤ) + 1) % 4 := fun i hi ↦ by
        simpa using mod_four_of_u3_mem_widthFour hP (hmem' i hi)
      have hconst := mod_four_eq_of_arithProg hl hmod
      rcases mod_four_of_u3_mem_widthFour hP (hmem' 0 (by omega)) with ha0 | ha1
      · simp only [Nat.cast_zero, zero_mul, add_zero] at ha0
        refine d1_ap_of_shifted (ax + 1) vx hvx fun i hi ↦ ?_
        have hstep := d1_mem_of_u3_mem_mod_zero_widthFour hP (hmem' i hi) ((hconst i hi).trans ha0)
        have heq : ax + 1 + (i : ℤ) * vx = ax + (i : ℤ) * vx + 1 := by omega
        rwa [heq]
      · simp only [Nat.cast_zero, zero_mul, add_zero] at ha1
        refine d1_ap_of_shifted (ax - 1) vx hvx fun i hi ↦ ?_
        have hstep := d1_mem_of_u3_mem_mod_one_widthFour hP (hmem' i hi) ((hconst i hi).trans ha1)
        have heq : ax - 1 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 1 := by omega
        rwa [heq]
  · rcases hrow.2 (Or.inl rfl) with rfl | rfl
    · refine d1_ap_of_shifted (ax + 1) vx hvx fun i hi ↦ ?_
      have heq : ax + 1 + (i : ℤ) * vx = ax + (i : ℤ) * vx + 1 := by omega
      rw [heq]; exact d1_mem_of_r1_mem_widthFour hP (hmem' i hi)
    · exact d1_ap_of_shifted ax vx hvx fun i hi ↦ d1_mem_of_r2_mem_widthFour hP (hmem' i hi)
  · rcases hrow.2 (Or.inr rfl) with rfl | rfl
    · refine d1_ap_of_shifted (ax - 2) vx hvx fun i hi ↦ ?_
      have heq : ax - 2 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 2 := by omega
      rw [heq]; exact d1_mem_of_l1_mem_widthFour hP (hmem' i hi)
    · refine d1_ap_of_shifted (ax - 1) vx hvx fun i hi ↦ ?_
      have heq : ax - 1 + (i : ℤ) * vx = ax + (i : ℤ) * vx - 1 := by omega
      rw [heq]; exact d1_mem_of_l2_mem_widthFour hP (hmem' i hi)

end D1Lemma

/-! ### 4. A/B Unit Tilings and the AB Lemma -/

section ABLemma

/-- The four T-tetrominos forming a `4 × 4` Type I (`A`, `b = 0`) or Type II (`B`, `b = 1`)
Feller unit on `rectBoard 4 4`. -/
def fellerUnitTiles (b : Fin 2) : Finset Tetromino :=
  if b = 0 then
    {⟨.r, (0, 0)⟩, ⟨.d, (1, 0)⟩, ⟨.u, (0, 2)⟩, ⟨.l, (2, 1)⟩}
  else
    {⟨.d, (0, 0)⟩, ⟨.r, (0, 1)⟩, ⟨.u, (1, 2)⟩, ⟨.l, (2, 0)⟩}

/-- Definitional unfolding of `fellerUnitTiles`. -/
theorem fellerUnitTiles_def (b : Fin 2) :
    fellerUnitTiles b =
      if b = 0 then {⟨.r, (0, 0)⟩, ⟨.d, (1, 0)⟩, ⟨.u, (0, 2)⟩, ⟨.l, (2, 1)⟩}
      else {⟨.d, (0, 0)⟩, ⟨.r, (0, 1)⟩, ⟨.u, (1, 2)⟩, ⟨.l, (2, 0)⟩} := by rfl

private lemma fellerUnitTiles_subset_rectBoard {b : Fin 2} {t : Tetromino}
    (ht : t ∈ fellerUnitTiles b) : t.cells ⊆ rectBoard 4 4 := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  all_goals revert t ht; decide

private lemma fellerUnitTiles_pairwiseDisjoint (b : Fin 2) :
    ∀ t₁ ∈ fellerUnitTiles b, ∀ t₂ ∈ fellerUnitTiles b, t₁ ≠ t₂ → Disjoint t₁.cells t₂.cells := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> decide

private lemma fellerUnitTiles_cover (b : Fin 2) :
    ∀ p ∈ rectBoard 4 4, ∃ t ∈ fellerUnitTiles b, p ∈ t.cells := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> decide

/-- The `4 × (4 * k)` tiling obtained by concatenating Type I `A`-units (`c j = 0`) and Type II
`B`-units (`c j = 1`) according to a `2`-coloring `c : Fin k → Fin 2`. -/
def abTilingOfColoring {k : ℕ} (c : Fin k → Fin 2) : Finpartition (rectBoard (4 * k) 4) where
  parts := Finset.univ.biUnion fun j : Fin k ↦
    (fellerUnitTiles (c j)).image fun t ↦ (t.translate (4 * (j : ℤ), 0)).cells
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    change Disjoint A C
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hA hC
    rcases hA with ⟨j₁, t₁, ht₁, rfl⟩
    rcases hC with ⟨j₂, t₂, ht₂, rfl⟩
    by_cases hj : j₁ = j₂
    · subst hj
      have hdisj := fellerUnitTiles_pairwiseDisjoint (c j₁) t₁ ht₁ t₂ ht₂ (fun h ↦ hAC (by rw [h]))
      rw [Finset.disjoint_left] at hdisj ⊢
      intro p hp₁ hp₂
      rw [Tetromino.cells_translate, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨q₁, hq₁, hq₁eq⟩; rcases hp₂ with ⟨q₂, hq₂, hq₂eq⟩
      rcases Prod.mk.inj (hq₁eq.trans hq₂eq.symm) with ⟨h1, h2⟩
      exact hdisj hq₁ ((Prod.ext (by omega) (by omega) : q₁ = q₂) ▸ hq₂)
    · rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Tetromino.cells_translate, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨q₁, hq₁, hq₁eq⟩; rcases hp₂ with ⟨q₂, hq₂, hq₂eq⟩
      have hb₁ := mem_rectBoard.mp (fellerUnitTiles_subset_rectBoard ht₁ hq₁)
      have hb₂ := mem_rectBoard.mp (fellerUnitTiles_subset_rectBoard ht₂ hq₂)
      have hq12 := congrArg Prod.fst (hq₁eq.trans hq₂eq.symm)
      dsimp only at hq12
      exact hj (Fin.ext (by omega))
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, true_and, Finset.mem_image,
      mem_rectBoard]
    constructor
    · rintro ⟨_, ⟨j, t, ht, rfl⟩, hp⟩
      rw [Tetromino.cells_translate, Finset.mem_image] at hp
      rcases hp with ⟨q, hq, hqeq⟩
      have hqb := mem_rectBoard.mp (fellerUnitTiles_subset_rectBoard ht hq)
      rcases Prod.mk.inj hqeq with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨hx0, hxk, hy0, hy4⟩
      let j : Fin k := ⟨(x / 4).toNat, by omega⟩
      have hjx : (j : ℤ) = x / 4 := Int.toNat_of_nonneg (by omega)
      obtain ⟨t, ht, hpt⟩ := fellerUnitTiles_cover (c j) (x - 4 * (j : ℤ), y)
        (mem_rectBoard.mpr ⟨by omega, by omega, hy0, hy4⟩)
      refine ⟨(t.translate (4 * (j : ℤ), 0)).cells, ⟨j, t, ht, rfl⟩, ?_⟩
      rw [Tetromino.cells_translate, Finset.mem_image]
      exact ⟨(x - 4 * (j : ℤ), y), hpt, Prod.ext (by simp) (by simp)⟩
  bot_notMem := by
    intro hbot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hbot
    rcases hbot with ⟨_, t, _, heq⟩
    exact (t.translate _).cells_nonempty.ne_empty heq

/-- Definitional unfolding of the parts of `abTilingOfColoring`. -/
theorem parts_abTilingOfColoring_def {k : ℕ} (c : Fin k → Fin 2) :
    (abTilingOfColoring c).parts = Finset.univ.biUnion fun j : Fin k ↦
      (fellerUnitTiles (c j)).image fun t ↦ (t.translate (4 * (j : ℤ), 0)).cells := by rfl

/-- Parts of `abTilingOfColoring c`. -/
@[simp]
theorem parts_abTilingOfColoring {k : ℕ} (c : Fin k → Fin 2) :
    (abTilingOfColoring c).parts = Finset.univ.biUnion fun j : Fin k ↦
      (fellerUnitTiles (c j)).image fun t ↦ (t.translate (4 * (j : ℤ), 0)).cells := by rfl

/-- Every `abTilingOfColoring c` is an exact T-tetromino tiling of `rectBoard (4 * k) 4`. -/
theorem isTetrominoTiling_abTilingOfColoring {k : ℕ} (c : Fin k → Fin 2) :
    (abTilingOfColoring c).IsTetrominoTiling := by
  intro part hpart
  simp only [parts_abTilingOfColoring, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hpart
  rcases hpart with ⟨j, t, _, rfl⟩
  exact ⟨t.translate (4 * (j : ℤ), 0), rfl⟩

/-- The `A`/`B`-unit replacement `AB(P)` of a `4 × (4 * k)` tiling `P`. -/
def abTiling {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) :
    Finpartition (rectBoard (4 * k) 4) :=
  abTilingOfColoring (widthFourBlockColor P)

/-- Definitional unfolding of `abTiling`. -/
theorem abTiling_def {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) :
    abTiling P = abTilingOfColoring (widthFourBlockColor P) := by rfl

/-- Every `abTiling P` is an exact T-tetromino tiling of `rectBoard (4 * k) 4`. -/
theorem isTetrominoTiling_abTiling {k : ℕ} (P : Finpartition (rectBoard (4 * k) 4)) :
    (abTiling P).IsTetrominoTiling :=
  isTetrominoTiling_abTilingOfColoring (widthFourBlockColor P)

/-- Characterization of `d1` tiles in `abTilingOfColoring c`. -/
theorem d1_mem_abTilingOfColoring_iff {k : ℕ} (c : Fin k → Fin 2) (x : ℤ) :
    (⟨.d, (x, 0)⟩ : Tetromino).cells ∈ (abTilingOfColoring c).parts ↔
      ∃ j : Fin k, x = 4 * (j : ℤ) + (if c j = 0 then 1 else 0) := by
  simp only [parts_abTilingOfColoring, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨j, t, ht, heq⟩
    have hteq := Tetromino.cells_injective heq
    have hb : c j = 0 ∨ c j = 1 := by omega
    rcases hb with hcj | hcj
    · simp only [fellerUnitTiles_def, hcj, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [Tetromino.translate_def] at hteq
      exact ⟨j, by simp [hcj]; omega⟩
    · simp only [fellerUnitTiles_def, hcj, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [Tetromino.translate_def] at hteq
      exact ⟨j, by simp [hcj]; omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j, ⟨.d, (if c j = 0 then 1 else 0, 0)⟩, ?_, ?_⟩
    · have hb : c j = 0 ∨ c j = 1 := by omega
      rcases hb with hcj | hcj <;> simp [fellerUnitTiles_def, hcj]
    · congr 1; ext <;> simp [Tetromino.translate_def, add_comm]

/-- `abTiling P` preserves all `d1` tiles of `P`. -/
theorem d1_mem_abTiling_iff {k : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) (x : ℤ) :
    (⟨.d, (x, 0)⟩ : Tetromino).cells ∈ (abTiling P).parts ↔
      (⟨.d, (x, 0)⟩ : Tetromino).cells ∈ P.parts :=
  (d1_mem_abTilingOfColoring_iff (widthFourBlockColor P) x).trans
    (d1_mem_parts_iff_widthFourBlockColor hP x).symm

/-- `P` and `abTiling P` have the same `d1` arithmetic progressions of any length `l`. -/
theorem hasTileArithProgD1_abTiling_iff {k l : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) :
    HasTileArithProgD1 P l ↔ HasTileArithProgD1 (abTiling P) l := by
  simp only [hasTileArithProgD1_iff, isTileArithProg_iff]
  constructor <;> rintro ⟨⟨dir, ⟨x, y⟩⟩, ⟨dx, dy⟩, rfl, rfl, rfl, hne, hmem⟩ <;>
    refine ⟨⟨.d, (x, 0)⟩, (dx, 0), rfl, rfl, rfl, hne, fun i hi ↦ ?_⟩
  · have hm := hmem i hi
    simp only [Tetromino.translate_def] at hm ⊢
    exact (d1_mem_abTiling_iff hP _).mpr hm
  · have hm := hmem i hi
    simp only [Tetromino.translate_def] at hm ⊢
    exact (d1_mem_abTiling_iff hP _).mp hm

private lemma mem_fellerUnitTiles_of_four_mul_one {P : Finpartition (rectBoard (4 * 1) 4)}
    (hP : P.IsTetrominoTiling) {t : Tetromino} (ht : t.cells ∈ P.parts) :
    t ∈ fellerUnitTiles (widthFourBlockColor P 0) := by
  obtain ⟨j, hj⟩ := widthFour_tile_classification hP ht
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hsub := P.subset ht
  rcases hj with ⟨hc0, _, hc⟩ | ⟨hc1, _, hc⟩
  · simp only [fellerUnitTiles_def, hc0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · have := mem_rectBoard.mp (hsub (by simp :
        (4, 0) ∈ (⟨.u, (4 * (0 : ℤ) + 3, 0)⟩ : Tetromino).cells)); omega
    · have := mem_rectBoard.mp (hsub (by simp :
        (4, 2) ∈ (⟨.d, (4 * (0 : ℤ) + 2, 2)⟩ : Tetromino).cells)); omega
  · simp only [fellerUnitTiles_def, hc1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · have := mem_rectBoard.mp (hsub (by simp :
        (4, 1) ∈ (⟨.u, (4 * (0 : ℤ) + 2, 0)⟩ : Tetromino).cells)); omega
    · have := mem_rectBoard.mp (hsub (by simp :
        (4, 2) ∈ (⟨.d, (4 * (0 : ℤ) + 3, 2)⟩ : Tetromino).cells)); omega

private lemma fellerUnitTiles_dir_inj : ∀ b : Fin 2,
    ∀ t₁ ∈ fellerUnitTiles b, ∀ t₂ ∈ fellerUnitTiles b, t₁.dir = t₂.dir → t₁ = t₂ := by
  decide

private lemma not_hasTileArithProg_two_four_one {P : Finpartition (rectBoard (4 * 1) 4)}
    (hP : P.IsTetrominoTiling) : ¬ HasTileArithProg P 2 := by
  intro h
  obtain ⟨t₀, ⟨vx, vy⟩, hvap⟩ := hasTileArithProg_iff.mp h
  obtain ⟨hv, hmem⟩ := isTileArithProg_iff.mp hvap
  have ht0 := mem_fellerUnitTiles_of_four_mul_one hP (hmem 0 (by omega))
  have ht1 := mem_fellerUnitTiles_of_four_mul_one hP (hmem 1 (by omega))
  have heq := fellerUnitTiles_dir_inj _ _ ht1 _ ht0 (by simp)
  have hanc := congrArg Tetromino.anchor heq
  simp only [Tetromino.translate_anchor, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
    one_mul, Prod.mk.injEq] at hanc
  exact hv (Prod.ext (by omega) (by omega))

/-- For any coloring `c : Fin 1 → Fin 2`, `abTilingOfColoring c` on `rectBoard 4 4` contains no
`2`-term tile arithmetic progression. -/
theorem not_hasTileArithProg_abTilingOfColoring_two_four_four (c : Fin 1 → Fin 2) :
    ¬ HasTileArithProg (abTilingOfColoring c) 2 :=
  not_hasTileArithProg_two_four_one (isTetrominoTiling_abTilingOfColoring c)

private lemma hasTileArithProg_two_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {P : Finpartition (rectBoard (4 * k) 4)} (hP : P.IsTetrominoTiling) :
    HasTileArithProg P 2 := by
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  let x₀ : ℤ := if widthFourBlockColor P j0 = 0 then 1 else 0
  let x₁ : ℤ := 4 + if widthFourBlockColor P j1 = 0 then 1 else 0
  have hx0 := (d1_mem_parts_iff_widthFourBlockColor hP x₀).mpr ⟨j0, by simp [j0, x₀]⟩
  have hx1 := (d1_mem_parts_iff_widthFourBlockColor hP x₁).mpr ⟨j1, by simp [j1, x₁]⟩
  refine hasTileArithProg_iff.mpr ⟨⟨.d, (x₀, 0)⟩, (x₁ - x₀, 0), isTileArithProg_iff.mpr ⟨?_, ?_⟩⟩
  · intro h0
    have := congrArg Prod.fst h0; dsimp only [x₀, x₁] at this; split_ifs at this <;> omega
  · intro i hi
    have hi2 : i < 2 := hi
    rcases i with _ | _ | i
    · simpa [Tetromino.translate_def] using hx0
    · simpa [Tetromino.translate_def] using hx1
    · omega

/-- The `AB` lemma: for every exact T-tetromino tiling `P` of `rectBoard (4 * k) 4` and every
length `l : ℕ`, `P` contains an `l`-term tile arithmetic progression iff `abTiling P` does. -/
theorem hasTileArithProg_iff_abTiling {k l : ℕ} {P : Finpartition (rectBoard (4 * k) 4)}
    (hP : P.IsTetrominoTiling) :
    HasTileArithProg P l ↔ HasTileArithProg (abTiling P) l := by
  have hAB : (abTiling P).IsTetrominoTiling := isTetrominoTiling_abTiling P
  have hzero_no : ∀ {Q : Finpartition (rectBoard (4 * 0) 4)} {m : ℕ}, 1 ≤ m →
      Q.IsTetrominoTiling → ¬ HasTileArithProg Q m := by
    intro Q m hm hQ hAP
    have hle := hAP.card_parts_ge
    have hcard := card_parts_mul_four_of_isTetrominoTiling hQ
    rw [card_rectBoard] at hcard; have : #Q.parts = 0 := by omega
    omega
  rcases Nat.lt_trichotomy l 2 with hl2 | rfl | hl3
  · have hl01 : l = 0 ∨ l = 1 := by omega
    rcases hl01 with rfl | rfl
    · simp only [hasTileArithProg_zero]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨fun h ↦ absurd h (hzero_no le_rfl hP), fun h ↦ absurd h (hzero_no le_rfl hAB)⟩
      · have hne : (rectBoard (4 * k) 4).Nonempty :=
          ⟨(0, 0), mem_rectBoard.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩
        exact ⟨fun _ ↦ hasTileArithProg_one_of_nonempty hAB hne,
          fun _ ↦ hasTileArithProg_one_of_nonempty hP hne⟩
  · rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      exact ⟨fun h ↦ absurd h (hzero_no (by omega) hP),
        fun h ↦ absurd h (hzero_no (by omega) hAB)⟩
    · have hp1 := not_hasTileArithProg_two_four_one hP
      have hab1 := not_hasTileArithProg_two_four_one hAB
      exact ⟨fun h ↦ absurd h hp1, fun h ↦ absurd h hab1⟩
    · exact ⟨fun _ ↦ hasTileArithProg_two_of_two_le hk2 hAB,
        fun _ ↦ hasTileArithProg_two_of_two_le hk2 hP⟩
  · exact (hasTileArithProg_iff_hasTileArithProgD1_widthFour hl3 hP).trans
      ((hasTileArithProgD1_abTiling_iff hP).trans
        (hasTileArithProg_iff_hasTileArithProgD1_widthFour hl3 hAB).symm)

/-- A monochromatic `l`-term arithmetic progression in `c : Fin k → Fin 2` yields an `l`-term
tile arithmetic progression in `abTilingOfColoring c`. -/
theorem abTilingOfColoring_hasTileArithProg_of_hasMonoArithProg {k l : ℕ}
    {c : Fin k → Fin 2} (h : Nat.HasMonoArithProg k (fun _ : Fin 2 ↦ l) c) :
    HasTileArithProg (abTilingOfColoring c) l := by
  rcases Nat.eq_zero_or_pos l with rfl | _
  · exact hasTileArithProg_zero _
  · obtain ⟨col, a, d, hd, hu⟩ := Nat.hasMonoArithProg_iff.mp h
    let off : ℤ := if col = 0 then 1 else 0
    refine hasTileArithProg_iff.mpr
      ⟨⟨.d, (4 * (a : ℤ) + off, 0)⟩, (4 * (d : ℤ), 0), isTileArithProg_iff.mpr ⟨?_, ?_⟩⟩
    · intro h0; have := congrArg Prod.fst h0; omega
    · intro u hlt
      obtain ⟨hu_lt, hcu⟩ := hu u hlt
      have heq : ((⟨.d, (4 * (a : ℤ) + off, 0)⟩ : Tetromino).translate
          ((u : ℤ) * (4 * (d : ℤ)), (u : ℤ) * 0)).cells =
          (⟨.d, (4 * ((⟨a + u * d, hu_lt⟩ : Fin k) : ℤ) +
            (if c ⟨a + u * d, hu_lt⟩ = 0 then 1 else 0), 0)⟩ : Tetromino).cells := by
        congr 1; ext
        · rfl
        · dsimp only [Tetromino.translate_anchor, off]; rw [hcu]; push_cast; ring
        · simp [Tetromino.translate_anchor]
      rw [heq]
      exact (d1_mem_abTilingOfColoring_iff c _).mpr ⟨⟨a + u * d, hu_lt⟩, rfl⟩

private lemma hasMonoArithProg_of_d1_pos {k l : ℕ} (hl : 3 ≤ l) (c : Fin k → Fin 2)
    {x₀ dx : ℤ} (hdx : 0 < dx)
    (hmem : ∀ i : ℕ, i < l → (⟨.d, (x₀ + (i : ℤ) * dx, 0)⟩ : Tetromino).cells ∈
      (abTilingOfColoring c).parts) :
    Nat.HasMonoArithProg k (fun _ : Fin 2 ↦ l) c := by
  have hmem_d1 : ∀ i : ℕ, i < l →
      ∃ j : Fin k, x₀ + (i : ℤ) * dx = 4 * (j : ℤ) + (if c j = 0 then 1 else 0) :=
    fun i hi ↦ (d1_mem_abTilingOfColoring_iff c _).mp (hmem i hi)
  have hmod : ∀ i : ℕ, i < l → (x₀ + (i : ℤ) * dx) % 4 = (0 : ℤ) % 4 ∨
      (x₀ + (i : ℤ) * dx) % 4 = ((0 : ℤ) + 1) % 4 := by
    intro i hi; obtain ⟨j, hj⟩ := hmem_d1 i hi; rw [hj]; split_ifs <;> [right; left] <;> omega
  have hdmod : dx % 4 = 0 := mod_four_step_eq_zero_of_arithProg hl hmod
  have hconst := mod_four_eq_of_arithProg hl hmod
  let col : Fin 2 := if x₀ % 4 = 1 then 0 else 1
  let d : ℕ := (dx / 4).toNat
  have hd_pos : 0 < d := by omega
  have hdx_eq : dx = 4 * (d : ℤ) := by omega
  obtain ⟨j0, hj0⟩ := hmem_d1 0 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hj0
  refine Nat.hasMonoArithProg_iff.mpr ⟨col, j0.1, d, hd_pos, fun u hu ↦ ?_⟩
  obtain ⟨ju, hju⟩ := hmem_d1 u hu
  have hrem : (if c ju = 0 then 1 else 0 : ℤ) = x₀ % 4 := by
    have := hconst u hu
    have : (4 * (ju : ℤ) + (if c ju = 0 then 1 else 0)) % 4 =
        if c ju = 0 then 1 else 0 := by split_ifs <;> omega
    omega
  have hrem0 : (if c j0 = 0 then 1 else 0 : ℤ) = x₀ % 4 := by
    have : (4 * (j0 : ℤ) + (if c j0 = 0 then 1 else 0)) % 4 =
        if c j0 = 0 then 1 else 0 := by split_ifs <;> omega
    omega
  have hj_eq : (j0 : ℤ) + (u : ℤ) * (d : ℤ) = (ju : ℤ) := by
    have hud : (u : ℤ) * dx = 4 * ((u : ℤ) * (d : ℤ)) := by rw [hdx_eq]; ring
    have hju' : 4 * (ju : ℤ) + (if c ju = 0 then 1 else 0) = x₀ + (u : ℤ) * dx := hju.symm
    rw [hj0, hud, hrem0, hrem] at hju'
    omega
  have hnat : j0.1 + u * d = ju.1 := by zify; exact hj_eq
  have hu_lt : j0.1 + u * d < k := hnat ▸ ju.2
  refine ⟨hu_lt, ?_⟩
  have hfin : (⟨j0.1 + u * d, hu_lt⟩ : Fin k) = ju := Fin.ext hnat
  rw [hfin]; dsimp only [col]
  have hcj : c ju = 0 ∨ c ju = 1 := by omega
  rcases hcj with hcj0 | hcj1
  · simp only [hcj0, ↓reduceIte] at hrem; simp [hcj0, ← hrem]
  · simp only [hcj1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hrem
    simp [hcj1, ← hrem]

/-- For `l ≥ 3`, `abTilingOfColoring c` contains an `l`-term tile arithmetic progression iff `c`
contains a monochromatic `l`-term arithmetic progression. -/
theorem hasTileArithProg_abTilingOfColoring_iff {k l : ℕ} (hl : 3 ≤ l)
    (c : Fin k → Fin 2) :
    HasTileArithProg (abTilingOfColoring c) l ↔
      Nat.HasMonoArithProg k (fun _ : Fin 2 ↦ l) c := by
  refine ⟨fun h ↦ ?_, abTilingOfColoring_hasTileArithProg_of_hasMonoArithProg⟩
  obtain ⟨t₀, v, ht0dir, ht0y, hvy, hvap⟩ :=
    hasTileArithProgD1_iff.mp
      ((hasTileArithProg_iff_hasTileArithProgD1_widthFour hl
        (isTetrominoTiling_abTilingOfColoring c)).mp h)
  obtain ⟨hv, hmem⟩ := isTileArithProg_iff.mp hvap
  rcases t₀ with ⟨dir, ⟨x₀, y₀⟩⟩
  rcases v with ⟨dx, dy⟩
  dsimp only at ht0dir ht0y hvy
  subst ht0dir ht0y hvy
  have hdx : dx ≠ 0 := fun h0 ↦ hv (Prod.ext h0 rfl)
  have hmem' : ∀ i : ℕ, i < l →
      (⟨.d, (x₀ + (i : ℤ) * dx, 0)⟩ : Tetromino).cells ∈ (abTilingOfColoring c).parts :=
    fun i hi ↦ by simpa [Tetromino.translate_def] using hmem i hi
  rcases lt_or_gt_of_ne hdx with hneg | hpos
  · refine hasMonoArithProg_of_d1_pos hl c (x₀ := x₀ + ((l - 1 : ℕ) : ℤ) * dx) (dx := -dx)
      (by omega) fun i hi ↦ ?_
    have hidx : x₀ + ((l - 1 : ℕ) : ℤ) * dx + (i : ℤ) * (-dx) =
        x₀ + ((l - 1 - i : ℕ) : ℤ) * dx := by
      have hcast : ((l - 1 - i : ℕ) : ℤ) = ((l - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      rw [hcast]; ring
    rw [hidx]; exact hmem' (l - 1 - i) (by omega)
  · exact hasMonoArithProg_of_d1_pos hl c hpos hmem'

end ABLemma

/-! ### 5. Main Width-4 Theorem: `T_4(l) = 4 W(2, l)` and `L(4, 4) = 1` -/

section WidthFourMain

private lemma not_tetrominoArrows_four_mul_one : ∀ W : ℕ, W = 4 * 1 → ¬ TetrominoArrows 4 W 2 := by
  rintro _ rfl
  rw [tetrominoArrows_iff]
  intro harr
  exact not_hasTileArithProg_abTilingOfColoring_two_four_four (fun _ : Fin 1 ↦ (0 : Fin 2))
    (harr _ (isTetrominoTiling_abTilingOfColoring _))

/-- Every `4 × 4` T-tetromino tiling avoids `2`-term arithmetic progressions, so `(4, 4) ¬→ 2`. -/
theorem not_tetrominoArrows_four_four_two : ¬ TetrominoArrows 4 4 2 :=
  not_tetrominoArrows_four_mul_one 4 rfl

/-- Exact extremal progression length on the `4 × 4` square: `L(4, 4) = 1`. -/
theorem tetrominoMaxAP_four_four : tetrominoMaxAP 4 4 = 1 :=
  (tetrominoMaxAP_eq_iff (by decide) (by decide)).mpr
    ⟨tetrominoArrows_one (by omega) (by omega), not_tetrominoArrows_four_four_two⟩

/-- Upper-bound arrow for width `4`: for all `l ≥ 3`, `(4, 4 * W(2, l)) → l`. -/
theorem tetrominoArrows_four_vanDerWaerden {l : ℕ} (hl : 3 ≤ l) :
    TetrominoArrows 4 (4 * Nat.vanDerWaerden 2 l) l := by
  rw [tetrominoArrows_iff]
  intro P hP
  have hmono : Nat.HasMonoArithProg (Nat.vanDerWaerden 2 l) (fun _ : Fin 2 ↦ l)
      (widthFourBlockColor P) :=
    Nat.isArithProgRamsey_vanDerWaerden 2 l (widthFourBlockColor P)
  have hab : HasTileArithProg (abTiling P) l :=
    (hasTileArithProg_abTilingOfColoring_iff hl (widthFourBlockColor P)).mpr hmono
  exact (hasTileArithProg_iff_abTiling hP).mpr hab

/-- Lower bound for width `4`: for all `l ≥ 3` and every positive multiple `T` of `4` strictly
below `4 * W(2, l)`, `(4, T) ¬→ l`. -/
theorem not_tetrominoArrows_four_lt {l T : ℕ} (hl : 3 ≤ l) (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 4 * Nat.vanDerWaerden 2 l) : ¬ TetrominoArrows 4 T l := by
  rcases h4 with ⟨k, rfl⟩
  have hk_pos : 0 < k := by omega
  have hltW : k < Nat.vanDerWaerden 2 l := by omega
  have hnoRam : ¬ Nat.IsArithProgRamsey k (fun _ : Fin 2 ↦ l) :=
    Nat.lt_vanDerWaerden_iff.mp hltW
  obtain ⟨c, hc⟩ := Nat.not_isArithProgRamsey_iff.mp hnoRam
  rw [tetrominoArrows_iff]
  intro harr
  have htile := harr (abTilingOfColoring c) (isTetrominoTiling_abTilingOfColoring c)
  exact hc ((hasTileArithProg_abTilingOfColoring_iff hl c).mp htile)

/-- Width-4 case of the tile Ramsey theorem: for all `l ≥ 3`, `T_4(l) = 4 * W(2, l)`. -/
theorem tetrominoRamsey_four_eq {l : ℕ} (hl : 3 ≤ l) :
    tetrominoRamsey 4 l = 4 * Nat.vanDerWaerden 2 l := by
  have hW_pos : 0 < Nat.vanDerWaerden 2 l := by
    have hle := Nat.le_vanDerWaerden (by omega : 1 ≤ 2) l
    omega
  have hpos : 0 < 4 * Nat.vanDerWaerden 2 l := by omega
  have hdvd : 4 ∣ 4 * Nat.vanDerWaerden 2 l := dvd_mul_right 4 _
  have harr := tetrominoArrows_four_vanDerWaerden hl
  refine le_antisymm (tetrominoRamsey_le hpos hdvd harr) ?_
  exact le_tetrominoRamsey ⟨4 * Nat.vanDerWaerden 2 l, hpos, hdvd, harr⟩
    fun T hT h4 hlt ↦ not_tetrominoArrows_four_lt hl hT h4 hlt

end WidthFourMain

end Papers.arxiv_2207_00533
