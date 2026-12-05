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

public import Papers.arxiv_2207_00533.Defs
public import Papers.arxiv_2207_00533.BasicResults
public import Papers.arxiv_2207_00533.WidthFour
public import Papers.arxiv_2207_00533.FiniteTilings12
public import Papers.arxiv_2207_00533.FiniteTilings16A
public import Papers.arxiv_2207_00533.FiniteTilings16B
public import PaperLib.Combinatorics.BoardTiling.TetrominoChainGraph
public import PaperLib.Combinatorics.Ramsey.CyclicProgression

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chain Graphs, Main Tile Ramsey Theorem, Monotonicity, and Exact Values

Formalization of Sections 4 and 5 of *T-Tetrominos in Arithmetic Progression* under standard Lean
axioms:

1. **Chain-graph interfaces**: equivalence between `l`-term T-tetromino arithmetic progressions and
   shaded-arrow progressions (`l ≥ 3`), the modulo-`4` step congruence, and forward/backward HV
   cycle-orientation characterizations.
2. **General upper bound**: for any positive height `h` and progression length `l ≥ 1`,
   `4 * W(2, l) ≤ w` forces a `d1` (hence tile) arithmetic progression of length `l`, yielding
   `T_w(l) ≤ 4 * W(2, l)`.
3. **Stacked A/B tilings**: vertical stacking of `r` identical `A`/`B`-unit rows yields a
   `4 * r × 4 * k` tiling avoiding `l`-term tile progressions whenever `r < l`, `3 ≤ l`, and the
   underlying `2`-coloring avoids monochromatic `l`-term progressions.
4. **Main tile Ramsey theorem**: `T_4(l) = T_8(l) = T_{12}(l) = T_{16}(l) = 4 * W(2, l)` for all
   `l ≥ 3`.
5. **Monotonicity and exact values**: full characterization of `(h, w) → l` for
   `h ∈ {4, 8, 12, 16}`, monotonicity of `L(h, w)` in `w` for those heights, the lower bound
   `40 < W(2, 5)`, and exact evaluations of `L(h, w)`.

## Main declarations

- `Papers.arxiv_2207_00533.hasTileArithProg_iff_hasShadedArrowAP`,
  `Papers.arxiv_2207_00533.three_term_tileAP_step_mod_four`,
  `Papers.arxiv_2207_00533.exists_hvWhiteChoice_of_tiling`,
  `Papers.arxiv_2207_00533.finpartitionOfCycleOrientationHV_spec`: chain-graph lemmas.
- `Papers.arxiv_2207_00533.tetrominoArrows_of_four_mul_vanDerWaerden_le`,
  `Papers.arxiv_2207_00533.tetrominoRamsey_le_four_mul_vanDerWaerden`: general `4 * W(2, l)`
  upper bound.
- `Papers.arxiv_2207_00533.stackedABTiling`,
  `Papers.arxiv_2207_00533.not_hasTileArithProg_stackedABTiling`,
  `Papers.arxiv_2207_00533.not_tetrominoArrows_stacked_lt`: stacked `A`/`B`-unit lower bound.
- `Papers.arxiv_2207_00533.tetrominoRamsey_eight_eq`,
  `Papers.arxiv_2207_00533.tetrominoRamsey_twelve_eq`,
  `Papers.arxiv_2207_00533.tetrominoRamsey_sixteen_eq`,
  `Papers.arxiv_2207_00533.tetrominoRamsey_four_eight_twelve_sixteen`: main tile Ramsey theorem
  for widths `4, 8, 12, 16`.
- `Papers.arxiv_2207_00533.tetrominoArrows_two_of_eight_le`,
  `Papers.arxiv_2207_00533.tetrominoArrows_small_width_iff`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_mono_width`,
  `Papers.arxiv_2207_00533.forty_lt_vanDerWaerden_two_five`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_twelve_twenty`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_twenty_twenty`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_sixteen_136`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_small_width_eq_two`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_small_width_eq_three`,
  `Papers.arxiv_2207_00533.tetrominoMaxAP_small_width_eq_four`: arrow characterization,
  monotonicity, and exact extremal values.

## Source correspondence

Formalizes Sections 4 and 5 of `TileRamseyNumbers.tex`
(`arXiv:2207.00533v1`):
- Section 4: `\label{lemma-bijection}`, and the proof of `\label{thm-4812}` for widths `8, 12, 16`.
- Section 5 (`Exact values`): monotonicity of `L(h, w)` for `h ∈ {4, 8, 12, 16}` and exact
  evaluations of `L(h, w)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00533

open Combinatorics.Grid Finset

/-! ### 1. Chain-Graph Interfaces -/

section ChainGraphInterfaces

/-- For `l ≥ 3`, an exact T-tetromino tiling of `rectBoard (2 * m) (2 * n)` contains an `l`-term
tile arithmetic progression iff its chain graph contains an `l`-term shaded-arrow arithmetic
progression. -/
theorem hasTileArithProg_iff_hasShadedArrowAP {m n l : ℕ} (hl : 3 ≤ l)
    {P : Finpartition (rectBoard (2 * m) (2 * n))} (hP : P.IsTetrominoTiling) :
    HasTileArithProg P l ↔ HasShadedArrowAP m n l (chainDirGridOfTiling P hP) := by
  have hiff : HasTileArithProg P l ↔ P.HasTetrominoAP l := by
    simp only [hasTileArithProg_iff, isTileArithProg_iff, Finpartition.hasTetrominoAP_iff]
  exact hiff.trans (hP.hasTetrominoAP_iff_hasShadedArrowAP hl)

/-- Any step vector `v` supporting a tile arithmetic progression of length at least `3` in an exact
T-tetromino tiling of a rectangle satisfies `(v.1, v.2) ≡ (0, 0)` or `(2, 2) (mod 4)`. -/
theorem three_term_tileAP_step_mod_four {W H l : ℕ} (hl : 3 ≤ l)
    {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {t₀ : Tetromino} {v : ℤ × ℤ} (hAP : IsTileArithProg P l t₀ v) :
    (v.1 % 4 = 0 ∧ v.2 % 4 = 0) ∨ (v.1 % 4 = 2 ∧ v.2 % 4 = 2) := by
  have h0 : t₀.IsWalkupValid := by
    have hm := hP.walkupValid (hAP.mem_parts (i := 0) (by omega))
    simpa [Tetromino.translate_def] using hm
  have h1 : (t₀.translate v).IsWalkupValid := by
    have hm := hP.walkupValid (hAP.mem_parts (i := 1) (by omega))
    simpa [Tetromino.translate_def] using hm
  have h2 : (t₀.translate (2 * v.1, 2 * v.2)).IsWalkupValid := by
    have hm := hP.walkupValid (hAP.mem_parts (i := 2) (by omega))
    simpa [Tetromino.translate_def] using hm
  exact h0.three_term_translate_mod_four h1 h2

/-- Forward HV characterization: every exact T-tetromino tiling of `rectBoard (2 * m) (2 * n)`
with positive even `m, n` induces a cycle orientation of the HV chain graph for some white
antiblock choice. -/
theorem exists_hvWhiteChoice_of_tiling {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) {P : Finpartition (rectBoard (2 * m) (2 * n))}
    (hP : P.IsTetrominoTiling) :
    ∃ h : HVWhiteChoice m n, IsCycleOrientationOfHV m n h (chainDirGridOfTiling P hP) :=
  hP.exists_hvWhiteChoice hm hn hme hne

/-- Backward HV characterization: every cycle orientation `g` of the HV chain graph on a
`2 * m × 2 * n` board (`m, n` positive and even) produces an exact T-tetromino tiling whose chain
graph recovers `g`. -/
theorem finpartitionOfCycleOrientationHV_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hme : Even m) (hne : Even n) (h : HVWhiteChoice m n) (g : Fin m → Fin n → BlockDir)
    (hg : IsCycleOrientationOfHV m n h g) :
    (finpartitionOfCycleOrientationHV hm hn hme hne h g hg).IsTetrominoTiling ∧
      chainDirGridOfTiling (finpartitionOfCycleOrientationHV hm hn hme hne h g hg)
        (isTetrominoTiling_finpartitionOfCycleOrientationHV hm hn hme hne h g hg) = g :=
  ⟨isTetrominoTiling_finpartitionOfCycleOrientationHV hm hn hme hne h g hg,
   chainDirGridOfTiling_finpartitionOfCycleOrientationHV hm hn hme hne h g hg⟩

end ChainGraphInterfaces

/-! ### 2. General Upper Bound `T_w(l) ≤ 4 * W(2, l)` -/

section GeneralUpperBound

private lemma tile_covering_four_mul_add_one_zero {t : Tetromino} (hv : t.IsWalkupValid)
    (hnn : ∀ p ∈ t.cells, 0 ≤ p.2) {k : ℤ} (hmem : (4 * k + 1, 0) ∈ t.cells) :
    t = ⟨.d, (4 * k, 0)⟩ ∨ t = ⟨.d, (4 * k + 1, 0)⟩ := by
  rcases t with ⟨dir, ⟨ax, ay⟩⟩
  rw [Tetromino.isWalkupValid_def] at hv
  cases dir
  · rw [Tetromino.mem_cells_d] at hmem
    have hay : 0 ≤ ay := hnn (ax, ay) (Tetromino.mem_cells_d.mpr (Or.inl rfl))
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · right; ext <;> dsimp <;> omega
    · left; ext <;> dsimp <;> omega
    · exfalso; dsimp only at hv; omega
    · omega
  · rw [Tetromino.mem_cells_u] at hmem
    have hay : 0 ≤ ay := hnn (ax + 1, ay) (Tetromino.mem_cells_u.mpr (Or.inl rfl))
    dsimp only at hv
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · rw [Tetromino.mem_cells_r] at hmem
    have hay : 0 ≤ ay := hnn (ax, ay) (Tetromino.mem_cells_r.mpr (Or.inl rfl))
    dsimp only at hv
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · rw [Tetromino.mem_cells_l] at hmem
    have hay : 0 ≤ ay := hnn (ax + 1, ay) (Tetromino.mem_cells_l.mpr (Or.inl rfl))
    dsimp only at hv
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- General upper-bound arrow: for any `h > 0` and `4 * W(2, l) ≤ w`, every exact T-tetromino
tiling of `rectBoard w h` contains an `l`-term arithmetic progression of T-tetrominos (realized
along the bottom boundary `y = 0`). -/
theorem tetrominoArrows_of_four_mul_vanDerWaerden_le {h w l : ℕ} (hh : 0 < h)
    (hw : 4 * Nat.vanDerWaerden 2 l ≤ w) : TetrominoArrows h w l := by
  refine tetrominoArrows_iff.mpr fun P hP ↦ ?_
  let N : ℕ := Nat.vanDerWaerden 2 l
  have hd1_or : ∀ k : Fin N,
      (⟨.d, (4 * (k.1 : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts ∨
      (⟨.d, (4 * (k.1 : ℤ) + 1, 0)⟩ : Tetromino).cells ∈ P.parts := by
    intro k
    have hcell : (4 * (k.1 : ℤ) + 1, 0) ∈ rectBoard w h :=
      mem_rectBoard.mpr ⟨by omega, by omega, le_rfl, by omega⟩
    obtain ⟨part, hpart, hp⟩ := P.exists_mem hcell
    obtain ⟨t, rfl⟩ := hP part hpart
    have hnn : ∀ p ∈ t.cells, 0 ≤ p.2 := fun p hp' ↦ (mem_rectBoard.mp (P.subset hpart hp')).2.2.1
    rcases tile_covering_four_mul_add_one_zero (hP.walkupValid hpart) hnn hp with rfl | rfl
    · exact Or.inl hpart
    · exact Or.inr hpart
  let c : Fin N → Fin 2 := fun k ↦
    if (⟨.d, (4 * (k.1 : ℤ), 0)⟩ : Tetromino).cells ∈ P.parts then 0 else 1
  have hvdw := Nat.isArithProgRamsey_iff.mp (Nat.isArithProgRamsey_vanDerWaerden 2 l) c
  rcases Nat.hasMonoArithProg_iff.mp hvdw with ⟨col, a, d, hd, hap⟩
  let off : ℤ := if col = 0 then 0 else 1
  refine hasTileArithProg_iff.mpr
    ⟨⟨.d, (4 * (a : ℤ) + off, 0)⟩, (4 * (d : ℤ), 0), isTileArithProg_iff.mpr ⟨?_, ?_⟩⟩
  · intro h0
    have := congrArg Prod.fst h0
    omega
  · intro u hu
    obtain ⟨huN, hcu⟩ := hap u hu
    let ku : Fin N := ⟨a + u * d, huN⟩
    have hmem_ku : (⟨.d, (4 * (ku.1 : ℤ) + off, 0)⟩ : Tetromino).cells ∈ P.parts := by
      dsimp only [c, off] at hcu ⊢
      split_ifs at hcu with h0
      · have hcol0 : col = 0 := hcu.symm
        simp only [hcol0, ↓reduceIte, add_zero]
        exact h0
      · have hcol1 : col = 1 := hcu.symm
        simp only [hcol1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        exact (hd1_or ku).resolve_left h0
    have htr : ((⟨.d, (4 * (a : ℤ) + off, 0)⟩ : Tetromino).translate
        ((u : ℤ) * (4 * (d : ℤ)), (u : ℤ) * 0)) = ⟨.d, (4 * (ku.1 : ℤ) + off, 0)⟩ := by
      ext
      · rfl
      · dsimp only [Tetromino.translate_anchor, ku]; push_cast; ring
      · simp [Tetromino.translate_anchor]
    rwa [htr]

/-- General tile Ramsey upper bound: for every `w > 0` and `l ≥ 1`, `T_w(l) ≤ 4 * W(2, l)`. -/
theorem tetrominoRamsey_le_four_mul_vanDerWaerden {w l : ℕ} (hw : 0 < w) (hl : 1 ≤ l) :
    tetrominoRamsey w l ≤ 4 * Nat.vanDerWaerden 2 l := by
  have hW : 1 ≤ Nat.vanDerWaerden 2 l := hl.trans (Nat.le_vanDerWaerden (by decide) l)
  exact tetrominoRamsey_le (by omega) (dvd_mul_right 4 _)
    (tetrominoArrows_of_four_mul_vanDerWaerden_le hw le_rfl)

end GeneralUpperBound

/-! ### 3. Stacked A/B Tilings and Lower Bound -/

section StackedABTilings

/-- Vertical stack of `r` identical copies of `abTilingOfColoring c`, shifted by `(0, 4 * s)` for
`s : Fin r`, forming an exact T-tetromino tiling of `rectBoard (4 * k) (4 * r)`. -/
def stackedABTiling {k : ℕ} (r : ℕ) (c : Fin k → Fin 2) :
    Finpartition (rectBoard (4 * k) (4 * r)) where
  parts := Finset.univ.biUnion fun s : Fin r ↦
    (abTilingOfColoring c).parts.image fun part ↦
      part.image fun p ↦ (p.1, p.2 + 4 * (s : ℤ))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    change Disjoint A C
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hA hC
    rcases hA with ⟨s₁, part₁, hpart₁, rfl⟩
    rcases hC with ⟨s₂, part₂, hpart₂, rfl⟩
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, hq₁eq⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hq₂eq⟩
    have hb₁ := mem_rectBoard.mp ((abTilingOfColoring c).subset hpart₁ hq₁)
    have hb₂ := mem_rectBoard.mp ((abTilingOfColoring c).subset hpart₂ hq₂)
    rcases Prod.mk.inj (hq₁eq.trans hq₂eq.symm) with ⟨hx, hy⟩
    have hs : s₁ = s₂ := Fin.ext (by omega)
    subst hs
    have hqeq : q₁ = q₂ := Prod.ext hx (by omega)
    subst hqeq
    have hpeq : part₁ = part₂ := (abTilingOfColoring c).eq_of_mem_parts hpart₁ hpart₂ hq₁ hq₂
    exact hAC (by rw [hpeq])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, true_and, Finset.mem_image,
      mem_rectBoard]
    constructor
    · rintro ⟨_, ⟨s, part, hpart, rfl⟩, hp⟩
      rcases Finset.mem_image.mp hp with ⟨q, hq, hqeq⟩
      have hb := mem_rectBoard.mp ((abTilingOfColoring c).subset hpart hq)
      rcases Prod.mk.inj hqeq with ⟨rfl, rfl⟩
      exact ⟨hb.1, hb.2.1, by omega, by omega⟩
    · rintro ⟨hx0, hxk, hy0, hyr⟩
      let s : Fin r := ⟨(y / 4).toNat, by omega⟩
      have hsy : (s : ℤ) = y / 4 := Int.toNat_of_nonneg (by omega)
      have hmem0 : (x, y - 4 * (s : ℤ)) ∈ rectBoard (4 * k) 4 :=
        mem_rectBoard.mpr ⟨hx0, hxk, by omega, by omega⟩
      obtain ⟨part, hpart, hq⟩ := (abTilingOfColoring c).exists_mem hmem0
      refine ⟨part.image (fun p ↦ (p.1, p.2 + 4 * (s : ℤ))), ⟨s, part, hpart, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨(x, y - 4 * (s : ℤ)), hq, Prod.ext rfl (by omega)⟩
  bot_notMem := by
    intro hbot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hbot
    rcases hbot with ⟨s, part, hpart, heq⟩
    exact (((abTilingOfColoring c).nonempty_of_mem_parts hpart).image _).ne_empty heq

/-- Definitional unfolding of the parts of `stackedABTiling`. -/
theorem parts_stackedABTiling_def {k r : ℕ} (c : Fin k → Fin 2) :
    (stackedABTiling r c).parts = Finset.univ.biUnion fun s : Fin r ↦
      (abTilingOfColoring c).parts.image fun part ↦
        part.image fun p ↦ (p.1, p.2 + 4 * (s : ℤ)) := by rfl

/-- Parts of `stackedABTiling r c`. -/
@[simp]
theorem parts_stackedABTiling {k r : ℕ} (c : Fin k → Fin 2) :
    (stackedABTiling r c).parts = Finset.univ.biUnion fun s : Fin r ↦
      (abTilingOfColoring c).parts.image fun part ↦
        part.image fun p ↦ (p.1, p.2 + 4 * (s : ℤ)) := by rfl

/-- Every `stackedABTiling r c` is an exact T-tetromino tiling of `rectBoard (4 * k) (4 * r)`. -/
theorem isTetrominoTiling_stackedABTiling {k r : ℕ} (c : Fin k → Fin 2) :
    (stackedABTiling r c).IsTetrominoTiling := by
  intro part hpart
  simp only [parts_stackedABTiling, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hpart
  rcases hpart with ⟨s, part₀, hpart₀, rfl⟩
  rcases isTetrominoTiling_abTilingOfColoring c part₀ hpart₀ with ⟨t, rfl⟩
  refine ⟨t.translate (0, 4 * (s : ℤ)), ?_⟩
  rw [Tetromino.cells_translate]
  exact Finset.image_congr fun p _ ↦ Prod.ext (by simp) rfl

/-- Membership characterization for T-tetrominos in `stackedABTiling r c`. -/
theorem mem_parts_stackedABTiling_iff {k r : ℕ} (c : Fin k → Fin 2) (t : Tetromino) :
    t.cells ∈ (stackedABTiling r c).parts ↔
      ∃ s : Fin r, (t.translate (0, -(4 * (s : ℤ)))).cells ∈ (abTilingOfColoring c).parts := by
  simp only [parts_stackedABTiling, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨s, part₀, hpart₀, heq⟩
    rcases isTetrominoTiling_abTilingOfColoring c part₀ hpart₀ with ⟨t₀, rfl⟩
    have htr : (t₀.translate (0, 4 * (s : ℤ))).cells = t.cells := by
      rw [← heq, Tetromino.cells_translate]
      exact Finset.image_congr fun p _ ↦ Prod.ext (by simp) rfl
    have hteq : t₀.translate (0, 4 * (s : ℤ)) = t := Tetromino.cells_injective htr
    have hinv : t.translate (0, -(4 * (s : ℤ))) = t₀ := by
      rw [← hteq]; ext <;> simp
    exact ⟨s, hinv.symm ▸ hpart₀⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, (t.translate (0, -(4 * (s : ℤ)))).cells, hs, ?_⟩
    have hinv : (t.translate (0, -(4 * (s : ℤ)))).translate (0, 4 * (s : ℤ)) = t := by
      ext <;> simp
    conv_rhs => rw [← hinv, Tetromino.cells_translate]
    exact Finset.image_congr fun p _ ↦ Prod.ext (by simp) rfl

private lemma abTilingOfColoring_anchor_snd {k : ℕ} (c : Fin k → Fin 2) {u : Tetromino}
    (hu : u.cells ∈ (abTilingOfColoring c).parts) :
    match u.dir with
    | .d => u.anchor.2 = 0
    | .u => u.anchor.2 = 2
    | .r => u.anchor.2 = 0 ∨ u.anchor.2 = 1
    | .l => u.anchor.2 = 0 ∨ u.anchor.2 = 1 := by
  simp only [parts_abTilingOfColoring, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hu
  rcases hu with ⟨j, t, ht, heq⟩
  have hteq := Tetromino.cells_injective heq
  subst hteq
  have hb : c j = 0 ∨ c j = 1 := by omega
  rcases hb with hcj | hcj
  · simp only [fellerUnitTiles_def, hcj, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Tetromino.translate_def]
  · simp only [fellerUnitTiles_def, hcj, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Tetromino.translate_def]

/-- Stacked A/B avoidance lemma: if `3 ≤ l`, `r < l`, and `c : Fin k → Fin 2` contains no
monochromatic `l`-term arithmetic progression, then `stackedABTiling r c` contains no `l`-term
arithmetic progression of T-tetrominos. -/
theorem not_hasTileArithProg_stackedABTiling {k r l : ℕ} (hl : 3 ≤ l) (hrl : r < l)
    {c : Fin k → Fin 2} (hc : ¬ Nat.HasMonoArithProg k (fun _ : Fin 2 ↦ l) c) :
    ¬ HasTileArithProg (stackedABTiling r c) l := by
  intro hAP
  rcases hasTileArithProg_iff.mp hAP with ⟨t₀, v, hvAP⟩
  have hstrip : ∀ i : ℕ, i < l → ∃ s : Fin r,
      ((t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).translate (0, -(4 * (s : ℤ)))).cells ∈
        (abTilingOfColoring c).parts :=
    fun i hi ↦ (mem_parts_stackedABTiling_iff c _).mp (hvAP.mem_parts hi)
  have hrow_mod : ∃ r₀ : ℤ, ∀ i : ℕ, i < l →
      (t₀.anchor.2 + (i : ℤ) * v.2) % 4 = r₀ % 4 ∨
      (t₀.anchor.2 + (i : ℤ) * v.2) % 4 = (r₀ + 1) % 4 := by
    refine ⟨if t₀.dir = .u then 2 else 0, fun i hi ↦ ?_⟩
    obtain ⟨s, hs⟩ := hstrip i hi
    have hy := abTilingOfColoring_anchor_snd c hs
    simp only [Tetromino.translate_dir, Tetromino.translate_anchor] at hy
    cases hdir : t₀.dir <;> simp only [hdir, reduceCtorEq, ↓reduceIte] at hy ⊢
    · left; omega
    · left; omega
    · rcases hy with hy | hy <;> [left; right] <;> omega
    · rcases hy with hy | hy <;> [left; right] <;> omega
  obtain ⟨r₀, hmod⟩ := hrow_mod
  have hv2_mod : v.2 % 4 = 0 := mod_four_step_eq_zero_of_arithProg hl hmod
  have hy_bounds : ∀ i : ℕ, i < l → 0 ≤ t₀.anchor.2 + (i : ℤ) * v.2 ∧
      t₀.anchor.2 + (i : ℤ) * v.2 < 4 * (r : ℤ) := by
    intro i hi
    obtain ⟨s, hs⟩ := hstrip i hi
    have hy := abTilingOfColoring_anchor_snd c hs
    simp only [Tetromino.translate_dir, Tetromino.translate_anchor] at hy
    have hs_lt := s.isLt
    cases hdir : t₀.dir <;> rw [hdir] at hy <;> dsimp only at hy <;> omega
  have hv2_zero : v.2 = 0 := by
    obtain ⟨h0_lo, h0_hi⟩ := hy_bounds 0 (by omega)
    obtain ⟨hl_lo, hl_hi⟩ := hy_bounds (l - 1) (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0_lo h0_hi
    have hrl' : (r : ℤ) ≤ ((l - 1 : ℕ) : ℤ) := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hstep : v.2 ≤ -4 := by omega
      have hmul : ((l - 1 : ℕ) : ℤ) * v.2 ≤ -(4 * (r : ℤ)) := by nlinarith
      omega
    · have hstep : 4 ≤ v.2 := by omega
      have hmul : 4 * (r : ℤ) ≤ ((l - 1 : ℕ) : ℤ) * v.2 := by nlinarith
      omega
  obtain ⟨s₀, hs₀⟩ := hstrip 0 (by omega)
  have hsingle : HasTileArithProg (abTilingOfColoring c) l := by
    refine hasTileArithProg_iff.mpr
      ⟨t₀.translate (0, -(4 * (s₀ : ℤ))), v, isTileArithProg_iff.mpr ⟨hvAP.ne_zero, ?_⟩⟩
    intro i hi
    obtain ⟨si, hsi⟩ := hstrip i hi
    have hsi_eq : si = s₀ := by
      have hy0 := abTilingOfColoring_anchor_snd c hs₀
      have hyi := abTilingOfColoring_anchor_snd c hsi
      simp only [Tetromino.translate_dir, Tetromino.translate_anchor, Nat.cast_zero, zero_mul,
        add_zero, hv2_zero, mul_zero] at hy0 hyi
      cases hdir : t₀.dir <;> rw [hdir] at hy0 hyi <;> dsimp only at hy0 hyi <;>
        exact Fin.ext (by omega)
    rw [hsi_eq] at hsi
    have htr : (t₀.translate (0, -(4 * (s₀ : ℤ)))).translate ((i : ℤ) * v.1, (i : ℤ) * v.2) =
        (t₀.translate ((i : ℤ) * v.1, (i : ℤ) * v.2)).translate (0, -(4 * (s₀ : ℤ))) := by
      ext <;> simp [Tetromino.translate_anchor]; ring
    rwa [htr]
  exact hc ((hasTileArithProg_abTilingOfColoring_iff hl c).mp hsingle)

/-- Stacked A/B lower bound for `TetrominoArrows`: whenever `3 ≤ l`, `r < l`, and `T` is a
positive multiple of `4` strictly below `4 * W(2, l)`, `(4 * r, T) ¬→ l`. -/
theorem not_tetrominoArrows_stacked_lt {r l T : ℕ} (hl : 3 ≤ l) (hrl : r < l)
    (hT : 0 < T) (h4 : 4 ∣ T) (hlt : T < 4 * Nat.vanDerWaerden 2 l) :
    ¬ TetrominoArrows (4 * r) T l := by
  rcases h4 with ⟨k, rfl⟩
  have hltW : k < Nat.vanDerWaerden 2 l := by omega
  have hnoRam : ¬ Nat.IsArithProgRamsey k (fun _ : Fin 2 ↦ l) :=
    Nat.lt_vanDerWaerden_iff.mp hltW
  obtain ⟨c, hc⟩ := Nat.not_isArithProgRamsey_iff.mp hnoRam
  rw [tetrominoArrows_iff]
  intro harr
  exact not_hasTileArithProg_stackedABTiling hl hrl hc
    (harr (stackedABTiling r c) (isTetrominoTiling_stackedABTiling c))

end StackedABTilings

/-! ### 4. Headline Tile Ramsey Theorem for Widths `4, 8, 12, 16` -/

section MainRamseyTheorem

/-- Lower bound for width `8`: for `l ≥ 3` and every positive multiple `T < 4 * W(2, l)` of `4`,
`(8, T) ¬→ l`. -/
theorem not_tetrominoArrows_eight_lt {l T : ℕ} (hl : 3 ≤ l) (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 4 * Nat.vanDerWaerden 2 l) : ¬ TetrominoArrows 8 T l :=
  not_tetrominoArrows_stacked_lt (r := 2) hl (by omega) hT h4 hlt

/-- Lower bound for width `12`: for `l ≥ 3` and every positive multiple `T < 4 * W(2, l)` of `4`,
`(12, T) ¬→ l`. -/
theorem not_tetrominoArrows_twelve_lt {l T : ℕ} (hl : 3 ≤ l) (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 4 * Nat.vanDerWaerden 2 l) : ¬ TetrominoArrows 12 T l := by
  rcases eq_or_lt_of_le hl with rfl | hgt
  · rw [Nat.vanDerWaerden_two_three] at hlt
    exact not_tetrominoArrows_twelve_three_of_lt hT h4 hlt
  · exact not_tetrominoArrows_stacked_lt (r := 3) hl (by omega) hT h4 hlt

/-- Lower bound for width `16`: for `l ≥ 3` and every positive multiple `T < 4 * W(2, l)` of `4`,
`(16, T) ¬→ l`. -/
theorem not_tetrominoArrows_sixteen_lt {l T : ℕ} (hl : 3 ≤ l) (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 4 * Nat.vanDerWaerden 2 l) : ¬ TetrominoArrows 16 T l := by
  by_cases h3 : l = 3
  · subst h3
    rw [Nat.vanDerWaerden_two_three] at hlt
    exact not_tetrominoArrows_sixteen_three_of_lt hT h4 hlt
  · by_cases h4l : l = 4
    · subst h4l
      rw [Nat.vanDerWaerden_two_four] at hlt
      by_cases h80 : T ≤ 80
      · exact not_tetrominoArrows_sixteen_four_of_le_eighty hT h4 h80
      · have h84 : 84 ≤ T := by rcases h4 with ⟨b, rfl⟩; omega
        exact not_tetrominoArrows_sixteen_four_of_eightyfour_to_lt h4 h84 hlt
    · exact not_tetrominoArrows_stacked_lt (r := 4) hl (by omega) hT h4 hlt

private lemma tetrominoRamsey_eq_of_not_arrows_lt {w l : ℕ} (hw : 0 < w) (hl : 1 ≤ l)
    (hno : ∀ T : ℕ, 0 < T → 4 ∣ T → T < 4 * Nat.vanDerWaerden 2 l → ¬ TetrominoArrows w T l) :
    tetrominoRamsey w l = 4 * Nat.vanDerWaerden 2 l :=
  le_antisymm (tetrominoRamsey_le_four_mul_vanDerWaerden hw hl)
    (le_tetrominoRamsey (exists_tetrominoRamsey_witness hw hl) hno)

/-- Width-`8` tile Ramsey number: for all `l ≥ 3`, `T_8(l) = 4 * W(2, l)`. -/
theorem tetrominoRamsey_eight_eq {l : ℕ} (hl : 3 ≤ l) :
    tetrominoRamsey 8 l = 4 * Nat.vanDerWaerden 2 l :=
  tetrominoRamsey_eq_of_not_arrows_lt (by omega) (by omega)
    fun _ hT h4 hlt ↦ not_tetrominoArrows_eight_lt hl hT h4 hlt

/-- Width-`12` tile Ramsey number: for all `l ≥ 3`, `T_{12}(l) = 4 * W(2, l)`. -/
theorem tetrominoRamsey_twelve_eq {l : ℕ} (hl : 3 ≤ l) :
    tetrominoRamsey 12 l = 4 * Nat.vanDerWaerden 2 l :=
  tetrominoRamsey_eq_of_not_arrows_lt (by omega) (by omega)
    fun _ hT h4 hlt ↦ not_tetrominoArrows_twelve_lt hl hT h4 hlt

/-- Width-`16` tile Ramsey number: for all `l ≥ 3`, `T_{16}(l) = 4 * W(2, l)`. -/
theorem tetrominoRamsey_sixteen_eq {l : ℕ} (hl : 3 ≤ l) :
    tetrominoRamsey 16 l = 4 * Nat.vanDerWaerden 2 l :=
  tetrominoRamsey_eq_of_not_arrows_lt (by omega) (by omega)
    fun _ hT h4 hlt ↦ not_tetrominoArrows_sixteen_lt hl hT h4 hlt

/-- Main tile Ramsey theorem for small widths: for every `l ≥ 3`,
`T_4(l) = T_8(l) = T_{12}(l) = T_{16}(l) = 4 * W(2, l)`. -/
theorem tetrominoRamsey_four_eight_twelve_sixteen {l : ℕ} (hl : 3 ≤ l) :
    tetrominoRamsey 4 l = 4 * Nat.vanDerWaerden 2 l ∧
    tetrominoRamsey 8 l = 4 * Nat.vanDerWaerden 2 l ∧
    tetrominoRamsey 12 l = 4 * Nat.vanDerWaerden 2 l ∧
    tetrominoRamsey 16 l = 4 * Nat.vanDerWaerden 2 l :=
  ⟨tetrominoRamsey_four_eq hl, tetrominoRamsey_eight_eq hl,
   tetrominoRamsey_twelve_eq hl, tetrominoRamsey_sixteen_eq hl⟩

end MainRamseyTheorem

/-! ### 5. Arrow Characterization, Monotonicity of `L(h, w)`, and Exact Values -/

section ExactValuesAndMonotonicity

/-- Any nonempty rectangle with at least one side of length at least `8` forces a `2`-term
T-tetromino arithmetic progression. -/
theorem tetrominoArrows_two_of_eight_le {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (h8 : 8 ≤ h ∨ 8 ≤ w) : TetrominoArrows h w 2 := by
  rcases h8 with h8 | w8
  · refine tetrominoArrows_swap_iff.mpr (tetrominoArrows_iff.mpr fun P hP ↦ ?_)
    exact hasTileArithProg_two_of_isBoundaryTiling_seven
      (IsTetrominoTiling.isBoundaryTiling (by omega) (by omega) hP)
  · refine tetrominoArrows_iff.mpr fun P hP ↦ ?_
    exact hasTileArithProg_two_of_isBoundaryTiling_seven
      (IsTetrominoTiling.isBoundaryTiling (by omega) (by omega) hP)

/-- Exact threshold characterization of `(h, w) → l` for `h ∈ {4, 8, 12, 16}`, positive multiples
`w` of `4`, and `l ≥ 3`: `(h, w) → l ↔ 4 * W(2, l) ≤ w`. -/
theorem tetrominoArrows_small_width_iff {h w l : ℕ}
    (hh : h = 4 ∨ h = 8 ∨ h = 12 ∨ h = 16) (hw : 0 < w) (hw4 : 4 ∣ w) (hl : 3 ≤ l) :
    TetrominoArrows h w l ↔ 4 * Nat.vanDerWaerden 2 l ≤ w := by
  constructor
  · intro harr
    by_contra! hlt
    rcases hh with rfl | rfl | rfl | rfl
    · exact not_tetrominoArrows_four_lt hl hw hw4 hlt harr
    · exact not_tetrominoArrows_eight_lt hl hw hw4 hlt harr
    · exact not_tetrominoArrows_twelve_lt hl hw hw4 hlt harr
    · exact not_tetrominoArrows_sixteen_lt hl hw hw4 hlt harr
  · intro hle
    have hh_pos : 0 < h := by rcases hh with rfl | rfl | rfl | rfl <;> omega
    exact tetrominoArrows_of_four_mul_vanDerWaerden_le hh_pos hle

/-- Monotonicity of `L(h, w)` in the width `w` for heights `h ∈ {4, 8, 12, 16}`: if `4 ∣ w₁`,
`4 ∣ w₂`, and `w₂ ≤ w₁`, then `L(h, w₂) ≤ L(h, w₁)`. -/
theorem tetrominoMaxAP_mono_width {h w₁ w₂ : ℕ}
    (hh : h = 4 ∨ h = 8 ∨ h = 12 ∨ h = 16) (hw₁ : 4 ∣ w₁) (hw₂ : 4 ∣ w₂) (hle : w₂ ≤ w₁) :
    tetrominoMaxAP h w₂ ≤ tetrominoMaxAP h w₁ := by
  have hh4 : 4 ∣ h := by rcases hh with rfl | rfl | rfl | rfl <;> decide
  have hh_pos : 0 < h := by rcases hh with rfl | rfl | rfl | rfl <;> omega
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw2_pos
  · rw [tetrominoMaxAP_zero_right hh4]
    exact Nat.zero_le _
  · have hw1_pos : 0 < w₁ := lt_of_lt_of_le hw2_pos hle
    refine (tetrominoArrows_le_tetrominoMaxAP hh4 hw₁).mp ?_
    have hl_arr : TetrominoArrows h w₂ (tetrominoMaxAP h w₂) :=
      tetrominoArrows_tetrominoMaxAP hh4 hw₂
    generalize tetrominoMaxAP h w₂ = l at hl_arr ⊢
    rcases Nat.lt_trichotomy l 2 with hl2 | rfl | hl3
    · have hl01 : l = 0 ∨ l = 1 := by omega
      rcases hl01 with rfl | rfl
      · exact tetrominoArrows_zero h w₁
      · exact tetrominoArrows_one hh_pos hw1_pos
    · rcases hh with rfl | rfl | rfl | rfl
      · have hw2_ne : w₂ ≠ 4 := fun h4eq ↦
          not_tetrominoArrows_four_four_two (h4eq ▸ hl_arr)
        have hw2_ge8 : 8 ≤ w₂ := by rcases hw₂ with ⟨b, rfl⟩; omega
        exact tetrominoArrows_two_of_eight_le hh_pos hw1_pos (Or.inr (le_trans hw2_ge8 hle))
      · exact tetrominoArrows_two_of_eight_le hh_pos hw1_pos (Or.inl (by omega))
      · exact tetrominoArrows_two_of_eight_le hh_pos hw1_pos (Or.inl (by omega))
      · exact tetrominoArrows_two_of_eight_le hh_pos hw1_pos (Or.inl (by omega))
    · have hl3' : 3 ≤ l := hl3
      have hbound : 4 * Nat.vanDerWaerden 2 l ≤ w₂ :=
        (tetrominoArrows_small_width_iff hh hw2_pos hw₂ hl3').mp hl_arr
      exact (tetrominoArrows_small_width_iff hh hw1_pos hw₁ hl3').mpr (le_trans hbound hle)

/-- Exact extremal progression length on `12 × 20`: `L(12, 20) = 2`. -/
theorem tetrominoMaxAP_twelve_twenty : tetrominoMaxAP 12 20 = 2 :=
  (tetrominoMaxAP_eq_iff (by decide) (by decide)).mpr
    ⟨tetrominoArrows_two_of_eight_le (by omega) (by omega) (Or.inl (by omega)),
     not_tetrominoArrows_twelve_20_three⟩

/-- Exact extremal progression length on `20 × 20`: `L(20, 20) = 2`. -/
theorem tetrominoMaxAP_twenty_twenty : tetrominoMaxAP 20 20 = 2 :=
  (tetrominoMaxAP_eq_iff (by decide) (by decide)).mpr
    ⟨tetrominoArrows_two_of_eight_le (by omega) (by omega) (Or.inl (by omega)),
     not_tetrominoArrows_twenty_twenty_three⟩

/-- Exact extremal progression length on `16 × 136`: `L(16, 136) = 3`. -/
theorem tetrominoMaxAP_sixteen_136 : tetrominoMaxAP 16 136 = 3 :=
  (tetrominoMaxAP_eq_iff (by decide) (by decide)).mpr
    ⟨tetrominoArrows_of_four_mul_vanDerWaerden_le (by omega)
        (by rw [Nat.vanDerWaerden_two_three]; omega),
     not_tetrominoArrows_sixteen_136_four⟩

private def word40Mask : ℕ := 285489012008

private def word40Color (i : Fin 40) : Fin 2 :=
  if word40Mask.testBit i.1 then 1 else 0

private def checkNoMonoAP5 (n : ℕ) (mask : ℕ) : Bool :=
  (List.range n).all fun a ↦
    (List.range ((n - 1 - a) / 4)).all fun r ↦
      let d := r + 1
      let b0 := mask.testBit a
      !(mask.testBit (a + d) == b0 &&
        mask.testBit (a + 2 * d) == b0 &&
        mask.testBit (a + 3 * d) == b0 &&
        mask.testBit (a + 4 * d) == b0)

private lemma checkNoMonoAP5_word40 : checkNoMonoAP5 40 word40Mask = true := by decide

/-- Lower bound `40 < W(2, 5)`, certified by an explicit `5`-AP-free binary word of length `40`. -/
theorem forty_lt_vanDerWaerden_two_five : 40 < Nat.vanDerWaerden 2 5 := by
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff]
  refine ⟨word40Color, fun hmono ↦ ?_⟩
  rcases Nat.hasMonoArithProg_iff.mp hmono with ⟨col, a, d, hd, hap⟩
  obtain ⟨h0_lt, h0_eq⟩ := hap 0 (by omega)
  obtain ⟨h1_lt, h1_eq⟩ := hap 1 (by omega)
  obtain ⟨h2_lt, h2_eq⟩ := hap 2 (by omega)
  obtain ⟨h3_lt, h3_eq⟩ := hap 3 (by omega)
  obtain ⟨h4_lt, h4_eq⟩ := hap 4 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0_lt h0_eq h1_lt h1_eq
  have hbit : ∀ {x : ℕ} (hx : x < 40), word40Color ⟨x, hx⟩ = col →
      word40Mask.testBit x = decide (col = 1) := by
    intro x hx hEq
    dsimp only [word40Color] at hEq
    cases htb : word40Mask.testBit x <;>
      simp only [htb, Bool.false_eq_true, ↓reduceIte] at hEq <;> rw [← hEq] <;> decide
  have hb0 := hbit h0_lt h0_eq
  have hb1 := hbit h1_lt h1_eq
  have hb2 := hbit h2_lt h2_eq
  have hb3 := hbit h3_lt h3_eq
  have hb4 := hbit h4_lt h4_eq
  have hchk := checkNoMonoAP5_word40
  simp only [checkNoMonoAP5, List.all_eq_true, List.mem_range] at hchk
  have hr_lt : d - 1 < (40 - 1 - a) / 4 := by omega
  have hspec := hchk a h0_lt (d - 1) hr_lt
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, hb0, hb1, hb2, hb3, hb4, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true] at hspec

/-- Exact values `L(h, 4 * b) = 2` for `h ∈ {4, 8, 12, 16}` and `1 ≤ b ≤ 8` excluding
`(h, b) = (4, 1)`. -/
theorem tetrominoMaxAP_small_width_eq_two {h b : ℕ}
    (hh : h = 4 ∨ h = 8 ∨ h = 12 ∨ h = 16) (hb1 : 1 ≤ b) (hb8 : b ≤ 8)
    (hne : ¬ (h = 4 ∧ b = 1)) : tetrominoMaxAP h (4 * b) = 2 := by
  have hh4 : 4 ∣ h := by rcases hh with rfl | rfl | rfl | rfl <;> decide
  have hh_pos : 0 < h := by rcases hh with rfl | rfl | rfl | rfl <;> omega
  refine (tetrominoMaxAP_eq_iff hh4 (dvd_mul_right 4 b)).mpr ⟨?_, ?_⟩
  · have h8 : 8 ≤ h ∨ 8 ≤ 4 * b := by
      rcases hh with rfl | rfl | rfl | rfl
      · right; omega
      · left; omega
      · left; omega
      · left; omega
    exact tetrominoArrows_two_of_eight_le hh_pos (by omega) h8
  · rw [tetrominoArrows_small_width_iff hh (by omega) (dvd_mul_right 4 b) le_rfl,
      Nat.vanDerWaerden_two_three]
    omega

/-- Exact values `L(h, 4 * b) = 3` for `h ∈ {4, 8, 12, 16}` and `9 ≤ b ≤ 34`. -/
theorem tetrominoMaxAP_small_width_eq_three {h b : ℕ}
    (hh : h = 4 ∨ h = 8 ∨ h = 12 ∨ h = 16) (hb9 : 9 ≤ b) (hb34 : b ≤ 34) :
    tetrominoMaxAP h (4 * b) = 3 := by
  have hh4 : 4 ∣ h := by rcases hh with rfl | rfl | rfl | rfl <;> decide
  refine (tetrominoMaxAP_eq_iff hh4 (dvd_mul_right 4 b)).mpr ⟨?_, ?_⟩
  · rw [tetrominoArrows_small_width_iff hh (by omega) (dvd_mul_right 4 b) le_rfl,
      Nat.vanDerWaerden_two_three]
    omega
  · rw [tetrominoArrows_small_width_iff hh (by omega) (dvd_mul_right 4 b) (by omega),
      Nat.vanDerWaerden_two_four]
    omega

/-- Exact values `L(h, 4 * b) = 4` for `h ∈ {4, 8, 12, 16}` and `35 ≤ b ≤ 40`. -/
theorem tetrominoMaxAP_small_width_eq_four {h b : ℕ}
    (hh : h = 4 ∨ h = 8 ∨ h = 12 ∨ h = 16) (hb35 : 35 ≤ b) (hb40 : b ≤ 40) :
    tetrominoMaxAP h (4 * b) = 4 := by
  have hh4 : 4 ∣ h := by rcases hh with rfl | rfl | rfl | rfl <;> decide
  refine (tetrominoMaxAP_eq_iff hh4 (dvd_mul_right 4 b)).mpr ⟨?_, ?_⟩
  · rw [tetrominoArrows_small_width_iff hh (by omega) (dvd_mul_right 4 b) (by omega),
      Nat.vanDerWaerden_two_four]
    omega
  · change ¬ TetrominoArrows h (4 * b) 5
    rw [tetrominoArrows_small_width_iff hh (by omega) (dvd_mul_right 4 b) (by omega)]
    have h40 := forty_lt_vanDerWaerden_two_five
    omega

end ExactValuesAndMonotonicity

end Papers.arxiv_2207_00533
