module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Surface.Polysquare
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith

/-!
# Quadratis Puzzles: Boards, Standard Pasting, Configurations, Moves, and Puzzle Spaces

Foundational definitions and general theorems for Quadratis puzzles
(`QuadratisPuzzlesFinalVersion.tex`, `arXiv:2208.01367`): boards as combinatorial square-tiled
orientable surfaces (`Dynamics.Origami`), standard row/column pasting of planar square-tiled
shapes via `Dynamics.PolysquareRegion.toOrigami`, color schemes and configurations with exact
multinomial cardinality, cyclic row/column shift moves and move groups, configuration graphs and
puzzle spaces (connected components of home configurations), and general alternating-group
transitivity criteria.

## Main declarations

- `Papers.arxiv_2208_01367.standardPasting`: standard left-to-right and bottom-to-top pasting of
  a planar square-tiled shape `S : Finset (ℤ × ℤ)` as a `Dynamics.Origami S`, with
  `standardPasting_free_left_right_matching` and `standardPasting_free_bot_top_matching`
  verifying the rank-preserving pairing of free sides on each horizontal line and vertical column.
- `Papers.arxiv_2208_01367.board_euler_genus`: Euler characteristic and topological genus
  relation `|V(O)| - 2|Sq| + |Sq| = 2 - 2g(O)` for finite nonempty boards.
- `Papers.arxiv_2208_01367.Config`: colorings of `Sq` with prescribed color multiplicities
  `counts : Col → ℕ`, with `card_config` proving
  `Fintype.card = Nat.multinomial Finset.univ counts`.
- `Papers.arxiv_2208_01367.horizMovePerm`, `Papers.arxiv_2208_01367.vertMovePerm`,
  `Papers.arxiv_2208_01367.moveGroup`, `Papers.arxiv_2208_01367.applyMove`: cyclic street-shift
  moves along `O.σa` and `O.σb` and their subgroup action on configurations.
- `Papers.arxiv_2208_01367.configGraph`, `Papers.arxiv_2208_01367.puzzleSpace`,
  `Papers.arxiv_2208_01367.puzzleSpace_connected`: the configuration graph and connected puzzle
  space of a home configuration.
- `Papers.arxiv_2208_01367.alternatingGroup_le_of_basePair_threeCycles` and
  `Papers.arxiv_2208_01367.configGraph_connected_of_alternatingGroup_le`: general 3-cycle
  generation criterion and connectedness of configuration graphs when
  `alternatingGroup Sq ≤ moveGroup O` and at least two squares share a color.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *Defining puzzles* (L66–L139): boards as `Dynamics.Origami`, `standardPasting`, `Config`,
  `horizMovePerm`, `vertMovePerm`, `applyMove`.
- Section *The configuration spaces of puzzles* (L140–L145): `configGraph`, `puzzleSpace`,
  `puzzleSpace_connected`.
- Section *Relationships to moduli theory* (L190–L195): `board_euler_genus`.

## Formalization notes

None in this module (see `Papers/arxiv_2208_01367/README.md` under `## Formalization Notes` for
the Figure 8(b) configuration count).
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

section StandardPasting

private abbrev emptyWallsRegion (S : Finset (ℤ × ℤ)) : Dynamics.PolysquareRegion :=
  { squares := S, horizWalls := ∅, vertWalls := ∅ }

/-- Standard pasting of a planar square-tiled shape `S : Finset (ℤ × ℤ)` into a combinatorial
square-tiled surface (`Dynamics.Origami S`), obtained by gluing each maximal horizontal strip and
vertical strip cyclically (matching free sides in left-to-right / bottom-to-top order along each
line and column). -/
def standardPasting (S : Finset (ℤ × ℤ)) : Dynamics.Origami S :=
  (emptyWallsRegion S).toOrigami

/-- Definitional formula for `standardPasting`. -/
lemma standardPasting_def (S : Finset (ℤ × ℤ)) :
    standardPasting S =
      ({ squares := S, horizWalls := ∅, vertWalls := ∅ } : Dynamics.PolysquareRegion).toOrigami :=
  by rfl

/-- Horizontal shift along `standardPasting S` agrees with `horizStreetPerm`. -/
@[simp]
lemma standardPasting_σa (S : Finset (ℤ × ℤ)) :
    (standardPasting S).σa =
      ({ squares := S, horizWalls := ∅, vertWalls := ∅ } :
        Dynamics.PolysquareRegion).horizStreetPerm := by rfl

/-- Vertical shift along `standardPasting S` agrees with `vertStreetPerm`. -/
@[simp]
lemma standardPasting_σb (S : Finset (ℤ × ℤ)) :
    (standardPasting S).σb =
      ({ squares := S, horizWalls := ∅, vertWalls := ∅ } :
        Dynamics.PolysquareRegion).vertStreetPerm := by rfl

/-- Every horizontal step of `standardPasting S` preserves the $y$-coordinate. -/
lemma standardPasting_σa_snd (S : Finset (ℤ × ℤ)) (c : S) :
    ((standardPasting S).σa c).1.2 = c.1.2 := by
  change (if h : (emptyWallsRegion S).CanStepHoriz c.1 then
      (⟨(c.1.1 + 1, c.1.2), h.2.1⟩ : S)
    else ⟨((emptyWallsRegion S).horizMinX c.1 c.2, c.1.2), _⟩).1.2 = c.1.2
  split_ifs <;> rfl

/-- Every vertical step of `standardPasting S` preserves the $x$-coordinate. -/
lemma standardPasting_σb_fst (S : Finset (ℤ × ℤ)) (c : S) :
    ((standardPasting S).σb c).1.1 = c.1.1 := by
  let R := emptyWallsRegion S
  change (R.transposeEquiv.symm (if h : R.transpose.CanStepHoriz (R.transposeEquiv c).1 then
      (⟨((R.transposeEquiv c).1.1 + 1, (R.transposeEquiv c).1.2), h.2.1⟩ : R.transpose.squares)
    else ⟨(R.transpose.horizMinX _ (R.transposeEquiv c).2,
      (R.transposeEquiv c).1.2), _⟩)).1.1 = c.1.1
  split_ifs <;> rfl

/-- When `(c.1.1 + 1, c.1.2) ∈ S`, `standardPasting S` moves right to `(c.1.1 + 1, c.1.2)`. -/
lemma standardPasting_σa_of_right_mem {S : Finset (ℤ × ℤ)} (c : S)
    (h : (c.1.1 + 1, c.1.2) ∈ S) :
    ((standardPasting S).σa c).1 = (c.1.1 + 1, c.1.2) := by
  have hc : (emptyWallsRegion S).CanStepHoriz c.1 := ⟨c.2, h, Finset.notMem_empty _⟩
  exact congrArg Subtype.val
    (Dynamics.PolysquareRegion.toOrigami_σa_apply_of_canStepHoriz (R := emptyWallsRegion S) c hc)

/-- When `(c.1.1, c.1.2 + 1) ∈ S`, `standardPasting S` moves up to `(c.1.1, c.1.2 + 1)`. -/
lemma standardPasting_σb_of_up_mem {S : Finset (ℤ × ℤ)} (c : S)
    (h : (c.1.1, c.1.2 + 1) ∈ S) :
    ((standardPasting S).σb c).1 = (c.1.1, c.1.2 + 1) := by
  have hc : (emptyWallsRegion S).CanStepVert c.1 := ⟨c.2, h, Finset.notMem_empty _⟩
  exact congrArg Subtype.val
    (Dynamics.PolysquareRegion.toOrigami_σb_apply_of_canStepVert (R := emptyWallsRegion S) c hc)

/-- Free left squares on horizontal line `y` in `S`. -/
def freeLeftSquares (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p ↦ p.2 = y ∧ (p.1 - 1, y) ∉ S

/-- Free right squares on horizontal line `y` in `S`. -/
def freeRightSquares (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p ↦ p.2 = y ∧ (p.1 + 1, y) ∉ S

/-- Free bottom squares on vertical column `x` in `S`. -/
def freeBotSquares (S : Finset (ℤ × ℤ)) (x : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p ↦ p.1 = x ∧ (x, p.2 - 1) ∉ S

/-- Free top squares on vertical column `x` in `S`. -/
def freeTopSquares (S : Finset (ℤ × ℤ)) (x : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p ↦ p.1 = x ∧ (x, p.2 + 1) ∉ S

private lemma sameHorizStreet_empty_iff (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) :
    (emptyWallsRegion S).SameHorizStreet a b ↔
      a.2 = b.2 ∧ ∀ x : ℤ, min a.1 b.1 ≤ x → x ≤ max a.1 b.1 → (x, a.2) ∈ S :=
  ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, fun x hx1 hx2 ↦ h2 x (Finset.mem_Icc.mpr ⟨hx1, hx2⟩)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ h2 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2,
     fun _ _ ↦ Finset.notMem_empty _⟩⟩

private lemma sameHorizStreet_refl_empty {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ S) :
    (emptyWallsRegion S).SameHorizStreet c c :=
  (sameHorizStreet_empty_iff S c c).mpr ⟨rfl, fun x h1 h2 ↦ by
    obtain rfl : x = c.1 := by omega
    exact hc⟩

private lemma horizMinX_props {S : Finset (ℤ × ℤ)} (p : ℤ × ℤ) (hp : p ∈ S) :
    ((emptyWallsRegion S).horizMinX p hp, p.2) ∈ freeLeftSquares S p.2 ∧
      (emptyWallsRegion S).horizMinX p hp ≤ p.1 ∧
      ∀ x : ℤ, (emptyWallsRegion S).horizMinX p hp ≤ x → x ≤ p.1 → (x, p.2) ∈ S := by
  have hmem := Finset.min'_mem ((emptyWallsRegion S).horizStreetXs p)
    (Dynamics.PolysquareRegion.horizStreetXs_nonempty hp)
  rw [Dynamics.PolysquareRegion.mem_horizStreetXs_iff, sameHorizStreet_empty_iff] at hmem
  have hle : (emptyWallsRegion S).horizMinX p hp ≤ p.1 :=
    Finset.min'_le ((emptyWallsRegion S).horizStreetXs p) p.1
      (Dynamics.PolysquareRegion.mem_horizStreetXs_iff.mpr ⟨hp, sameHorizStreet_refl_empty hp⟩)
  have hmem_seg : ∀ x : ℤ, (emptyWallsRegion S).horizMinX p hp ≤ x → x ≤ p.1 → (x, p.2) ∈ S :=
    fun x h1 h2 ↦ hmem.2.2 x (le_trans (min_le_right _ _) h1) (le_trans h2 (le_max_left _ _))
  refine ⟨Finset.mem_filter.mpr ⟨hmem.1, rfl, fun hleft ↦ ?_⟩, hle, hmem_seg⟩
  have hmem2 : (emptyWallsRegion S).horizMinX p hp - 1 ∈ (emptyWallsRegion S).horizStreetXs p := by
    refine Dynamics.PolysquareRegion.mem_horizStreetXs_iff.mpr ⟨hleft,
      (sameHorizStreet_empty_iff S _ _).mpr ⟨rfl, fun x hx1 hx2 ↦ ?_⟩⟩
    rcases (by omega : x = (emptyWallsRegion S).horizMinX p hp - 1 ∨
        ((emptyWallsRegion S).horizMinX p hp ≤ x ∧ x ≤ p.1)) with rfl | hseg
    · exact hleft
    · exact hmem_seg x hseg.1 hseg.2
  have hbad := Finset.min'_le ((emptyWallsRegion S).horizStreetXs p) _ hmem2
  change (emptyWallsRegion S).horizMinX p hp ≤ (emptyWallsRegion S).horizMinX p hp - 1 at hbad
  omega

private lemma horizMaxX_props {S : Finset (ℤ × ℤ)} (p : ℤ × ℤ) (hp : p ∈ S) :
    ((emptyWallsRegion S).horizMaxX p hp, p.2) ∈ freeRightSquares S p.2 ∧
      p.1 ≤ (emptyWallsRegion S).horizMaxX p hp ∧
      ∀ x : ℤ, p.1 ≤ x → x ≤ (emptyWallsRegion S).horizMaxX p hp → (x, p.2) ∈ S := by
  have hmem := Finset.max'_mem ((emptyWallsRegion S).horizStreetXs p)
    (Dynamics.PolysquareRegion.horizStreetXs_nonempty hp)
  rw [Dynamics.PolysquareRegion.mem_horizStreetXs_iff, sameHorizStreet_empty_iff] at hmem
  have hle : p.1 ≤ (emptyWallsRegion S).horizMaxX p hp :=
    Finset.le_max' ((emptyWallsRegion S).horizStreetXs p) p.1
      (Dynamics.PolysquareRegion.mem_horizStreetXs_iff.mpr ⟨hp, sameHorizStreet_refl_empty hp⟩)
  have hmem_seg : ∀ x : ℤ, p.1 ≤ x → x ≤ (emptyWallsRegion S).horizMaxX p hp → (x, p.2) ∈ S :=
    fun x h1 h2 ↦ hmem.2.2 x (le_trans (min_le_left _ _) h1) (le_trans h2 (le_max_right _ _))
  refine ⟨Finset.mem_filter.mpr ⟨hmem.1, rfl, fun hright ↦ ?_⟩, hle, hmem_seg⟩
  have hmem2 : (emptyWallsRegion S).horizMaxX p hp + 1 ∈ (emptyWallsRegion S).horizStreetXs p := by
    refine Dynamics.PolysquareRegion.mem_horizStreetXs_iff.mpr ⟨hright,
      (sameHorizStreet_empty_iff S _ _).mpr ⟨rfl, fun x hx1 hx2 ↦ ?_⟩⟩
    rcases (by omega : x = (emptyWallsRegion S).horizMaxX p hp + 1 ∨
        (p.1 ≤ x ∧ x ≤ (emptyWallsRegion S).horizMaxX p hp)) with rfl | hseg
    · exact hright
    · exact hmem_seg x hseg.1 hseg.2
  have hbad := Finset.le_max' ((emptyWallsRegion S).horizStreetXs p) _ hmem2
  change (emptyWallsRegion S).horizMaxX p hp + 1 ≤ (emptyWallsRegion S).horizMaxX p hp at hbad
  omega

/-- When `(c.1.1 + 1, c.1.2) ∉ S` and `c` ends the maximal contiguous horizontal segment
`[minX, c.1.1]` on line `c.1.2`, `standardPasting S` wraps right to `(minX, c.1.2)`. -/
lemma standardPasting_σa_of_right_notMem {S : Finset (ℤ × ℤ)} (c : S) (minX : ℤ)
    (hright : (c.1.1 + 1, c.1.2) ∉ S) (hle : minX ≤ c.1.1)
    (hleft : (minX - 1, c.1.2) ∉ S)
    (hseg : ∀ x : ℤ, minX ≤ x → x ≤ c.1.1 → (x, c.1.2) ∈ S) :
    ((standardPasting S).σa c).1 = (minX, c.1.2) := by
  have hnot : ¬ (emptyWallsRegion S).CanStepHoriz c.1 := fun h ↦ hright h.2.1
  have hσa : ((standardPasting S).σa c).1 = ((emptyWallsRegion S).horizMinX c.1 c.2, c.1.2) := by
    change (if h : (emptyWallsRegion S).CanStepHoriz c.1 then
        (⟨(c.1.1 + 1, c.1.2), h.2.1⟩ : S)
      else ⟨((emptyWallsRegion S).horizMinX c.1 c.2, c.1.2), _⟩).1 = _
    simp only [hnot, ↓reduceDIte]
  rw [hσa]
  refine congrArg (·, c.1.2) (le_antisymm ?_ ?_)
  · refine Finset.min'_le ((emptyWallsRegion S).horizStreetXs c.1) minX
      (Dynamics.PolysquareRegion.mem_horizStreetXs_iff.mpr ⟨hseg minX le_rfl hle,
        (sameHorizStreet_empty_iff S _ _).mpr ⟨rfl, fun x hx1 hx2 ↦ ?_⟩⟩)
    rw [min_eq_right hle] at hx1
    rw [max_eq_left hle] at hx2
    exact hseg x hx1 hx2
  · obtain ⟨_, _, hseg_min⟩ := horizMinX_props c.1 c.2
    by_contra hlt
    push Not at hlt
    exact hleft (hseg_min (minX - 1) (by omega) (by omega))

private lemma horizStreetPerm_val_congr {R₁ R₂ : Dynamics.PolysquareRegion} (hR : R₁ = R₂)
    (c₁ : R₁.squares) (c₂ : R₂.squares) (hc : c₁.1 = c₂.1) :
    (R₁.horizStreetPerm c₁).1 = (R₂.horizStreetPerm c₂).1 := by
  subst hR
  cases Subtype.ext hc
  rfl

private lemma transpose_emptyWallsRegion (S : Finset (ℤ × ℤ)) :
    (emptyWallsRegion S).transpose =
      emptyWallsRegion (emptyWallsRegion S).transpose.squares :=
  Dynamics.PolysquareRegion.ext rfl
    (Finset.ext fun p ↦ by
      change p ∈ Dynamics.PolysquareRegion.swapFinset ∅ ↔ p ∈ (∅ : Finset (ℤ × ℤ))
      rw [Dynamics.PolysquareRegion.mem_swapFinset_iff]; simp)
    (Finset.ext fun p ↦ by
      change p ∈ Dynamics.PolysquareRegion.swapFinset ∅ ↔ p ∈ (∅ : Finset (ℤ × ℤ))
      rw [Dynamics.PolysquareRegion.mem_swapFinset_iff]; simp)

/-- When `(c.1.1, c.1.2 + 1) ∉ S` and `c` ends the maximal contiguous vertical segment
`[minY, c.1.2]` on column `c.1.1`, `standardPasting S` wraps up to `(c.1.1, minY)`. -/
lemma standardPasting_σb_of_up_notMem {S : Finset (ℤ × ℤ)} (c : S) (minY : ℤ)
    (hup : (c.1.1, c.1.2 + 1) ∉ S) (hle : minY ≤ c.1.2)
    (hbot : (c.1.1, minY - 1) ∉ S)
    (hseg : ∀ y : ℤ, minY ≤ y → y ≤ c.1.2 → (c.1.1, y) ∈ S) :
    ((standardPasting S).σb c).1 = (c.1.1, minY) := by
  let R := emptyWallsRegion S
  let S' := R.transpose.squares
  let e := R.transposeEquiv
  have htr : R.transpose = emptyWallsRegion S' := transpose_emptyWallsRegion S
  have he_mem : ∀ p : ℤ × ℤ, p ∈ S' ↔ Prod.swap p ∈ S := fun _ ↦
    Dynamics.PolysquareRegion.mem_swapFinset_iff
  have hc' : (e c).1 ∈ S' := (e c).2
  have hσa' := standardPasting_σa_of_right_notMem (S := S') ⟨(e c).1, hc'⟩ minY
    (fun h ↦ hup ((he_mem _).mp h)) hle (fun h ↦ hbot ((he_mem _).mp h))
    (fun y hy1 hy2 ↦ (he_mem _).mpr (hseg y hy1 hy2))
  have hσb :
      Prod.swap ((standardPasting S).σb c).1 = ((standardPasting S').σa ⟨(e c).1, hc'⟩).1 :=
    horizStreetPerm_val_congr htr (e c) ⟨(e c).1, hc'⟩ rfl
  have hswap := congrArg Prod.swap (hσb.trans hσa')
  exact (Prod.swap_swap ((standardPasting S).σb c).1).symm.trans hswap

/-- On every horizontal line `y`, `standardPasting S |>.σa` sends every free-right square `c` to
a free-left square on line `y` having the exact same number of free-left neighbors strictly to its
left as `c` has free-right neighbors strictly to its left (matching the $k$-th free left edge to
the $k$-th free right edge). -/
theorem standardPasting_free_left_right_matching (S : Finset (ℤ × ℤ)) (y : ℤ) (c : S)
    (hc : c.1 ∈ freeRightSquares S y) :
    ((standardPasting S).σa c).1 ∈ freeLeftSquares S y ∧
      ((freeLeftSquares S y).filter fun p ↦ p.1 < ((standardPasting S).σa c).1.1).card =
        ((freeRightSquares S y).filter fun p ↦ p.1 < c.1.1).card := by
  rcases Finset.mem_filter.mp hc with ⟨_, hcy, hc_not⟩
  have hnot : ¬ (emptyWallsRegion S).CanStepHoriz c.1 := fun h ↦ hc_not (by simpa [hcy] using h.2.1)
  have hσa : ((standardPasting S).σa c).1 = ((emptyWallsRegion S).horizMinX c.1 c.2, c.1.2) := by
    change (if h : (emptyWallsRegion S).CanStepHoriz c.1 then
        (⟨(c.1.1 + 1, c.1.2), h.2.1⟩ : S)
      else ⟨((emptyWallsRegion S).horizMinX c.1 c.2, c.1.2), _⟩).1 = _
    simp only [hnot, ↓reduceDIte]
  obtain ⟨hLmem, hmin_le, hseg_c⟩ := horizMinX_props c.1 c.2
  refine ⟨by rw [hσa, ← hcy]; exact hLmem, ?_⟩
  rw [hσa]
  refine Finset.card_bij (fun p _ ↦
      if hpS : p ∈ S then ((emptyWallsRegion S).horizMaxX p hpS, y) else p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases Finset.mem_filter.mp hp.1 with ⟨hpS, hpy, _⟩
    obtain ⟨hRmem, hp_le, hseg_p⟩ := horizMaxX_props p hpS
    have hp_lt_cmin : p.1 < (emptyWallsRegion S).horizMinX c.1 c.2 := hp.2
    have hlt_c : (emptyWallsRegion S).horizMaxX p hpS < c.1.1 := by
      by_contra hge
      push Not at hge
      have hprev : ((emptyWallsRegion S).horizMinX c.1 c.2 - 1, y) ∈ S := by
        rw [← hpy]; exact hseg_p ((emptyWallsRegion S).horizMinX c.1 c.2 - 1) (by omega) (by omega)
      exact (Finset.mem_filter.mp hLmem).2.2 (by simpa [hcy] using hprev)
    simp only [hpS, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨by simpa [hpy] using hRmem, hlt_c⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    rcases Finset.mem_filter.mp hp₁.1 with ⟨hp₁S, hp₁y, hp₁not⟩
    rcases Finset.mem_filter.mp hp₂.1 with ⟨hp₂S, hp₂y, hp₂not⟩
    simp only [hp₁S, hp₂S, ↓reduceDIte] at heq
    have hmx : (emptyWallsRegion S).horizMaxX p₁ hp₁S = (emptyWallsRegion S).horizMaxX p₂ hp₂S :=
      congrArg Prod.fst heq
    obtain ⟨_, hle1, hseg1⟩ := horizMaxX_props p₁ hp₁S
    obtain ⟨_, hle2, hseg2⟩ := horizMaxX_props p₂ hp₂S
    have hx_eq : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp₂not (by rw [← hp₁y]; exact hseg1 (p₂.1 - 1) (by omega) (by rw [hmx]; omega))
      · exact hp₁not (by rw [← hp₂y]; exact hseg2 (p₁.1 - 1) (by omega) (by rw [← hmx]; omega))
    exact Prod.ext hx_eq (hp₁y.trans hp₂y.symm)
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases Finset.mem_filter.mp hq.1 with ⟨hqS, hqy, hq_not⟩
    obtain ⟨hL_q, hmin_q, hseg_q⟩ := horizMinX_props q hqS
    let p : ℤ × ℤ := ((emptyWallsRegion S).horizMinX q hqS, y)
    have hpS : p ∈ S := by
      have hp_mem := (Finset.mem_filter.mp hL_q).1
      simpa [p, hqy] using hp_mem
    have hp_lt : p.1 < (emptyWallsRegion S).horizMinX c.1 c.2 := by
      by_contra hge
      push Not at hge
      have hq_lt : q.1 < c.1.1 := hq.2
      have hp_x : p.1 = (emptyWallsRegion S).horizMinX q hqS := rfl
      have hsucc : (q.1 + 1, y) ∈ S := by
        rw [← hcy]; exact hseg_c (q.1 + 1) (by omega) (by omega)
      exact hq_not hsucc
    refine ⟨p, Finset.mem_filter.mpr ⟨by simpa [p, hqy] using hL_q, hp_lt⟩, ?_⟩
    simp only [hpS, ↓reduceDIte]
    obtain ⟨hR_p, hp_le, hseg_p⟩ := horizMaxX_props p hpS
    have hmax_eq : (emptyWallsRegion S).horizMaxX p hpS = q.1 := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hpx : p.1 = (emptyWallsRegion S).horizMinX q hqS := rfl
        have hsucc : (q.1 + 1, y) ∈ S := hseg_p (q.1 + 1) (by omega) (by omega)
        exact hq_not hsucc
      · by_contra hlt
        push Not at hlt
        have hmem_succ : ((emptyWallsRegion S).horizMaxX p hpS + 1, y) ∈ S := by
          rw [← hqy]
          exact hseg_q ((emptyWallsRegion S).horizMaxX p hpS + 1) (by
            have hpx : p.1 = (emptyWallsRegion S).horizMinX q hqS := rfl
            omega) (by omega)
        exact (Finset.mem_filter.mp hR_p).2.2 hmem_succ
    exact Prod.ext hmax_eq hqy.symm

/-- On every vertical column `x`, `standardPasting S |>.σb` sends every free-top square `c` to a
free-bottom square on column `x` having the exact same number of free-bottom neighbors strictly
below it as `c` has free-top neighbors strictly below `c` (matching the $k$-th free bottom edge to
the $k$-th free top edge). -/
theorem standardPasting_free_bot_top_matching (S : Finset (ℤ × ℤ)) (x : ℤ) (c : S)
    (hc : c.1 ∈ freeTopSquares S x) :
    ((standardPasting S).σb c).1 ∈ freeBotSquares S x ∧
      ((freeBotSquares S x).filter fun p ↦ p.2 < ((standardPasting S).σb c).1.2).card =
        ((freeTopSquares S x).filter fun p ↦ p.2 < c.1.2).card := by
  let R := emptyWallsRegion S
  let S' := R.transpose.squares
  let e := R.transposeEquiv
  have htr : R.transpose = emptyWallsRegion S' := transpose_emptyWallsRegion S
  have he_mem : ∀ p : ℤ × ℤ, p ∈ S' ↔ Prod.swap p ∈ S := fun p ↦
    Dynamics.PolysquareRegion.mem_swapFinset_iff
  have hec_val : (e c).1 = Prod.swap c.1 := rfl
  have hc' : (e c).1 ∈ freeRightSquares S' x := by
    rcases Finset.mem_filter.mp hc with ⟨hcS, hcx, htop⟩
    refine Finset.mem_filter.mpr ⟨(e c).2,
      by rw [hec_val]; exact hcx, fun h ↦ ?_⟩
    have h' : (x, c.1.2 + 1) ∈ S := by
      have hm := (he_mem _).mp h
      rw [hec_val] at hm
      simpa [hcx] using hm
    exact htop h'
  have hmatch := standardPasting_free_left_right_matching S' x (e c) hc'
  have hσb : (e ((standardPasting S).σb c)).1 = ((standardPasting S').σa (e c)).1 :=
    horizStreetPerm_val_congr htr (e c) (e c) rfl
  have hσb_swap : Prod.swap ((standardPasting S).σb c).1 = ((standardPasting S').σa (e c)).1 :=
    hσb
  refine ⟨?_, ?_⟩
  · have hL := hmatch.1
    rw [← hσb_swap] at hL
    rcases Finset.mem_filter.mp hL with ⟨hmem, h1, hnot⟩
    have hmem' : ((standardPasting S).σb c).1 ∈ S := by
      have hm := (he_mem _).mp hmem
      rwa [Prod.swap_swap] at hm
    have h1' : ((standardPasting S).σb c).1.1 = x := h1
    refine Finset.mem_filter.mpr ⟨hmem', h1', fun hbad ↦ hnot ((he_mem _).mpr ?_)⟩
    simpa [h1'] using hbad
  · have hcard := hmatch.2
    rw [← hσb_swap] at hcard
    have hL_eq : ((freeBotSquares S x).filter fun p ↦
          p.2 < ((standardPasting S).σb c).1.2).card =
        ((freeLeftSquares S' x).filter fun p ↦
          p.1 < (Prod.swap ((standardPasting S).σb c).1).1).card := by
      refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases Finset.mem_filter.mp hp.1 with ⟨hpS, hpx, hpnot⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(he_mem _).mpr (by simpa using hpS), hpx,
            fun hbad ↦ hpnot (by simpa [hpx] using (he_mem _).mp hbad)⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq; exact Prod.swap_injective heq
      · intro q hq
        rw [Finset.mem_filter] at hq
        rcases Finset.mem_filter.mp hq.1 with ⟨hqS, hqx, hqnot⟩
        exact ⟨Prod.swap q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(he_mem _).mp hqS, hqx,
            fun hbad ↦ hqnot ((he_mem _).mpr (by simpa [hqx] using hbad))⟩,
          hq.2⟩, Prod.swap_swap q⟩
    have hR_eq : ((freeTopSquares S x).filter fun p ↦ p.2 < c.1.2).card =
        ((freeRightSquares S' x).filter fun p ↦ p.1 < (e c).1.1).card := by
      refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases Finset.mem_filter.mp hp.1 with ⟨hpS, hpx, hpnot⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(he_mem _).mpr (by simpa using hpS), hpx,
            fun hbad ↦ hpnot (by simpa [hpx] using (he_mem _).mp hbad)⟩,
          by rw [hec_val]; exact hp.2⟩
      · intro p₁ _ p₂ _ heq; exact Prod.swap_injective heq
      · intro q hq
        rw [Finset.mem_filter] at hq
        rcases Finset.mem_filter.mp hq.1 with ⟨hqS, hqx, hqnot⟩
        exact ⟨Prod.swap q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(he_mem _).mp hqS, hqx,
            fun hbad ↦ hqnot ((he_mem _).mpr (by simpa [hqx] using hbad))⟩,
          by rw [hec_val] at hq; exact hq.2⟩, Prod.swap_swap q⟩
    rw [hL_eq, hR_eq, hcard]

end StandardPasting

section EulerGenus

/-- Euler characteristic and topological genus relation `|V(O)| - 2|Sq| + |Sq| = 2 - 2g(O)` for any
finite nonempty combinatorial board `O : Dynamics.Origami Sq`. -/
theorem board_euler_genus {Sq : Type*} [Fintype Sq] [Nonempty Sq] (O : Dynamics.Origami Sq) :
    (Fintype.card O.Vertices : ℤ) - 2 * (Fintype.card Sq : ℤ) + (Fintype.card Sq : ℤ) =
      2 - 2 * (O.genus : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (O.two_mul_genus)
  have hle : Fintype.card O.Vertices ≤ Fintype.card Sq := O.card_vertices_le_card
  omega

end EulerGenus

section ConfigAndMoves

/-- A coloring configuration of a finite square set `Sq` with palette `Col` matching the prescribed
color multiplicities `counts : Col → ℕ`. -/
@[ext]
structure Config (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ) where
  /-- Assignment of a color to each square. -/
  color : Sq → Col
  /-- Each color `c` appears on exactly `counts c` squares. -/
  card_fiber : ∀ c : Col, (Finset.univ.filter fun s ↦ color s = c).card = counts c

instance instDecidableEqConfig (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ) :
    DecidableEq (Config Sq Col counts) := fun f g ↦
  decidable_of_iff (∀ s : Sq, f.color s = g.color s)
    ⟨fun h ↦ Config.ext (funext h), fun h s ↦ congrArg (fun x ↦ x.color s) h⟩

/-- Equivalence between `Config Sq Col counts` and the corresponding subtype of functions. -/
def configEquivSubtype (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ) :
    Config Sq Col counts ≃
      { f : Sq → Col // ∀ c : Col, (Finset.univ.filter fun s ↦ f s = c).card = counts c } where
  toFun c := ⟨c.color, c.card_fiber⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeConfig (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ) :
    Fintype (Config Sq Col counts) :=
  let _ : Finite (Config Sq Col counts) :=
    Finite.of_injective (fun f : Config Sq Col counts ↦ f.color) (fun _ _ h ↦ Config.ext h)
  Fintype.ofFinite _

/-- Multiplicative identity counting configurations times product of color factorials. -/
theorem card_config_mul_prod_factorial (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ)
    (hsum : ∑ c : Col, counts c = Fintype.card Sq) :
    Fintype.card (Config Sq Col counts) * ∏ c : Col, (counts c)! = (Fintype.card Sq)! := by
  classical
  let P := Σ c : Col, Fin (counts c)
  have hcardP : Fintype.card P = Fintype.card Sq := by
    simp only [P, Fintype.card_sigma, Fintype.card_fin, hsum]
  let e₀ : Sq ≃ P := Fintype.equivOfCardEq hcardP.symm
  let toConf (e : Sq ≃ P) : Config Sq Col counts :=
    ⟨fun s ↦ (e s).1, fun c ↦ by
      rw [← Fintype.card_coe, ← Fintype.card_fin (counts c)]
      refine Fintype.card_congr
        { toFun := fun s ↦ ((e s.1).2.cast (by
            have hs := (Finset.mem_filter.mp s.2).2
            rw [hs]))
          invFun := fun i ↦ ⟨e.symm ⟨c, i⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨s, hs⟩ ↦ by
            ext
            dsimp only
            have hcs : (e s).1 = c := (Finset.mem_filter.mp hs).2
            have heq : e s = (⟨c, (e s).2.cast (congrArg counts hcs)⟩ : P) :=
              Sigma.ext hcs ((Fin.heq_ext_iff (congrArg counts hcs)).mpr rfl)
            rw [← heq, e.symm_apply_apply]
          right_inv := fun i ↦ by
            ext
            rw [Fin.val_cast, e.apply_symm_apply] }⟩
  let toFib (e : Sq ≃ P) (c : Col) : { s : Sq // (toConf e).color s = c } ≃ Fin (counts c) :=
    { toFun := fun s ↦ (e s.1).2.cast (by have h : (e s.1).1 = c := s.2; rw [h])
      invFun := fun i ↦ ⟨e.symm ⟨c, i⟩, by simp [toConf]⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        ext
        dsimp only
        have hcs : (e s).1 = c := hs
        have heq : e s = (⟨c, (e s).2.cast (congrArg counts hcs)⟩ : P) :=
          Sigma.ext hcs ((Fin.heq_ext_iff (congrArg counts hcs)).mpr rfl)
        rw [← heq, e.symm_apply_apply]
      right_inv := fun i ↦ by
        ext
        rw [Fin.val_cast, e.apply_symm_apply] }
  let hbij : (Sq ≃ P) ≃
      (Σ f : Config Sq Col counts, ∀ c : Col, { s : Sq // f.color s = c } ≃ Fin (counts c)) :=
    { toFun := fun e ↦ ⟨toConf e, toFib e⟩
      invFun := fun ⟨f, g⟩ ↦
        (Equiv.sigmaFiberEquiv f.color).symm.trans (Equiv.sigmaCongrRight g)
      left_inv := fun e ↦ by
        ext s
        · rfl
        · exact (Fin.heq_ext_iff (by rfl)).mpr rfl
      right_inv := fun ⟨f, g⟩ ↦ by
        refine Sigma.ext (Config.ext rfl) ?_
        refine heq_of_eq (funext fun c ↦ Equiv.ext fun ⟨s, hs⟩ ↦ ?_)
        ext
        dsimp only [toFib, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
        change (g (f.color s) ⟨s, rfl⟩).1 = (g c ⟨s, hs⟩).1
        subst hs
        rfl }
  have hcard_eq := Fintype.card_congr hbij
  rw [Fintype.card_equiv e₀, Fintype.card_sigma] at hcard_eq
  have hfiber : ∀ f : Config Sq Col counts,
      Fintype.card (∀ c : Col, { s : Sq // f.color s = c } ≃ Fin (counts c)) =
        ∏ c : Col, (counts c)! := fun f ↦ by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hfc : Fintype.card { s : Sq // f.color s = c } = counts c := by
      rw [Fintype.card_subtype, f.card_fiber c]
    let ef : { s : Sq // f.color s = c } ≃ Fin (counts c) :=
      Fintype.equivOfCardEq (by rw [hfc, Fintype.card_fin])
    rw [Fintype.card_equiv ef, hfc]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard_eq
  exact hcard_eq.symm

/-- Exact multinomial formula for the number of configurations of a color scheme. -/
theorem card_config (Sq Col : Type*) [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] (counts : Col → ℕ)
    (hsum : ∑ c : Col, counts c = Fintype.card Sq) :
    Fintype.card (Config Sq Col counts) = Nat.multinomial Finset.univ counts := by
  have h1 := card_config_mul_prod_factorial Sq Col counts hsum
  have h2 := Nat.multinomial_spec (s := Finset.univ) (f := counts)
  rw [hsum, mul_comm] at h2
  have hpos : 0 < ∏ c : Col, (counts c)! :=
    Finset.prod_pos fun c _ ↦ Nat.factorial_pos (counts c)
  exact Nat.mul_right_cancel hpos (h1.trans h2.symm)

/-- Horizontal single-square push permutation at square `s`: shifts the `O.σa`-cycle of `s` by one
step while fixing all other squares. -/
noncomputable def horizMovePerm {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    Equiv.Perm Sq :=
  @Equiv.Perm.cycleOf Sq O.σa (Classical.decRel _) s

/-- Vertical single-square push permutation at square `s`: shifts the `O.σb`-cycle of `s` by one
step while fixing all other squares. -/
noncomputable def vertMovePerm {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    Equiv.Perm Sq :=
  @Equiv.Perm.cycleOf Sq O.σb (Classical.decRel _) s

/-- Definitional formula for `horizMovePerm`. -/
lemma horizMovePerm_def {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    horizMovePerm O s = @Equiv.Perm.cycleOf Sq O.σa (Classical.decRel _) s := by rfl

/-- Definitional formula for `vertMovePerm`. -/
lemma vertMovePerm_def {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    vertMovePerm O s = @Equiv.Perm.cycleOf Sq O.σb (Classical.decRel _) s := by rfl

/-- Evaluation of `horizMovePerm O s` at any square `x` in terms of `O.σa.SameCycle s x`. -/
@[simp]
lemma horizMovePerm_apply {Sq : Type*} (O : Dynamics.Origami Sq) (s x : Sq)
    [Decidable (O.σa.SameCycle s x)] :
    horizMovePerm O s x = if O.σa.SameCycle s x then O.σa x else x := by
  rw [horizMovePerm_def, Equiv.Perm.cycleOf_apply]
  by_cases h : O.σa.SameCycle s x
  · simp [h]
  · simp [h]

/-- Evaluation of `vertMovePerm O s` at any square `x` in terms of `O.σb.SameCycle s x`. -/
@[simp]
lemma vertMovePerm_apply {Sq : Type*} (O : Dynamics.Origami Sq) (s x : Sq)
    [Decidable (O.σb.SameCycle s x)] :
    vertMovePerm O s x = if O.σb.SameCycle s x then O.σb x else x := by
  rw [vertMovePerm_def, Equiv.Perm.cycleOf_apply]
  by_cases h : O.σb.SameCycle s x
  · simp [h]
  · simp [h]

/-- Subgroup of `Equiv.Perm Sq` generated by all horizontal and vertical moves of `O`. -/
noncomputable def moveGroup {Sq : Type*} (O : Dynamics.Origami Sq) : Subgroup (Equiv.Perm Sq) :=
  Subgroup.closure
    ((Set.range (horizMovePerm O)) ∪ (Set.range (vertMovePerm O)))

/-- Definitional formula for `moveGroup`. -/
lemma moveGroup_def {Sq : Type*} (O : Dynamics.Origami Sq) :
    moveGroup O = Subgroup.closure
      ((Set.range (horizMovePerm O)) ∪ (Set.range (vertMovePerm O))) := by rfl

lemma horizMovePerm_mem_moveGroup {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    horizMovePerm O s ∈ moveGroup O := by
  rw [moveGroup_def]
  exact Subgroup.subset_closure (Or.inl ⟨s, rfl⟩)

lemma vertMovePerm_mem_moveGroup {Sq : Type*} (O : Dynamics.Origami Sq) (s : Sq) :
    vertMovePerm O s ∈ moveGroup O := by
  rw [moveGroup_def]
  exact Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)

/-- Action of a square permutation `σ : Equiv.Perm Sq` on a configuration `f`: moves the color at
square `s` to square `σ s`, i.e., `s ↦ f.color (σ⁻¹ s)`. -/
def applyMove {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] {counts : Col → ℕ}
    (σ : Equiv.Perm Sq) (f : Config Sq Col counts) : Config Sq Col counts where
  color s := f.color (σ⁻¹ s)
  card_fiber c := by
    rw [← f.card_fiber c]
    refine Finset.card_bij (fun s _ ↦ σ⁻¹ s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ h; exact σ⁻¹.injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨σ s, by simpa using hs, σ.symm_apply_apply s⟩

@[simp]
lemma applyMove_color {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] {counts : Col → ℕ}
    (σ : Equiv.Perm Sq) (f : Config Sq Col counts) (s : Sq) :
    (applyMove σ f).color s = f.color (σ⁻¹ s) := by rfl

@[simp]
lemma applyMove_one {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] {counts : Col → ℕ}
    (f : Config Sq Col counts) : applyMove (1 : Equiv.Perm Sq) f = f := by
  ext s; simp

@[simp]
lemma applyMove_mul {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] {counts : Col → ℕ}
    (σ τ : Equiv.Perm Sq) (f : Config Sq Col counts) :
    applyMove (σ * τ) f = applyMove σ (applyMove τ f) := by
  ext s; simp [mul_inv_rev]

/-- Any two configurations of the same color scheme differ by a square permutation. -/
theorem exists_perm_of_config {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col] {counts : Col → ℕ}
    (f₁ f₂ : Config Sq Col counts) :
    ∃ π : Equiv.Perm Sq, f₂ = applyMove π f₁ := by
  classical
  have hfib : ∀ c : Col, { s : Sq // f₁.color s = c } ≃ { s : Sq // f₂.color s = c } := fun c ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, f₁.card_fiber c, f₂.card_fiber c])
  let π : Equiv.Perm Sq :=
    (Equiv.sigmaFiberEquiv f₁.color).symm.trans
      ((Equiv.sigmaCongrRight hfib).trans (Equiv.sigmaFiberEquiv f₂.color))
  refine ⟨π, Config.ext (funext fun s ↦ ?_)⟩
  change f₂.color s = f₁.color (π⁻¹ s)
  have hinv : π⁻¹ s = ((hfib (f₂.color s)).symm ⟨s, rfl⟩).1 := rfl
  rw [hinv]
  exact ((hfib (f₂.color s)).symm ⟨s, rfl⟩).2.symm

/-- The configuration graph of board `O` and color scheme `counts`: vertices are configurations
and edges join distinct configurations related by a single horizontal or vertical push move
(right, left, up, or down). -/
noncomputable def configGraph {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ) :
    SimpleGraph (Config Sq Col counts) where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ s : Sq,
    f₂ = applyMove (horizMovePerm O s) f₁ ∨
    f₂ = applyMove (horizMovePerm O s)⁻¹ f₁ ∨
    f₂ = applyMove (vertMovePerm O s) f₁ ∨
    f₂ = applyMove (vertMovePerm O s)⁻¹ f₁
  symm := ⟨fun f₁ f₂ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨s, h1 | h2 | h3 | h4⟩
    · refine ⟨s, Or.inr (Or.inl ?_)⟩
      rw [h1, ← applyMove_mul, inv_mul_cancel, applyMove_one]
    · refine ⟨s, Or.inl ?_⟩
      rw [h2, ← applyMove_mul, mul_inv_cancel, applyMove_one]
    · refine ⟨s, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [h3, ← applyMove_mul, inv_mul_cancel, applyMove_one]
    · refine ⟨s, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [h4, ← applyMove_mul, mul_inv_cancel, applyMove_one]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma configGraph_adj_iff {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ) (f₁ f₂ : Config Sq Col counts) :
    (configGraph O counts).Adj f₁ f₂ ↔ f₁ ≠ f₂ ∧ ∃ s : Sq,
      f₂ = applyMove (horizMovePerm O s) f₁ ∨
      f₂ = applyMove (horizMovePerm O s)⁻¹ f₁ ∨
      f₂ = applyMove (vertMovePerm O s) f₁ ∨
      f₂ = applyMove (vertMovePerm O s)⁻¹ f₁ := by
  rfl

/-- The puzzle space of a board `O`, color scheme `counts`, and home configuration `home`: the
connected component of `configGraph O counts` containing `home`. -/
noncomputable def puzzleSpace {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ)
    (home : Config Sq Col counts) :
    SimpleGraph ((configGraph O counts).connectedComponentMk home) :=
  ((configGraph O counts).connectedComponentMk home).toSimpleGraph

/-- Every puzzle space is a connected graph. -/
theorem puzzleSpace_connected {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ) (home : Config Sq Col counts) :
    (puzzleSpace O counts home).Connected :=
  SimpleGraph.ConnectedComponent.connected_toSimpleGraph _

/-- Two configurations are reachable in `configGraph O counts` iff they differ by an element of
`moveGroup O`. -/
theorem configGraph_reachable_iff_mem_moveGroup {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ) (f₁ f₂ : Config Sq Col counts) :
    (configGraph O counts).Reachable f₁ f₂ ↔ ∃ g ∈ moveGroup O, f₂ = applyMove g f₁ := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨1, Subgroup.one_mem _, (applyMove_one f₁).symm⟩
    | tail _ hadj ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      rw [configGraph_adj_iff] at hadj
      rcases hadj.2 with ⟨s, h1 | h2 | h3 | h4⟩
      · exact ⟨horizMovePerm O s * g, Subgroup.mul_mem _ (horizMovePerm_mem_moveGroup O s) hg,
          by rw [h1, applyMove_mul]⟩
      · exact ⟨(horizMovePerm O s)⁻¹ * g,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ (horizMovePerm_mem_moveGroup O s)) hg,
          by rw [h2, applyMove_mul]⟩
      · exact ⟨vertMovePerm O s * g, Subgroup.mul_mem _ (vertMovePerm_mem_moveGroup O s) hg,
          by rw [h3, applyMove_mul]⟩
      · exact ⟨(vertMovePerm O s)⁻¹ * g,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ (vertMovePerm_mem_moveGroup O s)) hg,
          by rw [h4, applyMove_mul]⟩
  · rintro ⟨g, hg, rfl⟩
    rw [moveGroup_def] at hg
    induction hg using Subgroup.closure_induction generalizing f₁ with
    | mem x hx =>
      have hx' : (∃ s, horizMovePerm O s = x) ∨ (∃ s, vertMovePerm O s = x) := by
        simpa [Set.mem_union, Set.mem_range] using hx
      by_cases heq : f₁ = applyMove x f₁
      · rw [← heq]
      · refine SimpleGraph.Adj.reachable ?_
        rw [configGraph_adj_iff]
        refine ⟨heq, ?_⟩
        rcases hx' with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact ⟨s, Or.inl rfl⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inl rfl))⟩
    | one => rw [applyMove_one]
    | mul x y _ _ ihx ihy =>
      rw [applyMove_mul]
      exact (ihy f₁).trans (ihx (applyMove y f₁))
    | inv x _ ih =>
      have hreach := ih (applyMove x⁻¹ f₁)
      rw [← applyMove_mul, mul_inv_cancel, applyMove_one] at hreach
      exact hreach.symm

/-- If `moveGroup O = ⊤` and a configuration exists, `configGraph O counts` is connected. -/
theorem configGraph_connected_of_moveGroup_eq_top {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ)
    (hne : Nonempty (Config Sq Col counts)) (htop : moveGroup O = ⊤) :
    (configGraph O counts).Connected := by
  refine { preconnected := fun f₁ f₂ ↦ ?_, nonempty := hne }
  obtain ⟨π, hπ⟩ := exists_perm_of_config f₁ f₂
  exact (configGraph_reachable_iff_mem_moveGroup O counts f₁ f₂).mpr
    ⟨π, by rw [htop]; exact Subgroup.mem_top π, hπ⟩

/-- If `alternatingGroup Sq ≤ moveGroup O`, `Config Sq Col counts` is nonempty, and at least one
color appears at least twice, then `configGraph O counts` is connected. -/
theorem configGraph_connected_of_alternatingGroup_le {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq]
    [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ)
    (hne : Nonempty (Config Sq Col counts))
    (halt : alternatingGroup Sq ≤ moveGroup O)
    (hdup : ∃ c₀ : Col, 2 ≤ counts c₀) :
    (configGraph O counts).Connected := by
  refine { preconnected := fun f₁ f₂ ↦ ?_, nonempty := hne }
  rw [configGraph_reachable_iff_mem_moveGroup]
  obtain ⟨π, hπ⟩ := exists_perm_of_config f₁ f₂
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · exact ⟨π, halt (Equiv.Perm.mem_alternatingGroup.mpr hs), hπ⟩
  · obtain ⟨c₀, hc₀⟩ := hdup
    have hcard : 1 < (Finset.univ.filter fun s ↦ f₁.color s = c₀).card := by
      rw [f₁.card_fiber c₀]; omega
    obtain ⟨s₁, hs₁, s₂, hs₂, hne12⟩ := Finset.one_lt_card.mp hcard
    have hs₁c : f₁.color s₁ = c₀ := (Finset.mem_filter.mp hs₁).2
    have hs₂c : f₁.color s₂ = c₀ := (Finset.mem_filter.mp hs₂).2
    let τ := Equiv.swap s₁ s₂
    have hfix : applyMove τ f₁ = f₁ := by
      ext s
      simp only [applyMove_color, τ, Equiv.swap_inv]
      by_cases h1 : s = s₁
      · subst h1; simp [hs₁c, hs₂c]
      · by_cases h2 : s = s₂
        · subst h2; simp [hs₁c, hs₂c]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsign : Equiv.Perm.sign (π * τ) = 1 := by
      rw [map_mul, hs, Equiv.Perm.sign_swap hne12]; decide
    refine ⟨π * τ, halt (Equiv.Perm.mem_alternatingGroup.mpr hsign), ?_⟩
    rw [applyMove_mul, hfix, hπ]

private lemma swap_mul_swap_apply {α : Type*} [DecidableEq α]
    (a u v z : α) (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v) :
    (Equiv.swap a v * Equiv.swap a u) z =
      if z = a then u else if z = u then v else if z = v then a else z := by
  rw [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hza : z = a
  · subst hza; simp [Equiv.swap_apply_of_ne_of_ne hau.symm huv]
  · by_cases hzu : z = u
    · subst hzu; simp [hza]
    · by_cases hzv : z = v
      · subst hzv; simp [hza, hzu, Equiv.swap_apply_of_ne_of_ne hav.symm huv.symm]
      · simp [hza, hzu, hzv, Equiv.swap_apply_of_ne_of_ne]

/-- Criterion for `alternatingGroup α ≤ H`: it suffices that for a fixed pair `a, b : α`, every
3-cycle `Equiv.swap a x * Equiv.swap a b` (`x ≠ a, b`) belongs to `H`. -/
theorem alternatingGroup_le_of_basePair_threeCycles {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} {a b : α}
    (hgen : ∀ x : α, x ≠ a → x ≠ b → Equiv.swap a x * Equiv.swap a b ∈ H) :
    alternatingGroup α ≤ H := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  have ha_pair : ∀ u v : α, u ≠ a → v ≠ a → u ≠ v →
      Equiv.swap a v * Equiv.swap a u ∈ H := by
    intro u v hua hva huv
    by_cases hv : v = b
    · have h1 : Equiv.swap a u * Equiv.swap a b ∈ H := hgen u hua (by rwa [← hv])
      have hinv : (Equiv.swap a u * Equiv.swap a b)⁻¹ = Equiv.swap a b * Equiv.swap a u := by
        simp [mul_inv_rev]
      rw [hv, ← hinv]
      exact Subgroup.inv_mem H h1
    · by_cases hu : u = b
      · rw [hu]; exact hgen v hva (by rw [← hu]; exact huv.symm)
      · have h1 : Equiv.swap a v * Equiv.swap a b ∈ H := hgen v hva hv
        have h2 : (Equiv.swap a u * Equiv.swap a b)⁻¹ ∈ H := Subgroup.inv_mem H (hgen u hua hu)
        have hmul : (Equiv.swap a v * Equiv.swap a b) * (Equiv.swap a u * Equiv.swap a b)⁻¹ =
            Equiv.swap a v * Equiv.swap a u := by
          simp [mul_inv_rev, mul_assoc]
        rw [← hmul]
        exact Subgroup.mul_mem H h1 h2
  have hg3 : g.IsThreeCycle := hg
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hg3.card_support]; omega)
  by_cases ha_mem : a ∈ g.support
  · have hnodup := hg3.nodup_iff_mem_support.mpr ha_mem
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have h1 : a ≠ g a := hnodup.1.1
    have h2 : a ≠ g (g a) := hnodup.1.2
    have h3 : g a ≠ g (g a) := hnodup.2.1
    have h3a : g (g (g a)) = a := by
      have hp : (g ^ 3) a = a := by rw [← hg3.orderOf, pow_orderOf_eq_one]; rfl
      simpa [pow_succ, pow_zero] using hp
    have heq : g = Equiv.swap a (g (g a)) * Equiv.swap a (g a) := by
      ext z
      rw [swap_mul_swap_apply a (g a) (g (g a)) z h1 h2 h3]
      by_cases hza : z = a
      · simp [hza]
      · by_cases hz1 : z = g a
        · simp [hz1]
        · by_cases hz2 : z = g (g a)
          · simp [hz2, h3a, h2.symm, h3.symm]
          · have hznot : z ∉ g.support := by
              rw [hg3.support_eq_iff_mem_support.mpr ha_mem]
              simp [hza, hz1, hz2]
            simp [hza, hz1, hz2, Equiv.Perm.notMem_support.mp hznot]
    rw [heq]
    exact ha_pair (g a) (g (g a)) h1.symm h2.symm h3
  · have hnodup := hg3.nodup_iff_mem_support.mpr hx
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have h12 : x ≠ g x := hnodup.1.1
    have h13 : x ≠ g (g x) := hnodup.1.2
    have h23 : g x ≠ g (g x) := hnodup.2.1
    have h3x : g (g (g x)) = x := by
      have hp : (g ^ 3) x = x := by rw [← hg3.orderOf, pow_orderOf_eq_one]; rfl
      simpa [pow_succ, pow_zero] using hp
    have hax : x ≠ a := fun h ↦ ha_mem (h ▸ hx)
    have hagx : g x ≠ a := fun h ↦ ha_mem (h ▸ (Equiv.Perm.mem_support.mpr (by
      intro hfix; exact h23 hfix.symm)))
    have haggx : g (g x) ≠ a := fun h ↦ ha_mem (h ▸ (Equiv.Perm.mem_support.mpr (by
      intro hfix; exact h13 (h3x.symm.trans hfix))))
    let c := Equiv.swap a (g (g x)) * Equiv.swap a x
    let h := Equiv.swap a (g x) * Equiv.swap a x
    have hc : c ∈ H := ha_pair x (g (g x)) hax haggx h13
    have hh : h ∈ H := ha_pair x (g x) hax hagx h12
    have hc_at : ∀ z, c z =
        if z = a then x else if z = x then g (g x) else if z = g (g x) then a else z :=
      fun z ↦ swap_mul_swap_apply a x (g (g x)) z hax.symm haggx.symm h13
    have hh_at : ∀ z, h z =
        if z = a then x else if z = x then g x else if z = g x then a else z :=
      fun z ↦ swap_mul_swap_apply a x (g x) z hax.symm hagx.symm h12
    have hca : c a = x := by rw [hc_at]; simp
    have hcx : c x = g (g x) := by rw [hc_at]; simp [hax]
    have hcgx : c (g x) = g x := by rw [hc_at]; simp [hagx, h12.symm, h23]
    have hcggx : c (g (g x)) = a := by rw [hc_at]; simp [haggx, h13.symm]
    have hha : h a = x := by rw [hh_at]; simp
    have hhx : h x = g x := by rw [hh_at]; simp [hax]
    have hhgx : h (g x) = a := by rw [hh_at]; simp [hagx, h12.symm]
    have hhggx : h (g (g x)) = g (g x) := by rw [hh_at]; simp [haggx, h13.symm, h23.symm]
    have hconj : h * c * h⁻¹ = g := by
      refine mul_inv_eq_iff_eq_mul.mpr (Equiv.ext fun z ↦ ?_)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hza : z = a
      · rw [hza, hca, hha, hhx]
      · by_cases hzx : z = x
        · rw [hzx, hcx, hhggx, hhx]
        · by_cases hzgx : z = g x
          · rw [hzgx, hcgx, hhgx, Equiv.Perm.notMem_support.mp ha_mem]
          · by_cases hzggx : z = g (g x)
            · rw [hzggx, hcggx, hha, hhggx, h3x]
            · have hznot : z ∉ g.support := by
                rw [hg3.support_eq_iff_mem_support.mpr hx]
                simp [hzx, hzgx, hzggx]
              rw [hc_at]
              simp only [hza, hzx, hzggx, ↓reduceIte]
              rw [hh_at]
              simp [hza, hzx, hzgx, Equiv.Perm.notMem_support.mp hznot]
    rw [← hconj]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H hh hc) (Subgroup.inv_mem H hh)

end ConfigAndMoves

end Papers.arxiv_2208_01367
