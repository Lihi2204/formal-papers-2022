module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, and Shunsuke
Nakamura, "Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games",
arXiv:2205.11884 (v1), https://arxiv.org/abs/2205.11884. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11884.Basic

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Even-Slope and `4m + 1`-Slope Conjectures, Special Cases, and Counterexamples

This module formalizes Section 3 ("othercases") of Ryohei Miyadera, Hikaru Manabe, and Shunsuke
Nakamura, *"Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games"*
(`arXiv:2205.11884v1`), studying three-dimensional chocolate-bar games with ceiling profile
`f(x, z) = ⌊(x + z) / k⌋` outside the odd-slope family `k = 4m + 3`:

1. **Bounded even-slope family (`k = 2 ^ (a + 2) * m + 2 ^ (a + 1)`)**:
   - Ceiling profile `Papers.arxiv_2205_11884.evenSlope` and bound
     `Papers.arxiv_2205_11884.evenSlopeBound`, with conditional eliminations
     `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_isPPosition_iff` and
     `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_geom_isPPosition_iff_of_le` from
     `Digraph.ManabeEvenSlopeConjecture`.
   - Unconditional proofs of the `a = 0` (`k = 4m + 2`) subfamily
     `Papers.arxiv_2205_11884.evenSlope_zero_isPPosition_iff` and specializations
     `Papers.arxiv_2205_11884.evenSlope_zero_zero_isPPosition_iff` (`k = 2`) and
     `Papers.arxiv_2205_11884.evenSlope_zero_one_isPPosition_iff` (`k = 6`), sharpness at
     `(1, 1, 2)` (`Papers.arxiv_2205_11884.evenSlope_zero_zero_bound_sharp`), and necessity of
     `y ≤ evenSlope a m x z` (`Papers.arxiv_2205_11884.evenSlope_unbounded_height_counterexample`,
     `Papers.arxiv_2205_11884.not_forall_evenSlope_unbounded_iff`).
2. **Shifted Nim-sum family (`k = 4m + 1`)**:
   - Ceiling profile `Papers.arxiv_2205_11884.modFourOneSlope`, monotonicity
     `Papers.arxiv_2205_11884.modFourOneSlope_isMonotoneCeiling`, and symmetry
     `Papers.arxiv_2205_11884.modFourOneSlope_comm`.
   - Disproof of `(x + 1) ⊕ y ⊕ (z + 1) = 0` for all `m : ℕ` at `(4m, 2, 4m + 2)`
     (`Papers.arxiv_2205_11884.modFourOne_printed_counterexample`,
     `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`).
   - Conditional eliminations
     `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_isPPosition_iff` and
     `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_geom_isPPosition_iff_of_le` from
     `Digraph.ChocolateBarModFourOneConjecture`, plus unconditional `m = 0` (`k = 1`) theorems
     `Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff`,
     `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff_of_le`,
     `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff`, and witnesses
     `Papers.arxiv_2205_11884.modFourOneSlope_zero_intended_domain_examples`.

## Main declarations

- `Papers.arxiv_2205_11884.evenSlope`, `Papers.arxiv_2205_11884.evenSlope_def`,
  `Papers.arxiv_2205_11884.evenSlope_comm`,
  `Papers.arxiv_2205_11884.evenSlope_isMonotoneCeiling`,
  `Papers.arxiv_2205_11884.evenSlopeBound`, `Papers.arxiv_2205_11884.evenSlopeBound_def`
- `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_isPPosition_iff`,
  `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_geom_isPPosition_iff_of_le`
- `Papers.arxiv_2205_11884.evenSlope_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_one_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_zero_bound_sharp`,
  `Papers.arxiv_2205_11884.evenSlope_unbounded_height_counterexample`,
  `Papers.arxiv_2205_11884.not_forall_evenSlope_unbounded_iff`
- `Papers.arxiv_2205_11884.modFourOneSlope`, `Papers.arxiv_2205_11884.modFourOneSlope_def`,
  `Papers.arxiv_2205_11884.modFourOneSlope_isMonotoneCeiling`,
  `Papers.arxiv_2205_11884.modFourOneSlope_comm`
- `Papers.arxiv_2205_11884.modFourOne_printed_counterexample`,
  `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`
- `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_isPPosition_iff`,
  `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_geom_isPPosition_iff_of_le`
- `Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff_of_le`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_intended_domain_examples`

## Source correspondence

Formalizes Section 3 (, lines 962–992) of
`mainthai.tex` (`arXiv:2205.11884v1`):
- : even inverse-slope family `k = 2 ^ (a + 2) * m + 2 ^ (a + 1)` and
  `k = 4 * m + 1` inverse-slope family for `CB(f, x, y, z)`.
- : `Digraph.ManabeEvenSlopeConjecture` (imported from
  `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`), `Papers.arxiv_2205_11884.evenSlope`,
  `Papers.arxiv_2205_11884.evenSlopeBound`,
  `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_isPPosition_iff`,
  `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_geom_isPPosition_iff_of_le`,
  `Papers.arxiv_2205_11884.evenSlope_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_one_isPPosition_iff`,
  `Papers.arxiv_2205_11884.evenSlope_zero_zero_bound_sharp`,
  `Papers.arxiv_2205_11884.evenSlope_unbounded_height_counterexample`, and
  `Papers.arxiv_2205_11884.not_forall_evenSlope_unbounded_iff`.
- Second conjecture of Section 3 (`k = 4m + 1`, lines 987–992):
  `Papers.arxiv_2205_11884.modFourOneSlope`,
  `Papers.arxiv_2205_11884.modFourOne_printed_counterexample`,
  `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`,
  `Digraph.ChocolateBarModFourOneConjecture` (imported from
  `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`),
  `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_isPPosition_iff`,
  `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_geom_isPPosition_iff_of_le`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff_of_le`,
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff`, and
  `Papers.arxiv_2205_11884.modFourOneSlope_zero_intended_domain_examples`.

## Formalization Notes

1. **Implicit valid-height domain `y ≤ f(x, z)`**: Because `CB(f, x, y, z)` truncates column
   heights to `min(f(u, w), y) + 1`, coordinate characterizations require `y ≤ f(x, z)`. Without
   `y ≤ evenSlope a m x z`, `(0, 1, 1)` satisfies `0 ≤ evenSlopeBound a m`,
   `1 ≤ evenSlopeBound a m`, and `0 ⊕ 1 ⊕ 1 = 0` for all `a, m ∈ ℕ`, yet is an N-position in both
   `chocolateBarDigraph (evenSlope a m)` and `chocolateBarGeomDigraph`
   (`Papers.arxiv_2205_11884.evenSlope_unbounded_height_counterexample`,
   `Papers.arxiv_2205_11884.not_forall_evenSlope_unbounded_iff`).
2. **Coordinate-shift sign in the `k = 4m + 1` conjecture**: Section 3 prints the P-position
   condition for `f(x, z) = ⌊(x + z) / (4m + 1)⌋` as `(x + 1) ⊕ y ⊕ (z + 1) = 0`. For every
   `m ∈ ℕ`, `(4m, 2, 4m + 2)` satisfies `2 = ⌊(8m + 2) / (4m + 1)⌋` and
   `(4m + 1) ⊕ 2 ⊕ (4m + 3) = 0`, yet `CB(f, 4m, 2, 4m + 2)` is an N-position
   (`Papers.arxiv_2205_11884.modFourOne_printed_counterexample`,
   `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`): for `m = 0`, `(0, 2, 2)` cuts to
   `(0, 0, 0)`, and for `m ≥ 1`, `(4m, 2, 4m + 2)` cuts to the P-position `(4m, 1, 4m - 1)`.
   Also `(0, 0, 0)` is a terminal P-position while `(0 + 1) ⊕ 0 ⊕ (0 + 1) = 0`. Replacing `+ 1` by
   `- 1` on `1 ≤ x, z` with terminal disjunct `(x, y, z) = (0, 0, 0)` gives
   `Digraph.ChocolateBarModFourOneConjecture`, proved for `m = 0` in
   `Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff` and
   `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff`.
-/

public section

namespace Papers.arxiv_2205_11884

open Digraph

/-! ### 1. Bounded even-slope family (`k = 2 ^ (a + 2) * m + 2 ^ (a + 1)`) -/

section EvenSlope

/-- The even-divisor floor ceiling profile `f(x, z) = (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1))`
bounding column heights in a three-dimensional chocolate-bar game with inverse-slope
`k = 2 ^ (a + 2) * m + 2 ^ (a + 1)`. -/
@[expose] def evenSlope (a m x z : ℕ) : ℕ :=
  (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1))

/-- Definitional unfolding of `Papers.arxiv_2205_11884.evenSlope`. -/
theorem evenSlope_def (a m x z : ℕ) :
    evenSlope a m x z = (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1)) :=
  rfl

/-- `Papers.arxiv_2205_11884.evenSlope` is symmetric in `x` and `z`. -/
@[grind =]
theorem evenSlope_comm (a m x z : ℕ) : evenSlope a m x z = evenSlope a m z x := by
  simp only [evenSlope, add_comm]

/-- For every `a, m : ℕ`, `Papers.arxiv_2205_11884.evenSlope a m` is a monotone ceiling profile.
-/
theorem evenSlope_isMonotoneCeiling (a m : ℕ) : IsMonotoneCeiling (evenSlope a m) :=
  IsMonotoneCeiling.add_div (2 ^ (a + 2) * m + 2 ^ (a + 1))

/-- The horizontal coordinate bound `(2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1`
for the even inverse-slope family `k = 2 ^ (a + 2) * m + 2 ^ (a + 1)`. -/
@[expose] def evenSlopeBound (a m : ℕ) : ℕ :=
  (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1

/-- Definitional unfolding of `Papers.arxiv_2205_11884.evenSlopeBound`. -/
theorem evenSlopeBound_def (a m : ℕ) :
    evenSlopeBound a m = (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 :=
  rfl

private lemma one_le_evenSlopeBound (a m : ℕ) : 1 ≤ evenSlopeBound a m := by
  rw [evenSlopeBound_def]
  have hpow : 2 ^ 1 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Conditional coordinate elimination for `Digraph.ManabeEvenSlopeConjecture`: assuming the
conjecture, for `x, z ≤ evenSlopeBound a m` and `y ≤ evenSlope a m x z`, `(x, y, z)` is a
P-position of `chocolateBarDigraph (evenSlope a m)` if and only if `x ^^^ y ^^^ z = 0`
(equivalently, its Grundy value vanishes). -/
theorem manabeEvenSlopeConjecture_isPPosition_iff (h : ManabeEvenSlopeConjecture)
    {a m x y z : ℕ} (hx : x ≤ evenSlopeBound a m) (hz : z ≤ evenSlopeBound a m)
    (hy : y ≤ evenSlope a m x z) :
    (chocolateBarDigraph (evenSlope a m)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0 :=
  manabeEvenSlopeConjecture_iff.mp h a m x y z hx hz hy

/-- Conditional geometric elimination for `Digraph.ManabeEvenSlopeConjecture`: assuming the
conjecture, for `x, z ≤ evenSlopeBound a m` and `y ≤ evenSlope a m x z`, the geometric bar
`chocolateBarCells (evenSlope a m) x y z` is a P-position of `chocolateBarGeomDigraph` if and only
if `x ^^^ y ^^^ z = 0`. -/
theorem manabeEvenSlopeConjecture_geom_isPPosition_iff_of_le (h : ManabeEvenSlopeConjecture)
    {a m x y z : ℕ} (hx : x ≤ evenSlopeBound a m) (hz : z ≤ evenSlopeBound a m)
    (hy : y ≤ evenSlope a m x z) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (evenSlope a m) x y z) ↔ x ^^^ y ^^^ z = 0 :=
  ((evenSlope_isMonotoneCeiling a m).geom_isPPosition_iff_of_le hy).trans
    (manabeEvenSlopeConjecture_isPPosition_iff h hx hz hy)

/-- Unconditional proof of the `a = 0` (`k = 4 * m + 2`, `evenSlopeBound 0 m = 2 * m + 1`)
subfamily of the bounded even-slope characterization: for every `m, x, y, z : ℕ` with
`x, z ≤ evenSlopeBound 0 m` and `y ≤ evenSlope 0 m x z`, `(x, y, z)` is a P-position of
`chocolateBarDigraph (evenSlope 0 m)` if and only if `x ^^^ y ^^^ z = 0`. -/
theorem evenSlope_zero_isPPosition_iff {m x y z : ℕ}
    (hx : x ≤ evenSlopeBound 0 m) (hz : z ≤ evenSlopeBound 0 m)
    (hy : y ≤ evenSlope 0 m x z) :
    (chocolateBarDigraph (evenSlope 0 m)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0 := by
  have hbound : evenSlopeBound 0 m = 2 * m + 1 := by
    rw [evenSlopeBound_def]
    norm_num
  have hslope : evenSlope 0 m x z = (x + z) / (4 * m + 2) := by
    rw [evenSlope_def]
    norm_num
  have hx' : x ≤ 2 * m + 1 := hbound ▸ hx
  have hz' : z ≤ 2 * m + 1 := hbound ▸ hz
  have hy' : y ≤ (x + z) / (4 * m + 2) := hslope ▸ hy
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · exact chocolateBar_zero_height_isPPosition_iff_xor (evenSlope 0 m) x z
  · have hge : 4 * m + 2 ≤ x + z := by
      by_contra hlt
      have hdiv : (x + z) / (4 * m + 2) = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hxz : x = 2 * m + 1 ∧ z = 2 * m + 1 := by omega
    rcases hxz with ⟨rfl, rfl⟩
    have hdiv1 : (2 * m + 1 + (2 * m + 1)) / (4 * m + 2) = 1 := by
      have heq : 2 * m + 1 + (2 * m + 1) = 4 * m + 2 := by omega
      rw [heq]
      exact Nat.div_self (by omega)
    obtain rfl : y = 1 := by omega
    have hnP : ¬ (chocolateBarDigraph (evenSlope 0 m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * m + 1, 1, 2 * m + 1) := by
      rw [isPPosition_iff]
      push Not
      exact ⟨(2 * m + 1, 0, 2 * m + 1),
        chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨0, by omega, rfl⟩)),
        (chocolateBar_zero_height_isPPosition_iff (evenSlope 0 m) (2 * m + 1) (2 * m + 1)).mpr rfl⟩
    have hxor : (2 * m + 1) ^^^ 1 ^^^ (2 * m + 1) ≠ 0 := by
      rw [Nat.xor_comm (2 * m + 1) 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      decide
    exact iff_of_false hnP hxor

/-- Unconditional `a = 0, m = 0` (`k = 2`, `evenSlopeBound 0 0 = 1`) case of the bounded even-slope
characterization: for `x, z ≤ evenSlopeBound 0 0` and `y ≤ evenSlope 0 0 x z`, `(x, y, z)` is a
P-position of `chocolateBarDigraph (evenSlope 0 0)` if and only if `x ^^^ y ^^^ z = 0`. -/
theorem evenSlope_zero_zero_isPPosition_iff {x y z : ℕ}
    (hx : x ≤ evenSlopeBound 0 0) (hz : z ≤ evenSlopeBound 0 0)
    (hy : y ≤ evenSlope 0 0 x z) :
    (chocolateBarDigraph (evenSlope 0 0)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0 :=
  evenSlope_zero_isPPosition_iff hx hz hy

/-- Unconditional `a = 0, m = 1` (`k = 6`, `evenSlopeBound 0 1 = 3`) case of the bounded even-slope
characterization: for `x, z ≤ evenSlopeBound 0 1` and `y ≤ evenSlope 0 1 x z`, `(x, y, z)` is a
P-position of `chocolateBarDigraph (evenSlope 0 1)` if and only if `x ^^^ y ^^^ z = 0`. -/
theorem evenSlope_zero_one_isPPosition_iff {x y z : ℕ}
    (hx : x ≤ evenSlopeBound 0 1) (hz : z ≤ evenSlopeBound 0 1)
    (hy : y ≤ evenSlope 0 1 x z) :
    (chocolateBarDigraph (evenSlope 0 1)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0 :=
  evenSlope_zero_isPPosition_iff hx hz hy

/-- Sharpness of the horizontal bound `evenSlopeBound 0 0 = 1` for `k = 2`: at
`(x, y, z) = (1, 1, 2)` (`z = evenSlopeBound 0 0 + 1`), the height bound `1 ≤ evenSlope 0 0 1 2`
holds and `1 ^^^ 1 ^^^ 2 ≠ 0`, yet `(1, 1, 2)` is a P-position of
`chocolateBarDigraph (evenSlope 0 0)` (with Grundy value `0`). -/
theorem evenSlope_zero_zero_bound_sharp :
    evenSlopeBound 0 0 = 1 ∧
      1 ≤ evenSlope 0 0 1 2 ∧
      1 ^^^ 1 ^^^ 2 ≠ 0 ∧
      (chocolateBarDigraph (evenSlope 0 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (1, 1, 2) ∧
      (chocolateBarDigraph (evenSlope 0 0)).grundy
        (chocolateBarDigraph_wellFounded_flip _)
        (chocolateBarDigraph_isOutLocallyFinite _) (1, 1, 2) = 0 := by
  have hP112 : (chocolateBarDigraph (evenSlope 0 0)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (1, 1, 2) := by
    rw [isPPosition_iff_forall_isNPosition]
    intro q hadj
    rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · dsimp only at hu ⊢
      obtain rfl : u = 0 := by omega
      have hmin : min (evenSlope 0 0 0 2) 1 = 1 := by decide
      rw [hmin, isNPosition_iff]
      exact ⟨(0, 0, 0),
        chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨0, by decide, by decide⟩)),
        (chocolateBar_zero_height_isPPosition_iff (evenSlope 0 0) 0 0).mpr rfl⟩
    · dsimp only at hv ⊢
      obtain rfl : v = 0 := by omega
      rw [isNPosition_iff_not_isPPosition]
      exact (chocolateBar_zero_height_isPPosition_iff (evenSlope 0 0) 1 2).not.mpr (by decide)
    · dsimp only at hw ⊢
      interval_cases w
      · have hmin : min 1 (evenSlope 0 0 1 0) = 0 := by decide
        rw [hmin, isNPosition_iff_not_isPPosition]
        exact (chocolateBar_zero_height_isPPosition_iff (evenSlope 0 0) 1 0).not.mpr (by decide)
      · have hmin : min 1 (evenSlope 0 0 1 1) = 1 := by decide
        rw [hmin, isNPosition_iff]
        exact ⟨(1, 0, 1),
          chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨0, by decide, rfl⟩)),
          (chocolateBar_zero_height_isPPosition_iff (evenSlope 0 0) 1 1).mpr rfl⟩
  exact ⟨by decide, by decide, by decide, hP112,
    (chocolateBarDigraph_grundy_eq_zero_iff_isPPosition (evenSlope 0 0) (1, 1, 2)).mpr hP112⟩

/-- Necessity of the height bound `y ≤ evenSlope a m x z`: for every `a, m : ℕ`, the triple
`(x, y, z) = (0, 1, 1)` satisfies `0 ≤ evenSlopeBound a m`, `1 ≤ evenSlopeBound a m`, and
`0 ^^^ 1 ^^^ 1 = 0`, yet neither `(0, 1, 1)` in `chocolateBarDigraph (evenSlope a m)` nor
`chocolateBarCells (evenSlope a m) 0 1 1` in `chocolateBarGeomDigraph` is a P-position. -/
theorem evenSlope_unbounded_height_counterexample (a m : ℕ) :
    0 ≤ evenSlopeBound a m ∧
      1 ≤ evenSlopeBound a m ∧
      0 ^^^ 1 ^^^ 1 = 0 ∧
      ¬ (chocolateBarDigraph (evenSlope a m)).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (0, 1, 1) ∧
      ¬ chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
          (chocolateBarCells (evenSlope a m) 0 1 1) := by
  refine ⟨Nat.zero_le _, one_le_evenSlopeBound a m, by decide, ?_, ?_⟩
  · rw [isPPosition_iff]
    push Not
    have h00 : evenSlope a m 0 0 = 0 := by
      rw [evenSlope_def]
      simp
    exact ⟨(0, 0, 0),
      chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨0, by decide, by rw [h00, Nat.min_zero]⟩)),
      (chocolateBar_zero_height_isPPosition_iff (evenSlope a m) 0 0).mpr rfl⟩
  · rw [(evenSlope_isMonotoneCeiling a m).geom_isPPosition_iff]
    have h01 : evenSlope a m 0 1 = 0 := by
      rw [evenSlope_def]
      have hpow : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.div_eq_of_lt (by omega)
    rw [h01, Nat.zero_min]
    exact (chocolateBar_zero_height_isPPosition_iff (evenSlope a m) 0 1).not.mpr (by decide)

/-- For every `a, m : ℕ`, omitting the height bound `y ≤ evenSlope a m x z` falsifies the
raw `x ^^^ y ^^^ z = 0` equivalence on `x, z ≤ evenSlopeBound a m` in both
`chocolateBarDigraph (evenSlope a m)` and `chocolateBarGeomDigraph`. -/
theorem not_forall_evenSlope_unbounded_iff (a m : ℕ) :
    ¬ (∀ x y z : ℕ, x ≤ evenSlopeBound a m → z ≤ evenSlopeBound a m →
        ((chocolateBarDigraph (evenSlope a m)).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0)) ∧
      ¬ (∀ x y z : ℕ, x ≤ evenSlopeBound a m → z ≤ evenSlopeBound a m →
        (chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
          (chocolateBarCells (evenSlope a m) x y z) ↔ x ^^^ y ^^^ z = 0)) := by
  obtain ⟨h0, h1, hxor, hnP, hnG⟩ := evenSlope_unbounded_height_counterexample a m
  exact ⟨fun h ↦ hnP ((h 0 1 1 h0 h1).mpr hxor), fun h ↦ hnG ((h 0 1 1 h0 h1).mpr hxor)⟩

end EvenSlope

/-! ### 2. `k = 4m + 1` slope family, disproof of printed `+1` formula, and `m = 0` theorem -/

section ModFourOneSlope

/-- The `4m + 1` floor ceiling profile `f(x, z) = (x + z) / (4 * m + 1)` bounding column heights in
a three-dimensional chocolate-bar game with inverse-slope `k = 4 * m + 1`. -/
@[expose] def modFourOneSlope (m x z : ℕ) : ℕ :=
  (x + z) / (4 * m + 1)

/-- Definitional unfolding of `Papers.arxiv_2205_11884.modFourOneSlope`. -/
theorem modFourOneSlope_def (m x z : ℕ) :
    modFourOneSlope m x z = (x + z) / (4 * m + 1) :=
  rfl

/-- For every `m : ℕ`, `Papers.arxiv_2205_11884.modFourOneSlope m` is a monotone ceiling profile.
-/
theorem modFourOneSlope_isMonotoneCeiling (m : ℕ) : IsMonotoneCeiling (modFourOneSlope m) :=
  IsMonotoneCeiling.add_div (4 * m + 1)

/-- `Papers.arxiv_2205_11884.modFourOneSlope` is symmetric in `x` and `z`. -/
@[grind =]
theorem modFourOneSlope_comm (m x z : ℕ) :
    modFourOneSlope m x z = modFourOneSlope m z x := by
  simp only [modFourOneSlope, add_comm]

private lemma four_mul_add_one_xor_two (m : ℕ) : (4 * m + 1) ^^^ 2 = 4 * m + 3 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases i with _ | _ | k
  · simp only [Nat.testBit_zero]
    have h1 : (4 * m + 1) % 2 = 1 := by omega
    have h2 : (4 * m + 3) % 2 = 1 := by omega
    simp [h1, h2]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (4 * m + 1) / 2 = 2 * m := by omega
    have h2 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    have h3 : (2 * m) % 2 = 0 := by omega
    have h4 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    simp [Nat.testBit_zero, h3, h4]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (4 * m + 1) / 2 / 2 = m := by omega
    have h2 : (4 * m + 3) / 2 / 2 = m := by omega
    have h3 : (2 : ℕ) / 2 / 2 = 0 := by decide
    rw [h1, h2, h3, Nat.zero_testBit, Bool.xor_false]

private lemma xor_le_add (a b : ℕ) : a ^^^ b ≤ a + b := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    subst hs
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      decide
    · have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ,
          Nat.testBit_succ]
      have hmod : (a ^^^ b) % 2 ≤ a % 2 + b % 2 := by
        have htb : ((a ^^^ b).testBit 0) = ((a.testBit 0) != (b.testBit 0)) :=
          Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at htb
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hab | hab <;>
          simp_all
      have hih : (a / 2) ^^^ (b / 2) ≤ a / 2 + b / 2 :=
        ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdab := Nat.div_add_mod (a ^^^ b) 2
      rw [hdiv] at hdab
      omega

private lemma eq_xor_of_xor_three_eq_zero {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) : b = a ^^^ c := by
  have h1 : a ^^^ b = c := by
    simpa only [Nat.xor_xor_cancel_right, Nat.zero_xor] using congrArg (· ^^^ c) h
  simpa only [Nat.xor_xor_cancel_left] using congrArg (a ^^^ ·) h1

private lemma modFourOne_isNPosition_of_le {m j u Z : ℕ}
    (ih : ∀ i < j, m ≤ i →
      (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * i + 1, 1, 2 * i + 2) ∧
      (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * i + 2, 1, 2 * i + 1))
    (hu : u ≤ 2 * j) (hZ : 2 * j + 1 ≤ Z) :
    (chocolateBarDigraph (modFourOneSlope m)).IsNPosition
      (chocolateBarDigraph_wellFounded_flip _) (u, 1, Z) := by
  rw [isNPosition_iff]
  by_cases hum : u ≤ 2 * m
  · have hf0 : modFourOneSlope m u u = 0 := by
      rw [modFourOneSlope_def]
      exact Nat.div_eq_of_lt (by omega)
    exact ⟨(u, 0, u),
      chocolateBarDigraph_adj_iff.mpr
        (.inr (.inr ⟨u, by dsimp only; omega, by rw [hf0, Nat.min_zero]⟩)),
      (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope m) u u).mpr rfl⟩
  · set i := (u - 1) / 2
    have hmi : m ≤ i := by omega
    have hij : i < j := by omega
    obtain ⟨hP1, hP2⟩ := ih i hij hmi
    rcases Nat.mod_two_eq_zero_or_one (u - 1) with hpar | hpar
    · have hu_eq : u = 2 * i + 1 := by omega
      have hf1 : 1 ≤ modFourOneSlope m (2 * i + 1) (2 * i + 2) := by
        rw [modFourOneSlope_def, Nat.le_div_iff_mul_le (by omega)]
        omega
      rw [hu_eq]
      exact ⟨(2 * i + 1, 1, 2 * i + 2),
        chocolateBarDigraph_adj_iff.mpr
          (.inr (.inr ⟨2 * i + 2, by dsimp only; omega, by rw [Nat.min_eq_left hf1]⟩)),
        hP1⟩
    · have hu_eq : u = 2 * i + 2 := by omega
      have hf1 : 1 ≤ modFourOneSlope m (2 * i + 2) (2 * i + 1) := by
        rw [modFourOneSlope_def, Nat.le_div_iff_mul_le (by omega)]
        omega
      rw [hu_eq]
      exact ⟨(2 * i + 2, 1, 2 * i + 1),
        chocolateBarDigraph_adj_iff.mpr
          (.inr (.inr ⟨2 * i + 1, by dsimp only; omega, by rw [Nat.min_eq_left hf1]⟩)),
        hP2⟩

private lemma modFourOne_adj_pair_isPPosition {m j : ℕ} (hmj : m ≤ j) :
    (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * j + 1, 1, 2 * j + 2) ∧
      (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * j + 2, 1, 2 * j + 1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hP1 : (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * j + 1, 1, 2 * j + 2) := by
      rw [isPPosition_iff_forall_isNPosition]
      intro q hadj
      rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · dsimp only at hu ⊢
        rcases Nat.eq_zero_or_pos (modFourOneSlope m u (2 * j + 2)) with hf0 | hfpos
        · rw [hf0, Nat.zero_min, isNPosition_iff_not_isPPosition]
          exact (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope m) u (2 * j + 2)).not.mpr
            (by omega)
        · rw [Nat.min_eq_right hfpos]
          exact modFourOne_isNPosition_of_le ih (by omega) (by omega)
      · dsimp only at hv ⊢
        obtain rfl : v = 0 := by omega
        rw [isNPosition_iff_not_isPPosition]
        exact (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope m)
          (2 * j + 1) (2 * j + 2)).not.mpr (by omega)
      · dsimp only at hw ⊢
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hw) with rfl | hw_lt
        · have hf1 : 1 ≤ modFourOneSlope m (2 * j + 1) (2 * j + 1) := by
            rw [modFourOneSlope_def, Nat.le_div_iff_mul_le (by omega)]
            omega
          rw [Nat.min_eq_left hf1, isNPosition_iff]
          exact ⟨(2 * j + 1, 0, 2 * j + 1),
            chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨0, by dsimp only; omega, rfl⟩)),
            (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope m)
              (2 * j + 1) (2 * j + 1)).mpr rfl⟩
        · rcases Nat.eq_zero_or_pos (modFourOneSlope m (2 * j + 1) w) with hf0 | hfpos
          · rw [hf0, Nat.min_zero, isNPosition_iff_not_isPPosition]
            exact (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope m)
              (2 * j + 1) w).not.mpr (by omega)
          · rw [Nat.min_eq_left hfpos]
            have hNswap : (chocolateBarDigraph (modFourOneSlope m)).IsNPosition
                (chocolateBarDigraph_wellFounded_flip _) (w, 1, 2 * j + 1) :=
              modFourOne_isNPosition_of_le ih (by omega) le_rfl
            exact ((chocolateBarDigraphSwapIso (modFourOneSlope_comm m)).isNPosition_iff
              (chocolateBarDigraph_wellFounded_flip _)
              (chocolateBarDigraph_wellFounded_flip _) (w, 1, 2 * j + 1)).mpr hNswap
    have hP2 : (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2 * j + 2, 1, 2 * j + 1) :=
      ((chocolateBarDigraphSwapIso (modFourOneSlope_comm m)).isPPosition_iff
        (chocolateBarDigraph_wellFounded_flip _)
        (chocolateBarDigraph_wellFounded_flip _) (2 * j + 1, 1, 2 * j + 2)).mpr hP1
    exact ⟨hP1, hP2⟩

/-- Explicit counterexample for every `m : ℕ` to the literal `+ 1` formula
`(x + 1) ^^^ y ^^^ (z + 1) = 0` on inverse-slope `k = 4 * m + 1`: at
`(x, y, z) = (4 * m, 2, 4 * m + 2)`, the height `y = 2` equals the ceiling
`modFourOneSlope m (4 * m) (4 * m + 2)` and `(4 * m + 1) ^^^ 2 ^^^ (4 * m + 2 + 1) = 0`, yet
neither `(4 * m, 2, 4 * m + 2)` in `chocolateBarDigraph (modFourOneSlope m)` nor
`chocolateBarCells (modFourOneSlope m) (4 * m) 2 (4 * m + 2)` in `chocolateBarGeomDigraph` is a
P-position. -/
theorem modFourOne_printed_counterexample (m : ℕ) :
    2 = modFourOneSlope m (4 * m) (4 * m + 2) ∧
      (4 * m + 1) ^^^ 2 ^^^ (4 * m + 2 + 1) = 0 ∧
      ¬ (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (4 * m, 2, 4 * m + 2) ∧
      ¬ chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
          (chocolateBarCells (modFourOneSlope m) (4 * m) 2 (4 * m + 2)) := by
  have hy : 2 = modFourOneSlope m (4 * m) (4 * m + 2) := by
    rw [modFourOneSlope_def]
    have hsum : 4 * m + (4 * m + 2) = (4 * m + 1) * 2 := by omega
    rw [hsum, Nat.mul_div_right 2 (by omega)]
  have hxor : (4 * m + 1) ^^^ 2 ^^^ (4 * m + 2 + 1) = 0 := by
    rw [four_mul_add_one_xor_two m]
    exact Nat.xor_self (4 * m + 3)
  have hnP : ¬ (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (4 * m, 2, 4 * m + 2) := by
    rw [isPPosition_iff]
    push Not
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact ⟨(0, 0, 0),
        chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨0, by decide, by decide⟩)),
        (chocolateBar_zero_height_isPPosition_iff (modFourOneSlope 0) 0 0).mpr rfl⟩
    · have hmj : m ≤ 2 * m - 1 := by omega
      have hPpair := (modFourOne_adj_pair_isPPosition hmj).2
      have hx_eq : 2 * (2 * m - 1) + 2 = 4 * m := by omega
      have hz_eq : 2 * (2 * m - 1) + 1 = 4 * m - 1 := by omega
      rw [hx_eq, hz_eq] at hPpair
      have hf_eq : modFourOneSlope m (4 * m) (4 * m - 1) = 1 := by
        rw [modFourOneSlope_def]
        have hle : 1 ≤ (4 * m + (4 * m - 1)) / (4 * m + 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt : (4 * m + (4 * m - 1)) / (4 * m + 1) < 2 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      exact ⟨(4 * m, 1, 4 * m - 1),
        chocolateBarDigraph_adj_iff.mpr
          (.inr (.inr ⟨4 * m - 1, by dsimp only; omega, by rw [hf_eq]; rfl⟩)),
        hPpair⟩
  have hnG : ¬ chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (modFourOneSlope m) (4 * m) 2 (4 * m + 2)) :=
    ((modFourOneSlope_isMonotoneCeiling m).geom_isPPosition_iff_of_le hy.le).not.mpr hnP
  exact ⟨hy, hxor, hnP, hnG⟩

/-- For every `m : ℕ`, the literal `+ 1` equivalence `(x + 1) ^^^ y ^^^ (z + 1) = 0` fails on the
valid domain `y ≤ modFourOneSlope m x z` in both `chocolateBarDigraph (modFourOneSlope m)` and
`chocolateBarGeomDigraph`. -/
theorem not_forall_modFourOne_printed_iff (m : ℕ) :
    ¬ (∀ x y z : ℕ, y ≤ modFourOneSlope m x z →
        ((chocolateBarDigraph (modFourOneSlope m)).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
          (x + 1) ^^^ y ^^^ (z + 1) = 0)) ∧
      ¬ (∀ x y z : ℕ, y ≤ modFourOneSlope m x z →
        (chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
          (chocolateBarCells (modFourOneSlope m) x y z) ↔
          (x + 1) ^^^ y ^^^ (z + 1) = 0)) := by
  obtain ⟨hy, hxor, hnP, hnG⟩ := modFourOne_printed_counterexample m
  exact ⟨fun h ↦ hnP ((h (4 * m) 2 (4 * m + 2) hy.le).mpr hxor),
    fun h ↦ hnG ((h (4 * m) 2 (4 * m + 2) hy.le).mpr hxor)⟩

/-- Conditional coordinate elimination for `Digraph.ChocolateBarModFourOneConjecture`: assuming the
conjecture, for `y ≤ modFourOneSlope m x z`, `(x, y, z)` is a P-position of
`chocolateBarDigraph (modFourOneSlope m)` if and only if either `(x, y, z) = (0, 0, 0)` or `1 ≤ x`,
`1 ≤ z`, and `(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
theorem chocolateBarModFourOneConjecture_isPPosition_iff
    (h : ChocolateBarModFourOneConjecture) {m x y z : ℕ} (hy : y ≤ modFourOneSlope m x z) :
    (chocolateBarDigraph (modFourOneSlope m)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) :=
  chocolateBarModFourOneConjecture_iff.mp h m x y z hy

/-- Conditional geometric elimination for `Digraph.ChocolateBarModFourOneConjecture`: assuming the
conjecture, for `y ≤ modFourOneSlope m x z`, `chocolateBarCells (modFourOneSlope m) x y z` is a
P-position of `chocolateBarGeomDigraph` if and only if either `(x, y, z) = (0, 0, 0)` or `1 ≤ x`,
`1 ≤ z`, and `(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
theorem chocolateBarModFourOneConjecture_geom_isPPosition_iff_of_le
    (h : ChocolateBarModFourOneConjecture) {m x y z : ℕ} (hy : y ≤ modFourOneSlope m x z) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (modFourOneSlope m) x y z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) :=
  ((modFourOneSlope_isMonotoneCeiling m).geom_isPPosition_iff_of_le hy).trans
    (chocolateBarModFourOneConjecture_isPPosition_iff h hy)

/-- Unconditional P-position theorem for `m = 0` (`k = 1`, `modFourOneSlope 0 x z = x + z`): on the
valid domain `y ≤ modFourOneSlope 0 x z`, `(x, y, z)` is a P-position of
`chocolateBarDigraph (modFourOneSlope 0)` if and only if either `(x, y, z) = (0, 0, 0)` or `1 ≤ x`,
`1 ≤ z`, and `(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
theorem modFourOneSlope_zero_isPPosition_iff {x y z : ℕ} (hy : y ≤ modFourOneSlope 0 x z) :
    (chocolateBarDigraph (modFourOneSlope 0)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) := by
  let D : Set (ℕ × ℕ × ℕ) := { p | p.2.1 ≤ modFourOneSlope 0 p.1 p.2.2 }
  let K : ℕ × ℕ × ℕ → Prop := fun p ↦
    (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0) ∨
      (1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧ (p.1 - 1) ^^^ p.2.1 ^^^ (p.2.2 - 1) = 0)
  have hslope (a b : ℕ) : modFourOneSlope 0 a b = a + b := by
    rw [modFourOneSlope_def]
    simp
  refine isPPosition_iff_of_invariant (chocolateBarDigraph_wellFounded_flip (modFourOneSlope 0))
    (D := D) (K := K) (fun {_ _} ↦ IsMonotoneCeiling.valid_of_adj)
    (fun ⟨x₁, y₁, z₁⟩ q _ hK hadj ↦ ?_) (fun ⟨x₁, y₁, z₁⟩ hs hnK ↦ ?_) hy
  · dsimp only [K] at hK
    rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨hx₁, hz₁, hxor⟩
    · exact (chocolateBarDigraph_isSink_iff.mpr rfl q hadj).elim
    · rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · dsimp only [K] at hu ⊢
        rw [hslope u z₁]
        rintro (⟨-, -, hz0⟩ | ⟨hu₁, -, huxor⟩)
        · omega
        · have hy'_eq : min (u + z₁) y₁ = (u - 1) ^^^ (z₁ - 1) :=
            eq_xor_of_xor_three_eq_zero huxor
          have hle : (u - 1) ^^^ (z₁ - 1) ≤ (u - 1) + (z₁ - 1) := xor_le_add (u - 1) (z₁ - 1)
          have hmin_eq : min (u + z₁) y₁ = y₁ := by omega
          rw [hmin_eq] at huxor
          have hu_eq : u - 1 = x₁ - 1 := by
            have h1 : (u - 1) ^^^ (y₁ ^^^ (z₁ - 1)) = (x₁ - 1) ^^^ (y₁ ^^^ (z₁ - 1)) := by
              rw [← Nat.xor_assoc, huxor, ← Nat.xor_assoc, hxor]
            simpa only [Nat.xor_xor_cancel_right] using
              congrArg (· ^^^ (y₁ ^^^ (z₁ - 1))) h1
          omega
      · dsimp only [K] at hv ⊢
        rintro (⟨hx0, -, -⟩ | ⟨-, -, hvxor⟩)
        · omega
        · have hv_eq : v = y₁ :=
            (eq_xor_of_xor_three_eq_zero hvxor).trans (eq_xor_of_xor_three_eq_zero hxor).symm
          omega
      · dsimp only [K] at hw ⊢
        rw [hslope x₁ w]
        rintro (⟨hx0, -, -⟩ | ⟨-, hw₁, hwxor⟩)
        · omega
        · have hy'_eq : min y₁ (x₁ + w) = (x₁ - 1) ^^^ (w - 1) :=
            eq_xor_of_xor_three_eq_zero hwxor
          have hle : (x₁ - 1) ^^^ (w - 1) ≤ (x₁ - 1) + (w - 1) := xor_le_add (x₁ - 1) (w - 1)
          have hmin_eq : min y₁ (x₁ + w) = y₁ := by omega
          rw [hmin_eq] at hwxor
          have hw_eq : w - 1 = z₁ - 1 := by
            have h1 : ((x₁ - 1) ^^^ y₁) ^^^ (w - 1) = ((x₁ - 1) ^^^ y₁) ^^^ (z₁ - 1) := by
              rw [hwxor, hxor]
            simpa only [Nat.xor_xor_cancel_left] using congrArg (((x₁ - 1) ^^^ y₁) ^^^ ·) h1
          omega
  · dsimp only [D, K, Set.mem_ofPred_eq] at hs hnK
    rw [hslope x₁ z₁] at hs
    rcases Nat.eq_zero_or_pos x₁ with rfl | hxpos
    · have hzpos : 0 < z₁ := by
        by_contra hz0
        exact hnK (.inl ⟨rfl, by omega, by omega⟩)
      refine ⟨(0, 0, 0),
        chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨0, hzpos, by rw [hslope 0 0, Nat.min_zero]⟩)),
        .inl ⟨rfl, rfl, rfl⟩⟩
    · rcases Nat.eq_zero_or_pos z₁ with rfl | hzpos
      · refine ⟨(0, 0, 0),
          chocolateBarDigraph_adj_iff.mpr (.inl ⟨0, hxpos, by rw [hslope 0 0, Nat.zero_min]⟩),
          .inl ⟨rfl, rfl, rfl⟩⟩
      · have hne : ((x₁ - 1) ^^^ y₁) ^^^ (z₁ - 1) ≠ 0 := fun h ↦
          hnK (.inr ⟨hxpos, hzpos, h⟩)
        have hgt : 0 < ((x₁ - 1) ^^^ y₁) ^^^ (z₁ - 1) := Nat.pos_of_ne_zero hne
        rcases Nat.lt_xor_cases hgt with hxy | hzw
        · rw [Nat.zero_xor] at hxy
          rcases Nat.lt_xor_cases hxy with hux | hvy
          · set u' := (z₁ - 1) ^^^ y₁
            set u := u' + 1
            have hy_eq : y₁ = u' ^^^ (z₁ - 1) := by
              dsimp only [u']
              rw [Nat.xor_comm (z₁ - 1) y₁, Nat.xor_xor_cancel_right]
            have hy_le : y₁ ≤ u + z₁ := by
              have hle := xor_le_add u' (z₁ - 1)
              omega
            refine ⟨(u, y₁, z₁), chocolateBarDigraph_adj_iff.mpr
              (.inl ⟨u, by dsimp only; omega, by rw [hslope u z₁, Nat.min_eq_right hy_le]⟩),
              .inr ⟨by dsimp only; omega, hzpos, ?_⟩⟩
            dsimp only [u, u']
            rw [Nat.add_sub_cancel, Nat.xor_comm (z₁ - 1) y₁, Nat.xor_right_comm y₁ (z₁ - 1) y₁,
              Nat.xor_self, Nat.zero_xor, Nat.xor_self]
          · set v := (z₁ - 1) ^^^ (x₁ - 1)
            refine ⟨(x₁, v, z₁),
              chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨v, hvy, rfl⟩)),
              .inr ⟨hxpos, hzpos, ?_⟩⟩
            dsimp only [v]
            rw [Nat.xor_comm (z₁ - 1) (x₁ - 1), Nat.xor_xor_cancel_left, Nat.xor_self]
        · rw [Nat.zero_xor] at hzw
          set w' := (x₁ - 1) ^^^ y₁
          set w := w' + 1
          have hy_eq : y₁ = (x₁ - 1) ^^^ w' := by
            dsimp only [w']
            rw [Nat.xor_xor_cancel_left]
          have hy_le : y₁ ≤ x₁ + w := by
            have hle := xor_le_add (x₁ - 1) w'
            omega
          refine ⟨(x₁, y₁, w), chocolateBarDigraph_adj_iff.mpr
            (.inr (.inr ⟨w, by dsimp only; omega, by rw [hslope x₁ w, Nat.min_eq_left hy_le]⟩)),
            .inr ⟨hxpos, by dsimp only; omega, ?_⟩⟩
          dsimp only [w, w']
          rw [Nat.add_sub_cancel, Nat.xor_self]

/-- Unconditional geometric P-position theorem for `m = 0` (`k = 1`) on valid heights
`y ≤ modFourOneSlope 0 x z`. -/
theorem modFourOneSlope_zero_geom_isPPosition_iff_of_le {x y z : ℕ}
    (hy : y ≤ modFourOneSlope 0 x z) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (modFourOneSlope 0) x y z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) :=
  ((modFourOneSlope_isMonotoneCeiling 0).geom_isPPosition_iff_of_le hy).trans
    (modFourOneSlope_zero_isPPosition_iff hy)

/-- Unconditional geometric P-position theorem for `m = 0` (`k = 1`,
`modFourOneSlope 0 x z = x + z`) at arbitrary coordinates `(x, y, z)`:
`chocolateBarCells (modFourOneSlope 0) x y z` is a P-position of `chocolateBarGeomDigraph` if and
only if either `x = 0 ∧ z = 0` (the single terminal cell `{(0, 0, 0)}`) or `1 ≤ x`, `1 ≤ z`, and
`(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
theorem modFourOneSlope_zero_geom_isPPosition_iff (x y z : ℕ) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (modFourOneSlope 0) x y z) ↔
      (x = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) := by
  rw [(modFourOneSlope_isMonotoneCeiling 0).geom_isPPosition_iff x y z,
    modFourOneSlope_zero_isPPosition_iff (Nat.min_le_left _ _)]
  have hslope : modFourOneSlope 0 x z = x + z := by
    rw [modFourOneSlope_def]
    simp
  rw [hslope]
  constructor
  · rintro (⟨rfl, -, rfl⟩ | ⟨hx, hz, hxor⟩)
    · exact .inl ⟨rfl, rfl⟩
    · have hy'_eq : min (x + z) y = (x - 1) ^^^ (z - 1) :=
        eq_xor_of_xor_three_eq_zero hxor
      have hle := xor_le_add (x - 1) (z - 1)
      have hmin : min (x + z) y = y := by omega
      rw [hmin] at hxor
      exact .inr ⟨hx, hz, hxor⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hx, hz, hxor⟩)
    · exact .inl ⟨rfl, Nat.zero_min y, rfl⟩
    · have hy_eq : y = (x - 1) ^^^ (z - 1) :=
        eq_xor_of_xor_three_eq_zero hxor
      have hle := xor_le_add (x - 1) (z - 1)
      have hmin : min (x + z) y = y := by omega
      rw [hmin]
      exact .inr ⟨hx, hz, hxor⟩

/-- Concrete non-degenerate three-dimensional (`y > 0`) positions for `k = 1` (`m = 0`):
`(2, 3, 3)` satisfies `3 ≤ modFourOneSlope 0 2 3` and `(2 - 1) ^^^ 3 ^^^ (3 - 1) = 0` and is a
P-position in both models, while `(2, 1, 3)` satisfies `1 ≤ modFourOneSlope 0 2 3` and
`(2 - 1) ^^^ 1 ^^^ (3 - 1) ≠ 0` and is an N-position. -/
theorem modFourOneSlope_zero_intended_domain_examples :
    (chocolateBarDigraph (modFourOneSlope 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip _) (2, 3, 3) ∧
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (modFourOneSlope 0) 2 3 3) ∧
      (chocolateBarDigraph (modFourOneSlope 0)).IsNPosition
        (chocolateBarDigraph_wellFounded_flip _) (2, 1, 3) := by
  refine ⟨(modFourOneSlope_zero_isPPosition_iff (by decide)).mpr (.inr (by decide)),
    (modFourOneSlope_zero_geom_isPPosition_iff 2 3 3).mpr (.inr (by decide)), ?_⟩
  rw [isNPosition_iff_not_isPPosition]
  exact (modFourOneSlope_zero_isPPosition_iff (x := 2) (y := 1) (z := 3) (by decide)).not.mpr
    (by decide)

end ModFourOneSlope

end Papers.arxiv_2205_11884
