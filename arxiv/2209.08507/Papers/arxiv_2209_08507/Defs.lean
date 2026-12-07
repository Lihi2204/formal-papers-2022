module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507v1,
   https://arxiv.org/abs/2209.08507v1, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SquareFreeAvoidance

import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.Tactic.FinCases

/-!
# Extensions and Reductions of Square-Free Words: Core Definitions and Introductory Properties

This module formalizes the core word operations, avoidance properties, introductory examples,
small-alphabet obstructions, and bifurcate tree structures from Section 1 and Section 2.4 of
Michał Dębski, Jarosław Grytczuk, and Bartłomiej Pawlik, *"Extensions and reductions of
square-free words"* (`arXiv:2209.08507v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_08507.prefixWord`, `Papers.arxiv_2209_08507.suffixWord`,
  `Papers.arxiv_2209_08507.extendAt`, `Papers.arxiv_2209_08507.reduceAt`,
  `Papers.arxiv_2209_08507.IsExtension`, `Papers.arxiv_2209_08507.IsReduction`:
  length-`i` prefix $P_i(W)$, length-`i` suffix $S_i(W)$, single-letter extension
  $P_i(W) x S_{n-i}(W)$, and single-letter reduction (deletion).
* `Papers.arxiv_2209_08507.IsExtremalSquareFree`,
  `Papers.arxiv_2209_08507.IsExtremalSquareFreeOver`,
  `Papers.arxiv_2209_08507.IsIrreducibleSquareFree`: extremal and Harju-irreducible square-free
  words.
* `Papers.arxiv_2209_08507.IsSteady`: steady words (square-free words remaining square-free
  after deleting any single letter), basic API (`of_infix`, `reverse`, `map_of_injective`,
  `ne_getElem_add_two`), concrete witnesses `[0, 1, 2, 0]` (`1231`) and `[0, 1, 0, 2]` (`1213`),
  and non-existence of ternary steady words of length `≥ 6`.
* `Papers.arxiv_2209_08507.IsBifurcate`, `Papers.arxiv_2209_08507.IsBifurcateOver`:
  bifurcate words over an alphabet type or subset, concrete witnesses `[0, 1, 2, 0]` (`1231`),
  `[0]` over `Fin 1`, `[0, 1]` over `Fin 2`, `[]` over `Empty`, and `[0, 1, 2, 0, 1]` (`12312`),
  non-existence of ternary bifurcate words of length `≥ 6`, small-alphabet classification
  `not_isBifurcate_of_card_le_two_of_isSteady`, and bifurcateness of ternary square-free words over
  `4` letters.
* `Papers.arxiv_2209_08507.BifurcateTree`,
  `Papers.arxiv_2209_08507.BifurcateTree.IsComplete`,
  `Papers.arxiv_2209_08507.SquareFreeExtTree`,
  `Papers.arxiv_2209_08507.extendBiInfinite`,
  `Papers.arxiv_2209_08507.IsBifurcateBiInfinite`,
  `Papers.arxiv_2209_08507.BifurcateTreeBiInfinite`,
  `Papers.arxiv_2209_08507.BifurcateTreeBiInfinite.IsComplete`: rooted trees of finite and
  doubly infinite bifurcate words.

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507v1`):
* Lines 96–114: `prefixWord`, `suffixWord`, `prefixWord_append_suffixWord`, `extendAt`,
  `reduceAt`, `IsExtension`, `IsReduction`, `IsExtremalSquareFree`, `IsIrreducibleSquareFree`,
  `IsSteady`, `IsBifurcate`, `IsBifurcateOver`, introductory examples, and ternary length-`< 6`
  obstructions.
* Lines 219, 290: `[0]` over `Fin 1` is steady and not bifurcate (`[0, 1]` over `Fin 2` and `[]`
  over `Empty` give additional steady non-bifurcate counterexamples); `[0, 1, 2, 0, 1]` over
  `Fin 3` is bifurcate and not steady.
* Lines 294, 319–321: `BifurcateTree`, `BifurcateTree.IsComplete`, `SquareFreeExtTree`,
  `extendBiInfinite`, `IsBifurcateBiInfinite`, `BifurcateTreeBiInfinite`,
  `BifurcateTreeBiInfinite.IsComplete`.

## Formalization notes

* Line 102 (`Jumping_Thue_18.09_arxiv.tex:102`): the fourth single-letter reduction of `1231` is
  printed as `231` instead of `123`; `isSteady_example_fin3` checks all four indices and
  `reduceAt_example_fin3_three` checks `reduceAt [0, 1, 2, 0] 3 = [0, 1, 2] ≠ [1, 2, 0]`.
* Line 219 (`Jumping_Thue_18.09_arxiv.tex:219`): asserts that `1` over `{1}` is the *only*
  square-free word which is steady yet not bifurcate. Under the standing definitions, `[0, 1]` (and
  `[1, 0]`) over `Fin 2` (`isSteady_and_not_isBifurcate_pair_fin2`) and `[]` over `Empty`
  (`isSteady_and_not_isBifurcate_nil_empty`) are also steady and not bifurcate;
  `not_isBifurcate_of_card_le_two_of_isSteady` (completed in `SteadyBifurcate.lean`) classifies
  every steady non-bifurcate word.
-/

public section

namespace Papers.arxiv_2209_08507

open Function InfiniteWord Set

section WordOperations

variable {α β : Type*}

/-- The prefix $P_i(w)$ of length `i` of a finite word `w : List α`. -/
def prefixWord (w : List α) (i : ℕ) : List α :=
  w.take i

/-- Unapplied definitional equation for `prefixWord`. -/
theorem prefixWord_def : @prefixWord α = fun w i ↦ w.take i := by
  rfl

@[simp, grind =]
theorem prefixWord_apply (w : List α) (i : ℕ) : prefixWord w i = w.take i := by
  rfl

/-- The suffix $S_i(w)$ of length `i` of a finite word `w : List α`. -/
def suffixWord (w : List α) (i : ℕ) : List α :=
  w.drop (w.length - i)

/-- Unapplied definitional equation for `suffixWord`. -/
theorem suffixWord_def : @suffixWord α = fun w i ↦ w.drop (w.length - i) := by
  rfl

@[simp, grind =]
theorem suffixWord_apply (w : List α) (i : ℕ) : suffixWord w i = w.drop (w.length - i) := by
  rfl

/-- Decomposition $W = P_i(W) S_{n - i}(W)$ for every $0 \le i \le |W|$. -/
theorem prefixWord_append_suffixWord {w : List α} {i : ℕ} (hi : i ≤ w.length) :
    prefixWord w i ++ suffixWord w (w.length - i) = w := by
  rw [prefixWord_apply, suffixWord_apply, Nat.sub_sub_self hi, List.take_append_drop]

/-- Single-letter extension $P_i(w) x S_{n - i}(w)$ of `w` at position `i` (`0 ≤ i ≤ |w|`) by
letter `x : α`. -/
def extendAt (w : List α) (i : ℕ) (x : α) : List α :=
  w.take i ++ x :: w.drop i

/-- Unapplied definitional equation for `extendAt`. -/
theorem extendAt_def : @extendAt α = fun w i x ↦ w.take i ++ x :: w.drop i := by
  rfl

@[simp, grind =]
theorem extendAt_apply (w : List α) (i : ℕ) (x : α) :
    extendAt w i x = w.take i ++ x :: w.drop i := by
  rfl

/-- Equivalent formulation $U = P_i(W) x S_{n - i}(W)$ when $i \le |W|$. -/
theorem extendAt_eq_prefixWord_append_suffixWord {w : List α} {i : ℕ} (hi : i ≤ w.length)
    (x : α) :
    extendAt w i x = prefixWord w i ++ [x] ++ suffixWord w (w.length - i) := by
  rw [extendAt_apply, prefixWord_apply, suffixWord_apply, Nat.sub_sub_self hi, List.append_assoc,
    List.singleton_append]

/-- Extending `w` at position `i ≤ |w|` increases length by `1`. -/
theorem length_extendAt {w : List α} {i : ℕ} (hi : i ≤ w.length) (x : α) :
    (extendAt w i x).length = w.length + 1 := by
  rw [extendAt_apply, List.length_append, List.length_cons, List.length_take_of_le hi,
    List.length_drop]
  omega

/-- Single-letter reduction (deletion) of `u : List α` at index `i` (`0 ≤ i < |u|`). -/
def reduceAt (u : List α) (i : ℕ) : List α :=
  u.eraseIdx i

/-- Unapplied definitional equation for `reduceAt`. -/
theorem reduceAt_def : @reduceAt α = fun u i ↦ u.eraseIdx i := by
  rfl

@[simp, grind =]
theorem reduceAt_apply (u : List α) (i : ℕ) : reduceAt u i = u.eraseIdx i := by
  rfl

/-- Decomposition of `reduceAt u i` as `u.take i ++ u.drop (i + 1)`. -/
theorem reduceAt_eq_take_append_drop (u : List α) (i : ℕ) :
    reduceAt u i = u.take i ++ u.drop (i + 1) := by
  rw [reduceAt_apply, List.eraseIdx_eq_take_drop_succ]

/-- Deleting the inserted letter at position `i ≤ |w|` recovers `w`. -/
theorem reduceAt_extendAt {w : List α} {i : ℕ} (hi : i ≤ w.length) (x : α) :
    reduceAt (extendAt w i x) i = w := by
  rw [reduceAt_eq_take_append_drop, extendAt_apply]
  have hlen : (w.take i).length = i := List.length_take_of_le hi
  have ht : (w.take i ++ x :: w.drop i).take i = w.take i := by
    rw [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (le_of_eq hlen)]
  have hd : (w.take i ++ x :: w.drop i).drop (i + 1) = w.drop i := by
    rw [List.drop_append, hlen, List.drop_of_length_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
  rw [ht, hd, List.take_append_drop]

/-- Decomposition of a word `u` around its `i`-th letter as `extendAt (reduceAt u i) i u[i]`. -/
theorem extendAt_reduceAt {u : List α} {i : ℕ} (hi : i < u.length) :
    extendAt (reduceAt u i) i u[i] = u := by
  rw [reduceAt_eq_take_append_drop, extendAt_apply]
  have hlen : (u.take i).length = i := List.length_take_of_le hi.le
  have ht : (u.take i ++ u.drop (i + 1)).take i = u.take i := by
    rw [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (le_of_eq hlen)]
  have hd : (u.take i ++ u.drop (i + 1)).drop i = u.drop (i + 1) := by
    rw [List.drop_append, List.drop_of_length_le (le_of_eq hlen), List.nil_append, hlen,
      Nat.sub_self, List.drop_zero]
  rw [ht, hd, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- `u` is a single-letter extension of `w` if `u = extendAt w i x` for some `i ≤ |w|` and `x`. -/
def IsExtension (w u : List α) : Prop :=
  ∃ i ≤ w.length, ∃ x : α, u = extendAt w i x

/-- Definitional equation for `IsExtension`. -/
theorem isExtension_def (w u : List α) :
    IsExtension w u = (∃ i ≤ w.length, ∃ x : α, u = extendAt w i x) := by
  rfl

@[simp, grind =]
theorem isExtension_iff {w u : List α} :
    IsExtension w u ↔ ∃ i ≤ w.length, ∃ x : α, u = extendAt w i x := by
  rfl

/-- `w` is a single-letter reduction of `u` if `w = reduceAt u i` for some `i < |u|`. -/
def IsReduction (w u : List α) : Prop :=
  ∃ i < u.length, w = reduceAt u i

/-- Definitional equation for `IsReduction`. -/
theorem isReduction_def (w u : List α) :
    IsReduction w u = (∃ i < u.length, w = reduceAt u i) := by
  rfl

@[simp, grind =]
theorem isReduction_iff {w u : List α} :
    IsReduction w u ↔ ∃ i < u.length, w = reduceAt u i := by
  rfl

/-- Duality between single-letter extensions and single-letter reductions: `u` is an extension of
`w` if and only if `w` is a reduction of `u`. -/
theorem isExtension_iff_isReduction {w u : List α} :
    IsExtension w u ↔ IsReduction w u := by
  constructor
  · rintro ⟨i, hi, x, rfl⟩
    refine ⟨i, ?_, (reduceAt_extendAt hi x).symm⟩
    rw [length_extendAt hi]
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, ?_, u[i], (extendAt_reduceAt hi).symm⟩
    rw [reduceAt_eq_take_append_drop, List.length_append, List.length_take_of_le hi.le]
    omega

/-- Two square-free single-letter extensions of `w` at distinct positions `i ≠ j` are distinct
words. -/
theorem extendAt_ne_of_isSquareFree {w : List α} {i j : ℕ} (hi : i ≤ w.length)
    (hj : j ≤ w.length) (hne : i ≠ j) {x y : α} (hux : (extendAt w i x).IsSquareFree)
    (huy : (extendAt w j y).IsSquareFree) :
    extendAt w i x ≠ extendAt w j y := by
  wlog hij : i < j generalizing i j x y
  · exact (this hj hi hne.symm huy hux (Nat.lt_of_le_of_ne (Nat.not_lt.mp hij) hne.symm)).symm
  intro heq
  have hiw : i < w.length := lt_of_lt_of_le hij hj
  have hlen_ux : i + 1 < (extendAt w i x).length := by rw [length_extendAt hi]; omega
  have hlen_uy : i < (extendAt w j y).length := by rw [length_extendAt hj]; omega
  have hadj : (extendAt w i x)[i] ≠ (extendAt w i x)[i + 1] := hux.ne_getElem_succ i hlen_ux
  have hget_ux0 : (extendAt w i x)[i] = x := by
    simp only [extendAt_apply]
    rw [List.getElem_append_right (by simp [List.length_take_of_le hi])]
    simp [List.length_take_of_le hi]
  have hget_ux1 : (extendAt w i x)[i + 1] = w[i] := by
    simp only [extendAt_apply]
    rw [List.getElem_append_right (by simp [List.length_take_of_le hi])]
    simp [List.length_take_of_le hi]
  have hget_uy0 : (extendAt w j y)[i] = w[i] := by
    simp only [extendAt_apply]
    rw [List.getElem_append_left (by simp [List.length_take_of_le hj, hij])]
    simp
  have heq_idx : (extendAt w i x)[i] = (extendAt w j y)[i] := by simp only [heq]
  apply hadj
  rw [hget_ux0, hget_ux1, ← hget_uy0, ← heq_idx, hget_ux0]

end WordOperations

section ExtremalAndIrreducible

variable {α : Type*}

/-- A square-free word `w : List α` is *extremal* over `α` if it has no square-free single-letter
extension over `α`. -/
def IsExtremalSquareFree (w : List α) : Prop :=
  w.IsSquareFree ∧ ∀ i ≤ w.length, ∀ x : α, ¬ (extendAt w i x).IsSquareFree

/-- Definitional equation for `IsExtremalSquareFree`. -/
theorem isExtremalSquareFree_def (w : List α) :
    IsExtremalSquareFree w =
      (w.IsSquareFree ∧ ∀ i ≤ w.length, ∀ x : α, ¬ (extendAt w i x).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isExtremalSquareFree_iff {w : List α} :
    IsExtremalSquareFree w ↔
      w.IsSquareFree ∧ ∀ i ≤ w.length, ∀ x : α, ¬ (extendAt w i x).IsSquareFree := by
  rfl

/-- Subset-alphabet variant of `IsExtremalSquareFree`. -/
def IsExtremalSquareFreeOver (A : Set α) (w : List α) : Prop :=
  w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
    ∀ i ≤ w.length, ∀ x ∈ A, ¬ (extendAt w i x).IsSquareFree

/-- Definitional equation for `IsExtremalSquareFreeOver`. -/
theorem isExtremalSquareFreeOver_def (A : Set α) (w : List α) :
    IsExtremalSquareFreeOver A w =
      (w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
        ∀ i ≤ w.length, ∀ x ∈ A, ¬ (extendAt w i x).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isExtremalSquareFreeOver_iff {A : Set α} {w : List α} :
    IsExtremalSquareFreeOver A w ↔
      w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
        ∀ i ≤ w.length, ∀ x ∈ A, ¬ (extendAt w i x).IsSquareFree := by
  rfl

/-- A square-free word `w : List α` is *irreducible* (Harju) if deleting any interior letter
(`0 < i` and `i + 1 < |w|`) yields a word containing a square. -/
def IsIrreducibleSquareFree (w : List α) : Prop :=
  w.IsSquareFree ∧ ∀ i : ℕ, 0 < i → i + 1 < w.length → ¬ (reduceAt w i).IsSquareFree

/-- Definitional equation for `IsIrreducibleSquareFree`. -/
theorem isIrreducibleSquareFree_def (w : List α) :
    IsIrreducibleSquareFree w =
      (w.IsSquareFree ∧ ∀ i : ℕ, 0 < i → i + 1 < w.length → ¬ (reduceAt w i).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isIrreducibleSquareFree_iff {w : List α} :
    IsIrreducibleSquareFree w ↔
      w.IsSquareFree ∧ ∀ i : ℕ, 0 < i → i + 1 < w.length → ¬ (reduceAt w i).IsSquareFree := by
  rfl

end ExtremalAndIrreducible

section SteadyAndBifurcate

variable {α β : Type*}

/-- A finite word `w : List α` is *steady* if `w` is square-free and every single-letter reduction
`reduceAt w i` (`i < |w|`) is also square-free. -/
def IsSteady (w : List α) : Prop :=
  w.IsSquareFree ∧ ∀ i < w.length, (reduceAt w i).IsSquareFree

/-- Definitional equation for `IsSteady`. -/
theorem isSteady_def (w : List α) :
    IsSteady w = (w.IsSquareFree ∧ ∀ i < w.length, (reduceAt w i).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isSteady_iff {w : List α} :
    IsSteady w ↔ w.IsSquareFree ∧ ∀ i < w.length, (reduceAt w i).IsSquareFree := by
  rfl

/-- The empty word is steady. -/
theorem isSteady_nil : IsSteady ([] : List α) := by
  simp [isSteady_iff]

/-- Every single-letter word is steady. -/
theorem isSteady_singleton (a : α) : IsSteady [a] := by
  rw [isSteady_iff]
  refine ⟨List.isSquareFree_singleton a, fun i hi ↦ ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simp [reduceAt_apply]

/-- A two-letter word `[a, b]` is steady iff `a ≠ b`. -/
theorem isSteady_pair_iff {a b : α} : IsSteady [a, b] ↔ a ≠ b := by
  rw [isSteady_iff, List.isSquareFree_pair_iff]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun i hi ↦ ?_⟩⟩
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simpa [reduceAt_apply] using List.isSquareFree_singleton _

/-- Every steady word is square-free. -/
theorem IsSteady.isSquareFree {w : List α} (hw : IsSteady w) : w.IsSquareFree :=
  hw.1

/-- Every single-letter reduction of a steady word is square-free. -/
theorem IsSteady.isSquareFree_reduceAt {w : List α} (hw : IsSteady w) {i : ℕ}
    (hi : i < w.length) : (reduceAt w i).IsSquareFree :=
  hw.2 i hi

/-- Factor closure of `IsSteady`: every infix (factor) of a steady word is steady. -/
theorem IsSteady.of_infix {v w : List α} (hvw : v <:+: w) (hw : IsSteady w) : IsSteady v := by
  rcases hvw with ⟨l, r, rfl⟩
  refine ⟨hw.1.of_infix ⟨l, r, rfl⟩, fun i hi ↦ ?_⟩
  have hlen : l.length + i < (l ++ v ++ r).length := by simp; omega
  have hsub : reduceAt v i <:+: reduceAt (l ++ v ++ r) (l.length + i) := by
    rw [reduceAt_eq_take_append_drop, reduceAt_eq_take_append_drop]
    refine ⟨l, r, ?_⟩
    have ht : (l ++ v ++ r).take (l.length + i) = l ++ v.take i := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append,
        Nat.sub_eq_zero_of_le hi.le, List.take_zero, List.append_nil]
    have hd : (l ++ v ++ r).drop (l.length + i + 1) = v.drop (i + 1) ++ r := by
      rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show l.length + i + 1 - l.length = i + 1 by omega, List.drop_append,
        Nat.sub_eq_zero_of_le (by omega : i + 1 ≤ v.length), List.drop_zero]
    rw [ht, hd]
    simp [List.append_assoc]
  exact (hw.2 (l.length + i) hlen).of_infix hsub

/-- Prefix closure of `IsSteady`. -/
theorem IsSteady.of_prefix {v w : List α} (hvw : v <+: w) (hw : IsSteady w) : IsSteady v :=
  hw.of_infix hvw.isInfix

/-- Suffix closure of `IsSteady`. -/
theorem IsSteady.of_suffix {v w : List α} (hvw : v <:+ w) (hw : IsSteady w) : IsSteady v :=
  hw.of_infix hvw.isInfix

/-- Injective letter maps preserve `IsSteady`. -/
theorem IsSteady.map_of_injective {f : α → β} (hf : Injective f) {w : List α}
    (hw : IsSteady w) : IsSteady (w.map f) := by
  rw [isSteady_iff]
  refine ⟨hw.1.map_of_injective hf, fun i hi ↦ ?_⟩
  simp only [List.length_map] at hi
  rw [reduceAt_eq_take_append_drop, ← List.map_take, ← List.map_drop, ← List.map_append,
    ← reduceAt_eq_take_append_drop]
  exact (hw.2 i hi).map_of_injective hf

/-- Reversal preserves `IsSteady`. -/
theorem IsSteady.reverse {w : List α} (hw : IsSteady w) : IsSteady w.reverse := by
  rw [isSteady_iff, List.isSquareFree_reverse_iff]
  refine ⟨hw.1, fun i hi ↦ ?_⟩
  simp only [List.length_reverse] at hi
  let j := w.length - 1 - i
  have hj : j < w.length := by omega
  have hrev : reduceAt w.reverse i = (reduceAt w j).reverse := by
    rw [reduceAt_eq_take_append_drop, reduceAt_eq_take_append_drop, List.reverse_append,
      List.take_reverse, List.drop_reverse]
    have h1 : w.length - i = j + 1 := by omega
    have h2 : w.length - (i + 1) = j := by omega
    rw [h1, h2]
  rw [hrev, List.isSquareFree_reverse_iff]
  exact hw.2 j hj

/-- A steady word contains no palindromic factor `xyx`: letters at distance `2` are distinct. -/
theorem IsSteady.ne_getElem_add_two {w : List α} (hw : IsSteady w) {i : ℕ}
    (hi : i + 2 < w.length) : w[i] ≠ w[i + 2] := by
  intro heq
  have hinf : [w[i], w[i + 1], w[i + 2]] <:+: w := by
    refine ⟨w.take i, w.drop (i + 3), ?_⟩
    have h1 : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have h2 : w.drop (i + 1) = w[i + 1] :: w.drop (i + 2) := List.drop_eq_getElem_cons (by omega)
    have h3 : w.drop (i + 2) = w[i + 2] :: w.drop (i + 3) := List.drop_eq_getElem_cons hi
    conv_rhs => rw [← List.take_append_drop i w, h1, h2, h3]
    simp [List.append_assoc]
  have hst := hw.of_infix hinf
  have hred := hst.isSquareFree_reduceAt (i := 1) (by simp)
  rw [reduceAt_apply, show ([w[i], w[i + 1], w[i + 2]].eraseIdx 1) = [w[i], w[i + 2]] from rfl,
    List.isSquareFree_pair_iff] at hred
  exact hred heq

private lemma isSquareFree_of_fin_check {w : List (Fin 3)}
    (h : ∀ i m : Fin (w.length + 1), 1 ≤ m.val → i.val + 2 * m.val ≤ w.length →
      (w.drop i.val).take m.val ≠ (w.drop (i.val + m.val)).take m.val) :
    w.IsSquareFree := by
  rw [List.isSquareFree_iff_forall_slice]
  intro i m hm him
  exact h ⟨i, by omega⟩ ⟨m, by omega⟩ hm him

private lemma finite_and_natCard_le_of_enatCard_le {w_α : Type*} {k : ℕ}
    (h : ENat.card w_α ≤ k) : Finite w_α ∧ Nat.card w_α ≤ k := by
  have hlt : ENat.card w_α < ⊤ := lt_of_le_of_lt h (WithTop.coe_lt_top k)
  have hfin : Finite w_α := by
    by_contra hinf
    have : Infinite w_α := not_finite_iff_infinite.mp hinf
    exact hlt.ne ENat.card_eq_top_of_infinite
  refine ⟨hfin, ?_⟩
  rw [ENat.card_eq_coe_natCard w_α] at h
  exact WithTop.coe_le_coe.mp h

/-- Introductory example: `[0, 1, 2, 0]` (`1231`) over `Fin 3` is steady. -/
theorem isSteady_example_fin3 : IsSteady ([0, 1, 2, 0] : List (Fin 3)) := by
  rw [isSteady_iff]
  refine ⟨isSquareFree_of_fin_check (by decide), fun i hi ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    · rw [reduceAt_apply]; exact isSquareFree_of_fin_check (by decide)

/-- Introductory non-example: `[0, 1, 0, 2]` (`1213`) over `Fin 3` is square-free yet not
steady. -/
theorem isSquareFree_and_not_isSteady_example_fin3 :
    ([0, 1, 0, 2] : List (Fin 3)).IsSquareFree ∧ ¬ IsSteady ([0, 1, 0, 2] : List (Fin 3)) := by
  refine ⟨isSquareFree_of_fin_check (by decide), fun h ↦ ?_⟩
  have := h.ne_getElem_add_two (i := 0) (by decide)
  exact this rfl

/-- Over any alphabet `α` of cardinality at most `3`, no word of length at least `6` is steady. -/
theorem not_isSteady_of_card_le_three {w : List α} (hα : ENat.card α ≤ 3) (hlen : 6 ≤ w.length) :
    ¬ IsSteady w := by
  intro hw
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_of_enatCard_le hα
  obtain ⟨x, y, _, hinf⟩ :=
    @List.exists_palindromic_three_infix_of_isSquareFree α hfin hcard w hw.1 hlen
  have hxyx := hw.of_infix hinf
  exact hxyx.ne_getElem_add_two (i := 0) (by simp) rfl

/-- A finite word `w : List α` is *bifurcate* over `α` if `w` is square-free and at every
position `i ≤ |w|` there exists a letter `x : α` whose insertion yields a square-free word. -/
def IsBifurcate (w : List α) : Prop :=
  w.IsSquareFree ∧ ∀ i ≤ w.length, ∃ x : α, (extendAt w i x).IsSquareFree

/-- Definitional equation for `IsBifurcate`. -/
theorem isBifurcate_def (w : List α) :
    IsBifurcate w =
      (w.IsSquareFree ∧ ∀ i ≤ w.length, ∃ x : α, (extendAt w i x).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isBifurcate_iff {w : List α} :
    IsBifurcate w ↔
      w.IsSquareFree ∧ ∀ i ≤ w.length, ∃ x : α, (extendAt w i x).IsSquareFree := by
  rfl

/-- Subset-alphabet variant: `w` is *bifurcate over `A : Set α`* if `w` is square-free with
letters in `A` and has a square-free extension by some `x ∈ A` at every position `i ≤ |w|`. -/
def IsBifurcateOver (A : Set α) (w : List α) : Prop :=
  w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
    ∀ i ≤ w.length, ∃ x ∈ A, (extendAt w i x).IsSquareFree

/-- Definitional equation for `IsBifurcateOver`. -/
theorem isBifurcateOver_def (A : Set α) (w : List α) :
    IsBifurcateOver A w =
      (w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
        ∀ i ≤ w.length, ∃ x ∈ A, (extendAt w i x).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isBifurcateOver_iff {A : Set α} {w : List α} :
    IsBifurcateOver A w ↔
      w.IsSquareFree ∧ (∀ a ∈ w, a ∈ A) ∧
        ∀ i ≤ w.length, ∃ x ∈ A, (extendAt w i x).IsSquareFree := by
  rfl

/-- `IsBifurcateOver Set.univ` coincides with `IsBifurcate`. -/
theorem isBifurcateOver_univ_iff {w : List α} :
    IsBifurcateOver Set.univ w ↔ IsBifurcate w := by
  simp [isBifurcateOver_iff, isBifurcate_iff]

/-- Injective equivalences preserve `IsBifurcate`. -/
theorem IsBifurcate.map_equiv (e : α ≃ β) {w : List α} (hw : IsBifurcate w) :
    IsBifurcate (w.map e) := by
  rw [isBifurcate_iff]
  refine ⟨hw.1.map_of_injective e.injective, fun i hi ↦ ?_⟩
  simp only [List.length_map] at hi
  obtain ⟨x, hx⟩ := hw.2 i hi
  refine ⟨e x, ?_⟩
  have heq : extendAt (w.map e) i (e x) = (extendAt w i x).map e := by
    simp [extendAt_apply, List.map_take, List.map_drop]
  rw [heq]
  exact hx.map_of_injective e.injective

/-- Monotonicity of `IsBifurcate` under injective alphabet embeddings `α ↪ β`. -/
theorem IsBifurcate.map_of_injective {f : α → β} (hf : Injective f) {w : List α}
    (hw : IsBifurcate w) : IsBifurcate (w.map f) := by
  rw [isBifurcate_iff]
  refine ⟨hw.1.map_of_injective hf, fun i hi ↦ ?_⟩
  simp only [List.length_map] at hi
  obtain ⟨x, hx⟩ := hw.2 i hi
  refine ⟨f x, ?_⟩
  have heq : extendAt (w.map f) i (f x) = (extendAt w i x).map f := by
    simp [extendAt_apply, List.map_take, List.map_drop]
  rw [heq]
  exact hx.map_of_injective hf

/-- Introductory example: `[0, 1, 2, 0]` (`1231`) is bifurcate over `Fin 3`. -/
theorem isBifurcate_example_fin3 : IsBifurcate ([0, 1, 2, 0] : List (Fin 3)) := by
  rw [isBifurcate_iff]
  refine ⟨isSteady_example_fin3.1, fun i hi ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
  · exact ⟨2, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
  · exact ⟨0, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
  · exact ⟨1, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
  · exact ⟨1, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩

/-- Over a `1`-letter alphabet `Fin 1`, the word `[0]` is steady yet not bifurcate. -/
theorem isSteady_and_not_isBifurcate_singleton_fin1 :
    IsSteady ([0] : List (Fin 1)) ∧ ¬ IsBifurcate ([0] : List (Fin 1)) := by
  refine ⟨isSteady_singleton 0, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 0 (by simp)
  fin_cases x
  rw [extendAt_apply] at hx
  exact (List.isSquareFree_pair_iff.mp hx) rfl

/-- Formalization note (`Jumping_Thue_18.09_arxiv.tex:102`): the fourth reduction of `1231` is
`123`, not the misprinted `231`. -/
theorem reduceAt_example_fin3_three :
    reduceAt ([0, 1, 2, 0] : List (Fin 3)) 3 = [0, 1, 2] ∧
      reduceAt ([0, 1, 2, 0] : List (Fin 3)) 3 ≠ [1, 2, 0] := by
  simp [reduceAt_apply]

/-- Counterexample (`Jumping_Thue_18.09_arxiv.tex:219`): over `Fin 2`, `[0, 1]` (and similarly
`[1, 0]`) is steady yet not bifurcate, refuting uniqueness of `[0]` over `Fin 1`. -/
theorem isSteady_and_not_isBifurcate_pair_fin2 :
    IsSteady ([0, 1] : List (Fin 2)) ∧ ¬ IsBifurcate ([0, 1] : List (Fin 2)) := by
  refine ⟨isSteady_pair_iff.mpr (by decide), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 1 (by simp)
  fin_cases x
  · exact hx [0] (by decide) ⟨[], [1], by simp [extendAt_apply]⟩
  · exact hx [1] (by decide) ⟨[0], [], by simp [extendAt_apply]⟩

/-- Empty-alphabet counterexample (`Jumping_Thue_18.09_arxiv.tex:219`): `[] : List Empty` is
steady yet not bifurcate. -/
theorem isSteady_and_not_isBifurcate_nil_empty :
    IsSteady ([] : List Empty) ∧ ¬ IsBifurcate ([] : List Empty) := by
  refine ⟨isSteady_nil, fun h ↦ ?_⟩
  obtain ⟨x, _⟩ := h.2 0 (by simp)
  exact x.elim

/-- Over `Fin 3`, `[0, 1, 2, 0, 1]` (`12312`) is bifurcate yet not steady (converse counterexample
to Theorem 3). -/
theorem isBifurcate_and_not_isSteady_example_fin3 :
    IsBifurcate ([0, 1, 2, 0, 1] : List (Fin 3)) ∧
      ¬ IsSteady ([0, 1, 2, 0, 1] : List (Fin 3)) := by
  constructor
  · rw [isBifurcate_iff]
    refine ⟨isSquareFree_of_fin_check (by decide), fun i hi ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
    · exact ⟨2, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
    · exact ⟨0, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
    · exact ⟨1, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
    · exact ⟨2, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
    · exact ⟨0, by rw [extendAt_apply]; exact isSquareFree_of_fin_check (by decide)⟩
  · intro hst
    have hred := hst.isSquareFree_reduceAt (i := 2) (by decide)
    rw [reduceAt_apply, show ([0, 1, 2, 0, 1] : List (Fin 3)).eraseIdx 2 = [0, 1, 0, 1] from rfl]
      at hred
    exact hred [0, 1] (by decide) ⟨[], [], rfl⟩

/-- Over any alphabet `α` of cardinality at most `3`, no bifurcate word has length `≥ 6`. -/
theorem not_isBifurcate_of_card_le_three {w : List α} (hα : ENat.card α ≤ 3)
    (hlen : 6 ≤ w.length) : ¬ IsBifurcate w := by
  intro hbw
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_of_enatCard_le hα
  obtain ⟨x, y, z, hxy, hxz, hyz, hcase⟩ :=
    @List.exists_xyxz_or_zxyx_infix_of_isSquareFree α hfin hcard w hbw.1 hlen
  have three_cover : ∀ u : α, u = x ∨ u = y ∨ u = z := by
    by_contra! hu
    obtain ⟨u, hux, huy, huz⟩ := hu
    let f : Fin 4 → α := fun | 0 => x | 1 => y | 2 => z | 3 => u
    have hf : Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact absurd hij hxy | exact absurd hij hxy.symm |
          exact absurd hij hxz | exact absurd hij hxz.symm |
          exact absurd hij hyz | exact absurd hij hyz.symm |
          exact absurd hij hux | exact absurd hij hux.symm |
          exact absurd hij huy | exact absurd hij huy.symm |
          exact absurd hij huz | exact absurd hij huz.symm
    have hle : (4 : ℕ∞) ≤ ENat.card α := by
      simpa using ENat.card_le_card_of_injective hf
    exact absurd (hle.trans hα) (by decide)
  rcases hcase with ⟨l, r, hrw⟩ | ⟨l, r, hrw⟩
  · have hpos : l.length + 3 ≤ w.length := by
      have := congrArg List.length hrw; simp at this; omega
    obtain ⟨u, hu⟩ := hbw.2 (l.length + 3) hpos
    have hinf : [x, y, x, u, z] <:+: extendAt w (l.length + 3) u := by
      rw [extendAt_apply, ← hrw]
      refine ⟨l, r, ?_⟩
      have ht : (l ++ [x, y, x, z] ++ r).take (l.length + 3) = l ++ [x, y, x] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left]
        rfl
      have hd : (l ++ [x, y, x, z] ++ r).drop (l.length + 3) = z :: r := by
        rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
        rfl
      rw [ht, hd]
      simp [List.append_assoc]
    have hsf := hu.of_infix hinf
    rcases three_cover u with hu_eq | hu_eq | hu_eq
    · rw [hu_eq] at hsf
      exact hsf [x] (by simp) ⟨[x, y], [z], by simp⟩
    · rw [hu_eq] at hsf
      exact hsf [x, y] (by simp) ⟨[], [z], by simp⟩
    · rw [hu_eq] at hsf
      exact hsf [z] (by simp) ⟨[x, y, x], [], by simp⟩
  · have hpos : l.length + 1 ≤ w.length := by
      have := congrArg List.length hrw; simp at this; omega
    obtain ⟨u, hu⟩ := hbw.2 (l.length + 1) hpos
    have hinf : [z, u, x, y, x] <:+: extendAt w (l.length + 1) u := by
      rw [extendAt_apply, ← hrw]
      refine ⟨l, r, ?_⟩
      have ht : (l ++ [z, x, y, x] ++ r).take (l.length + 1) = l ++ [z] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left]
        rfl
      have hd : (l ++ [z, x, y, x] ++ r).drop (l.length + 1) = [x, y, x] ++ r := by
        rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
        rfl
      rw [ht, hd]
      simp [List.append_assoc]
    have hsf := hu.of_infix hinf
    rcases three_cover u with hu_eq | hu_eq | hu_eq
    · rw [hu_eq] at hsf
      exact hsf [x] (by simp) ⟨[z], [y, x], by simp⟩
    · rw [hu_eq] at hsf
      exact hsf [y, x] (by simp) ⟨[z], [], by simp⟩
    · rw [hu_eq] at hsf
      exact hsf [z] (by simp) ⟨[], [x, y, x], by simp⟩

/-- Small-alphabet sharp classification of steady non-bifurcate words (repairing Section 2.3,
line 219): over any alphabet `α` with `ENat.card α ≤ 2`, a steady word `w` fails to be bifurcate
iff either `IsEmpty α` and `w = []`, or `ENat.card α = 1` and `w.length = 1`, or `ENat.card α = 2`
and `w.length = 2`. -/
theorem not_isBifurcate_of_card_le_two_of_isSteady {w : List α} (hα : ENat.card α ≤ 2)
    (hw : IsSteady w) :
    ¬ IsBifurcate w ↔
      (IsEmpty α ∧ w = []) ∨ (ENat.card α = 1 ∧ w.length = 1) ∨
        (ENat.card α = 2 ∧ w.length = 2) := by
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_of_enatCard_le (k := 2) hα
  have : Finite α := hfin
  constructor
  · intro hnb
    rcases (by omega : Nat.card α = 0 ∨ Nat.card α = 1 ∨ Nat.card α = 2) with h0 | h1 | h2
    · have hem : IsEmpty α := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        exact absurd (Nat.card_pos (α := α)) (by omega)
      cases w with
      | nil => exact Or.inl ⟨hem, rfl⟩
      | cons a _ => exact hem.elim a
    · have hen1 : ENat.card α = 1 := by rw [ENat.card_eq_coe_natCard, h1]; rfl
      have hne : Nonempty α := (ENat.card_pos_iff_nonempty α).mp (by rw [hen1]; decide)
      have hsub : Subsingleton α := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hle : w.length ≤ 1 := hw.isSquareFree.length_le_one_of_subsingleton
      rcases (by omega : w.length = 0 ∨ w.length = 1) with hl0 | hl1
      · exfalso
        apply hnb
        obtain rfl := List.eq_nil_of_length_eq_zero hl0
        obtain ⟨a⟩ := hne
        refine ⟨List.isSquareFree_nil, fun i hi ↦ ?_⟩
        simp only [List.length_nil, Nat.le_zero] at hi
        subst hi
        exact ⟨a, by simpa [extendAt_apply] using List.isSquareFree_singleton a⟩
      · exact Or.inr (Or.inl ⟨hen1, hl1⟩)
    · have hen2 : ENat.card α = 2 := by rw [ENat.card_eq_coe_natCard, h2]; rfl
      have hne : Nonempty α := (ENat.card_pos_iff_nonempty α).mp (by rw [hen2]; decide)
      have hnt : Nontrivial α := (ENat.one_lt_card_iff_nontrivial α).mp (by rw [hen2]; decide)
      have hle : w.length ≤ 3 := hw.isSquareFree.length_le_three_of_card_le_two hcard
      rcases (by omega : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3) with
        hl0 | hl1 | hl2 | hl3
      · exfalso
        apply hnb
        obtain rfl := List.eq_nil_of_length_eq_zero hl0
        obtain ⟨a⟩ := hne
        refine ⟨List.isSquareFree_nil, fun i hi ↦ ?_⟩
        simp only [List.length_nil, Nat.le_zero] at hi
        subst hi
        exact ⟨a, by simpa [extendAt_apply] using List.isSquareFree_singleton a⟩
      · exfalso
        apply hnb
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl1
        obtain ⟨b, hba⟩ := exists_ne a
        refine ⟨hw.isSquareFree, fun i hi ↦ ⟨b, ?_⟩⟩
        simp only [List.length_singleton] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append,
            List.isSquareFree_pair_iff]
          exact hba
        · rw [extendAt_apply, show ([a] : List α).take 1 = [a] from rfl,
            show ([a] : List α).drop 1 = [] from rfl, List.singleton_append,
            List.isSquareFree_pair_iff]
          exact hba.symm
      · exact Or.inr (Or.inr ⟨hen2, hl2⟩)
      · exfalso
        obtain ⟨a, b, _, rfl⟩ := hw.isSquareFree.eq_aba_of_length_eq_three_of_card_le_two hcard hl3
        exact hw.ne_getElem_add_two (i := 0) (by simp) rfl
  · rintro (⟨hem, rfl⟩ | ⟨h1, hl1⟩ | ⟨h2, hl2⟩) hb
    · obtain ⟨x, _⟩ := hb.2 0 (by simp)
      exact hem.elim x
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl1
      have hsub : Subsingleton α :=
        Finite.card_le_one_iff_subsingleton.mp
          (by rw [ENat.card_eq_coe_natCard] at h1; norm_cast at h1; omega)
      obtain ⟨x, hx⟩ := hb.2 0 (by simp)
      rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append,
        List.isSquareFree_pair_iff] at hx
      exact hx (Subsingleton.elim x a)
    · rcases List.length_eq_two.mp hl2 with ⟨a, b, rfl⟩
      have hab : a ≠ b := hw.isSquareFree.ne_getElem_succ 0 (by simp)
      obtain ⟨x, hx⟩ := hb.2 1 (by simp)
      have hcov : x = a ∨ x = b := by
        by_contra h
        push Not at h
        let f : Fin 3 → α := fun | 0 => a | 1 => b | 2 => x
        have hf : Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
            first | rfl | exact absurd hij hab | exact absurd hij hab.symm |
              exact absurd hij h.1.symm | exact absurd hij h.1 |
              exact absurd hij h.2.symm | exact absurd hij h.2
        have hle3 : (3 : ℕ∞) ≤ ENat.card α := by
          simpa using ENat.card_le_card_of_injective hf
        rw [h2] at hle3
        exact absurd hle3 (by decide)
      rcases hcov with rfl | rfl
      · exact hx [x] (by simp) ⟨[], [b], by simp [extendAt_apply]⟩
      · exact hx [x] (by simp) ⟨[a], [], by simp [extendAt_apply]⟩

/-- Every square-free word whose letters omit at least one symbol `d ∈ A` is bifurcate over `A`
(in particular, every ternary square-free word is bifurcate over a `4`-letter alphabet). -/
theorem isBifurcateOver_of_exists_not_mem {A : Set α} {w : List α} (hw : w.IsSquareFree)
    (hwA : ∀ a ∈ w, a ∈ A) {d : α} (hdA : d ∈ A) (hdw : d ∉ w) :
    IsBifurcateOver A w := by
  refine ⟨hw, hwA, fun i hi ↦ ⟨d, hdA, ?_⟩⟩
  rw [List.isSquareFree_iff]
  intro x hx ⟨l, r, hlr⟩
  classical
  by_cases hdx : d ∈ x
  · have hcount2 := congrArg (List.count d) hlr
    have h1 : (extendAt w i d).count d = 1 := by
      rw [extendAt_apply, List.count_append, List.count_cons_self,
        List.count_eq_zero.mpr (fun hm ↦ hdw (List.mem_of_mem_take hm)),
        List.count_eq_zero.mpr (fun hm ↦ hdw (List.mem_of_mem_drop hm))]
    have h2 : 1 ≤ x.count d := List.count_pos_iff.mpr hdx
    simp only [List.count_append] at hcount2
    omega
  · have hnot_in_xx : d ∉ x ++ x := by simp [hdx]
    have hlen_take : (w.take i).length = i := List.length_take_of_le hi
    rw [extendAt_apply] at hlr
    rcases le_or_gt (l.length + (x ++ x).length) i with hleft | hright
    · have hsub : (x ++ x) <:+: w.take i := by
        have ht := congrArg (List.take i) hlr
        have ht_rhs : (w.take i ++ d :: w.drop i).take i = w.take i := by
          rw [List.take_append, hlen_take, Nat.sub_self, List.take_zero, List.append_nil,
            List.take_of_length_le (le_of_eq hlen_take)]
        have hlx : (l ++ (x ++ x)).length ≤ i := by rw [List.length_append]; exact hleft
        have ht_lhs : (l ++ (x ++ x) ++ r).take i =
            l ++ (x ++ x) ++ r.take (i - (l.length + (x ++ x).length)) := by
          rw [List.take_append, List.take_of_length_le hlx, List.length_append]
        exact ⟨l, r.take (i - (l.length + (x ++ x).length)), ht_lhs.symm.trans (ht.trans ht_rhs)⟩
      exact hw.of_prefix (List.take_prefix i w) x hx hsub
    · rcases le_or_gt (i + 1) l.length with hfar | hcross
      · have hsub : (x ++ x) <:+: w.drop i := by
          have hd := congrArg (List.drop (i + 1)) hlr
          have hd_rhs : (w.take i ++ d :: w.drop i).drop (i + 1) = w.drop i := by
            have h1 : (w.take i ++ d :: w.drop i).drop (w.take i).length = d :: w.drop i :=
              List.drop_left
            rw [hlen_take] at h1
            have h2 := congrArg (List.drop 1) h1
            simpa [List.drop_drop, Nat.add_comm 1 i] using h2
          have hd_lhs : (l ++ (x ++ x) ++ r).drop (i + 1) = l.drop (i + 1) ++ (x ++ x) ++ r := by
            rw [List.append_assoc, List.drop_append_of_le_length hfar, ← List.append_assoc]
          exact ⟨l.drop (i + 1), r, hd_lhs.symm.trans (hd.trans hd_rhs)⟩
        exact List.IsSquareFree.of_suffix (List.drop_suffix i w) hw x hx hsub
      · exfalso
        have hget := congrArg (·[i]?) hlr
        have hrhs : (w.take i ++ d :: w.drop i)[i]? = some d := by
          rw [List.getElem?_append_right (by omega), hlen_take, Nat.sub_self]
          rfl
        have hlhs : (l ++ ((x ++ x) ++ r))[i]? = (x ++ x)[i - l.length]? := by
          rw [List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
        rw [List.append_assoc, hlhs, hrhs] at hget
        exact hnot_in_xx (List.mem_of_getElem? hget)

end SteadyAndBifurcate

section BifurcateTrees

universe u

/-- A *bifurcate tree* over an alphabet `α` is a rooted tree of bifurcate words over `α` in which
the children of each vertex `v` correspond injectively to single-letter extensions of `word v` at
distinct positions `0 ≤ i ≤ |word v|`. -/
structure BifurcateTree (α : Type u) where
  /-- Underlying vertex type of the rooted tree. -/
  Vertex : Type u
  /-- Distinguished root vertex. -/
  root : Vertex
  /-- Parent pointer (`none` at `root`, `some parent` elsewhere). -/
  parent : Vertex → Option Vertex
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every vertex reaches `root` in finitely many `parent` steps. -/
  reaches_root : ∀ v : Vertex,
    ∃ d : ℕ, (fun o : Option Vertex ↦ o.bind parent)^[d] (some v) = some root
  /-- Bifurcate word assigned to each tree vertex. -/
  word : Vertex → List α
  /-- Every vertex word is bifurcate over `α`. -/
  isBifurcate_word : ∀ v : Vertex, IsBifurcate (word v)
  /-- Insertion position `0 ≤ i ≤ |word v|` witnessing each child `u` of `v`. -/
  posOfChild : ∀ {u v : Vertex}, parent u = some v → Fin ((word v).length + 1)
  /-- Distinct children of `v` extend `word v` at distinct positions. -/
  posOfChild_injective : ∀ {v u₁ u₂ : Vertex} (h₁ : parent u₁ = some v)
    (h₂ : parent u₂ = some v), posOfChild h₁ = posOfChild h₂ → u₁ = u₂
  /-- Each child's word is obtained by inserting a single letter at `posOfChild`. -/
  word_child : ∀ {u v : Vertex} (h : parent u = some v),
    ∃ x : α, word u = extendAt (word v) (posOfChild h).val x

/-- A bifurcate tree `T` is *complete* if every vertex `v` has a child in `T` at every insertion
position `0 ≤ i ≤ |T.word v|` (hence exactly `|T.word v| + 1` children). -/
def BifurcateTree.IsComplete {α : Type u} (T : BifurcateTree α) : Prop :=
  ∀ (v : T.Vertex) (i : Fin ((T.word v).length + 1)),
    ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = i

/-- Definitional equation for `BifurcateTree.IsComplete`. -/
theorem BifurcateTree.isComplete_def {α : Type u} (T : BifurcateTree α) :
    T.IsComplete = ∀ (v : T.Vertex) (i : Fin ((T.word v).length + 1)),
      ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = i := by
  rfl

@[simp, grind =]
theorem BifurcateTree.isComplete_iff {α : Type u} {T : BifurcateTree α} :
    T.IsComplete ↔ ∀ (v : T.Vertex) (i : Fin ((T.word v).length + 1)),
      ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = i := by
  rfl

/-- Every vertex `v` in a bifurcate tree has at most `|T.word v| + 1` children. -/
theorem BifurcateTree.ncard_children_le {α : Type u} (T : BifurcateTree α) (v : T.Vertex) :
    {u : T.Vertex | T.parent u = some v}.ncard ≤ (T.word v).length + 1 := by
  let f : {u : T.Vertex // T.parent u = some v} → Fin ((T.word v).length + 1) :=
    fun u ↦ T.posOfChild u.2
  have hf : Injective f := fun u₁ u₂ heq ↦
    Subtype.ext (T.posOfChild_injective u₁.2 u₂.2 heq)
  have hfin : {u : T.Vertex | T.parent u = some v}.Finite :=
    Finite.of_injective f hf
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f hf).trans (by simp)

/-- Every complete bifurcate tree has infinitely many vertices (as observed in Section 2.4). -/
theorem BifurcateTree.IsComplete.infinite_vertex {α : Type u} {T : BifurcateTree α}
    (hT : T.IsComplete) : Infinite T.Vertex := by
  let stepVertex : ℕ → T.Vertex := fun k ↦
    Nat.rec T.root (fun _ v ↦ (hT v 0).choose) k
  have hlen : ∀ k : ℕ, (T.word (stepVertex k)).length = (T.word T.root).length + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hu := (hT (stepVertex k) 0).choose_spec.1
      obtain ⟨x, hx⟩ := T.word_child hu
      change (T.word ((hT (stepVertex k) 0).choose)).length = _
      rw [hx, length_extendAt (Nat.le_of_lt_succ (T.posOfChild hu).isLt), ih]
      omega
  refine Infinite.of_injective stepVertex fun m n heq ↦ ?_
  have := congrArg (fun v ↦ (T.word v).length) heq
  rw [hlen m, hlen n] at this
  omega

/-- Finite/truncated rooted tree of square-free single-letter extensions, used to state the sharp
length-`6` obstruction of Theorem 7. -/
structure SquareFreeExtTree (α : Type u) where
  /-- Underlying vertex type of the rooted tree. -/
  Vertex : Type u
  /-- Distinguished root vertex. -/
  root : Vertex
  /-- Parent pointer. -/
  parent : Vertex → Option Vertex
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every vertex reaches `root` in finitely many `parent` steps. -/
  reaches_root : ∀ v : Vertex,
    ∃ d : ℕ, (fun o : Option Vertex ↦ o.bind parent)^[d] (some v) = some root
  /-- Square-free word assigned to each tree vertex. -/
  word : Vertex → List α
  /-- Every vertex word is square-free. -/
  isSquareFree_word : ∀ v : Vertex, (word v).IsSquareFree
  /-- Insertion position witnessing each child `u` of `v`. -/
  posOfChild : ∀ {u v : Vertex}, parent u = some v → Fin ((word v).length + 1)
  /-- Distinct children of `v` extend `word v` at distinct positions. -/
  posOfChild_injective : ∀ {v u₁ u₂ : Vertex} (h₁ : parent u₁ = some v)
    (h₂ : parent u₂ = some v), posOfChild h₁ = posOfChild h₂ → u₁ = u₂
  /-- Each child's word is obtained by inserting a single letter at `posOfChild`. -/
  word_child : ∀ {u v : Vertex} (h : parent u = some v),
    ∃ x : α, word u = extendAt (word v) (posOfChild h).val x

/-- A `SquareFreeExtTree` is *complete up to length `m`* if every vertex `v` of word length `< m`
has a child at every insertion position `0 ≤ i ≤ |word v|`. -/
def SquareFreeExtTree.IsCompleteBelow {α : Type u} (m : ℕ) (T : SquareFreeExtTree α) : Prop :=
  ∀ v : T.Vertex, (T.word v).length < m →
    ∀ i : Fin ((T.word v).length + 1),
      ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = i

@[simp, grind =]
theorem SquareFreeExtTree.isCompleteBelow_iff {α : Type u} {m : ℕ} {T : SquareFreeExtTree α} :
    T.IsCompleteBelow m ↔ ∀ v : T.Vertex, (T.word v).length < m →
      ∀ i : Fin ((T.word v).length + 1),
        ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = i := by
  rfl

/-- Every `BifurcateTree` forgets to a `SquareFreeExtTree`. -/
def BifurcateTree.toSquareFreeExtTree {α : Type u} (T : BifurcateTree α) :
    SquareFreeExtTree α where
  Vertex := T.Vertex
  root := T.root
  parent := T.parent
  parent_root := T.parent_root
  reaches_root := T.reaches_root
  word := T.word
  isSquareFree_word v := (T.isBifurcate_word v).1
  posOfChild := T.posOfChild
  posOfChild_injective := T.posOfChild_injective
  word_child := T.word_child

/-- Single-letter extension of a doubly infinite word `w : ℤ → α` at integer position `j : ℤ` by
inserting `x : α` at index `j` and shifting indices `≥ j` right by `1`. -/
def extendBiInfinite {α : Type*} (w : ℤ → α) (j : ℤ) (x : α) : ℤ → α :=
  fun n ↦ if n < j then w n else if n = j then x else w (n - 1)

/-- Unapplied definitional equation for `extendBiInfinite`. -/
theorem extendBiInfinite_def {α : Type*} :
    @extendBiInfinite α =
      fun w j x n ↦ if n < j then w n else if n = j then x else w (n - 1) := by
  rfl

@[simp, grind =]
theorem extendBiInfinite_apply {α : Type*} (w : ℤ → α) (j : ℤ) (x : α) (n : ℤ) :
    extendBiInfinite w j x n = if n < j then w n else if n = j then x else w (n - 1) := by
  rfl

/-- A doubly infinite word `w : ℤ → α` is *bifurcate* over `α` if `w` is square-free and for every
position `j : ℤ` there exists `x : α` such that `extendBiInfinite w j x` is square-free. -/
def IsBifurcateBiInfinite {α : Type*} (w : ℤ → α) : Prop :=
  IsSquareFreeBiInfinite w ∧ ∀ j : ℤ, ∃ x : α, IsSquareFreeBiInfinite (extendBiInfinite w j x)

/-- Definitional equation for `IsBifurcateBiInfinite`. -/
theorem isBifurcateBiInfinite_def {α : Type*} (w : ℤ → α) :
    IsBifurcateBiInfinite w =
      (IsSquareFreeBiInfinite w ∧
        ∀ j : ℤ, ∃ x : α, IsSquareFreeBiInfinite (extendBiInfinite w j x)) := by
  rfl

@[simp, grind =]
theorem isBifurcateBiInfinite_iff {α : Type*} {w : ℤ → α} :
    IsBifurcateBiInfinite w ↔
      IsSquareFreeBiInfinite w ∧
        ∀ j : ℤ, ∃ x : α, IsSquareFreeBiInfinite (extendBiInfinite w j x) := by
  rfl

/-- Injective letter maps preserve `IsBifurcateBiInfinite`. -/
theorem IsBifurcateBiInfinite.comp_of_injective {α β : Type*} {f : α → β} (hf : Injective f)
    {w : ℤ → α} (hw : IsBifurcateBiInfinite w) : IsBifurcateBiInfinite (f ∘ w) := by
  rw [isBifurcateBiInfinite_iff]
  refine ⟨hw.1.comp_of_injective hf, fun j ↦ ?_⟩
  obtain ⟨x, hx⟩ := hw.2 j
  refine ⟨f x, ?_⟩
  have heq : extendBiInfinite (f ∘ w) j (f x) = f ∘ extendBiInfinite w j x := by
    ext n; simp only [Function.comp_apply, extendBiInfinite_apply]; split_ifs <;> rfl
  rw [heq]
  exact hx.comp_of_injective hf

/-- A *bifurcate tree of doubly infinite words* over `α` is a rooted tree of doubly infinite
bifurcate words in which children of `v` correspond injectively to single-letter extensions of
`word v` at distinct integer positions `j : ℤ`. -/
structure BifurcateTreeBiInfinite (α : Type u) where
  /-- Underlying vertex type of the rooted tree. -/
  Vertex : Type u
  /-- Distinguished root vertex. -/
  root : Vertex
  /-- Parent pointer. -/
  parent : Vertex → Option Vertex
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every vertex reaches `root` in finitely many `parent` steps. -/
  reaches_root : ∀ v : Vertex,
    ∃ d : ℕ, (fun o : Option Vertex ↦ o.bind parent)^[d] (some v) = some root
  /-- Doubly infinite bifurcate word assigned to each vertex. -/
  word : Vertex → (ℤ → α)
  /-- Every vertex word is bifurcate. -/
  isBifurcate_word : ∀ v : Vertex, IsBifurcateBiInfinite (word v)
  /-- Integer insertion position witnessing each child `u` of `v`. -/
  posOfChild : ∀ {u v : Vertex}, parent u = some v → ℤ
  /-- Distinct children of `v` extend `word v` at distinct integer positions. -/
  posOfChild_injective : ∀ {v u₁ u₂ : Vertex} (h₁ : parent u₁ = some v)
    (h₂ : parent u₂ = some v), posOfChild h₁ = posOfChild h₂ → u₁ = u₂
  /-- Each child's word is obtained by inserting a single letter at `posOfChild`. -/
  word_child : ∀ {u v : Vertex} (h : parent u = some v),
    ∃ x : α, word u = extendBiInfinite (word v) (posOfChild h) x

/-- A `BifurcateTreeBiInfinite` is *complete* if every vertex `v` has a child extending `word v`
at every integer position `j : ℤ`. -/
def BifurcateTreeBiInfinite.IsComplete {α : Type u} (T : BifurcateTreeBiInfinite α) : Prop :=
  ∀ (v : T.Vertex) (j : ℤ),
    ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = j

/-- Definitional equation for `BifurcateTreeBiInfinite.IsComplete`. -/
theorem BifurcateTreeBiInfinite.isComplete_def {α : Type u} (T : BifurcateTreeBiInfinite α) :
    T.IsComplete = ∀ (v : T.Vertex) (j : ℤ),
      ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = j := by
  rfl

@[simp, grind =]
theorem BifurcateTreeBiInfinite.isComplete_iff {α : Type u} {T : BifurcateTreeBiInfinite α} :
    T.IsComplete ↔ ∀ (v : T.Vertex) (j : ℤ),
      ∃ (u : T.Vertex) (h : T.parent u = some v), T.posOfChild h = j := by
  rfl

end BifurcateTrees

end Papers.arxiv_2209_08507
