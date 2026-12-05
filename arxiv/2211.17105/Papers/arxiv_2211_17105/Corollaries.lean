module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shudi Liang, Xue-ping Wang, "Constructing
   2-uninorms on bounded lattices by using additive generators", arXiv:2211.17105,
   https://arxiv.org/abs/2211.17105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17105.Defs
public import Papers.arxiv_2211_17105.IncreasingGen
public import Papers.arxiv_2211_17105.DecreasingGen

import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Corollaries on Uni-Nullnorms, Null-Uninorms, and Nullnorms

This module formalizes Corollary 3.1 (i)–(vi) from Section 3 of Shudi Liang and
Xue-ping Wang, "Constructing 2-uninorms on bounded lattices by using additive generators"
(`arXiv:2211.17105v1`), under standard Lean axioms.

## Main declarations

- **Uni-nullnorms (`e₂ = ⊤`)**: `incUniNullnorm`, `incUniNullnorm_eq_incTwoUninorm`,
  `incUniNullnorm_isUniNullnorm`, `incUniNullnorm_isUniNullnorm_of_literal`,
  `incUniNullnormLiteral`, `exists_incUniNullnormLiteral_not_isUniNullnorm`, `decUniNullnorm`,
  `decUniNullnorm_eq_decTwoUninorm`, `decUniNullnorm_isUniNullnorm`, and
  `decUniNullnorm_isUniNullnorm_of_repaired_iii`.
- **Null-uninorms (`e₁ = ⊥`)**: `IsIncNullUninormGen`, `incNullUninorm`,
  `incNullUninorm_eq_incTwoUninorm`, `incNullUninorm_isNullUninorm`, `incNullUninormLiteral`,
  `exists_incNullUninormLiteral_not_isNullUninorm`, `IsDecNullUninormGen`, `decNullUninorm`,
  `decNullUninorm_eq_decTwoUninorm`, and `decNullUninorm_isNullUninorm`.
- **Nullnorms (`e₁ = ⊥`, `e₂ = ⊤`)**: `IsIncNullnormGen`, `incNullnorm`,
  `incNullnorm_eq_incTwoUninorm`, `incNullnorm_isNullnorm`, `incNullnormLiteral`,
  `exists_incNullnormLiteral_not_isNullnorm`, `IsDecNullnormGen`, `decNullnorm`,
  `decNullnorm_eq_decTwoUninorm`, and `decNullnorm_isNullnorm`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Corollary 3.1 (i)–(ii): `incUniNullnorm`, `incUniNullnorm_isUniNullnorm`, `decUniNullnorm`,
  `decUniNullnorm_isUniNullnorm`.
- Corollary 3.1 (iii)–(iv): `IsIncNullUninormGen`, `incNullUninorm`, `incNullUninorm_isNullUninorm`,
  `IsDecNullUninormGen`, `decNullUninorm`, `decNullUninorm_isNullUninorm`.
- Corollary 3.1 (v)–(vi): `IsIncNullnormGen`, `incNullnorm`, `incNullnorm_isNullnorm`,
  `IsDecNullnormGen`, `decNullnorm`, `decNullnorm_isNullnorm`.

## Formalization Notes

- **Open upper endpoint `[f(a), +∞)` in Corollary 3.1 (i), (iii), (v)**: The constant-`a` branch
  literally uses `[f(a), +∞)` (open at `+∞`) instead of `[f(a), +∞]`. When `f(⊤) = +∞`, pairs
  involving `⊤` miss the `a`-branch and fall through to `min` or `max`, breaking monotonicity on
  `Fin 3` (`exists_incUniNullnormLiteral_not_isUniNullnorm`,
  `exists_incNullUninormLiteral_not_isNullUninorm`, `exists_incNullnormLiteral_not_isNullnorm`).
  Replacing `[f(a), +∞)` with `[f(a), +∞]` restores agreement with `\eqref{eq-1}`.
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Shared private helpers for EReal, finite orders, and linear orders -/

section Helpers

private lemma not_mem_incIncompImage_of_linear {L : Type*} [LinearOrder L]
    {f : L → EReal} {a : L} {y : EReal} : y ∉ incIncompImage f a := by
  rintro ⟨x, hx, _⟩
  exact (not_mem_incompSet_iff_areComparable.mpr (areComparable_of_linear x a)) hx

private lemma cond_i_nonpos_of_map_bot_zero {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} (hf_mono : Monotone f) (hbot : f ⊥ = 0) {a x y : L} (hfa : 0 ≤ f a)
    (hx : f x ≤ 0) (hy : f y ≤ 0) :
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥) := by
  have hx0 : f x = 0 := le_antisymm hx (hbot ▸ hf_mono bot_le)
  have hy0 : f y = 0 := le_antisymm hy (hbot ▸ hf_mono bot_le)
  rw [hx0, hy0, zero_add, min_eq_left hfa]
  exact Or.inl ⟨⊥, hbot⟩

private lemma cond_ii_nonpos_absurd_of_map_bot_zero {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} (hf_mono : Monotone f) (hbot : f ⊥ = 0) {x y : L}
    (hx : f x ≤ 0) (hs : ∃ z : L, IsSummand (Set.range f) (f x) (f z) ∧
      IsSummand (Set.range f) (f y) (f z)) : AreComparable x y := by
  have hx0 : f x = 0 := le_antisymm hx (hbot ▸ hf_mono bot_le)
  obtain ⟨z, hz, _⟩ := hs
  rw [hx0] at hz
  exact False.elim (not_isSummand_zero _ _ hz)

private lemma mem_incIncompImage_of_le_a {L : Type*} [Lattice L]
    {f : L → EReal} {e₁ a y : L} (hf_inj : Function.Injective f) (he₁a : e₁ ≤ a)
    (hfe₁ : f e₁ = 0) (hy0 : 0 ≤ f y) (hya : f y ≤ f a) (hyI : y ∈ incompSet a) :
    f y ∈ incIncompImage f a := by
  have hy_pos : 0 < f y := lt_of_le_of_ne hy0 fun h0 ↦
    (not_mem_incompSet_of_le he₁a) ((hf_inj (h0.symm.trans hfe₁.symm)) ▸ hyI)
  have hy_lt : f y < f a := lt_of_le_of_ne hya fun ha ↦
    not_mem_incompSet_self a ((hf_inj ha) ▸ hyI)
  exact (mem_incIncompImage_of_inj hf_inj).mpr ⟨hyI, hy_pos, hy_lt⟩

private lemma mem_decIncompImage_of_ge_a {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {a y : L} (hf_inj : Function.Injective f) (hbot : f ⊥ = 0)
    (hay : f a ≤ f y) (hy0 : f y ≤ 0) (hyI : y ∈ incompSet a) :
    f y ∈ decIncompImage f a := by
  have hy_gt : f a < f y := lt_of_le_of_ne hay fun ha ↦
    not_mem_incompSet_self a ((hf_inj ha.symm) ▸ hyI)
  have hy_neg : f y < 0 := lt_of_le_of_ne hy0 fun h0 ↦
    (not_mem_incompSet_bot a) ((hf_inj (h0.trans hbot.symm)) ▸ hyI)
  exact (mem_decIncompImage_of_inj hf_inj).mpr ⟨hyI, hy_gt, hy_neg⟩

private lemma branch_a_inc_closed_iff_open {L : Type*} [Lattice L]
    {f : L → EReal} {e₁ a x y : L}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (he₁a : e₁ ≤ a) (hfe₁ : f e₁ = 0)
    (h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a)) :
    ((f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) ↔
    ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
  have hfa : 0 ≤ f a := hfe₁ ▸ hf_mono he₁a
  constructor
  · rintro (⟨hax, hy0, hya⟩ | ⟨hx0, hxa, hay⟩ | h | h)
    · rcases hax.eq_or_lt with hEq | hlt
      · have hxI : x ∉ incompSet a := (hf_inj hEq.symm) ▸ not_mem_incompSet_self a
        have hyI : y ∈ incompSet a := by
          by_contra hnot
          exact h2 ⟨hEq ▸ hfa, hEq.symm.le, hy0, hya, hxI, hnot⟩
        exact Or.inr (Or.inr (Or.inl ⟨hEq ▸ hfa, hEq.symm.le,
          mem_incIncompImage_of_le_a hf_inj he₁a hfe₁ hy0 hya hyI⟩))
      · exact Or.inl ⟨hlt, hy0, hya⟩
    · rcases hay.eq_or_lt with hEq | hlt
      · have hyI : y ∉ incompSet a := (hf_inj hEq.symm) ▸ not_mem_incompSet_self a
        have hxI : x ∈ incompSet a := by
          by_contra hnot
          exact h2 ⟨hx0, hxa, hEq ▸ hfa, hEq.symm.le, hnot, hyI⟩
        exact Or.inr (Or.inr (Or.inr
          ⟨mem_incIncompImage_of_le_a hf_inj he₁a hfe₁ hx0 hxa hxI, hEq ▸ hfa, hEq.symm.le⟩))
      · exact Or.inr (Or.inl ⟨hx0, hxa, hlt⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨hx, hy⟩ | ⟨hx0, hxa, hy⟩ | h | h)
    · exact Or.inl ⟨hx.le, hy⟩
    · exact Or.inr (Or.inl ⟨hx0, hxa, hy.le⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

private lemma IsLiteralIncTwoUninormGen.of_linearOrder {L : Type*} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {e₁ a e₂ : L} (he₁a : e₁ ≤ a) (hae₂ : a ≤ e₂)
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (hfe₁ : f e₁ = 0)
    (hi : ∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) :
    IsLiteralIncTwoUninormGen f e₁ a e₂ :=
  ⟨he₁a, hae₂, hf_inj, hf_mono, hfe₁, hi,
    (fun x y _ _ ↦ areComparable_of_linear x y),
    (fun x y _ _ _ _ ↦ areComparable_of_linear x y),
    ⟨(fun x y _ _ ↦ areComparable_of_linear x y), (fun x y _ _ _ ↦ areComparable_of_linear x y)⟩,
    (fun _ _ _ _ _ _ _ _ _ ↦ areComparable_of_linear _ _)⟩

private lemma dec_ite_branch23_eq {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {a x y u v : L}
    (h : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ x ∉ incompSet a ∧ y ∉ incompSet a) →
      ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
        (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
        (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) → u = v) :
    (by classical exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a else u) =
    (by classical exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a else v) := by
  classical
  split_ifs with h2 h3
  · rfl
  · rfl
  · exact h h2 h3

end Helpers

/-! ### Corollary 3.1 (i)–(ii): Uni-nullnorms (`e₂ = ⊤`) -/

section Corollary3_1_UniNullnorm

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Uni-nullnorm induced by an increasing additive generator `f` at `e₂ = ⊤`, with the upper
constant-`a` interval closed at `+∞` (`[f a, +∞]`). -/
noncomputable def incUniNullnorm (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
  else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incUniNullnorm`. -/
lemma incUniNullnorm_def (f : L → EReal) (a : L) (x y : L) :
    incUniNullnorm f a x y = (by
      classical
      exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
      else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- Equivalence between `incUniNullnorm f a` and `incTwoUninorm f a ⊤` for an injective monotone
function `f` with `f e₁ = 0` and `e₁ ≤ a`. -/
lemma incUniNullnorm_eq_incTwoUninorm {f : L → EReal} {e₁ a : L}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (he₁a : e₁ ≤ a) (hfe₁ : f e₁ = 0)
    (x y : L) :
    incUniNullnorm f a x y = incTwoUninorm f a ⊤ x y := by
  classical
  rw [incUniNullnorm_def, incTwoUninorm_def]
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp only [branch_a_inc_closed_iff_open hf_inj hf_mono he₁a hfe₁ h2]
      have h4 : ¬ ((f ⊤ < f x ∧ f ⊤ < f y) ∨ (f ⊤ < f x ∧ f a < f y ∧ f y ≤ f ⊤) ∨
          (f a < f x ∧ f x ≤ f ⊤ ∧ f ⊤ < f y)) := by
        rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, hy⟩)
        · exact hx.not_ge (hf_mono le_top)
        · exact hx.not_ge (hf_mono le_top)
        · exact hy.not_ge (hf_mono le_top)
      by_cases h3 : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h4]

/-- Every increasing additive generator at `e₂ = ⊤` with `e₁ < a` induces a uni-nullnorm
`incUniNullnorm f a` with parameters `e₁ < a`. -/
theorem incUniNullnorm_isUniNullnorm {f : L → EReal} {e₁ a : L}
    (hf : IsIncTwoUninormGen f e₁ a ⊤) (he₁ : e₁ < a) :
    IsUniNullnorm (incUniNullnorm f a) e₁ a := by
  have hEq : incUniNullnorm f a = incTwoUninorm f a ⊤ :=
    funext fun x ↦ funext fun y ↦ incUniNullnorm_eq_incTwoUninorm hf.injective hf.monotone
      hf.e₁_le_a hf.map_e₁ x y
  rw [hEq]
  exact (incTwoUninorm_isTwoUninorm hf).isUniNullnorm rfl he₁

/-- Every literal increasing additive generator at `e₂ = ⊤` with `e₁ < a` induces a uni-nullnorm
`incUniNullnorm f a` with parameters `e₁ < a`. -/
theorem incUniNullnorm_isUniNullnorm_of_literal {f : L → EReal} {e₁ a : L}
    (hf : IsLiteralIncTwoUninormGen f e₁ a ⊤) (he₁ : e₁ < a) :
    IsUniNullnorm (incUniNullnorm f a) e₁ a :=
  incUniNullnorm_isUniNullnorm (hf.to_isIncTwoUninormGen he₁ (lt_or_eq_of_le le_top)) he₁

/-- Literal formula for the increasing uni-nullnorm with open upper endpoint `[f a, +∞)`. -/
noncomputable def incUniNullnormLiteral (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
  else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incUniNullnormLiteral`. -/
lemma incUniNullnormLiteral_def (f : L → EReal) (a : L) (x y : L) :
    incUniNullnormLiteral f a x y = (by
      classical
      exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
      else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- When `f ⊤ < ⊤`, `incUniNullnormLiteral f a` agrees everywhere with `incUniNullnorm f a`. -/
lemma incUniNullnormLiteral_eq_incUniNullnorm_of_map_top_lt_top {f : L → EReal}
    (hf_mono : Monotone f) (htop : f ⊤ < ⊤) (a x y : L) :
    incUniNullnormLiteral f a x y = incUniNullnorm f a x y := by
  classical
  have hx : f x < ⊤ := (hf_mono le_top).trans_lt htop
  have hy : f y < ⊤ := (hf_mono le_top).trans_lt htop
  rw [incUniNullnormLiteral_def, incUniNullnorm_def]
  simp only [hx, hy, and_true, true_and]

private lemma ereal_one_lt_top : (1 : EReal) < ⊤ := EReal.coe_one ▸ EReal.coe_lt_top 1
private lemma ereal_one_ne_top : (1 : EReal) ≠ ⊤ := ereal_one_lt_top.ne
private lemma ereal_top_ne_one : (⊤ : EReal) ≠ 1 := ereal_one_lt_top.ne.symm

/-- Shared 3-element chain witness with `f 0 = 0`, `f 1 = 1`, `f 2 = ⊤`. -/
private noncomputable def fin3TopGen : Fin 3 → EReal
  | 0 => 0
  | 1 => 1
  | 2 => ⊤

private lemma fin3TopGen_0 : fin3TopGen 0 = 0 := rfl
private lemma fin3TopGen_1 : fin3TopGen 1 = 1 := rfl
private lemma fin3TopGen_2 : fin3TopGen 2 = ⊤ := rfl

private lemma fin3TopGen_inj : Function.Injective fin3TopGen := by
  intro x y h
  fin_cases x <;> fin_cases y <;>
    simp [fin3TopGen, ereal_one_ne_top, ereal_top_ne_one] at h ⊢

private lemma fin3TopGen_mono : Monotone fin3TopGen := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [fin3TopGen] at h ⊢

private lemma fin3TopGen_cond_i {x y : Fin 3}
    (h : (0 ≤ fin3TopGen x ∧ fin3TopGen x ≤ fin3TopGen 1 ∧
        0 ≤ fin3TopGen y ∧ fin3TopGen y ≤ fin3TopGen 1) ∨
      (fin3TopGen x ≤ 0 ∧ fin3TopGen y ≤ 0)) :
    min (fin3TopGen x + fin3TopGen y) (fin3TopGen 1) ∈
      Set.range fin3TopGen ∪ Set.Iio (fin3TopGen ⊥) := by
  left
  fin_cases x <;> fin_cases y
  · exact ⟨0, by simp [fin3TopGen]⟩
  · exact ⟨1, by simp [fin3TopGen]⟩
  · exfalso; simp [fin3TopGen, ereal_one_ne_top] at h
  · exact ⟨1, by simp [fin3TopGen]⟩
  · refine ⟨1, ?_⟩
    change (1 : EReal) = min (1 + 1) 1
    rw [min_eq_right (le_add_of_nonneg_right zero_le_one)]
  · exfalso; simp [fin3TopGen, ereal_one_ne_top] at h
  · exfalso; simp [fin3TopGen, ereal_one_ne_top] at h
  · exfalso; simp [fin3TopGen, ereal_one_ne_top] at h
  · exfalso; simp [fin3TopGen, ereal_one_ne_top] at h

private lemma fin3TopGen_branch_a_false_of_two {u v : Fin 3} (hu : u = 2 ∨ v = 2)
    (_hle : u = 0 ∨ v = 0) :
    ¬ ((fin3TopGen 1 ≤ fin3TopGen u ∧ fin3TopGen u < ⊤ ∧
          0 ≤ fin3TopGen v ∧ fin3TopGen v ≤ fin3TopGen 1) ∨
        (0 ≤ fin3TopGen u ∧ fin3TopGen u ≤ fin3TopGen 1 ∧
          fin3TopGen 1 ≤ fin3TopGen v ∧ fin3TopGen v < ⊤) ∨
        (0 ≤ fin3TopGen u ∧ fin3TopGen u ≤ fin3TopGen 1 ∧
          fin3TopGen v ∈ incIncompImage fin3TopGen 1) ∨
        (fin3TopGen u ∈ incIncompImage fin3TopGen 1 ∧
          0 ≤ fin3TopGen v ∧ fin3TopGen v ≤ fin3TopGen 1)) := by
  rintro (⟨h1, htop, _, h2⟩ | ⟨_, h2, h1, htop⟩ | ⟨_, _, hI⟩ | ⟨hI, _⟩)
  · rcases hu with rfl | rfl
    · exact htop.ne rfl
    · simp [fin3TopGen, ereal_one_ne_top] at h2
  · rcases hu with rfl | rfl
    · simp [fin3TopGen, ereal_one_ne_top] at h2
    · exact htop.ne rfl
  · exact not_mem_incIncompImage_of_linear hI
  · exact not_mem_incIncompImage_of_linear hI

/-- Literal `[f a, +∞)` fails to produce a uni-nullnorm on `Fin 3` when `f ⊤ = ⊤`, because `(⊤, 0)`
misses the `a`-branch and evaluates to `0`, violating monotonicity against `(a, 0)`. -/
theorem exists_incUniNullnormLiteral_not_isUniNullnorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a : L),
      IsLiteralIncTwoUninormGen f e₁ a ⊤ ∧ e₁ < a ∧
      ¬ IsUniNullnorm (incUniNullnormLiteral f a) e₁ a := by
  refine ⟨Fin 3, inferInstance, inferInstance, fin3TopGen, 0, 1, ?_, by decide, ?_⟩
  · exact IsLiteralIncTwoUninormGen.of_linearOrder (by decide) (by decide) fin3TopGen_inj
      fin3TopGen_mono rfl (fun _ _ h ↦ fin3TopGen_cond_i h)
  · intro hU
    have hmono := hU.mono_left (show (1 : Fin 3) ≤ 2 by decide) 0
    have h1 : incUniNullnormLiteral fin3TopGen 1 1 0 = 1 := by
      classical
      rw [incUniNullnormLiteral_def, ite_eq_right (by simp [fin3TopGen]), ite_eq_left
        ⟨by simp [fin3TopGen], le_rfl, by simp [fin3TopGen], by simp [fin3TopGen],
          not_mem_incompSet_self 1, not_mem_incompSet_iff_areComparable.mpr (Or.inl (by decide))⟩,
        fin3TopGen_1, fin3TopGen_0, add_zero, min_self, ← fin3TopGen_1,
        incPseudoInv_apply fin3TopGen_inj]
    have h2 : incUniNullnormLiteral fin3TopGen 1 2 0 = 0 := by
      classical
      rw [incUniNullnormLiteral_def, ite_eq_right (by simp [fin3TopGen]),
        ite_eq_right (by simp [fin3TopGen, ereal_one_ne_top]),
        ite_eq_right (fin3TopGen_branch_a_false_of_two (Or.inl rfl) (Or.inr rfl)),
        fin3TopGen_2, fin3TopGen_0, min_top_left, ← fin3TopGen_0,
        incPseudoInv_apply fin3TopGen_inj]
    rw [h1, h2] at hmono
    exact absurd hmono (by decide)

/-- Uni-nullnorm induced by a decreasing additive generator `f` at `e₂ = ⊤`, matching the literal
strictly positive region `(0, +∞]^2`. -/
noncomputable def decUniNullnorm (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if 0 < f x ∧ 0 < f y then decPseudoInv f (f x + f y)
  else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    decPseudoInv f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else decPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `decUniNullnorm`. -/
lemma decUniNullnorm_def (f : L → EReal) (a : L) (x y : L) :
    decUniNullnorm f a x y = (by
      classical
      exact if 0 < f x ∧ 0 < f y then decPseudoInv f (f x + f y)
      else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else decPseudoInv f (max (f x) (f y))) := rfl

/-- Equivalence between `decUniNullnorm f a` and `decTwoUninorm f a ⊤`, showing that replacing
`[0, +∞]^2` by `(0, +∞]^2` leaves the operation unchanged. -/
lemma decUniNullnorm_eq_decTwoUninorm {f : L → EReal} {e₁ a : L}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (he₁a : e₁ ≤ a) (hfe₁ : f e₁ = 0)
    (x y : L) :
    decUniNullnorm f a x y = decTwoUninorm f a ⊤ x y := by
  classical
  rw [decUniNullnorm_def, decTwoUninorm_def]
  have hfa : f a ≤ 0 := hfe₁ ▸ hf_anti he₁a
  have h4 : ¬ ((f x < f ⊤ ∧ f y < f ⊤) ∨ (f x < f ⊤ ∧ f ⊤ ≤ f y ∧ f y < f a) ∨
      (f ⊤ ≤ f x ∧ f x < f a ∧ f y < f ⊤)) := by
    rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, hy⟩)
    · exact hx.not_ge (hf_anti le_top)
    · exact hx.not_ge (hf_anti le_top)
    · exact hy.not_ge (hf_anti le_top)
  by_cases h1 : 0 < f x ∧ 0 < f y
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1.le, h1.2.le⟩]
  · rw [ite_eq_right h1]
    by_cases h1' : 0 ≤ f x ∧ 0 ≤ f y
    · rw [ite_eq_left h1']
      rcases h1'.1.eq_or_lt with hx0 | hxpos
      · rcases h1'.2.eq_or_lt with hy0 | hypos
        · have hx_eq : x = e₁ := hf_inj (hx0.symm.trans hfe₁.symm)
          have hy_eq : y = e₁ := hf_inj (hy0.symm.trans hfe₁.symm)
          rw [ite_eq_left ⟨hx0 ▸ hfa, hx0.symm.le, hy0 ▸ hfa, hy0.symm.le,
            hx_eq ▸ not_mem_incompSet_of_le he₁a, hy_eq ▸ not_mem_incompSet_of_le he₁a⟩,
            ← hx0, ← hy0, zero_add, max_eq_left hfa]
        · have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
              x ∉ incompSet a ∧ y ∉ incompSet a) := fun h ↦ hypos.not_ge h.2.2.2.1
          have h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
              (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
              (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
              (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) := by
            rintro (⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hyG⟩ | ⟨_, _, hy⟩)
            · exact hypos.not_ge hy
            · exact hypos.not_ge (hy.le.trans hfa)
            · exact hypos.not_ge (neg_of_mem_decIncompImage hyG).le
            · exact hypos.not_ge hy
          rw [ite_eq_right h2, ite_eq_right h3, ← hx0, zero_add, max_eq_right hypos.le]
      · have hy0 : 0 = f y := le_antisymm h1'.2 (not_lt.mp fun hypos ↦ h1 ⟨hxpos, hypos⟩)
        have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
            x ∉ incompSet a ∧ y ∉ incompSet a) := fun h ↦ hxpos.not_ge h.2.1
        have h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
            (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
            (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
            (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) := by
          rintro (⟨hx, _⟩ | ⟨_, hx, _⟩ | ⟨_, hx, _⟩ | ⟨hxG, _⟩)
          · exact hxpos.not_ge (hx.le.trans hfa)
          · exact hxpos.not_ge hx
          · exact hxpos.not_ge hx
          · exact hxpos.not_ge (neg_of_mem_decIncompImage hxG).le
        rw [ite_eq_right h2, ite_eq_right h3, ← hy0, add_zero, max_eq_left hxpos.le]
    · rw [ite_eq_right h1']
      exact dec_ite_branch23_eq fun _ _ ↦ (ite_eq_right h4).symm

/-- Every decreasing additive generator at `e₂ = ⊤` with `e₁ < a` induces a uni-nullnorm
`decUniNullnorm f a` with parameters `e₁ < a`. -/
theorem decUniNullnorm_isUniNullnorm {f : L → EReal} {e₁ a : L}
    (hf : IsDecTwoUninormGen f e₁ a ⊤) (he₁ : e₁ < a) :
    IsUniNullnorm (decUniNullnorm f a) e₁ a := by
  have hEq : decUniNullnorm f a = decTwoUninorm f a ⊤ :=
    funext fun x ↦ funext fun y ↦ decUniNullnorm_eq_decTwoUninorm hf.injective hf.antitone
      hf.e₁_le_a hf.map_e₁ x y
  rw [hEq]
  exact (decTwoUninorm_isTwoUninorm hf).isUniNullnorm rfl he₁

/-- Every literal decreasing additive generator at `e₂ = ⊤` with repaired condition (iii)
(`y < e₁`) and `e₁ < a` induces a uni-nullnorm `decUniNullnorm f a`. -/
theorem decUniNullnorm_isUniNullnorm_of_repaired_iii {f : L → EReal} {e₁ a : L}
    (hf : IsLiteralDecTwoUninormGen f e₁ a ⊤)
    (hiii : ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y)
    (he₁ : e₁ < a) :
    IsUniNullnorm (decUniNullnorm f a) e₁ a :=
  decUniNullnorm_isUniNullnorm
    (IsDecTwoUninormGen.of_repaired_iii hf hiii he₁ (lt_or_eq_of_le le_top)) he₁

end Corollary3_1_UniNullnorm

/-! ### Corollary 3.1 (iii)–(iv): Null-uninorms (`e₁ = ⊥`) -/

section Corollary3_1_NullUninorm

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Sharp generator conditions for an increasing additive generator of a null-uninorm
(`e₁ = ⊥`, `a < e₂`), permitting the boundary case `a = ⊥`. -/
def IsIncNullUninormGen (f : L → EReal) (a e₂ : L) : Prop :=
  a < e₂ ∧ Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
  (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
  (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
    x ∉ incompSet a → y ∉ incompSet a →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
  (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
    0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsIncNullUninormGen`. -/
lemma isIncNullUninormGen_def (f : L → EReal) (a e₂ : L) :
    IsIncNullUninormGen f a e₂ =
      (a < e₂ ∧ Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsIncNullUninormGen`. -/
@[simp, grind =]
lemma isIncNullUninormGen_iff {f : L → EReal} {a e₂ : L} :
    IsIncNullUninormGen f a e₂ ↔
      a < e₂ ∧ Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) :=
  Iff.rfl

/-- Strict order `a < e₂` of `IsIncNullUninormGen`. -/
lemma IsIncNullUninormGen.a_lt_e₂ {f : L → EReal} {a e₂ : L}
    (h : IsIncNullUninormGen f a e₂) : a < e₂ := h.1

/-- Injectivity of `IsIncNullUninormGen`. -/
lemma IsIncNullUninormGen.injective {f : L → EReal} {a e₂ : L}
    (h : IsIncNullUninormGen f a e₂) : Function.Injective f := h.2.1

/-- Monotonicity of `IsIncNullUninormGen`. -/
lemma IsIncNullUninormGen.monotone {f : L → EReal} {a e₂ : L}
    (h : IsIncNullUninormGen f a e₂) : Monotone f := h.2.2.1

/-- Boundary value `f ⊥ = 0` of `IsIncNullUninormGen`. -/
lemma IsIncNullUninormGen.map_bot {f : L → EReal} {a e₂ : L}
    (h : IsIncNullUninormGen f a e₂) : f ⊥ = 0 := h.2.2.2.1

/-- Construct `IsIncNullUninormGen` from the literal unguarded common-summand condition (ii). -/
lemma IsIncNullUninormGen.of_literal {f : L → EReal} {a e₂ : L}
    (hae₂ : a < e₂) (hinj : Function.Injective f) (hmono : Monotone f) (hbot : f ⊥ = 0)
    (hi : ∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
      min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥))
    (hii : ∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y)
    (hiv : ∀ x y, f a ≤ f x → f x < f y → AreComparable x y)
    (hv : ∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
      0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) :
    IsIncNullUninormGen f a e₂ :=
  ⟨hae₂, hinj, hmono, hbot, hi, (fun x y hx0 hxa hy0 hya _ _ hs ↦ hii x y hx0 hxa hy0 hya hs),
    hiv, hv⟩

/-- Embedding `IsIncNullUninormGen f a e₂` into `IsIncTwoUninormGen f ⊥ a e₂`, valid even when
`a = ⊥`. -/
lemma IsIncNullUninormGen.to_isIncTwoUninormGen {f : L → EReal} {a e₂ : L}
    (h : IsIncNullUninormGen f a e₂) : IsIncTwoUninormGen f ⊥ a e₂ := by
  have hfa : 0 ≤ f a := h.map_bot ▸ h.monotone bot_le
  refine ⟨bot_le, h.a_lt_e₂.le, Or.inl h.a_lt_e₂, h.injective, h.monotone, h.map_bot,
    ?_, ?_, ?_, ⟨h.2.2.2.2.2.2.1, ?_⟩, h.2.2.2.2.2.2.2⟩
  · rintro x y (⟨hx0, hxa, hy0, hya⟩ | ⟨hx0, hy0⟩)
    · exact h.2.2.2.2.1 x y hx0 hxa hy0 hya
    · exact cond_i_nonpos_of_map_bot_zero h.monotone h.map_bot hfa hx0 hy0
  · rintro x y (⟨hx0, _⟩ | ⟨hx0, hxa, hy0, hya, hxI, hyI⟩) hs
    · exact cond_ii_nonpos_absurd_of_map_bot_zero h.monotone h.map_bot hx0 hs
    · exact h.2.2.2.2.2.1 x y hx0 hxa hy0 hya hxI hyI hs
  · intro _ _ hx _ _ _
    exact False.elim (hx.not_ge (h.map_bot ▸ h.monotone bot_le))
  · intro _ _ hx _
    exact False.elim (hx.not_ge (h.map_bot ▸ h.monotone bot_le))

/-- Null-uninorm induced by an increasing additive generator `f` at `e₁ = ⊥`, with the upper
constant-`a` interval closed at `+∞` (`[f a, +∞]`). -/
noncomputable def incNullUninorm (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else if f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ then
    incPseudoInv f (min (f x) (f y))
  else incPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `incNullUninorm`. -/
lemma incNullUninorm_def (f : L → EReal) (a e₂ : L) (x y : L) :
    incNullUninorm f a e₂ x y = (by
      classical
      exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else if f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ then
        incPseudoInv f (min (f x) (f y))
      else incPseudoInv f (max (f x) (f y))) := rfl

/-- Equivalence between `incNullUninorm f a e₂` and `incTwoUninorm f a e₂` for an injective
monotone `f` with `f ⊥ = 0`. -/
lemma incNullUninorm_eq_incTwoUninorm {f : L → EReal} {a e₂ : L}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (hbot : f ⊥ = 0) (x y : L) :
    incNullUninorm f a e₂ x y = incTwoUninorm f a e₂ x y := by
  classical
  rw [incNullUninorm_def, incTwoUninorm_def]
  have hx0 : 0 ≤ f x := hbot ▸ hf_mono bot_le
  have hy0 : 0 ≤ f y := hbot ▸ hf_mono bot_le
  have hfa : 0 ≤ f a := hbot ▸ hf_mono bot_le
  by_cases hzero : f x ≤ 0 ∧ f y ≤ 0
  · have hfx0 : f x = 0 := le_antisymm hzero.1 hx0
    have hfy0 : f y = 0 := le_antisymm hzero.2 hy0
    rw [ite_eq_left ⟨hx0, hfx0.symm ▸ hfa, hy0, hfy0.symm ▸ hfa,
      (hf_inj (hfx0.trans hbot.symm)) ▸ not_mem_incompSet_bot a,
      (hf_inj (hfy0.trans hbot.symm)) ▸ not_mem_incompSet_bot a⟩,
      ite_eq_left hzero, hfx0, hfy0, zero_add, min_eq_left hfa]
  · rw [ite_eq_right hzero]
    by_cases h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp only [branch_a_inc_closed_iff_open hf_inj hf_mono bot_le hbot h2]
      by_cases h3 : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
        have hax : f a < f x := by
          by_contra! hle
          rcases le_or_gt (f y) (f a) with hya | hay
          · by_cases hxI : x ∈ incompSet a
            · exact h3 (Or.inr (Or.inr (Or.inr
                ⟨mem_incIncompImage_of_le_a hf_inj bot_le hbot hx0 hle hxI, hy0, hya⟩)))
            · by_cases hyI : y ∈ incompSet a
              · exact h3 (Or.inr (Or.inr (Or.inl
                  ⟨hx0, hle, mem_incIncompImage_of_le_a hf_inj bot_le hbot hy0 hya hyI⟩)))
              · exact h2 ⟨hx0, hle, hy0, hya, hxI, hyI⟩
          · exact h3 (Or.inr (Or.inl ⟨hx0, hle, hay⟩))
        have hay : f a < f y := by
          by_contra! hle
          exact h3 (Or.inl ⟨hax, hy0, hle⟩)
        by_cases hmid : f x ≤ f e₂ ∧ f y ≤ f e₂
        · have h4_neg : ¬ ((f e₂ < f x ∧ f e₂ < f y) ∨
              (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
              (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)) := by
            rintro (⟨hx2, _⟩ | ⟨hx2, _⟩ | ⟨_, _, hy2⟩)
            · exact hx2.not_ge hmid.1
            · exact hx2.not_ge hmid.1
            · exact hy2.not_ge hmid.2
          rw [ite_eq_left ⟨hax.le, hmid.1, hay.le, hmid.2⟩, ite_eq_right h4_neg]
        · have hmid' : ¬ (f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂) :=
            fun h ↦ hmid ⟨h.2.1, h.2.2.2⟩
          rw [not_and_or, not_le, not_le] at hmid
          have h4 : (f e₂ < f x ∧ f e₂ < f y) ∨
              (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
              (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) := by
            rcases hmid with hx2 | hy2
            · by_cases hy2' : f e₂ < f y
              · exact Or.inl ⟨hx2, hy2'⟩
              · exact Or.inr (Or.inl ⟨hx2, hay, not_lt.mp hy2'⟩)
            · by_cases hx2' : f e₂ < f x
              · exact Or.inl ⟨hx2', hy2⟩
              · exact Or.inr (Or.inr ⟨hax, not_lt.mp hx2', hy2⟩)
          rw [ite_eq_right hmid', ite_eq_left h4]

/-- Every generator satisfying `IsIncNullUninormGen f a e₂` induces a null-uninorm
`incNullUninorm f a e₂` with parameters `a < e₂`. -/
theorem incNullUninorm_isNullUninorm {f : L → EReal} {a e₂ : L}
    (hf : IsIncNullUninormGen f a e₂) :
    IsNullUninorm (incNullUninorm f a e₂) a e₂ := by
  have hEq : incNullUninorm f a e₂ = incTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ incNullUninorm_eq_incTwoUninorm hf.injective hf.monotone
      hf.map_bot x y
  rw [hEq]
  exact (incTwoUninorm_isTwoUninorm hf.to_isIncTwoUninormGen).isNullUninorm rfl hf.a_lt_e₂

/-- Null-uninorm construction from `IsIncTwoUninormGen f ⊥ a e₂` with `a < e₂`. -/
theorem incNullUninorm_isNullUninorm_of_isIncTwoUninormGen {f : L → EReal} {a e₂ : L}
    (hf : IsIncTwoUninormGen f ⊥ a e₂) (ha : a < e₂) :
    IsNullUninorm (incNullUninorm f a e₂) a e₂ := by
  have hEq : incNullUninorm f a e₂ = incTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ incNullUninorm_eq_incTwoUninorm hf.injective hf.monotone
      hf.map_e₁ x y
  rw [hEq]
  exact (incTwoUninorm_isTwoUninorm hf).isNullUninorm rfl ha

/-- Literal formula for the increasing null-uninorm with open upper endpoint `[f a, +∞)`. -/
noncomputable def incNullUninormLiteral (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else if f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ then
    incPseudoInv f (min (f x) (f y))
  else incPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `incNullUninormLiteral`. -/
lemma incNullUninormLiteral_def (f : L → EReal) (a e₂ : L) (x y : L) :
    incNullUninormLiteral f a e₂ x y = (by
      classical
      exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else if f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ then
        incPseudoInv f (min (f x) (f y))
      else incPseudoInv f (max (f x) (f y))) := rfl

/-- When `f ⊤ < ⊤`, `incNullUninormLiteral f a e₂` agrees everywhere with
`incNullUninorm f a e₂`. -/
lemma incNullUninormLiteral_eq_incNullUninorm_of_map_top_lt_top {f : L → EReal}
    (hf_mono : Monotone f) (htop : f ⊤ < ⊤) (a e₂ x y : L) :
    incNullUninormLiteral f a e₂ x y = incNullUninorm f a e₂ x y := by
  classical
  have hx : f x < ⊤ := (hf_mono le_top).trans_lt htop
  have hy : f y < ⊤ := (hf_mono le_top).trans_lt htop
  rw [incNullUninormLiteral_def, incNullUninorm_def]
  simp only [hx, hy, and_true, true_and]

/-- Literal `[f a, +∞)` fails to produce a null-uninorm on `Fin 3` when `f ⊤ = ⊤`, because
`(⊥, ⊤)` falls through to `max` giving `⊤` whereas `(a, ⊤)` gives `a`, breaking monotonicity. -/
theorem exists_incNullUninormLiteral_not_isNullUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (a e₂ : L),
      IsIncNullUninormGen f a e₂ ∧
      ¬ IsNullUninorm (incNullUninormLiteral f a e₂) a e₂ := by
  refine ⟨Fin 3, inferInstance, inferInstance, fin3TopGen, 1, 2, ?_, ?_⟩
  · exact IsIncNullUninormGen.of_literal (by decide) fin3TopGen_inj fin3TopGen_mono rfl
      (fun _ _ hx0 hxa hy0 hya ↦ fin3TopGen_cond_i (Or.inl ⟨hx0, hxa, hy0, hya⟩))
      (fun x y _ _ _ _ _ ↦ areComparable_of_linear x y)
      (fun x y _ _ ↦ areComparable_of_linear x y)
      (fun _ _ _ _ _ _ _ _ _ ↦ areComparable_of_linear _ _)
  · intro hU
    have hmono := hU.mono_left (show (0 : Fin 3) ≤ 1 by decide) 2
    have h02 : incNullUninormLiteral fin3TopGen 1 2 0 2 = 2 := by
      classical
      rw [incNullUninormLiteral_def, ite_eq_right (by simp [fin3TopGen, ereal_one_ne_top]),
        ite_eq_right (fin3TopGen_branch_a_false_of_two (Or.inr rfl) (Or.inl rfl)),
        ite_eq_right (by simp [fin3TopGen]), fin3TopGen_0, fin3TopGen_2, max_top_right,
        ← fin3TopGen_2, incPseudoInv_apply fin3TopGen_inj]
    have h12 : incNullUninormLiteral fin3TopGen 1 2 1 2 = 1 := by
      classical
      rw [incNullUninormLiteral_def, ite_eq_right (by simp [fin3TopGen, ereal_one_ne_top])]
      have h2_neg : ¬ ((fin3TopGen 1 ≤ fin3TopGen 1 ∧ fin3TopGen 1 < ⊤ ∧
            0 ≤ fin3TopGen 2 ∧ fin3TopGen 2 ≤ fin3TopGen 1) ∨
          (0 ≤ fin3TopGen 1 ∧ fin3TopGen 1 ≤ fin3TopGen 1 ∧
            fin3TopGen 1 ≤ fin3TopGen 2 ∧ fin3TopGen 2 < ⊤) ∨
          (0 ≤ fin3TopGen 1 ∧ fin3TopGen 1 ≤ fin3TopGen 1 ∧
            fin3TopGen 2 ∈ incIncompImage fin3TopGen 1) ∨
          (fin3TopGen 1 ∈ incIncompImage fin3TopGen 1 ∧
            0 ≤ fin3TopGen 2 ∧ fin3TopGen 2 ≤ fin3TopGen 1)) := by
        rintro (⟨_, _, _, h21⟩ | ⟨_, _, _, htop⟩ | ⟨_, _, hI⟩ | ⟨hI, _⟩)
        · simp [fin3TopGen, ereal_one_ne_top] at h21
        · exact htop.ne rfl
        · exact not_mem_incIncompImage_of_linear hI
        · exact not_mem_incIncompImage_of_linear hI
      rw [ite_eq_right h2_neg, ite_eq_left (by simp [fin3TopGen]), fin3TopGen_1, fin3TopGen_2,
        min_top_right, ← fin3TopGen_1, incPseudoInv_apply fin3TopGen_inj]
    rw [h02, h12] at hmono
    exact absurd hmono (by decide)

/-- Sharp generator conditions for a decreasing additive generator of a null-uninorm
(`e₁ = ⊥`, `a < e₂`), permitting the boundary case `a = ⊥`. -/
def IsDecNullUninormGen (f : L → EReal) (a e₂ : L) : Prop :=
  a < e₂ ∧ Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
  (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
  (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
    x ∉ incompSet a → y ∉ incompSet a →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
  (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
    f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsDecNullUninormGen`. -/
lemma isDecNullUninormGen_def (f : L → EReal) (a e₂ : L) :
    IsDecNullUninormGen f a e₂ =
      (a < e₂ ∧ Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsDecNullUninormGen`. -/
@[simp, grind =]
lemma isDecNullUninormGen_iff {f : L → EReal} {a e₂ : L} :
    IsDecNullUninormGen f a e₂ ↔
      a < e₂ ∧ Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) :=
  Iff.rfl

/-- Strict order `a < e₂` of `IsDecNullUninormGen`. -/
lemma IsDecNullUninormGen.a_lt_e₂ {f : L → EReal} {a e₂ : L}
    (h : IsDecNullUninormGen f a e₂) : a < e₂ := h.1

/-- Injectivity of `IsDecNullUninormGen`. -/
lemma IsDecNullUninormGen.injective {f : L → EReal} {a e₂ : L}
    (h : IsDecNullUninormGen f a e₂) : Function.Injective f := h.2.1

/-- Antitonicity of `IsDecNullUninormGen`. -/
lemma IsDecNullUninormGen.antitone {f : L → EReal} {a e₂ : L}
    (h : IsDecNullUninormGen f a e₂) : Antitone f := h.2.2.1

/-- Boundary value `f ⊥ = 0` of `IsDecNullUninormGen`. -/
lemma IsDecNullUninormGen.map_bot {f : L → EReal} {a e₂ : L}
    (h : IsDecNullUninormGen f a e₂) : f ⊥ = 0 := h.2.2.2.1

/-- Construct `IsDecNullUninormGen` from literal unguarded condition (ii). -/
lemma IsDecNullUninormGen.of_literal {f : L → EReal} {a e₂ : L}
    (hae₂ : a < e₂) (hinj : Function.Injective f) (hanti : Antitone f) (hbot : f ⊥ = 0)
    (hi : ∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
      max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥))
    (hii : ∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y)
    (hiv : ∀ x y, f y < f x → f x ≤ f a → AreComparable x y)
    (hv : ∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
      f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) :
    IsDecNullUninormGen f a e₂ :=
  ⟨hae₂, hinj, hanti, hbot, hi, (fun x y hax hx0 hay hy0 _ _ hs ↦ hii x y hax hx0 hay hy0 hs),
    hiv, hv⟩

/-- Embedding `IsDecNullUninormGen f a e₂` into `IsDecTwoUninormGen f ⊥ a e₂`, valid even when
`a = ⊥`. -/
lemma IsDecNullUninormGen.to_isDecTwoUninormGen {f : L → EReal} {a e₂ : L}
    (h : IsDecNullUninormGen f a e₂) : IsDecTwoUninormGen f ⊥ a e₂ := by
  have hfa : f a ≤ 0 := h.map_bot ▸ h.antitone bot_le
  refine ⟨bot_le, h.a_lt_e₂.le, Or.inl h.a_lt_e₂, h.injective, h.antitone, h.map_bot,
    ?_, ?_, ?_, ⟨h.2.2.2.2.2.2.1, ?_⟩, h.2.2.2.2.2.2.2⟩
  · rintro x y (⟨hax, hx0, hay, hy0⟩ | ⟨hx0, hy0⟩)
    · exact h.2.2.2.2.1 x y hax hx0 hay hy0
    · have hx : f x = 0 := le_antisymm (h.map_bot ▸ h.antitone bot_le) hx0
      have hy : f y = 0 := le_antisymm (h.map_bot ▸ h.antitone bot_le) hy0
      rw [hx, hy, zero_add, max_eq_left hfa]
      exact Or.inl ⟨⊥, h.map_bot⟩
  · rintro x y (⟨hx0, _⟩ | ⟨hax, hx0, hay, hy0, hxI, hyI⟩) ⟨z, hz, _⟩
    · have hx : f x = 0 := le_antisymm (h.map_bot ▸ h.antitone bot_le) hx0
      rw [hx] at hz
      exact False.elim (not_isSummand_zero _ _ hz)
    · exact h.2.2.2.2.2.1 x y hax hx0 hay hy0 hxI hyI ⟨z, hz, ‹_›⟩
  · intro _ _ _ _ hy _
    exact False.elim (hy.not_ge (h.map_bot ▸ h.antitone bot_le))
  · intro _ _ _ hy
    exact False.elim (hy.not_ge (h.map_bot ▸ h.antitone bot_le))

/-- Null-uninorm induced by a decreasing additive generator `f` at `e₁ = ⊥`. -/
noncomputable def decNullUninorm (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    decPseudoInv f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else if f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a then
    decPseudoInv f (max (f x) (f y))
  else decPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `decNullUninorm`. -/
lemma decNullUninorm_def (f : L → EReal) (a e₂ : L) (x y : L) :
    decNullUninorm f a e₂ x y = (by
      classical
      exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else if f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a then
        decPseudoInv f (max (f x) (f y))
      else decPseudoInv f (min (f x) (f y))) := rfl

private lemma dec_lt_a_of_not_branch23 {f : L → EReal} {a x y : L}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (hbot : f ⊥ = 0)
    (h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a))
    (h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0))) :
    f x < f a ∧ f y < f a := by
  have hx0 : f x ≤ 0 := hbot ▸ hf_anti bot_le
  have hy0 : f y ≤ 0 := hbot ▸ hf_anti bot_le
  have hxa : f x < f a := by
    by_contra! hle
    rcases le_or_gt (f a) (f y) with hay | hya
    · by_cases hxI : x ∈ incompSet a
      · exact h3 (Or.inr (Or.inr (Or.inr
          ⟨mem_decIncompImage_of_ge_a hf_inj hbot hle hx0 hxI, hay, hy0⟩)))
      · by_cases hyI : y ∈ incompSet a
        · exact h3 (Or.inr (Or.inr (Or.inl
            ⟨hle, hx0, mem_decIncompImage_of_ge_a hf_inj hbot hay hy0 hyI⟩)))
        · exact h2 ⟨hle, hx0, hay, hy0, hxI, hyI⟩
    · exact h3 (Or.inr (Or.inl ⟨hle, hx0, hya⟩))
  have hya : f y < f a := by
    by_contra! hle
    exact h3 (Or.inl ⟨hxa, hle, hy0⟩)
  exact ⟨hxa, hya⟩

/-- Equivalence between `decNullUninorm f a e₂` and `decTwoUninorm f a e₂` for an injective
antitone `f` with `f ⊥ = 0`. -/
lemma decNullUninorm_eq_decTwoUninorm {f : L → EReal} {a e₂ : L}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (hbot : f ⊥ = 0) (x y : L) :
    decNullUninorm f a e₂ x y = decTwoUninorm f a e₂ x y := by
  classical
  have hx0 : f x ≤ 0 := hbot ▸ hf_anti bot_le
  have hy0 : f y ≤ 0 := hbot ▸ hf_anti bot_le
  have hfa : f a ≤ 0 := hbot ▸ hf_anti bot_le
  rw [decNullUninorm_def, decTwoUninorm_def]
  by_cases hzero : 0 ≤ f x ∧ 0 ≤ f y
  · have hfx0 : f x = 0 := le_antisymm hx0 hzero.1
    have hfy0 : f y = 0 := le_antisymm hy0 hzero.2
    rw [ite_eq_left ⟨hfx0.symm ▸ hfa, hx0, hfy0.symm ▸ hfa, hy0,
      (hf_inj (hfx0.trans hbot.symm)) ▸ not_mem_incompSet_bot a,
      (hf_inj (hfy0.trans hbot.symm)) ▸ not_mem_incompSet_bot a⟩,
      ite_eq_left hzero, hfx0, hfy0, zero_add, max_eq_left hfa]
  · rw [ite_eq_right hzero]
    refine dec_ite_branch23_eq fun h2 h3 ↦ ?_
    obtain ⟨hxa, hya⟩ := dec_lt_a_of_not_branch23 hf_inj hf_anti hbot h2 h3
    by_cases hmid : f e₂ ≤ f x ∧ f e₂ ≤ f y
    · have h4_neg : ¬ ((f x < f e₂ ∧ f y < f e₂) ∨
          (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) := by
        rintro (⟨hx2, _⟩ | ⟨hx2, _⟩ | ⟨_, _, hy2⟩)
        · exact hx2.not_ge hmid.1
        · exact hx2.not_ge hmid.1
        · exact hy2.not_ge hmid.2
      rw [ite_eq_left ⟨hmid.1, hxa.le, hmid.2, hya.le⟩, ite_eq_right h4_neg]
    · have hmid' : ¬ (f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a) :=
        fun h ↦ hmid ⟨h.1, h.2.2.1⟩
      rw [not_and_or, not_le, not_le] at hmid
      have h4 : (f x < f e₂ ∧ f y < f e₂) ∨
          (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) := by
        rcases hmid with hx2 | hy2
        · by_cases hy2' : f y < f e₂
          · exact Or.inl ⟨hx2, hy2'⟩
          · exact Or.inr (Or.inl ⟨hx2, not_lt.mp hy2', hya⟩)
        · by_cases hx2' : f x < f e₂
          · exact Or.inl ⟨hx2', hy2⟩
          · exact Or.inr (Or.inr ⟨not_lt.mp hx2', hxa, hy2⟩)
      rw [ite_eq_right hmid', ite_eq_left h4]

/-- Every generator satisfying `IsDecNullUninormGen f a e₂` induces a null-uninorm
`decNullUninorm f a e₂` with parameters `a < e₂`. -/
theorem decNullUninorm_isNullUninorm {f : L → EReal} {a e₂ : L}
    (hf : IsDecNullUninormGen f a e₂) :
    IsNullUninorm (decNullUninorm f a e₂) a e₂ := by
  have hEq : decNullUninorm f a e₂ = decTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ decNullUninorm_eq_decTwoUninorm hf.injective hf.antitone
      hf.map_bot x y
  rw [hEq]
  exact (decTwoUninorm_isTwoUninorm hf.to_isDecTwoUninormGen).isNullUninorm rfl hf.a_lt_e₂

/-- Null-uninorm construction from `IsDecTwoUninormGen f ⊥ a e₂` with `a < e₂`. -/
theorem decNullUninorm_isNullUninorm_of_isDecTwoUninormGen {f : L → EReal} {a e₂ : L}
    (hf : IsDecTwoUninormGen f ⊥ a e₂) (ha : a < e₂) :
    IsNullUninorm (decNullUninorm f a e₂) a e₂ := by
  have hEq : decNullUninorm f a e₂ = decTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ decNullUninorm_eq_decTwoUninorm hf.injective hf.antitone
      hf.map_e₁ x y
  rw [hEq]
  exact (decTwoUninorm_isTwoUninorm hf).isNullUninorm rfl ha

end Corollary3_1_NullUninorm

/-! ### Corollary 3.1 (v)–(vi): Nullnorms (`e₁ = ⊥`, `e₂ = ⊤`) -/

section Corollary3_1_Nullnorm

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Sharp generator conditions for an increasing additive generator of a nullnorm
(`e₁ = ⊥`, `e₂ = ⊤`), permitting `a = ⊥` and `a = ⊤`. -/
def IsIncNullnormGen (f : L → EReal) (a : L) : Prop :=
  Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
  (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
  (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
    x ∉ incompSet a → y ∉ incompSet a →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
  (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
    0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsIncNullnormGen`. -/
lemma isIncNullnormGen_def (f : L → EReal) (a : L) :
    IsIncNullnormGen f a =
      (Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsIncNullnormGen`. -/
@[simp, grind =]
lemma isIncNullnormGen_iff {f : L → EReal} {a : L} :
    IsIncNullnormGen f a ↔
      Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) :=
  Iff.rfl

/-- Construct `IsIncNullnormGen` from unguarded condition (ii). -/
lemma IsIncNullnormGen.of_literal {f : L → EReal} {a : L}
    (hinj : Function.Injective f) (hmono : Monotone f) (hbot : f ⊥ = 0)
    (hi : ∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
      min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥))
    (hii : ∀ x y, 0 ≤ f x → f x ≤ f a → 0 ≤ f y → f y ≤ f a →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y)
    (hiv : ∀ x y, f a ≤ f x → f x < f y → AreComparable x y)
    (hv : ∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
      0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) :
    IsIncNullnormGen f a :=
  ⟨hinj, hmono, hbot, hi, (fun x y hx0 hxa hy0 hya _ _ hs ↦ hii x y hx0 hxa hy0 hya hs),
    hiv, hv⟩

/-- Embedding `IsIncNullnormGen f a` into `IsIncTwoUninormGen f ⊥ a ⊤`, valid even when
`a = ⊥` or `a = ⊤`. -/
lemma IsIncNullnormGen.to_isIncTwoUninormGen {f : L → EReal} {a : L}
    (h : IsIncNullnormGen f a) : IsIncTwoUninormGen f ⊥ a ⊤ := by
  have hfa : 0 ≤ f a := h.2.2.1 ▸ h.2.1 bot_le
  refine ⟨bot_le, le_top, lt_or_eq_of_le le_top, h.1, h.2.1, h.2.2.1, ?_, ?_, ?_,
    ⟨h.2.2.2.2.2.1, ?_⟩, h.2.2.2.2.2.2⟩
  · rintro x y (⟨hx0, hxa, hy0, hya⟩ | ⟨hx0, hy0⟩)
    · exact h.2.2.2.1 x y hx0 hxa hy0 hya
    · exact cond_i_nonpos_of_map_bot_zero h.2.1 h.2.2.1 hfa hx0 hy0
  · rintro x y (⟨hx0, _⟩ | ⟨hx0, hxa, hy0, hya, hxI, hyI⟩) hs
    · exact cond_ii_nonpos_absurd_of_map_bot_zero h.2.1 h.2.2.1 hx0 hs
    · exact h.2.2.2.2.1 x y hx0 hxa hy0 hya hxI hyI hs
  · intro _ _ hx _ _ _
    exact False.elim (hx.not_ge (h.2.2.1 ▸ h.2.1 bot_le))
  · intro _ _ hx _
    exact False.elim (hx.not_ge (h.2.2.1 ▸ h.2.1 bot_le))

/-- Nullnorm induced by an increasing additive generator `f` at `e₁ = ⊥`, `e₂ = ⊤`, with the upper
constant-`a` interval closed at `+∞` (`[f a, +∞]`). -/
noncomputable def incNullnorm (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incNullnorm`. -/
lemma incNullnorm_def (f : L → EReal) (a : L) (x y : L) :
    incNullnorm f a x y = (by
      classical
      exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- Equivalence between `incNullnorm f a` and `incTwoUninorm f a ⊤` for an injective monotone `f`
with `f ⊥ = 0`. -/
lemma incNullnorm_eq_incTwoUninorm {f : L → EReal} {a : L}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (hbot : f ⊥ = 0) (x y : L) :
    incNullnorm f a x y = incTwoUninorm f a ⊤ x y := by
  classical
  have h1 : incNullnorm f a x y = incUniNullnorm f a x y := by
    rw [incNullnorm_def, incUniNullnorm_def]
    by_cases hz : f x ≤ 0 ∧ f y ≤ 0
    · have hfx0 : f x = 0 := le_antisymm hz.1 (hbot ▸ hf_mono bot_le)
      have hfy0 : f y = 0 := le_antisymm hz.2 (hbot ▸ hf_mono bot_le)
      have hfa : 0 ≤ f a := hbot ▸ hf_mono bot_le
      rw [ite_eq_left ⟨hfx0.ge, hfx0.symm ▸ hfa, hfy0.ge, hfy0.symm ▸ hfa,
        (hf_inj (hfx0.trans hbot.symm)) ▸ not_mem_incompSet_bot a,
        (hf_inj (hfy0.trans hbot.symm)) ▸ not_mem_incompSet_bot a⟩,
        ite_eq_left hz, hfx0, hfy0, zero_add, min_eq_left hfa]
    · rw [ite_eq_right hz]
  exact h1.trans (incUniNullnorm_eq_incTwoUninorm hf_inj hf_mono bot_le hbot x y)

/-- Every generator satisfying `IsIncTwoUninormGen f ⊥ a ⊤` induces a nullnorm `incNullnorm f a`
with zero element `a`. -/
theorem incNullnorm_isNullnorm {f : L → EReal} {a : L}
    (hf : IsIncTwoUninormGen f ⊥ a ⊤) :
    IsNullnorm (incNullnorm f a) a := by
  have hEq : incNullnorm f a = incTwoUninorm f a ⊤ :=
    funext fun x ↦ funext fun y ↦ incNullnorm_eq_incTwoUninorm hf.injective hf.monotone
      hf.map_e₁ x y
  rw [hEq]
  exact (incTwoUninorm_isTwoUninorm hf).isNullnorm rfl rfl

/-- Every generator satisfying the reduced conditions `IsIncNullnormGen f a` (allowing `a = ⊥` or
`a = ⊤`) induces a nullnorm `incNullnorm f a` with zero element `a`. -/
theorem incNullnorm_isNullnorm_of_gen {f : L → EReal} {a : L}
    (hf : IsIncNullnormGen f a) :
    IsNullnorm (incNullnorm f a) a :=
  incNullnorm_isNullnorm hf.to_isIncTwoUninormGen

/-- Literal formula for the increasing nullnorm with open upper endpoint `[f a, +∞)`. -/
noncomputable def incNullnormLiteral (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incNullnormLiteral`. -/
lemma incNullnormLiteral_def (f : L → EReal) (a : L) (x y : L) :
    incNullnormLiteral f a x y = (by
      classical
      exact if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a ≤ f x ∧ f x < ⊤ ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y ∧ f y < ⊤) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- When `f ⊤ < ⊤`, `incNullnormLiteral f a` agrees everywhere with `incNullnorm f a`. -/
lemma incNullnormLiteral_eq_incNullnorm_of_map_top_lt_top {f : L → EReal}
    (hf_mono : Monotone f) (htop : f ⊤ < ⊤) (a x y : L) :
    incNullnormLiteral f a x y = incNullnorm f a x y := by
  classical
  have hx : f x < ⊤ := (hf_mono le_top).trans_lt htop
  have hy : f y < ⊤ := (hf_mono le_top).trans_lt htop
  rw [incNullnormLiteral_def, incNullnorm_def]
  simp only [hx, hy, and_true, true_and]

/-- Literal `[f a, +∞)` fails to produce a nullnorm on `Fin 3` when `f ⊤ = ⊤`, because `(a, ⊥)`
gives `a` while `(⊤, ⊥)` misses the `a`-branch and evaluates to `⊥`, breaking monotonicity. -/
theorem exists_incNullnormLiteral_not_isNullnorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (a : L),
      IsIncNullnormGen f a ∧
      ¬ IsNullnorm (incNullnormLiteral f a) a := by
  refine ⟨Fin 3, inferInstance, inferInstance, fin3TopGen, 1, ?_, ?_⟩
  · exact IsIncNullnormGen.of_literal fin3TopGen_inj fin3TopGen_mono rfl
      (fun _ _ hx0 hxa hy0 hya ↦ fin3TopGen_cond_i (Or.inl ⟨hx0, hxa, hy0, hya⟩))
      (fun x y _ _ _ _ _ ↦ areComparable_of_linear x y)
      (fun x y _ _ ↦ areComparable_of_linear x y)
      (fun _ _ _ _ _ _ _ _ _ ↦ areComparable_of_linear _ _)
  · intro hN
    have hmono := hN.mono_left (show (1 : Fin 3) ≤ 2 by decide) 0
    have h10 : incNullnormLiteral fin3TopGen 1 1 0 = 1 := by
      classical
      rw [incNullnormLiteral_def, ite_eq_left ⟨by simp [fin3TopGen], le_rfl, by simp [fin3TopGen],
        by simp [fin3TopGen], not_mem_incompSet_self 1,
        not_mem_incompSet_iff_areComparable.mpr (Or.inl (by decide))⟩, fin3TopGen_1, fin3TopGen_0,
        add_zero, min_self, ← fin3TopGen_1, incPseudoInv_apply fin3TopGen_inj]
    have h20 : incNullnormLiteral fin3TopGen 1 2 0 = 0 := by
      classical
      rw [incNullnormLiteral_def, ite_eq_right (by simp [fin3TopGen, ereal_one_ne_top]),
        ite_eq_right (fin3TopGen_branch_a_false_of_two (Or.inl rfl) (Or.inr rfl)), fin3TopGen_2,
        fin3TopGen_0, min_top_left, ← fin3TopGen_0, incPseudoInv_apply fin3TopGen_inj]
    rw [h10, h20] at hmono
    exact absurd hmono (by decide)

/-- Sharp generator conditions for a decreasing additive generator of a nullnorm
(`e₁ = ⊥`, `e₂ = ⊤`), permitting `a = ⊥` and `a = ⊤`. -/
def IsDecNullnormGen (f : L → EReal) (a : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
  (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
  (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
    x ∉ incompSet a → y ∉ incompSet a →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
  (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
    f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsDecNullnormGen`. -/
lemma isDecNullnormGen_def (f : L → EReal) (a : L) :
    IsDecNullnormGen f a =
      (Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsDecNullnormGen`. -/
@[simp, grind =]
lemma isDecNullnormGen_iff {f : L → EReal} {a : L} :
    IsDecNullnormGen f a ↔
      Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
        x ∉ incompSet a → y ∉ incompSet a →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) :=
  Iff.rfl

/-- Construct `IsDecNullnormGen` from unguarded condition (ii). -/
lemma IsDecNullnormGen.of_literal {f : L → EReal} {a : L}
    (hinj : Function.Injective f) (hanti : Antitone f) (hbot : f ⊥ = 0)
    (hi : ∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
      max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥))
    (hii : ∀ x y, f a ≤ f x → f x ≤ 0 → f a ≤ f y → f y ≤ 0 →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y)
    (hiv : ∀ x y, f y < f x → f x ≤ f a → AreComparable x y)
    (hv : ∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
      f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) :
    IsDecNullnormGen f a :=
  ⟨hinj, hanti, hbot, hi, (fun x y hax hx0 hay hy0 _ _ hs ↦ hii x y hax hx0 hay hy0 hs),
    hiv, hv⟩

/-- Embedding `IsDecNullnormGen f a` into `IsDecTwoUninormGen f ⊥ a ⊤`, valid even when
`a = ⊥` or `a = ⊤`. -/
lemma IsDecNullnormGen.to_isDecTwoUninormGen {f : L → EReal} {a : L}
    (h : IsDecNullnormGen f a) : IsDecTwoUninormGen f ⊥ a ⊤ := by
  have hfa : f a ≤ 0 := h.2.2.1 ▸ h.2.1 bot_le
  refine ⟨bot_le, le_top, lt_or_eq_of_le le_top, h.1, h.2.1, h.2.2.1, ?_, ?_, ?_,
    ⟨h.2.2.2.2.2.1, ?_⟩, h.2.2.2.2.2.2⟩
  · rintro x y (⟨hax, hx0, hay, hy0⟩ | ⟨hx0, hy0⟩)
    · exact h.2.2.2.1 x y hax hx0 hay hy0
    · have hx : f x = 0 := le_antisymm (h.2.2.1 ▸ h.2.1 bot_le) hx0
      have hy : f y = 0 := le_antisymm (h.2.2.1 ▸ h.2.1 bot_le) hy0
      rw [hx, hy, zero_add, max_eq_left hfa]
      exact Or.inl ⟨⊥, h.2.2.1⟩
  · rintro x y (⟨hx0, _⟩ | ⟨hax, hx0, hay, hy0, hxI, hyI⟩) ⟨z, hz, _⟩
    · have hx : f x = 0 := le_antisymm (h.2.2.1 ▸ h.2.1 bot_le) hx0
      rw [hx] at hz
      exact False.elim (not_isSummand_zero _ _ hz)
    · exact h.2.2.2.2.1 x y hax hx0 hay hy0 hxI hyI ⟨z, hz, ‹_›⟩
  · intro _ _ _ _ hy _
    exact False.elim (hy.not_ge (h.2.2.1 ▸ h.2.1 bot_le))
  · intro _ _ _ hy
    exact False.elim (hy.not_ge (h.2.2.1 ▸ h.2.1 bot_le))

/-- Nullnorm induced by a decreasing additive generator `f` at `e₁ = ⊥`, `e₂ = ⊤`. -/
noncomputable def decNullnorm (f : L → EReal) (a : L) (x y : L) : L := by
  classical
  exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    decPseudoInv f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else decPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `decNullnorm`. -/
lemma decNullnorm_def (f : L → EReal) (a : L) (x y : L) :
    decNullnorm f a x y = (by
      classical
      exact if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else decPseudoInv f (max (f x) (f y))) := rfl

/-- Equivalence between `decNullnorm f a` and `decTwoUninorm f a ⊤` for an injective antitone `f`
with `f ⊥ = 0`. -/
lemma decNullnorm_eq_decTwoUninorm {f : L → EReal} {a : L}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (hbot : f ⊥ = 0) (x y : L) :
    decNullnorm f a x y = decTwoUninorm f a ⊤ x y := by
  classical
  have h1 : decNullnorm f a x y = decNullUninorm f a ⊤ x y := by
    rw [decNullnorm_def, decNullUninorm_def]
    refine dec_ite_branch23_eq fun h2 h3 ↦ ?_
    obtain ⟨hxa, hya⟩ := dec_lt_a_of_not_branch23 hf_inj hf_anti hbot h2 h3
    rw [ite_eq_left ⟨hf_anti le_top, hxa.le, hf_anti le_top, hya.le⟩]
  exact h1.trans (decNullUninorm_eq_decTwoUninorm hf_inj hf_anti hbot x y)

/-- Every generator satisfying `IsDecTwoUninormGen f ⊥ a ⊤` induces a nullnorm `decNullnorm f a`
with zero element `a`. -/
theorem decNullnorm_isNullnorm {f : L → EReal} {a : L}
    (hf : IsDecTwoUninormGen f ⊥ a ⊤) :
    IsNullnorm (decNullnorm f a) a := by
  have hEq : decNullnorm f a = decTwoUninorm f a ⊤ :=
    funext fun x ↦ funext fun y ↦ decNullnorm_eq_decTwoUninorm hf.injective hf.antitone
      hf.map_e₁ x y
  rw [hEq]
  exact (decTwoUninorm_isTwoUninorm hf).isNullnorm rfl rfl

/-- Every generator satisfying the reduced conditions `IsDecNullnormGen f a` (allowing `a = ⊥` or
`a = ⊤`) induces a nullnorm `decNullnorm f a` with zero element `a`. -/
theorem decNullnorm_isNullnorm_of_gen {f : L → EReal} {a : L}
    (hf : IsDecNullnormGen f a) :
    IsNullnorm (decNullnorm f a) a :=
  decNullnorm_isNullnorm hf.to_isDecTwoUninormGen

end Corollary3_1_Nullnorm

end Papers.arxiv_2211_17105
