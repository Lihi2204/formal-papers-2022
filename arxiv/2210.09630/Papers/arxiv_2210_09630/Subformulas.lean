module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Syntax

import Mathlib.Data.Set.Finite.Basic

/-!
# Two-Dimensional Hybrid Product Logic: Subformulas and Quasi-Subformulas

This module formalizes syntactic subformulas, inner quasi-subformulas, and doubly `@`-prefixed
quasi-subformulas for two-dimensional hybrid product logic (`HplFormula`), together with
finiteness, nominal containment, closure properties under tableau decomposition rules, and
non-degeneracy witnesses.

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.subformulas`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSubformula`: syntactic subformula set and relation,
  finiteness, reflexivity, transitivity, complexity monotonicity, and nominal containment.
- `Papers.«arxiv-2210.09630».HplFormula.IsQuasiSubformula`,
  `Papers.«arxiv-2210.09630».HplFormula.quasiSubformulas`: inner quasi-subformulas (subformulas and
  single negations of subformulas), finiteness, nominal containment, and closure under tableau
  decomposition steps.
- `Papers.«arxiv-2210.09630».HplFormula.IsAtQuasiSubformula`: doubly prefixed quasi-subformula
  relation `@_i @_a φ` vs. `@_j @_b ψ`.

## Source correspondence

- `main.tex` (Section 5, Definition 5.1 and `\label{lemquasi}`):
  `HplFormula.subformulas`, `HplFormula.IsSubformula`, `HplFormula.IsQuasiSubformula`,
  `HplFormula.IsAtQuasiSubformula`, and the `IsQuasiSubformula` closure lemmas.

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section SubformulasAndQuasiSubformulas

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Set of syntactic subformulas of `φ : HplFormula P N₁ N₂`. -/
def subformulas : HplFormula P N₁ N₂ → Set (HplFormula P N₁ N₂)
  | prop p => {prop p}
  | nom1 i => {nom1 i}
  | nom2 a => {nom2 a}
  | neg φ => insert (neg φ) φ.subformulas
  | and φ ψ => insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | dia1 φ => insert (dia1 φ) φ.subformulas
  | dia2 φ => insert (dia2 φ) φ.subformulas
  | at1 i φ => insert (at1 i φ) φ.subformulas
  | at2 a φ => insert (at2 a φ) φ.subformulas

/-- Definitional expansion of `HplFormula.subformulas`. -/
lemma subformulas_def (φ : HplFormula P N₁ N₂) :
    φ.subformulas = match φ with
      | prop p => {prop p}
      | nom1 i => {nom1 i}
      | nom2 a => {nom2 a}
      | neg ψ => insert (neg ψ) ψ.subformulas
      | and ψ χ => insert (and ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | dia1 ψ => insert (dia1 ψ) ψ.subformulas
      | dia2 ψ => insert (dia2 ψ) ψ.subformulas
      | at1 i ψ => insert (at1 i ψ) ψ.subformulas
      | at2 a ψ => insert (at2 a ψ) ψ.subformulas := by
  cases φ <;> rfl

/-- Subformulas of an atomic proposition `prop p` are `{prop p}`. -/
@[simp, grind =]
theorem subformulas_prop (p : P) :
    (prop p : HplFormula P N₁ N₂).subformulas = {prop p} := rfl

/-- Subformulas of a nominal `nom1 i` are `{nom1 i}`. -/
@[simp, grind =]
theorem subformulas_nom1 (i : N₁) :
    (nom1 i : HplFormula P N₁ N₂).subformulas = {nom1 i} := rfl

/-- Subformulas of a nominal `nom2 a` are `{nom2 a}`. -/
@[simp, grind =]
theorem subformulas_nom2 (a : N₂) :
    (nom2 a : HplFormula P N₁ N₂).subformulas = {nom2 a} := rfl

/-- Subformulas of `neg φ` are `neg φ` together with the subformulas of `φ`. -/
@[simp, grind =]
theorem subformulas_neg (φ : HplFormula P N₁ N₂) :
    (neg φ).subformulas = insert (neg φ) φ.subformulas := rfl

/-- Subformulas of `and φ ψ` are `and φ ψ` together with those of `φ` and `ψ`. -/
@[simp, grind =]
theorem subformulas_and (φ ψ : HplFormula P N₁ N₂) :
    (and φ ψ).subformulas = insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Subformulas of `dia1 φ` are `dia1 φ` together with the subformulas of `φ`. -/
@[simp, grind =]
theorem subformulas_dia1 (φ : HplFormula P N₁ N₂) :
    (dia1 φ).subformulas = insert (dia1 φ) φ.subformulas := rfl

/-- Subformulas of `dia2 φ` are `dia2 φ` together with the subformulas of `φ`. -/
@[simp, grind =]
theorem subformulas_dia2 (φ : HplFormula P N₁ N₂) :
    (dia2 φ).subformulas = insert (dia2 φ) φ.subformulas := rfl

/-- Subformulas of `at1 i φ` are `at1 i φ` together with the subformulas of `φ`. -/
@[simp, grind =]
theorem subformulas_at1 (i : N₁) (φ : HplFormula P N₁ N₂) :
    (at1 i φ).subformulas = insert (at1 i φ) φ.subformulas := rfl

/-- Subformulas of `at2 a φ` are `at2 a φ` together with the subformulas of `φ`. -/
@[simp, grind =]
theorem subformulas_at2 (a : N₂) (φ : HplFormula P N₁ N₂) :
    (at2 a φ).subformulas = insert (at2 a φ) φ.subformulas := rfl

/-- Every formula has only finitely many subformulas. -/
theorem subformulas_finite (φ : HplFormula P N₁ N₂) : φ.subformulas.Finite := by
  induction φ with
  | prop p => exact Set.finite_singleton (prop p)
  | nom1 i => exact Set.finite_singleton (nom1 i)
  | nom2 a => exact Set.finite_singleton (nom2 a)
  | neg ψ ih => exact ih.insert (neg ψ)
  | and ψ χ ih₁ ih₂ => exact (ih₁.union ih₂).insert (and ψ χ)
  | dia1 ψ ih => exact ih.insert (dia1 ψ)
  | dia2 ψ ih => exact ih.insert (dia2 ψ)
  | at1 i ψ ih => exact ih.insert (at1 i ψ)
  | at2 a ψ ih => exact ih.insert (at2 a ψ)

/-- Subformula relation: `φ` is a syntactic subformula of `ψ`. -/
def IsSubformula (φ ψ : HplFormula P N₁ N₂) : Prop :=
  φ ∈ ψ.subformulas

/-- Definitional expansion of `HplFormula.IsSubformula`. -/
lemma isSubformula_def (φ ψ : HplFormula P N₁ N₂) :
    IsSubformula φ ψ = (φ ∈ ψ.subformulas) := rfl

/-- Equivalence between `IsSubformula φ ψ` and membership in `ψ.subformulas`. -/
lemma isSubformula_iff {φ ψ : HplFormula P N₁ N₂} :
    IsSubformula φ ψ ↔ φ ∈ ψ.subformulas := Iff.rfl

/-- Subformulas of `prop p` are `prop p`. -/
@[simp, grind =]
theorem isSubformula_prop {φ : HplFormula P N₁ N₂} {p : P} :
    IsSubformula φ (prop p) ↔ φ = prop p := Iff.rfl

/-- Subformulas of `nom1 i` are `nom1 i`. -/
@[simp, grind =]
theorem isSubformula_nom1 {φ : HplFormula P N₁ N₂} {i : N₁} :
    IsSubformula φ (nom1 i) ↔ φ = nom1 i := Iff.rfl

/-- Subformulas of `nom2 a` are `nom2 a`. -/
@[simp, grind =]
theorem isSubformula_nom2 {φ : HplFormula P N₁ N₂} {a : N₂} :
    IsSubformula φ (nom2 a) ↔ φ = nom2 a := Iff.rfl

/-- Subformulas of `neg ψ` are `neg ψ` or subformulas of `ψ`. -/
@[simp, grind =]
theorem isSubformula_neg {φ ψ : HplFormula P N₁ N₂} :
    IsSubformula φ (neg ψ) ↔ φ = neg ψ ∨ IsSubformula φ ψ := Iff.rfl

/-- Subformulas of `and ψ χ` are `and ψ χ` or subformulas of `ψ` or `χ`. -/
@[simp, grind =]
theorem isSubformula_and {φ ψ χ : HplFormula P N₁ N₂} :
    IsSubformula φ (and ψ χ) ↔ φ = and ψ χ ∨ IsSubformula φ ψ ∨ IsSubformula φ χ := Iff.rfl

/-- Subformulas of `dia1 ψ` are `dia1 ψ` or subformulas of `ψ`. -/
@[simp, grind =]
theorem isSubformula_dia1 {φ ψ : HplFormula P N₁ N₂} :
    IsSubformula φ (dia1 ψ) ↔ φ = dia1 ψ ∨ IsSubformula φ ψ := Iff.rfl

/-- Subformulas of `dia2 ψ` are `dia2 ψ` or subformulas of `ψ`. -/
@[simp, grind =]
theorem isSubformula_dia2 {φ ψ : HplFormula P N₁ N₂} :
    IsSubformula φ (dia2 ψ) ↔ φ = dia2 ψ ∨ IsSubformula φ ψ := Iff.rfl

/-- Subformulas of `at1 i ψ` are `at1 i ψ` or subformulas of `ψ`. -/
@[simp, grind =]
theorem isSubformula_at1 {φ ψ : HplFormula P N₁ N₂} {i : N₁} :
    IsSubformula φ (at1 i ψ) ↔ φ = at1 i ψ ∨ IsSubformula φ ψ := Iff.rfl

/-- Subformulas of `at2 a ψ` are `at2 a ψ` or subformulas of `ψ`. -/
@[simp, grind =]
theorem isSubformula_at2 {φ ψ : HplFormula P N₁ N₂} {a : N₂} :
    IsSubformula φ (at2 a ψ) ↔ φ = at2 a ψ ∨ IsSubformula φ ψ := Iff.rfl

/-- Every formula is a subformula of itself. -/
@[simp]
theorem isSubformula_refl (φ : HplFormula P N₁ N₂) : IsSubformula φ φ := by
  cases φ <;> simp

/-- Reflexivity of `HplFormula.IsSubformula` in dot-notation form. -/
theorem IsSubformula.refl (φ : HplFormula P N₁ N₂) : IsSubformula φ φ :=
  isSubformula_refl φ

/-- Transitivity of `HplFormula.IsSubformula`. -/
theorem IsSubformula.trans {φ ψ χ : HplFormula P N₁ N₂}
    (h₁ : IsSubformula φ ψ) (h₂ : IsSubformula ψ χ) : IsSubformula φ χ := by
  induction χ with
  | prop p => rw [isSubformula_prop] at h₂; rwa [h₂] at h₁
  | nom1 i => rw [isSubformula_nom1] at h₂; rwa [h₂] at h₁
  | nom2 a => rw [isSubformula_nom2] at h₂; rwa [h₂] at h₁
  | neg δ ih =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact Or.inr (ih h₂)
  | and δ₁ δ₂ ih₁ ih₂ =>
    rcases h₂ with rfl | h₂ | h₂
    · exact h₁
    · exact Or.inr (Or.inl (ih₁ h₂))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | dia1 δ ih =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact Or.inr (ih h₂)
  | dia2 δ ih =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact Or.inr (ih h₂)
  | at1 i δ ih =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact Or.inr (ih h₂)
  | at2 a δ ih =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact Or.inr (ih h₂)

/-- Structural complexity is monotone along `HplFormula.IsSubformula`. -/
theorem IsSubformula.complexity_le {φ ψ : HplFormula P N₁ N₂} (h : IsSubformula φ ψ) :
    φ.complexity ≤ ψ.complexity := by
  induction ψ with
  | prop _ => rw [isSubformula_prop] at h; rw [h]
  | nom1 _ => rw [isSubformula_nom1] at h; rw [h]
  | nom2 _ => rw [isSubformula_nom2] at h; rw [h]
  | neg δ ih | dia1 δ ih | dia2 δ ih | at1 _ δ ih | at2 _ δ ih =>
    rcases h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by simp)
  | and δ₁ δ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ih₁ h).trans (by simp; omega)
    · exact (ih₂ h).trans (by simp; omega)

/-- First-dimension nominal occurrences are monotone along `HplFormula.IsSubformula`. -/
theorem IsSubformula.noms1_subset {φ ψ : HplFormula P N₁ N₂} (h : IsSubformula φ ψ) :
    φ.noms1 ⊆ ψ.noms1 := by
  induction ψ with
  | prop _ => rw [isSubformula_prop] at h; rw [h]
  | nom1 _ => rw [isSubformula_nom1] at h; rw [h]
  | nom2 _ => rw [isSubformula_nom2] at h; rw [h]
  | neg δ ih | dia1 δ ih | dia2 δ ih | at2 _ δ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact ih h
  | and δ₁ δ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact Set.Subset.rfl
    · exact (ih₁ h).trans Set.subset_union_left
    · exact (ih₂ h).trans Set.subset_union_right
  | at1 i δ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact (ih h).trans (Set.subset_insert i δ.noms1)

/-- Second-dimension nominal occurrences are monotone along `HplFormula.IsSubformula`. -/
theorem IsSubformula.noms2_subset {φ ψ : HplFormula P N₁ N₂} (h : IsSubformula φ ψ) :
    φ.noms2 ⊆ ψ.noms2 := by
  induction ψ with
  | prop _ => rw [isSubformula_prop] at h; rw [h]
  | nom1 _ => rw [isSubformula_nom1] at h; rw [h]
  | nom2 _ => rw [isSubformula_nom2] at h; rw [h]
  | neg δ ih | dia1 δ ih | dia2 δ ih | at1 _ δ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact ih h
  | and δ₁ δ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact Set.Subset.rfl
    · exact (ih₁ h).trans Set.subset_union_left
    · exact (ih₂ h).trans Set.subset_union_right
  | at2 a δ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact (ih h).trans (Set.subset_insert a δ.noms2)

/-- Quasi-subformula relation on inner formulas: `φ` is a quasi-subformula of `ψ` if either `φ`
is a subformula of `ψ` or `φ = neg χ` for a subformula `χ` of `ψ`. -/
def IsQuasiSubformula (φ ψ : HplFormula P N₁ N₂) : Prop :=
  IsSubformula φ ψ ∨ ∃ χ, φ = neg χ ∧ IsSubformula χ ψ

/-- Definitional expansion of `HplFormula.IsQuasiSubformula`. -/
lemma isQuasiSubformula_def (φ ψ : HplFormula P N₁ N₂) :
    IsQuasiSubformula φ ψ = (IsSubformula φ ψ ∨ ∃ χ, φ = neg χ ∧ IsSubformula χ ψ) := rfl

/-- Characterization of `HplFormula.IsQuasiSubformula`. -/
lemma isQuasiSubformula_iff {φ ψ : HplFormula P N₁ N₂} :
    IsQuasiSubformula φ ψ ↔ IsSubformula φ ψ ∨ ∃ χ, φ = neg χ ∧ IsSubformula χ ψ := Iff.rfl

/-- Every formula is a quasi-subformula of itself. -/
@[simp]
theorem isQuasiSubformula_refl (φ : HplFormula P N₁ N₂) : IsQuasiSubformula φ φ :=
  Or.inl (isSubformula_refl φ)

/-- Reflexivity of `HplFormula.IsQuasiSubformula` in dot-notation form. -/
theorem IsQuasiSubformula.refl (φ : HplFormula P N₁ N₂) : IsQuasiSubformula φ φ :=
  isQuasiSubformula_refl φ

/-- Every subformula of `ψ` is a quasi-subformula of `ψ`. -/
theorem isQuasiSubformula_of_isSubformula {φ ψ : HplFormula P N₁ N₂} (h : IsSubformula φ ψ) :
    IsQuasiSubformula φ ψ :=
  Or.inl h

/-- Every subformula of `ψ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_isSubformula {φ ψ : HplFormula P N₁ N₂} (h : IsSubformula φ ψ) :
    IsQuasiSubformula φ ψ :=
  Or.inl h

/-- The negation `neg χ` of any subformula `χ` of `ψ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.neg_of_isSubformula {χ ψ : HplFormula P N₁ N₂} (h : IsSubformula χ ψ) :
    IsQuasiSubformula (neg χ) ψ :=
  Or.inr ⟨χ, rfl, h⟩

/-- If `neg φ` is a quasi-subformula of `r`, then `φ` is a subformula of `r`. -/
theorem isSubformula_of_isQuasiSubformula_neg {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg φ) r) : IsSubformula φ r := by
  rcases h with hsub | ⟨χ, hEq, hsub⟩
  · exact (isSubformula_neg.mpr (Or.inr (isSubformula_refl φ))).trans hsub
  · cases hEq
    exact hsub

/-- Set of quasi-subformulas of `ψ : HplFormula P N₁ N₂`. -/
def quasiSubformulas (ψ : HplFormula P N₁ N₂) : Set (HplFormula P N₁ N₂) :=
  ψ.subformulas ∪ (neg '' ψ.subformulas)

/-- Definitional expansion of `HplFormula.quasiSubformulas`. -/
lemma quasiSubformulas_def (ψ : HplFormula P N₁ N₂) :
    ψ.quasiSubformulas = ψ.subformulas ∪ (neg '' ψ.subformulas) := rfl

/-- Membership in `ψ.quasiSubformulas` is equivalent to `IsQuasiSubformula φ ψ`. -/
theorem mem_quasiSubformulas_iff {φ ψ : HplFormula P N₁ N₂} :
    φ ∈ ψ.quasiSubformulas ↔ IsQuasiSubformula φ ψ := by
  simp only [quasiSubformulas_def, Set.mem_union, Set.mem_image, isQuasiSubformula_iff,
    isSubformula_iff]
  constructor
  · rintro (h | ⟨χ, hχ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨χ, rfl, hχ⟩
  · rintro (h | ⟨χ, rfl, hχ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨χ, hχ, rfl⟩

/-- Every formula has only finitely many quasi-subformulas. -/
theorem quasiSubformulas_finite (ψ : HplFormula P N₁ N₂) : ψ.quasiSubformulas.Finite :=
  ψ.subformulas_finite.union (ψ.subformulas_finite.image neg)

/-- Doubly prefixed quasi-subformula relation: `f` is an `@`-quasi-subformula of `r` iff
`f = @_i @_a φ` and `r = @_j @_b ψ` for some nominals `i, j, a, b` with `IsQuasiSubformula φ ψ`. -/
def IsAtQuasiSubformula (f r : HplFormula P N₁ N₂) : Prop :=
  ∃ i a φ j b ψ, f = at1 i (at2 a φ) ∧ r = at1 j (at2 b ψ) ∧ IsQuasiSubformula φ ψ

/-- Definitional expansion of `HplFormula.IsAtQuasiSubformula`. -/
lemma isAtQuasiSubformula_def (f r : HplFormula P N₁ N₂) :
    IsAtQuasiSubformula f r =
      ∃ i a φ j b ψ, f = at1 i (at2 a φ) ∧ r = at1 j (at2 b ψ) ∧ IsQuasiSubformula φ ψ := rfl

/-- Characterization of `HplFormula.IsAtQuasiSubformula`. -/
lemma isAtQuasiSubformula_iff {f r : HplFormula P N₁ N₂} :
    IsAtQuasiSubformula f r ↔
      ∃ i a φ j b ψ, f = at1 i (at2 a φ) ∧ r = at1 j (at2 b ψ) ∧ IsQuasiSubformula φ ψ := Iff.rfl

/-- On doubly prefixed formulas `@_i @_a φ` and `@_j @_b ψ`, `IsAtQuasiSubformula` is equivalent
to `IsQuasiSubformula φ ψ`. -/
@[simp, grind =]
theorem isAtQuasiSubformula_at1_at2 (i j : N₁) (a b : N₂) (φ ψ : HplFormula P N₁ N₂) :
    IsAtQuasiSubformula (at1 i (at2 a φ)) (at1 j (at2 b ψ)) ↔ IsQuasiSubformula φ ψ := by
  constructor
  · rintro ⟨i', a', φ', j', b', ψ', h₁, h₂, hq⟩
    cases h₁
    cases h₂
    exact hq
  · intro hq
    exact ⟨i, a, φ, j, b, ψ, rfl, rfl, hq⟩

/-- Extraction of inner quasi-subformula membership from `HplFormula.IsAtQuasiSubformula`. -/
theorem isQuasiSubformula_of_isAtQuasiSubformula {i j : N₁} {a b : N₂}
    {φ ψ : HplFormula P N₁ N₂}
    (h : IsAtQuasiSubformula (at1 i (at2 a φ)) (at1 j (at2 b ψ))) :
    IsQuasiSubformula φ ψ :=
  (isAtQuasiSubformula_at1_at2 i j a b φ ψ).mp h

/-- Closure under double negation elimination for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_neg {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (neg φ)) r) : IsQuasiSubformula φ r :=
  .of_isSubformula <| (isSubformula_neg.mpr (Or.inr (isSubformula_refl φ))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under left conjunct projection for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.and_left {φ ψ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (and φ ψ) r) : IsQuasiSubformula φ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <|
      (isSubformula_and.mpr (Or.inr (Or.inl (isSubformula_refl φ)))).trans hsub
  · cases hEq

/-- Closure under right conjunct projection for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.and_right {φ ψ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (and φ ψ) r) : IsQuasiSubformula ψ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <|
      (isSubformula_and.mpr (Or.inr (Or.inr (isSubformula_refl ψ)))).trans hsub
  · cases hEq

/-- Closure under negated conjunction left branch for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_and_left {φ ψ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (and φ ψ)) r) : IsQuasiSubformula (neg φ) r :=
  .neg_of_isSubformula <| (isSubformula_and.mpr (Or.inr (Or.inl (isSubformula_refl φ)))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under negated conjunction right branch for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_and_right {φ ψ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (and φ ψ)) r) : IsQuasiSubformula (neg ψ) r :=
  .neg_of_isSubformula <| (isSubformula_and.mpr (Or.inr (Or.inr (isSubformula_refl ψ)))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under `dia1` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.dia1 {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (dia1 φ) r) : IsQuasiSubformula φ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <| (isSubformula_dia1.mpr (Or.inr (isSubformula_refl φ))).trans hsub
  · cases hEq

/-- Closure under `dia2` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.dia2 {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (dia2 φ) r) : IsQuasiSubformula φ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <| (isSubformula_dia2.mpr (Or.inr (isSubformula_refl φ))).trans hsub
  · cases hEq

/-- Closure under negated `dia1` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_dia1 {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (HplFormula.dia1 φ)) r) : IsQuasiSubformula (neg φ) r :=
  .neg_of_isSubformula <| (isSubformula_dia1.mpr (Or.inr (isSubformula_refl φ))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under negated `dia2` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_dia2 {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (HplFormula.dia2 φ)) r) : IsQuasiSubformula (neg φ) r :=
  .neg_of_isSubformula <| (isSubformula_dia2.mpr (Or.inr (isSubformula_refl φ))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under `at1` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.at1 {j : N₁} {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (HplFormula.at1 j φ) r) : IsQuasiSubformula φ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <| (isSubformula_at1.mpr (Or.inr (isSubformula_refl φ))).trans hsub
  · cases hEq

/-- Closure under `at2` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.at2 {b : N₂} {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (HplFormula.at2 b φ) r) : IsQuasiSubformula φ r := by
  rcases h with hsub | ⟨_, hEq, _⟩
  · exact .of_isSubformula <| (isSubformula_at2.mpr (Or.inr (isSubformula_refl φ))).trans hsub
  · cases hEq

/-- Closure under negated `at1` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_at1 {j : N₁} {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (HplFormula.at1 j φ)) r) : IsQuasiSubformula (neg φ) r :=
  .neg_of_isSubformula <| (isSubformula_at1.mpr (Or.inr (isSubformula_refl φ))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Closure under negated `at2` stripping for `HplFormula.IsQuasiSubformula`. -/
theorem IsQuasiSubformula.neg_at2 {b : N₂} {φ r : HplFormula P N₁ N₂}
    (h : IsQuasiSubformula (neg (HplFormula.at2 b φ)) r) : IsQuasiSubformula (neg φ) r :=
  .neg_of_isSubformula <| (isSubformula_at2.mpr (Or.inr (isSubformula_refl φ))).trans
    (isSubformula_of_isQuasiSubformula_neg h)

/-- Any quasi-subformula of `ψ` contains only first-dimension nominals already in `ψ`. -/
theorem IsQuasiSubformula.noms1_subset {φ ψ : HplFormula P N₁ N₂} (h : IsQuasiSubformula φ ψ) :
    φ.noms1 ⊆ ψ.noms1 := by
  rcases h with hsub | ⟨χ, rfl, hsub⟩
  · exact hsub.noms1_subset
  · simpa using hsub.noms1_subset

/-- Any quasi-subformula of `ψ` contains only second-dimension nominals already in `ψ`. -/
theorem IsQuasiSubformula.noms2_subset {φ ψ : HplFormula P N₁ N₂} (h : IsQuasiSubformula φ ψ) :
    φ.noms2 ⊆ ψ.noms2 := by
  rcases h with hsub | ⟨χ, rfl, hsub⟩
  · exact hsub.noms2_subset
  · simpa using hsub.noms2_subset

end SubformulasAndQuasiSubformulas

section BenchmarkWitnesses

/-- Benchmark witness on countable vocabularies `ℕ`: `neg (prop 0)` is a quasi-subformula of
`prop 0` without being a subformula, while `neg (neg (prop 0))` is not a quasi-subformula. -/
theorem exists_quasiSubformula_not_isSubformula :
    ∃ φ ψ χ : HplFormula ℕ ℕ ℕ,
      IsQuasiSubformula φ ψ ∧ ¬ IsSubformula φ ψ ∧ ¬ IsQuasiSubformula χ ψ := by
  refine ⟨neg (prop 0), prop 0, neg (neg (prop 0)), ?_, ?_, ?_⟩
  · exact .neg_of_isSubformula (isSubformula_refl _)
  · intro h
    simp at h
  · rintro (h | ⟨_, hEq, hsub⟩)
    · simp at h
    · cases hEq
      simp at hsub

/-- Benchmark witness for `HplFormula.IsAtQuasiSubformula`: prefix nominals may differ freely
while preserving quasi-subformula membership of the body. -/
theorem exists_isAtQuasiSubformula_ne_prefixes :
    ∃ f r : HplFormula ℕ ℕ ℕ,
      IsAtQuasiSubformula f r ∧ f.noms1 ≠ r.noms1 ∧ f.noms2 ≠ r.noms2 := by
  refine ⟨at1 1 (at2 1 (neg (prop 0))), at1 0 (at2 0 (and (prop 0) (prop 1))), ?_, ?_, ?_⟩
  · rw [isAtQuasiSubformula_at1_at2]
    exact .neg_of_isSubformula (isSubformula_and.mpr (Or.inr (Or.inl (isSubformula_refl _))))
  · intro h
    have hmem : (1 : ℕ) ∈ (at1 (1 : ℕ) (at2 (1 : ℕ) (neg (prop (0 : ℕ))))).noms1 := by simp
    rw [h] at hmem
    simp at hmem
  · intro h
    have hmem : (1 : ℕ) ∈ (at1 (1 : ℕ) (at2 (1 : ℕ) (neg (prop (0 : ℕ))))).noms2 := by simp
    rw [h] at hmem
    simp at hmem

/-- Benchmark separation for `IsNom1Lit` and `IsNom2Lit` on `HplFormula ℕ ℕ ℕ`. -/
theorem exists_isNom1Lit_and_not_isNom1Lit :
    ∃ φ₁ φ₂ ψ₁ ψ₂ : HplFormula ℕ ℕ ℕ,
      IsNom1Lit φ₁ ∧ ¬ IsNom1Lit φ₂ ∧ IsNom2Lit ψ₁ ∧ ¬ IsNom2Lit ψ₂ := by
  refine ⟨neg (nom1 0), nom2 0, neg (nom2 0), prop 0, ?_, ?_, ?_, ?_⟩ <;> simp

end BenchmarkWitnesses

end HplFormula

end Papers.arxiv_2210_09630
