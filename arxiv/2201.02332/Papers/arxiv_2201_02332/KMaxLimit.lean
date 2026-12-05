module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02332.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Limiting Value for `k`-Max `f`-Derangements and Theorem 1

This module formalizes Section 3 (`main.tex:165-191`) and Theorem 1 (`main.tex:54, 169`) of
Plantholt, Habibi, and Mussell, *On f-Derangements and Decomposing Bipartite Graphs into Paths*
(`arXiv:2201.02332v1`).

1. **Exact comparison under single-element fiber splitting** (`main.tex:173-189`):
   Given `f : α → α`, `x_r ∈ fiberFinset f y₁`, `y₂ ∉ Set.range f`, and
   `fStar := Function.update f x_r y₂`, left multiplication by `Equiv.swap y₁ y₂` establishes a
   bijection between `permFDerangements f \ permFDerangements fStar` and the subset of
   `permFDerangements fStar \ permFDerangements f` satisfying `g.symm y₂ ∉ fiberFinset f y₁`.
   The unmatched elements of `permFDerangements fStar \ permFDerangements f` are precisely those
   with `g x_r = y₁` and `g.symm y₂ ∈ (fiberFinset f y₁).erase x_r`, yielding:
   * Part `(*)` (`main.tex:174`): `numFDerangements f ≤ numFDerangements fStar`.
   * Sharp general Part `(**)`:
     `numFDerangements fStar - numFDerangements f ≤ ((fiberFinset f y₁).card - 1) * (|α| - 2)!`.
   * Exact literal Part `(**)` when `(fiberFinset f y₁).card = 2`:
     `numFDerangements fStar - numFDerangements f ≤ (|α| - 2)!`.
2. **Canonical `Fin n` formulation and Section 3 counterexamples for `r ≥ 3`**:
   The paper's Case 2 argument (`main.tex:183-184`) omits the `r - 2` unmatched configurations where
   `g(x_r) = y₁` and `g(j) = y₂` for some `j ∈ fiberFinset f y₁ \ {x₁, x_r}`. We prove explicit
   counterexamples to the literal bound `(n - 2)!` at `(n, r) = (3, 3)` (difference `2 > 1`) and
   `(n, r) = (5, 4)` (non-constant `f` with `D[f] = 24`, `D[f*] = 36`, difference `12 > 6`),
   alongside the repaired sharp bound `(r - 1) * (n - 2)!`.
3. **Iterative fiber-splitting reduction and Theorem 1** (`main.tex:54, 169`):
   Induction on `collisionExcess f := Fintype.card α - (Finset.univ.image f).card` shows that for
   every `k`-max function `f : α → α` (`1 ≤ k`),
   `numFDerangements f ≤ numDerangements |α|` and
   `numDerangements |α| - numFDerangements f ≤ (k - 1) * collisionExcess f * (|α| - 2)!`.
   Dividing by `n!` and squeezing against `numDerangements n / n! → 1 / e` establishes Theorem 1.

## Main declarations

* `Papers.«arxiv-2201.02332».swapMulEquivFDerangementsUpdate`,
  `Papers.«arxiv-2201.02332».numFDerangements_add_unmatched_eq_update`: exact comparison identity.
* `Papers.«arxiv-2201.02332».numFDerangements_le_update`,
  `Papers.«arxiv-2201.02332».numFDerangements_update_sub_le`,
  `Papers.«arxiv-2201.02332».numFDerangements_update_sub_le_of_card_two`: Section 3 Lemma on an
  arbitrary finite type `α`.
* `Papers.«arxiv-2201.02332».numFDerangements_le_update_fin`,
  `Papers.«arxiv-2201.02332».numFDerangements_update_sub_le_fin`,
  `Papers.«arxiv-2201.02332».numFDerangements_update_sub_le_fin_two`: literal `Fin n` forms.
* `Papers.«arxiv-2201.02332».section3_lemma_counterexample_three`,
  `Papers.«arxiv-2201.02332».not_section3_lemma_literal`,
  `Papers.«arxiv-2201.02332».section3_lemma_counterexample_five`: counterexamples and disproof of
  the literal `(n - 2)!` bound when `r ≥ 3`.
* `Papers.«arxiv-2201.02332».collisionExcess`,
  `Papers.«arxiv-2201.02332».numFDerangements_le_numDerangements_of_isKMax`,
  `Papers.«arxiv-2201.02332».numDerangements_sub_numFDerangements_le_of_isKMax`,
  `Papers.«arxiv-2201.02332».numDerangements_sub_numFDerangements_le_mul_card_of_isKMax`:
  quantitative reduction from `k`-max functions to permutations.
* `Papers.«arxiv-2201.02332».tendsto_fDerangementFraction_of_isKMax`,
  `Papers.«arxiv-2201.02332».tendsto_numFDerangements_div_factorial_of_isKMax`: Theorem 1.

## Source correspondence

* `main.tex` (`arXiv:2201.02332v1`), Section 1 (`L54`) and
  Section 3 (`L165-191`).

## Formalization notes

* Section 3 Lemma, part `(**)` (`main.tex:175`): the literal difference bound `(n - 2)!` holds
  for `r = 2` but fails for `r ≥ 3`; the sharp repaired bound is `(r - 1) * (n - 2)!`, which still
  yields `O(k / n)` error and proves Theorem 1 unmodified.
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2201_02332

/-! ### 1. Exact Comparison under Single-Element Fiber Splitting -/

section FiberSplitting

variable {α : Type*}

private lemma ne_of_mem_fiber_of_notMem_range [Fintype α] [DecidableEq α]
    {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) : y₁ ≠ y₂ := by
  intro hEq
  exact hy₂ ⟨x_r, (mem_fiberFinset_iff.mp hxr).trans hEq⟩

/-- A permutation in `permFDerangements f` cannot map any element of `fiberFinset f y₁` to `y₁`,
so `g.symm y₁ ∉ fiberFinset f y₁`. -/
theorem symm_notMem_fiberFinset_of_mem_permFDerangements [Fintype α] [DecidableEq α]
    {f : α → α} {y₁ : α} {g : Equiv.Perm α} (hg : g ∈ permFDerangements f) :
    g.symm y₁ ∉ fiberFinset f y₁ := by
  rw [mem_fiberFinset_iff]
  intro hEq
  exact hg (g.symm y₁) ((g.apply_symm_apply y₁).trans hEq.symm)

/-- When `g x_r` avoids both `y₁ = f x_r` and `y₂`, membership in `permFDerangements` is unchanged
by updating `f` at `x_r` to `y₂`. -/
theorem mem_permFDerangements_update_iff_of_ne [DecidableEq α]
    {f : α → α} {y₁ y₂ x_r : α} (hfx : f x_r = y₁) {g : Equiv.Perm α}
    (hg₁ : g x_r ≠ y₁) (hg₂ : g x_r ≠ y₂) :
    g ∈ permFDerangements (Function.update f x_r y₂) ↔ g ∈ permFDerangements f := by
  simp only [mem_permFDerangements_iff]
  constructor
  · intro hg x
    by_cases hx : x = x_r
    · subst hx; simpa [hfx] using hg₁
    · simpa [Function.update_of_ne hx] using hg x
  · intro hg x
    by_cases hx : x = x_r
    · subst hx; simpa using hg₂
    · simpa [Function.update_of_ne hx] using hg x

/-- An `f`-derangement fails to be a `(Function.update f x_r y₂)`-derangement if and only if
`g x_r = y₂`. -/
theorem mem_sdiff_permFDerangements_update_iff [DecidableEq α]
    {f : α → α} {y₂ x_r : α} {g : Equiv.Perm α} :
    g ∈ permFDerangements f \ permFDerangements (Function.update f x_r y₂) ↔
      g ∈ permFDerangements f ∧ g x_r = y₂ := by
  simp only [Set.mem_sdiff, mem_permFDerangements_iff, not_forall, not_not]
  constructor
  · rintro ⟨hg, ⟨x, hgx⟩⟩
    refine ⟨hg, ?_⟩
    by_cases hx : x = x_r
    · subst hx; simpa using hgx
    · rw [Function.update_of_ne hx] at hgx
      exact absurd hgx (hg x)
  · rintro ⟨hg, hgx⟩
    exact ⟨hg, x_r, by simpa using hgx⟩

/-- A `(Function.update f x_r y₂)`-derangement fails to be an `f`-derangement if and only if
`g x_r = f x_r`. -/
theorem mem_sdiff_permFDerangements_update_rev_iff [DecidableEq α]
    {f : α → α} {y₁ y₂ x_r : α} (hfx : f x_r = y₁) {g : Equiv.Perm α} :
    g ∈ permFDerangements (Function.update f x_r y₂) \ permFDerangements f ↔
      g ∈ permFDerangements (Function.update f x_r y₂) ∧ g x_r = y₁ := by
  simp only [Set.mem_sdiff, mem_permFDerangements_iff, not_forall, not_not]
  constructor
  · rintro ⟨hg, ⟨x, hgx⟩⟩
    refine ⟨hg, ?_⟩
    by_cases hx : x = x_r
    · subst hx; exact hgx.trans hfx
    · have hEq : g x = Function.update f x_r y₂ x := by rwa [Function.update_of_ne hx]
      exact absurd hEq (hg x)
  · rintro ⟨hg, hgx⟩
    exact ⟨hg, x_r, hgx.trans hfx.symm⟩

variable [Fintype α] [DecidableEq α]

/-- Left multiplication by `Equiv.swap y₁ y₂` restricts to a bijection from
`{g ∈ permFDerangements f | g x_r = y₂}` onto
`{g ∈ permFDerangements (Function.update f x_r y₂) | g x_r = y₁ ∧ g.symm y₂ ∉ fiberFinset f y₁}`. -/
def swapMulEquivFDerangementsUpdate {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) :
    {g : Equiv.Perm α // g ∈ permFDerangements f ∧ g x_r = y₂} ≃
      {g : Equiv.Perm α // g ∈ permFDerangements (Function.update f x_r y₂) ∧
        g x_r = y₁ ∧ g.symm y₂ ∉ fiberFinset f y₁} :=
  have hy₁₂ : y₁ ≠ y₂ := ne_of_mem_fiber_of_notMem_range hxr hy₂
  have hfxr : f x_r = y₁ := mem_fiberFinset_iff.mp hxr
  { toFun := fun g ↦
      ⟨Equiv.swap y₁ y₂ * g.1, by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          rw [Equiv.Perm.mul_apply]
          by_cases hx : x = x_r
          · subst hx
            rw [g.2.2, Equiv.swap_apply_right, Function.update_self]
            exact hy₁₂
          · rw [Function.update_of_ne hx]
            have hfx₂ : f x ≠ y₂ := fun h ↦ hy₂ ⟨x, h⟩
            by_cases hgy₁ : g.1 x = y₁
            · rw [hgy₁, Equiv.swap_apply_left]
              exact hfx₂.symm
            · have hgy₂ : g.1 x ≠ y₂ := fun h ↦ hx (g.1.injective (h.trans g.2.2.symm))
              rw [Equiv.swap_apply_of_ne_of_ne hgy₁ hgy₂]
              exact g.2.1 x
        · rw [Equiv.Perm.mul_apply, g.2.2, Equiv.swap_apply_right]
        · have hsymm : (Equiv.swap y₁ y₂ * g.1).symm y₂ = g.1.symm y₁ := by
            apply (Equiv.swap y₁ y₂ * g.1).injective
            rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, g.1.apply_symm_apply,
              Equiv.swap_apply_left]
          rw [hsymm]
          exact symm_notMem_fiberFinset_of_mem_permFDerangements g.2.1⟩
    invFun := fun g ↦
      ⟨Equiv.swap y₁ y₂ * g.1, by
        refine ⟨?_, ?_⟩
        · intro x
          rw [Equiv.Perm.mul_apply]
          by_cases hx : x = x_r
          · subst hx
            rw [g.2.2.1, Equiv.swap_apply_left, hfxr]
            exact hy₁₂.symm
          · by_cases hgy₂ : g.1 x = y₂
            · rw [hgy₂, Equiv.swap_apply_right]
              have hxeq : x = g.1.symm y₂ := (Equiv.eq_symm_apply g.1).mpr hgy₂
              rw [hxeq]
              intro hEq
              exact g.2.2.2 (mem_fiberFinset_iff.mpr hEq.symm)
            · have hgy₁ : g.1 x ≠ y₁ := fun h ↦ hx (g.1.injective (h.trans g.2.2.1.symm))
              rw [Equiv.swap_apply_of_ne_of_ne hgy₁ hgy₂]
              simpa [Function.update_of_ne hx] using g.2.1 x
        · rw [Equiv.Perm.mul_apply, g.2.2.1, Equiv.swap_apply_left]⟩
    left_inv := fun g ↦ Subtype.ext (by
      dsimp only
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
    right_inv := fun g ↦ Subtype.ext (by
      dsimp only
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]) }

/-- Application formula for `swapMulEquivFDerangementsUpdate`. -/
@[simp]
theorem swapMulEquivFDerangementsUpdate_apply {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f)
    (g : {g : Equiv.Perm α // g ∈ permFDerangements f ∧ g x_r = y₂}) :
    (swapMulEquivFDerangementsUpdate hxr hy₂ g).1 = Equiv.swap y₁ y₂ * g.1 := by
  rfl

/-- Inverse application formula for `swapMulEquivFDerangementsUpdate`. -/
@[simp]
theorem swapMulEquivFDerangementsUpdate_symm_apply {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f)
    (g : {g : Equiv.Perm α // g ∈ permFDerangements (Function.update f x_r y₂) ∧
      g x_r = y₁ ∧ g.symm y₂ ∉ fiberFinset f y₁}) :
    ((swapMulEquivFDerangementsUpdate hxr hy₂).symm g).1 = Equiv.swap y₁ y₂ * g.1 := by
  rfl

/-- Exact cardinality comparison between `numFDerangements f` and
`numFDerangements (Function.update f x_r y₂)`: the increase is the number of
`(Function.update f x_r y₂)`-derangements `g` satisfying `g x_r = y₁` and
`g.symm y₂ ∈ (fiberFinset f y₁).erase x_r`. -/
theorem numFDerangements_add_unmatched_eq_update {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) :
    numFDerangements f +
        Fintype.card {g : Equiv.Perm α //
          g ∈ permFDerangements (Function.update f x_r y₂) ∧
            g x_r = y₁ ∧ g.symm y₂ ∈ (fiberFinset f y₁).erase x_r} =
      numFDerangements (Function.update f x_r y₂) := by
  have hy₁₂ : y₁ ≠ y₂ := ne_of_mem_fiber_of_notMem_range hxr hy₂
  have hfxr : f x_r = y₁ := mem_fiberFinset_iff.mp hxr
  let A : Finset (Equiv.Perm α) := Finset.univ.filter (fun g ↦ g ∈ permFDerangements f)
  let B : Finset (Equiv.Perm α) :=
    Finset.univ.filter (fun g ↦ g ∈ permFDerangements (Function.update f x_r y₂))
  have hAcard : A.card = numFDerangements f := by
    rw [numFDerangements_eq_card_filter]; rfl
  have hBcard : B.card = numFDerangements (Function.update f x_r y₂) := by
    rw [numFDerangements_eq_card_filter]; rfl
  have hAsplit : (A ∩ B).card + (A \ B).card = A.card := Finset.card_inter_add_card_sdiff A B
  have hBsplit : (B ∩ A).card + (B \ A).card = B.card := Finset.card_inter_add_card_sdiff B A
  let Bmatched : Finset (Equiv.Perm α) :=
    (B \ A).filter (fun g ↦ g.symm y₂ ∉ fiberFinset f y₁)
  let Bunmatched : Finset (Equiv.Perm α) :=
    (B \ A).filter (fun g ↦ g.symm y₂ ∈ fiberFinset f y₁)
  have hBA_split : Bmatched.card + Bunmatched.card = (B \ A).card := by
    have hdisj : Disjoint Bmatched Bunmatched :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁ h₂
    have hunion : Bmatched ∪ Bunmatched = B \ A := by
      ext g
      simp only [Bmatched, Bunmatched, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAB_eq : (A \ B).card =
      Fintype.card {g : Equiv.Perm α // g ∈ permFDerangements f ∧ g x_r = y₂} := by
    rw [← Fintype.card_coe (A \ B)]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
    have hmem : g ∈ A \ B ↔
        g ∈ permFDerangements f \ permFDerangements (Function.update f x_r y₂) := by
      simp [A, B, Finset.mem_sdiff]
    exact hmem.trans mem_sdiff_permFDerangements_update_iff
  have hBm_eq : Bmatched.card =
      Fintype.card {g : Equiv.Perm α // g ∈ permFDerangements (Function.update f x_r y₂) ∧
        g x_r = y₁ ∧ g.symm y₂ ∉ fiberFinset f y₁} := by
    rw [← Fintype.card_coe Bmatched]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
    have hmem : g ∈ B \ A ↔
        g ∈ permFDerangements (Function.update f x_r y₂) \ permFDerangements f := by
      simp [A, B, Finset.mem_sdiff]
    simp only [Bmatched, Finset.mem_filter, hmem,
      mem_sdiff_permFDerangements_update_rev_iff hfxr, and_assoc]
  have hBu_eq : Bunmatched.card =
      Fintype.card {g : Equiv.Perm α // g ∈ permFDerangements (Function.update f x_r y₂) ∧
        g x_r = y₁ ∧ g.symm y₂ ∈ (fiberFinset f y₁).erase x_r} := by
    rw [← Fintype.card_coe Bunmatched]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
    have hmem : g ∈ B \ A ↔
        g ∈ permFDerangements (Function.update f x_r y₂) \ permFDerangements f := by
      simp [A, B, Finset.mem_sdiff]
    simp only [Bunmatched, Finset.mem_filter, hmem,
      mem_sdiff_permFDerangements_update_rev_iff hfxr, Finset.mem_erase, and_assoc]
    constructor
    · rintro ⟨hg, hgx, hfib⟩
      refine ⟨hg, hgx, ?_, hfib⟩
      intro hEq
      have hy : y₂ = y₁ := by
        calc y₂ = g (g.symm y₂) := (g.apply_symm_apply y₂).symm
          _ = g x_r := by rw [hEq]
          _ = y₁ := hgx
      exact hy₁₂ hy.symm
    · rintro ⟨hg, hgx, _, hfib⟩
      exact ⟨hg, hgx, hfib⟩
  have hmatch : (A \ B).card = Bmatched.card := by
    rw [hAB_eq, hBm_eq]
    exact Fintype.card_congr (swapMulEquivFDerangementsUpdate hxr hy₂)
  rw [Finset.inter_comm] at hBsplit
  omega

/-- Section 3 Lemma, part `(*)`: moving one element `x_r` of a fiber `f⁻¹(y₁)` to an unused
value `y₂ ∉ Set.range f` cannot decrease the number of `f`-derangements. -/
theorem numFDerangements_le_update {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) :
    numFDerangements f ≤ numFDerangements (Function.update f x_r y₂) := by
  have h := numFDerangements_add_unmatched_eq_update hxr hy₂
  omega

private lemma card_subtype_ne_single (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  let e : {x : α // x ≠ a} ≃ ({a}ᶜ : Finset α) :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2]⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Finset.mem_compl, Finset.mem_singleton] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl, Finset.card_singleton]

private lemma card_subtype_ne_two {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  let e : {x : α // x ≠ a ∧ x ≠ b} ≃ ({a, b}ᶜ : Finset α) :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2.1, x.2.2]⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl, Finset.card_pair hab]

/-- The number of permutations `g : Equiv.Perm α` sending a fixed element `x₁` to `y₁` equals
`(|α| - 1)!`. -/
theorem card_perm_apply_eq (x₁ y₁ : α) :
    Fintype.card {g : Equiv.Perm α // g x₁ = y₁} = (Fintype.card α - 1).factorial := by
  let e : {g : Equiv.Perm α // g x₁ = y₁} ≃ ({x : α // x ≠ x₁} ≃ {y : α // y ≠ y₁}) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g.1 x.1, fun hy ↦ x.2 (g.1.injective (hy.trans g.2.symm))⟩
          invFun := fun y ↦ ⟨g.1.symm y.1, fun hx ↦ y.2 (by
            calc y.1 = g.1 (g.1.symm y.1) := (g.1.apply_symm_apply y.1).symm
              _ = g.1 x₁ := by rw [hx]
              _ = y₁ := g.2)⟩
          left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (g.1.apply_symm_apply y.1) }
      invFun := fun h ↦
        ⟨{ toFun := fun x ↦ if hx : x = x₁ then y₁ else (h ⟨x, hx⟩).1
           invFun := fun y ↦ if hy : y = y₁ then x₁ else (h.symm ⟨y, hy⟩).1
           left_inv := fun x ↦ by
             by_cases hx : x = x₁
             · subst hx; simp
             · simp [hx, (h ⟨x, hx⟩).2]
           right_inv := fun y ↦ by
             by_cases hy : y = y₁
             · subst hy; simp
             · simp [hy, (h.symm ⟨y, hy⟩).2] },
          by simp⟩
      left_inv := fun g ↦ by
        ext x
        by_cases hx : x = x₁
        · subst hx; simp [g.2]
        · simp [hx]
      right_inv := fun h ↦ by
        ext x
        simp [x.2] }
  rw [Fintype.card_congr e]
  let e₁ : {x : α // x ≠ x₁} ≃ Fin (Fintype.card α - 1) :=
    Fintype.equivFinOfCardEq (card_subtype_ne_single x₁)
  let e₂ : {y : α // y ≠ y₁} ≃ Fin (Fintype.card α - 1) :=
    Fintype.equivFinOfCardEq (card_subtype_ne_single y₁)
  rw [Fintype.card_congr (Equiv.equivCongr e₁ e₂), Fintype.card_perm, Fintype.card_fin]

/-- For distinct `x₁ ≠ x₂` and distinct `y₁ ≠ y₂`, the number of permutations `g : Equiv.Perm α`
satisfying `g x₁ = y₁` and `g x₂ = y₂` equals `(|α| - 2)!`. -/
theorem card_perm_apply_eq_pair {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    Fintype.card {g : Equiv.Perm α // g x₁ = y₁ ∧ g x₂ = y₂} =
      (Fintype.card α - 2).factorial := by
  let e : {g : Equiv.Perm α // g x₁ = y₁ ∧ g x₂ = y₂} ≃
      ({x : α // x ≠ x₁ ∧ x ≠ x₂} ≃ {y : α // y ≠ y₁ ∧ y ≠ y₂}) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g.1 x.1,
            fun h₁ ↦ x.2.1 (g.1.injective (h₁.trans g.2.1.symm)),
            fun h₂ ↦ x.2.2 (g.1.injective (h₂.trans g.2.2.symm))⟩
          invFun := fun y ↦ ⟨g.1.symm y.1,
            fun h₁ ↦ y.2.1 (by
              calc y.1 = g.1 (g.1.symm y.1) := (g.1.apply_symm_apply y.1).symm
                _ = g.1 x₁ := by rw [h₁]
                _ = y₁ := g.2.1),
            fun h₂ ↦ y.2.2 (by
              calc y.1 = g.1 (g.1.symm y.1) := (g.1.apply_symm_apply y.1).symm
                _ = g.1 x₂ := by rw [h₂]
                _ = y₂ := g.2.2)⟩
          left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (g.1.apply_symm_apply y.1) }
      invFun := fun h ↦
        ⟨{ toFun := fun x ↦
             if hx₁ : x = x₁ then y₁ else if hx₂ : x = x₂ then y₂ else (h ⟨x, hx₁, hx₂⟩).1
           invFun := fun y ↦
             if hy₁ : y = y₁ then x₁ else if hy₂ : y = y₂ then x₂ else (h.symm ⟨y, hy₁, hy₂⟩).1
           left_inv := fun x ↦ by
             by_cases hx₁ : x = x₁
             · subst hx₁; simp
             · by_cases hx₂ : x = x₂
               · subst hx₂; simp [hx₁, hy.symm]
               · simp [hx₁, hx₂, (h ⟨x, hx₁, hx₂⟩).2.1, (h ⟨x, hx₁, hx₂⟩).2.2]
           right_inv := fun y ↦ by
             by_cases hy₁ : y = y₁
             · subst hy₁; simp
             · by_cases hy₂ : y = y₂
               · subst hy₂; simp [hy₁, hx.symm]
               · simp [hy₁, hy₂, (h.symm ⟨y, hy₁, hy₂⟩).2.1, (h.symm ⟨y, hy₁, hy₂⟩).2.2] },
          by simp, by simp [hx.symm]⟩
      left_inv := fun g ↦ by
        ext x
        by_cases hx₁ : x = x₁
        · subst hx₁; simp [g.2.1]
        · by_cases hx₂ : x = x₂
          · subst hx₂; simp [hx₁, g.2.2]
          · simp [hx₁, hx₂]
      right_inv := fun h ↦ by
        ext x
        simp [x.2.1, x.2.2] }
  rw [Fintype.card_congr e]
  let e₁ : {x : α // x ≠ x₁ ∧ x ≠ x₂} ≃ Fin (Fintype.card α - 2) :=
    Fintype.equivFinOfCardEq (card_subtype_ne_two hx)
  let e₂ : {y : α // y ≠ y₁ ∧ y ≠ y₂} ≃ Fin (Fintype.card α - 2) :=
    Fintype.equivFinOfCardEq (card_subtype_ne_two hy)
  rw [Fintype.card_congr (Equiv.equivCongr e₁ e₂), Fintype.card_perm, Fintype.card_fin]

/-- For each element `x₁ ∈ (fiberFinset f y₁).erase x_r`, the number of
`(Function.update f x_r y₂)`-derangements sending `x_r ↦ y₁` and `x₁ ↦ y₂` is at most
`(|α| - 2)!`. -/
theorem card_fDerangements_update_case3_le {f : α → α} {y₁ y₂ x_r x₁ : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hx₁ : x₁ ∈ (fiberFinset f y₁).erase x_r)
    (hy₂ : y₂ ∉ Set.range f) :
    Fintype.card {g : Equiv.Perm α //
      g ∈ permFDerangements (Function.update f x_r y₂) ∧ g x_r = y₁ ∧ g x₁ = y₂} ≤
      (Fintype.card α - 2).factorial := by
  have hy₁₂ : y₁ ≠ y₂ := ne_of_mem_fiber_of_notMem_range hxr hy₂
  have hne : x_r ≠ x₁ := (Finset.mem_erase.mp hx₁).1.symm
  rw [← card_perm_apply_eq_pair hne hy₁₂]
  refine Fintype.card_le_of_injective (fun g ↦ ⟨g.1, g.2.2.1, g.2.2.2⟩) ?_
  intro g₁ g₂ hEq
  exact Subtype.ext (Subtype.mk.inj hEq)

/-- Repaired sharp bound for Section 3 Lemma, part `(**)`: updating one element `x_r` of a fiber
`f⁻¹(y₁)` to an unused value `y₂ ∉ Set.range f` increases the number of `f`-derangements by at
most `(|f⁻¹(y₁)| - 1) * (|α| - 2)!`. -/
theorem numFDerangements_update_sub_le {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) :
    numFDerangements (Function.update f x_r y₂) - numFDerangements f ≤
      ((fiberFinset f y₁).card - 1) * (Fintype.card α - 2).factorial := by
  have hExact := numFDerangements_add_unmatched_eq_update hxr hy₂
  have hSub : numFDerangements (Function.update f x_r y₂) - numFDerangements f =
      Fintype.card {g : Equiv.Perm α //
        g ∈ permFDerangements (Function.update f x_r y₂) ∧
          g x_r = y₁ ∧ g.symm y₂ ∈ (fiberFinset f y₁).erase x_r} := by
    omega
  rw [hSub]
  let S : Finset (Equiv.Perm α) := Finset.univ.filter fun g ↦
    g ∈ permFDerangements (Function.update f x_r y₂) ∧
      g x_r = y₁ ∧ g.symm y₂ ∈ (fiberFinset f y₁).erase x_r
  let T : α → Finset (Equiv.Perm α) := fun x₁ ↦ Finset.univ.filter fun g ↦
    g ∈ permFDerangements (Function.update f x_r y₂) ∧ g x_r = y₁ ∧ g x₁ = y₂
  have hS_eq : Fintype.card {g : Equiv.Perm α //
      g ∈ permFDerangements (Function.update f x_r y₂) ∧
        g x_r = y₁ ∧ g.symm y₂ ∈ (fiberFinset f y₁).erase x_r} = S.card := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [S])
  have hS_sub : S ⊆ ((fiberFinset f y₁).erase x_r).biUnion T := by
    intro g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [Finset.mem_biUnion]
    exact ⟨g.symm y₂, hg.2.2, by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hg.1, hg.2.1, g.apply_symm_apply y₂⟩⟩
  rw [hS_eq]
  calc S.card
      ≤ (((fiberFinset f y₁).erase x_r).biUnion T).card := Finset.card_le_card hS_sub
    _ ≤ ∑ x₁ ∈ (fiberFinset f y₁).erase x_r, (T x₁).card := Finset.card_biUnion_le
    _ ≤ ∑ _x₁ ∈ (fiberFinset f y₁).erase x_r, (Fintype.card α - 2).factorial := by
        refine Finset.sum_le_sum fun x₁ hx₁ ↦ ?_
        have hT : (T x₁).card = Fintype.card {g : Equiv.Perm α //
            g ∈ permFDerangements (Function.update f x_r y₂) ∧ g x_r = y₁ ∧ g x₁ = y₂} := by
          rw [← Fintype.card_coe (T x₁)]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [T])
        rw [hT]
        exact card_fDerangements_update_case3_le hxr hx₁ hy₂
    _ = ((fiberFinset f y₁).erase x_r).card * (Fintype.card α - 2).factorial := by
        simp [Finset.sum_const]
    _ = ((fiberFinset f y₁).card - 1) * (Fintype.card α - 2).factorial := by
        rw [Finset.card_erase_of_mem hxr]

/-- Exact literal bound `(n - 2)!` for Section 3 Lemma, part `(**)` in the case `r = 2`. -/
theorem numFDerangements_update_sub_le_of_card_two {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hcard : (fiberFinset f y₁).card = 2)
    (hy₂ : y₂ ∉ Set.range f) :
    numFDerangements (Function.update f x_r y₂) - numFDerangements f ≤
      (Fintype.card α - 2).factorial := by
  have h := numFDerangements_update_sub_le hxr hy₂
  rw [hcard] at h
  simpa using h

end FiberSplitting

/-! ### 2. Canonical `Fin n` Formulation and Counterexamples for `r ≥ 3` -/

section CanonicalFinAndCounterexamples

private lemma fiberFinset_fin_lt_card {n r : ℕ} (hrn : r ≤ n) {y₀ : Fin n}
    {f : Fin n → Fin n} (hf : ∀ i : Fin n, f i = y₀ ↔ i.1 < r) :
    (fiberFinset f y₀).card = r := by
  have hEq : fiberFinset f y₀ =
      Finset.univ.map ⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩ := by
    ext i
    simp only [mem_fiberFinset_iff, hf, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩; exact hj
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Canonical `Fin n` form of Section 3 Lemma, part `(*)`: if `f : Fin n → Fin n` maps
`{0, ..., r - 1}` (and no other elements) to `0`, misses `1`, and `f*` updates `r - 1` to `1`,
then `numFDerangements f ≤ numFDerangements f*`. -/
theorem numFDerangements_le_update_fin {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n)
    {f : Fin n → Fin n} (hf0 : ∀ i : Fin n, f i = ⟨0, by omega⟩ ↔ i.1 < r)
    (hf1 : (⟨1, by omega⟩ : Fin n) ∉ Set.range f) :
    numFDerangements f ≤
      numFDerangements (Function.update f ⟨r - 1, by omega⟩ ⟨1, by omega⟩) := by
  have hxr : (⟨r - 1, by omega⟩ : Fin n) ∈ fiberFinset f ⟨0, by omega⟩ := by
    rw [mem_fiberFinset_iff, hf0]; dsimp only; omega
  exact numFDerangements_le_update hxr hf1

/-- Canonical `Fin n` form of the repaired sharp bound for Section 3 Lemma, part `(**)`:
`numFDerangements f* - numFDerangements f ≤ (r - 1) * (n - 2)!` for all `2 ≤ r ≤ n`. -/
theorem numFDerangements_update_sub_le_fin {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n)
    {f : Fin n → Fin n} (hf0 : ∀ i : Fin n, f i = ⟨0, by omega⟩ ↔ i.1 < r)
    (hf1 : (⟨1, by omega⟩ : Fin n) ∉ Set.range f) :
    numFDerangements (Function.update f ⟨r - 1, by omega⟩ ⟨1, by omega⟩) - numFDerangements f ≤
      (r - 1) * (n - 2).factorial := by
  have hxr : (⟨r - 1, by omega⟩ : Fin n) ∈ fiberFinset f ⟨0, by omega⟩ := by
    rw [mem_fiberFinset_iff, hf0]; dsimp only; omega
  have h := numFDerangements_update_sub_le hxr hf1
  rw [fiberFinset_fin_lt_card hrn hf0, Fintype.card_fin] at h
  exact h

/-- Canonical `Fin n` form of Section 3 Lemma, part `(**)` in the case `r = 2`:
`numFDerangements f* - numFDerangements f ≤ (n - 2)!`. -/
theorem numFDerangements_update_sub_le_fin_two {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Fin n} (hf0 : ∀ i : Fin n, f i = ⟨0, by omega⟩ ↔ i.1 < 2)
    (hf1 : (⟨1, by omega⟩ : Fin n) ∉ Set.range f) :
    numFDerangements (Function.update f ⟨1, by omega⟩ ⟨1, by omega⟩) - numFDerangements f ≤
      (n - 2).factorial := by
  have h := numFDerangements_update_sub_le_fin (n := n) (r := 2) le_rfl hn hf0 hf1
  simpa using h

/-- Counterexample function at `n = 3, r = 3`: constant map `0` on `Fin 3`. -/
def counterexample3Fun : Fin 3 → Fin 3 := fun _ ↦ 0

/-- Updated function at `n = 3, r = 3`: `Function.update counterexample3Fun 2 1`. -/
def counterexample3Update : Fin 3 → Fin 3 := Function.update counterexample3Fun 2 1

/-- Definitional expansion of `counterexample3Fun`. -/
theorem counterexample3Fun_def : counterexample3Fun = fun _ : Fin 3 ↦ (0 : Fin 3) := by rfl

/-- Definitional expansion of `counterexample3Update`. -/
theorem counterexample3Update_def :
    counterexample3Update = Function.update counterexample3Fun 2 1 := by rfl

/-- Counterexample at `n = 3, r = 3` refuting the literal bound `D[f*] - D[f] ≤ (n - 2)!`:
`counterexample3Fun` satisfies all hypotheses of the Section 3 Lemma with `r = 3`, has
`D[f] = 0` and `D[f*] = 2`, so `D[f*] - D[f] = 2 > 1 = (3 - 2)!`. -/
theorem section3_lemma_counterexample_three :
    (∀ i : Fin 3, counterexample3Fun i = 0 ↔ i.1 < 3) ∧
      ((1 : Fin 3) ∉ Set.range counterexample3Fun) ∧
      numFDerangements counterexample3Fun = 0 ∧
      numFDerangements counterexample3Update = 2 ∧
      (3 - 2).factorial <
        numFDerangements counterexample3Update - numFDerangements counterexample3Fun := by
  have hf0 : ∀ i : Fin 3, counterexample3Fun i = 0 ↔ i.1 < 3 := by
    intro i; simp [counterexample3Fun_def, i.2]
  have hf1 : (1 : Fin 3) ∉ Set.range counterexample3Fun := by
    rintro ⟨i, hi⟩
    rw [counterexample3Fun_def] at hi
    have h01 : (0 : Fin 3) = 1 := hi
    exact absurd h01 (by decide)
  have hD : numFDerangements counterexample3Fun = 0 := by
    rw [counterexample3Fun_def, numFDerangements_const]
  have hDstar : numFDerangements counterexample3Update = 2 := by
    rw [counterexample3Update_def, counterexample3Fun_def,
      numFDerangements_update_const (by decide : (0 : Fin 3) ≠ 1), Fintype.card_fin]
    decide
  refine ⟨hf0, hf1, hD, hDstar, ?_⟩
  rw [hD, hDstar]
  decide

/-- Disproof of the literal universal difference bound `D[f*] - D[f] ≤ (n - 2)!` in the Section 3
Lemma (`main.tex:173-175`): it fails for `r ≥ 3` (for example at `(n, r) = (3, 3)`). -/
theorem not_section3_lemma_literal :
    ¬ ∀ (n r : ℕ) (hr2 : 2 ≤ r) (hrn : r ≤ n) (f : Fin n → Fin n),
        (∀ i : Fin n, f i = ⟨0, by omega⟩ ↔ i.1 < r) →
        ((⟨1, by omega⟩ : Fin n) ∉ Set.range f) →
        numFDerangements (Function.update f ⟨r - 1, by omega⟩ ⟨1, by omega⟩) -
          numFDerangements f ≤ (n - 2).factorial := by
  intro h
  have ⟨hf0, hf1, _, _, hgt⟩ := section3_lemma_counterexample_three
  have hle := h 3 3 (by decide) (by decide) counterexample3Fun hf0 hf1
  change numFDerangements (Function.update counterexample3Fun 2 1) -
    numFDerangements counterexample3Fun ≤ (3 - 2).factorial at hle
  rw [← counterexample3Update_def] at hle
  omega

/-- Non-constant counterexample function at `n = 5, r = 4`: maps `0, 1, 2, 3 ↦ 0` and `4 ↦ 2`. -/
def counterexample5Fun : Fin 5 → Fin 5 := Function.update (fun _ ↦ 0) 4 2

/-- Updated function at `n = 5, r = 4`: `Function.update counterexample5Fun 3 1`. -/
def counterexample5Update : Fin 5 → Fin 5 := Function.update counterexample5Fun 3 1

/-- Definitional expansion of `counterexample5Fun`. -/
theorem counterexample5Fun_def :
    counterexample5Fun = Function.update (fun _ : Fin 5 ↦ (0 : Fin 5)) 4 2 := by rfl

/-- Definitional expansion of `counterexample5Update`. -/
theorem counterexample5Update_def :
    counterexample5Update = Function.update counterexample5Fun 3 1 := by rfl

private lemma card_perm_apply_eq_and_ne {α : Type*} [Fintype α] [DecidableEq α]
    {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    Fintype.card {g : Equiv.Perm α // g x₁ = y₁ ∧ g x₂ ≠ y₂} =
      (Fintype.card α - 1).factorial - (Fintype.card α - 2).factorial := by
  let S : Finset (Equiv.Perm α) := Finset.univ.filter (fun g ↦ g x₁ = y₁)
  let S₁ : Finset (Equiv.Perm α) := S.filter (fun g ↦ g x₂ = y₂)
  let S₂ : Finset (Equiv.Perm α) := S.filter (fun g ↦ g x₂ ≠ y₂)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : S₁ ∪ S₂ = S := by
    ext g; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS : S.card = (Fintype.card α - 1).factorial := by
    rw [← card_perm_apply_eq x₁ y₁, ← Fintype.card_coe S]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [S])
  have hS₁ : S₁.card = (Fintype.card α - 2).factorial := by
    rw [← card_perm_apply_eq_pair hx hy, ← Fintype.card_coe S₁]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [S₁, S])
  have hS₂ : S₂.card = Fintype.card {g : Equiv.Perm α // g x₁ = y₁ ∧ g x₂ ≠ y₂} := by
    rw [← Fintype.card_coe S₂]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [S₂, S])
  omega

/-- Non-constant counterexample at `n = 5, r = 4` with `D[f] = 24 > 0`: `counterexample5Fun`
satisfies all hypotheses of the Section 3 Lemma with `r = 4`, has `D[f] = 24` and `D[f*] = 36`,
so `D[f*] - D[f] = 12 > 6 = (5 - 2)!` while satisfying the repaired bound `12 ≤ 3 * (5 - 2)!`. -/
theorem section3_lemma_counterexample_five :
    (∀ i : Fin 5, counterexample5Fun i = 0 ↔ i.1 < 4) ∧
      ((1 : Fin 5) ∉ Set.range counterexample5Fun) ∧
      numFDerangements counterexample5Fun = 24 ∧
      numFDerangements counterexample5Update = 36 ∧
      (5 - 2).factorial <
        numFDerangements counterexample5Update - numFDerangements counterexample5Fun ∧
      numFDerangements counterexample5Update - numFDerangements counterexample5Fun ≤
        (4 - 1) * (5 - 2).factorial := by
  have hf0 : ∀ i : Fin 5, counterexample5Fun i = 0 ↔ i.1 < 4 := by
    intro i
    rw [counterexample5Fun_def]
    fin_cases i <;> decide
  have hf1 : (1 : Fin 5) ∉ Set.range counterexample5Fun := by
    rintro ⟨i, hi⟩
    rw [counterexample5Fun_def] at hi
    fin_cases i <;> exact absurd hi (by decide)
  have hD : numFDerangements counterexample5Fun = 24 := by
    rw [counterexample5Fun_def, numFDerangements_update_const (by decide : (0 : Fin 5) ≠ 2),
      Fintype.card_fin]
    decide
  have hDstar : numFDerangements counterexample5Update = 36 := by
    have hmem : ∀ g : Equiv.Perm (Fin 5), g ∈ permFDerangements counterexample5Update ↔
        (g 3 = 0 ∧ g 4 ≠ 2) ∨ (g 4 = 0 ∧ g 3 ≠ 1) := by
      intro g
      rw [mem_permFDerangements_iff]
      constructor
      · intro hg
        have hsymm : g.symm 0 = 3 ∨ g.symm 0 = 4 := by
          have hne : counterexample5Update (g.symm 0) ≠ 0 := by
            have := hg (g.symm 0)
            rwa [g.apply_symm_apply, ne_comm] at this
          rw [counterexample5Update_def, counterexample5Fun_def] at hne
          generalize hidx : g.symm 0 = i at hne ⊢
          fin_cases i
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hsymm with h3 | h4
        · left
          refine ⟨by rw [← h3, g.apply_symm_apply], ?_⟩
          simpa [counterexample5Update_def, counterexample5Fun_def] using hg 4
        · right
          refine ⟨by rw [← h4, g.apply_symm_apply], ?_⟩
          simpa [counterexample5Update_def, counterexample5Fun_def] using hg 3
      · intro h x
        rw [counterexample5Update_def, counterexample5Fun_def]
        rcases h with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · fin_cases x
          · exact fun h0 ↦ absurd (g.injective (h0.trans h3.symm)) (by decide)
          · exact fun h0 ↦ absurd (g.injective (h0.trans h3.symm)) (by decide)
          · exact fun h0 ↦ absurd (g.injective (h0.trans h3.symm)) (by decide)
          · simp [h3]
          · simpa using h4
        · fin_cases x
          · exact fun h0 ↦ absurd (g.injective (h0.trans h4.symm)) (by decide)
          · exact fun h0 ↦ absurd (g.injective (h0.trans h4.symm)) (by decide)
          · exact fun h0 ↦ absurd (g.injective (h0.trans h4.symm)) (by decide)
          · simpa using h3
          · simp [h4]
    let P₁ : Finset (Equiv.Perm (Fin 5)) := Finset.univ.filter (fun g ↦ g 3 = 0 ∧ g 4 ≠ 2)
    let P₂ : Finset (Equiv.Perm (Fin 5)) := Finset.univ.filter (fun g ↦ g 4 = 0 ∧ g 3 ≠ 1)
    have hdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_filter]
      intro g _ h₁ h₂
      exact absurd (g.injective (h₁.1.trans h₂.1.symm)) (by decide)
    have hP₁ : P₁.card = 18 := by
      rw [← Fintype.card_coe P₁]
      have hcard := card_perm_apply_eq_and_ne (α := Fin 5)
        (by decide : (3 : Fin 5) ≠ 4) (by decide : (0 : Fin 5) ≠ 2)
      rw [Fintype.card_fin] at hcard
      have hcongr : Fintype.card P₁ =
          Fintype.card {g : Equiv.Perm (Fin 5) // g 3 = 0 ∧ g 4 ≠ 2} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [P₁])
      rw [hcongr, hcard]
      decide
    have hP₂ : P₂.card = 18 := by
      rw [← Fintype.card_coe P₂]
      have hcard := card_perm_apply_eq_and_ne (α := Fin 5)
        (by decide : (4 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 1)
      rw [Fintype.card_fin] at hcard
      have hcongr : Fintype.card P₂ =
          Fintype.card {g : Equiv.Perm (Fin 5) // g 4 = 0 ∧ g 3 ≠ 1} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [P₂])
      rw [hcongr, hcard]
      decide
    have hcongr :
        Fintype.card (permFDerangements counterexample5Update) =
          Fintype.card (P₁ ∪ P₂ : Finset _) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by
        simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmem g)
    rw [numFDerangements_def, hcongr, Fintype.card_coe, Finset.card_union_of_disjoint hdisj,
      hP₁, hP₂]
  refine ⟨hf0, hf1, hD, hDstar, ?_, ?_⟩ <;> (rw [hD, hDstar]; decide)

end CanonicalFinAndCounterexamples

/-! ### 3. Iterative Fiber-Splitting Reduction and Theorem 1 -/

section IterativeReductionAndTheorem1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The excess collision count of an endofunction `f : α → α`, measuring how many single-element
fiber-splitting updates are needed to turn `f` into a bijection. -/
def collisionExcess (f : α → α) : ℕ :=
  Fintype.card α - (Finset.univ.image f).card

/-- Definitional expansion of `collisionExcess`. -/
theorem collisionExcess_def (f : α → α) :
    collisionExcess f = Fintype.card α - (Finset.univ.image f).card := by
  rfl

/-- `collisionExcess f = 0` if and only if `f` is injective. -/
theorem collisionExcess_eq_zero_iff_injective {f : α → α} :
    collisionExcess f = 0 ↔ Function.Injective f := by
  rw [collisionExcess_def]
  have hle : (Finset.univ.image f).card ≤ Fintype.card α := by
    simpa [Finset.card_univ] using (Finset.card_image_le (f := f) (s := Finset.univ))
  rw [Nat.sub_eq_zero_iff_le]
  constructor
  · intro hge
    have hEq : (Finset.univ.image f).card = (Finset.univ : Finset α).card :=
      le_antisymm (by simpa [Finset.card_univ] using hle) (by simpa [Finset.card_univ] using hge)
    have hinjOn : Set.InjOn f ↑(Finset.univ : Finset α) := Finset.card_image_iff.mp hEq
    intro x y hxy
    exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ x))
      (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
  · intro hinj
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- `collisionExcess f = 0` if and only if `f` is `1`-max. -/
theorem collisionExcess_eq_zero_iff_isKMax_one {f : α → α} :
    collisionExcess f = 0 ↔ IsKMax 1 f :=
  collisionExcess_eq_zero_iff_injective.trans isKMax_one_iff_injective.symm

/-- Whenever `collisionExcess f > 0`, there exist a fiber of size at least `2` with an element
`x_r ∈ fiberFinset f y₁` and an unused codomain value `y₂ ∉ Set.range f`. -/
theorem exists_fiber_ge_two_and_notMem_range_of_collisionExcess_pos {f : α → α}
    (hpos : 0 < collisionExcess f) :
    ∃ y₁ y₂ x_r : α, x_r ∈ fiberFinset f y₁ ∧ 2 ≤ (fiberFinset f y₁).card ∧
      y₂ ∉ Set.range f := by
  have hne0 : collisionExcess f ≠ 0 := Nat.ne_of_gt hpos
  have hnot1 : ¬ IsKMax 1 f := fun h ↦ hne0 (collisionExcess_eq_zero_iff_isKMax_one.mpr h)
  rw [isKMax_iff, not_forall] at hnot1
  obtain ⟨y₁, hy₁⟩ := hnot1
  have hcard : 2 ≤ (fiberFinset f y₁).card := by omega
  have hne : (fiberFinset f y₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x_r, hxr⟩ := hne
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset α).card := by
    rw [collisionExcess_def] at hpos
    rw [Finset.card_univ]
    omega
  have hssub : Finset.univ.image f ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun hEq ↦ by rw [hEq] at hlt; exact lt_irrefl _ hlt⟩
  obtain ⟨y₂, _, hy₂_not⟩ := Finset.exists_of_ssubset hssub
  have hy₂ : y₂ ∉ Set.range f := by
    rintro ⟨x, rfl⟩
    exact hy₂_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  exact ⟨y₁, y₂, x_r, hxr, hcard, hy₂⟩

/-- Updating one element of a fiber `f⁻¹(y₁)` to an unused value `y₂ ∉ Set.range f` preserves
`IsKMax k` for every `k ≥ 1`. -/
theorem isKMax_update_of_notMem_range {k : ℕ} (hk : 1 ≤ k) {f : α → α} (hf : IsKMax k f)
    {y₁ y₂ x_r : α} (hxr : x_r ∈ fiberFinset f y₁) (hy₂ : y₂ ∉ Set.range f) :
    IsKMax k (Function.update f x_r y₂) := by
  have hy₁₂ : y₁ ≠ y₂ := ne_of_mem_fiber_of_notMem_range hxr hy₂
  have hfxr : f x_r = y₁ := mem_fiberFinset_iff.mp hxr
  intro y
  by_cases hy2 : y = y₂
  · subst hy2
    have hEq : fiberFinset (Function.update f x_r y) y = {x_r} := by
      ext x
      simp only [mem_fiberFinset_iff, Finset.mem_singleton]
      by_cases hx : x = x_r
      · subst hx; simp
      · simp only [Function.update_of_ne hx, hx, iff_false]
        exact fun h ↦ hy₂ ⟨x, h⟩
    rw [hEq, Finset.card_singleton]
    exact hk
  · by_cases hy1 : y = y₁
    · subst hy1
      have hEq : fiberFinset (Function.update f x_r y₂) y = (fiberFinset f y).erase x_r := by
        ext x
        simp only [mem_fiberFinset_iff, Finset.mem_erase]
        by_cases hx : x = x_r
        · subst hx; simp [hy₁₂.symm]
        · simp [hx]
      rw [hEq, Finset.card_erase_of_mem hxr]
      exact (Nat.sub_le _ 1).trans (hf y)
    · have hEq : fiberFinset (Function.update f x_r y₂) y = fiberFinset f y := by
        ext x
        simp only [mem_fiberFinset_iff]
        by_cases hx : x = x_r
        · subst hx; simp [Ne.symm hy2, hfxr, Ne.symm hy1]
        · simp [Function.update_of_ne hx]
      rw [hEq]
      exact hf y

/-- Moving one element `x_r` from a fiber of size at least `2` to an unused value `y₂ ∉ Set.range f`
strictly decreases `collisionExcess` by `1`. -/
theorem collisionExcess_update_add_one {f : α → α} {y₁ y₂ x_r : α}
    (hxr : x_r ∈ fiberFinset f y₁) (hcard : 2 ≤ (fiberFinset f y₁).card)
    (hy₂ : y₂ ∉ Set.range f) :
    collisionExcess (Function.update f x_r y₂) + 1 = collisionExcess f := by
  have hfxr : f x_r = y₁ := mem_fiberFinset_iff.mp hxr
  have hImgEq : Finset.univ.image (Function.update f x_r y₂) =
      insert y₂ (Finset.univ.image f) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, hxEq⟩
      by_cases hx : x = x_r
      · left; rw [← hxEq, hx, Function.update_self]
      · right; exact ⟨x, by rwa [Function.update_of_ne hx] at hxEq⟩
    · rintro (hy | ⟨x, hxEq⟩)
      · exact ⟨x_r, by rw [Function.update_self, hy]⟩
      · by_cases hx : x = x_r
        · have hpos : 0 < ((fiberFinset f y₁).erase x_r).card := by
            rw [Finset.card_erase_of_mem hxr]; omega
          obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_erase.mp hx₁ with ⟨hne, hmem⟩
          exact ⟨x₁, by
            rw [Function.update_of_ne hne, mem_fiberFinset_iff.mp hmem, ← hfxr, ← hx, hxEq]⟩
        · exact ⟨x, by rw [Function.update_of_ne hx, hxEq]⟩
  have hy₂_notImg : y₂ ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact hy₂
  have hCardImg : (Finset.univ.image (Function.update f x_r y₂)).card =
      (Finset.univ.image f).card + 1 := by
    rw [hImgEq, Finset.card_insert_of_notMem hy₂_notImg]
  have hLe : (Finset.univ.image (Function.update f x_r y₂)).card ≤ Fintype.card α := by
    simpa [Finset.card_univ] using
      (Finset.card_image_le (f := Function.update f x_r y₂) (s := Finset.univ))
  rw [collisionExcess_def, collisionExcess_def, hCardImg]
  omega

private lemma numFDerangements_le_and_sub_le_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, ∀ f : α → α, IsKMax k f → collisionExcess f = m →
      numFDerangements f ≤ numDerangements (Fintype.card α) ∧
        numDerangements (Fintype.card α) - numFDerangements f ≤
          (k - 1) * m * (Fintype.card α - 2).factorial := by
  intro m
  induction m with
  | zero =>
    intro f _ hm
    have h1 : IsKMax 1 f := collisionExcess_eq_zero_iff_isKMax_one.mp hm
    rw [numFDerangements_of_isKMax_one h1]
    simp
  | succ m ih =>
    intro f hf hm
    have hpos : 0 < collisionExcess f := by omega
    obtain ⟨y₁, y₂, x_r, hxr, hcard, hy₂⟩ :=
      exists_fiber_ge_two_and_notMem_range_of_collisionExcess_pos hpos
    have hfStar : IsKMax k (Function.update f x_r y₂) :=
      isKMax_update_of_notMem_range hk hf hxr hy₂
    have hmStar : collisionExcess (Function.update f x_r y₂) = m := by
      have hdec := collisionExcess_update_add_one hxr hcard hy₂
      omega
    obtain ⟨hLeStar, hDiffStar⟩ := ih (Function.update f x_r y₂) hfStar hmStar
    have hStepLe : numFDerangements f ≤ numFDerangements (Function.update f x_r y₂) :=
      numFDerangements_le_update hxr hy₂
    have hStepDiff : numFDerangements (Function.update f x_r y₂) - numFDerangements f ≤
        (k - 1) * (Fintype.card α - 2).factorial := by
      calc numFDerangements (Function.update f x_r y₂) - numFDerangements f
          ≤ ((fiberFinset f y₁).card - 1) * (Fintype.card α - 2).factorial :=
            numFDerangements_update_sub_le hxr hy₂
        _ ≤ (k - 1) * (Fintype.card α - 2).factorial :=
            Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hf y₁) 1)
    refine ⟨hStepLe.trans hLeStar, ?_⟩
    have hTri : numDerangements (Fintype.card α) - numFDerangements f =
        (numDerangements (Fintype.card α) - numFDerangements (Function.update f x_r y₂)) +
          (numFDerangements (Function.update f x_r y₂) - numFDerangements f) := by
      omega
    rw [hTri]
    calc (numDerangements (Fintype.card α) - numFDerangements (Function.update f x_r y₂)) +
            (numFDerangements (Function.update f x_r y₂) - numFDerangements f)
        ≤ (k - 1) * m * (Fintype.card α - 2).factorial +
            (k - 1) * (Fintype.card α - 2).factorial :=
          Nat.add_le_add hDiffStar hStepDiff
      _ = (k - 1) * (m + 1) * (Fintype.card α - 2).factorial := by ring

/-- Every `k`-max endofunction `f : α → α` (`1 ≤ k`) has at most `numDerangements |α|`
`f`-derangements. -/
theorem numFDerangements_le_numDerangements_of_isKMax {k : ℕ} (hk : 1 ≤ k) {f : α → α}
    (hf : IsKMax k f) :
    numFDerangements f ≤ numDerangements (Fintype.card α) :=
  (numFDerangements_le_and_sub_le_aux hk (collisionExcess f) f hf rfl).1

/-- Quantitative fiber-splitting deficit bound for a `k`-max function `f : α → α` (`1 ≤ k`):
`D(|α|) - D[f] ≤ (k - 1) * (|α| - |range f|) * (|α| - 2)!`. -/
theorem numDerangements_sub_numFDerangements_le_of_isKMax {k : ℕ} (hk : 1 ≤ k) {f : α → α}
    (hf : IsKMax k f) :
    numDerangements (Fintype.card α) - numFDerangements f ≤
      (k - 1) * (Fintype.card α - (Finset.univ.image f).card) * (Fintype.card α - 2).factorial :=
  (numFDerangements_le_and_sub_le_aux hk (collisionExcess f) f hf rfl).2

/-- Coarse quantitative deficit bound for a `k`-max function `f : α → α` (`1 ≤ k`):
`D(|α|) - D[f] ≤ (k - 1) * |α| * (|α| - 2)!`. -/
theorem numDerangements_sub_numFDerangements_le_mul_card_of_isKMax {k : ℕ} (hk : 1 ≤ k)
    {f : α → α} (hf : IsKMax k f) :
    numDerangements (Fintype.card α) - numFDerangements f ≤
      (k - 1) * Fintype.card α * (Fintype.card α - 2).factorial := by
  calc numDerangements (Fintype.card α) - numFDerangements f
      ≤ (k - 1) * (Fintype.card α - (Finset.univ.image f).card) *
          (Fintype.card α - 2).factorial :=
        numDerangements_sub_numFDerangements_le_of_isKMax hk hf
    _ ≤ (k - 1) * Fintype.card α * (Fintype.card α - 2).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- Theorem 1: for any fixed positive integer `k` and any sequence `f n : Fin n → Fin n` of `k`-max
functions, the fraction `fDerangementFraction (f n)` of permutations of `Fin n` that are
`f n`-derangements converges to `1 / e` as `n → ∞`. -/
theorem tendsto_fDerangementFraction_of_isKMax {k : ℕ} (hk : 1 ≤ k)
    (f : (n : ℕ) → Fin n → Fin n) (hf : ∀ n : ℕ, IsKMax k (f n)) :
    Tendsto (fun n : ℕ ↦ fDerangementFraction (f n)) atTop (𝓝 (1 / Real.exp 1)) := by
  let upper : ℕ → ℝ := fun n ↦ (numDerangements n : ℝ) / (n.factorial : ℝ)
  let err : ℕ → ℝ := fun n ↦ ((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  let lower : ℕ → ℝ := fun n ↦ upper n - err n
  have hUpper : Tendsto upper atTop (𝓝 (1 / Real.exp 1)) := tendsto_derangement_fraction_inv_e
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      refine eventually_atTop.mpr ⟨b + 1, fun n hn ↦ by omega⟩
    have hDiv : Tendsto (fun m : ℕ ↦ ((k - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat ((k - 1 : ℕ) : ℝ)
    exact hDiv.comp hNat
  have hLower : Tendsto lower atTop (𝓝 (1 / Real.exp 1)) := by
    simpa only [sub_zero] using hUpper.sub hErr
  have hLeUpper : ∀ᶠ n in atTop, fDerangementFraction (f n) ≤ upper n := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [fDerangementFraction_def, Fintype.card_fin]
    have hLe : numFDerangements (f n) ≤ numDerangements n := by
      simpa [Fintype.card_fin] using numFDerangements_le_numDerangements_of_isKMax hk (hf n)
    have hPos : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hLe) hPos
  have hLowerLe : ∀ᶠ n in atTop, lower n ≤ fDerangementFraction (f n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [fDerangementFraction_def, Fintype.card_fin]
    have hLe : numFDerangements (f n) ≤ numDerangements n := by
      simpa [Fintype.card_fin] using numFDerangements_le_numDerangements_of_isKMax hk (hf n)
    have hDiffNat : numDerangements n - numFDerangements (f n) ≤
        (k - 1) * n * (n - 2).factorial := by
      simpa [Fintype.card_fin] using
        numDerangements_sub_numFDerangements_le_mul_card_of_isKMax hk (hf n)
    have hDiffReal : (numDerangements n : ℝ) - (numFDerangements (f n) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (n : ℝ) * ((n - 2).factorial : ℝ) := by
      have hSub : ((numDerangements n - numFDerangements (f n) : ℕ) : ℝ) =
          (numDerangements n : ℝ) - (numFDerangements (f n) : ℝ) := Nat.cast_sub hLe
      rw [← hSub]
      exact_mod_cast hDiffNat
    have hFact : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
      conv_lhs => rw [h2, Nat.factorial_succ]
      rw [← h2, mul_assoc]
    have hFactR : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast hFact
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1Pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hFact2Pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    have hFactPos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hDivBound :
        ((numDerangements n : ℝ) - (numFDerangements (f n) : ℝ)) / (n.factorial : ℝ) ≤ err n := by
      calc ((numDerangements n : ℝ) - (numFDerangements (f n) : ℝ)) / (n.factorial : ℝ)
          ≤ (((k - 1 : ℕ) : ℝ) * (n : ℝ) * ((n - 2).factorial : ℝ)) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hDiffReal hFactPos.le
        _ = err n := by
            dsimp only [err]
            rw [hFactR]
            field_simp
    have hSubDiv : upper n - (numFDerangements (f n) : ℝ) / (n.factorial : ℝ) =
        ((numDerangements n : ℝ) - (numFDerangements (f n) : ℝ)) / (n.factorial : ℝ) := by
      dsimp only [upper]
      rw [sub_div]
    dsimp only [lower]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper hLowerLe hLeUpper

/-- Explicit factorial-quotient form of Theorem 1: for any fixed positive integer `k` and any
sequence `f n : Fin n → Fin n` of `k`-max functions, `(numFDerangements (f n) : ℝ) / n!`
converges to `Real.exp (-1)` as `n → ∞`. -/
theorem tendsto_numFDerangements_div_factorial_of_isKMax {k : ℕ} (hk : 1 ≤ k)
    (f : (n : ℕ) → Fin n → Fin n) (hf : ∀ n : ℕ, IsKMax k (f n)) :
    Tendsto (fun n : ℕ ↦ (numFDerangements (f n) : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (Real.exp (-1))) := by
  have h := tendsto_fDerangementFraction_of_isKMax hk f hf
  rw [show (1 : ℝ) / Real.exp 1 = Real.exp (-1) by rw [Real.exp_neg, one_div]] at h
  simpa only [fDerangementFraction_def, Fintype.card_fin] using h

end IterativeReductionAndTheorem1

end Papers.arxiv_2201_02332
