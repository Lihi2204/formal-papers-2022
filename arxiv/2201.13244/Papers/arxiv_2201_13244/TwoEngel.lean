module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Lucchini, "A generalization of a
   question asked by B. H. Neumann", arXiv:2201.13244, https://arxiv.org/abs/2201.13244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.VerbalProbability.TwoEngelGap
public import Papers.arxiv_2201_13244.WordProperty

/-!
# Order Bound for the `(m, n)`-Word Property on the `2`-Engel Word

This module formalizes in Lean with standard Lean axioms Corollary  (lines 207–216)
of Andrea Lucchini, *"A generalization of a question asked by B. H. Neumann"*, `arXiv:2201.13244v1`,
combining `Papers.arxiv_2201_13244.satisfiesIdentity_or_card_le_of_satisfiesWordProperty` with
the Delizia–Jezernik–Moravec–Nicotera `95 / 96` probability gap
(`Group.wordProb_engelWord_two_le_of_not_satisfiesIdentity` in
`PaperLib.GroupTheory.VerbalProbability.TwoEngelGap`):

1. **Explicit and existential `2`-Engel order dichotomy**: if `m ≤ n` and a finite group `G`
   satisfies `satisfiesWordProperty G (FreeGroup.engelWord 2) m n`, then either `G` satisfies the
   `2`-Engel identity (equivalently `Group.IsBoundedEngel 2 G`) or
   `(Nat.card G : ℝ) ≤ 192 ^ m * (n - 1)`, since `2 / (1 - 95 / 96) = 192`.
2. **Nilpotency-class consequence**: if `satisfiesWordProperty G (FreeGroup.engelWord 2) m n`
   holds with `m ≤ n` and `192 ^ m * (n - 1) < (Nat.card G : ℝ)`, then `G` is `2`-Engel and
   hence nilpotent of class at most `3`.
3. **Intended-domain non-vacuity benchmarks**: joint checks on `Equiv.Perm (Fin 3)` (order `6`,
   non-`2`-Engel, satisfying `(2, 5)`-`2`-Engel), `DihedralGroup 4` (order `8`, `2`-Engel, where
   the `(1, 1)` order bound fails while the `2`-Engel identity holds), and `DihedralGroup 8`
   (order `16`, class `3`, non-`2`-Engel, with `wordProb = 3 / 4 ≤ 95 / 96`).

## Main declarations

* `Papers.arxiv_2201_13244.engelWord_two_eq`
* `Papers.arxiv_2201_13244.engelTwo_or_card_le_explicit`
* `Papers.arxiv_2201_13244.isBoundedEngel_two_or_card_le_of_satisfiesWordProperty`
* `Papers.arxiv_2201_13244.card_le_of_satisfiesWordProperty_engelTwo_of_not_isBoundedEngel`
* `Papers.arxiv_2201_13244.nilpotencyClass_le_three_of_engelTwo_card_gt`
* `Papers.arxiv_2201_13244.exists_const_engelTwo_or_card_le`
* `Papers.arxiv_2201_13244.perm_fin_three_engelTwo_nonvacuity`
* `Papers.arxiv_2201_13244.dihedral_four_engelTwo_witness`
* `Papers.arxiv_2201_13244.dihedral_eight_engelTwo_nonvacuity`

## Source correspondence

* `main.tex` (`arXiv:2201.13244v1`):
  * Corollary 6 (, lines 207–216):
    `Papers.arxiv_2201_13244.engelWord_two_eq`,
    `Papers.arxiv_2201_13244.engelTwo_or_card_le_explicit`,
    `Papers.arxiv_2201_13244.isBoundedEngel_two_or_card_le_of_satisfiesWordProperty`,
    `Papers.arxiv_2201_13244.card_le_of_satisfiesWordProperty_engelTwo_of_not_isBoundedEngel`,
    `Papers.arxiv_2201_13244.nilpotencyClass_le_three_of_engelTwo_card_gt`,
    `Papers.arxiv_2201_13244.exists_const_engelTwo_or_card_le`,
    `Papers.arxiv_2201_13244.perm_fin_three_engelTwo_nonvacuity`,
    `Papers.arxiv_2201_13244.dihedral_four_engelTwo_witness`,
    `Papers.arxiv_2201_13244.dihedral_eight_engelTwo_nonvacuity`.

## Formalization Notes

None (see `Papers.arxiv_2201_13244.WordProperty` and `README.md#formalization-notes` for
the Definition 3 `y ∈ N` correction used in `satisfiesWordProperty`).
-/

public section

namespace Papers.arxiv_2201_13244

open PaperLib
open scoped commutatorElement

universe u

/-- Explicit free-group presentation `FreeGroup.engelWord 2 = ⁅⁅x₀, x₁⁆, x₁⁆`. -/
theorem engelWord_two_eq :
    FreeGroup.engelWord 2 =
      ⁅⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆, FreeGroup.of (1 : Fin 2)⁆ := by
  rw [FreeGroup.engelWord_succ, FreeGroup.engelWord_succ, FreeGroup.engelWord_zero]

/-- Explicit `2`-Engel order bound (`τ = 192 = 2 / (1 - 95 / 96)`): if `m ≤ n` and a finite group
`G` satisfies `satisfiesWordProperty G (FreeGroup.engelWord 2) m n`, then either
`Group.SatisfiesIdentity G (FreeGroup.engelWord 2)` or
`(Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1)`. -/
theorem engelTwo_or_card_le_explicit {G : Type u} [Group G] [Finite G] {m n : ℕ}
    (hmn : m ≤ n) (hw : satisfiesWordProperty G (FreeGroup.engelWord 2) m n) :
    Group.SatisfiesIdentity G (FreeGroup.engelWord 2) ∨
      (Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1) := by
  have hdisj := satisfiesIdentity_or_card_le_of_satisfiesWordProperty
    (w := FreeGroup.engelWord 2) (γ := (95 / 96 : ℝ)) (by norm_num)
    (fun X _ _ hnsat ↦ by
      have hle : (Group.wordProb X (FreeGroup.engelWord 2) : ℝ) ≤ ((95 / 96 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (Group.wordProb_engelWord_two_le_of_not_satisfiesIdentity hnsat)
      exact hle.trans (by norm_num))
    hmn hw
  have hconst : (2 / (1 - (95 / 96 : ℝ))) = (192 : ℝ) := by norm_num
  rwa [hconst] at hdisj

/-- Bounded-Engel formulation of the `2`-Engel dichotomy: if `m ≤ n` and a finite group `G`
satisfies `satisfiesWordProperty G (FreeGroup.engelWord 2) m n`, then either
`Group.IsBoundedEngel 2 G` or `(Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1)`. -/
theorem isBoundedEngel_two_or_card_le_of_satisfiesWordProperty {G : Type u} [Group G] [Finite G]
    {m n : ℕ} (hmn : m ≤ n) (hw : satisfiesWordProperty G (FreeGroup.engelWord 2) m n) :
    Group.IsBoundedEngel 2 G ∨ (Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1) := by
  rcases engelTwo_or_card_le_explicit hmn hw with hsat | hle
  · exact Or.inl ((Group.satisfiesIdentity_engelWord_iff 2).mp hsat)
  · exact Or.inr hle

/-- If `G` is a finite group that is not `2`-Engel and satisfies
`satisfiesWordProperty G (FreeGroup.engelWord 2) m n` with `m ≤ n`, then
`(Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1)`. -/
theorem card_le_of_satisfiesWordProperty_engelTwo_of_not_isBoundedEngel {G : Type u} [Group G]
    [Finite G] {m n : ℕ} (hmn : m ≤ n)
    (hw : satisfiesWordProperty G (FreeGroup.engelWord 2) m n)
    (hG : ¬ Group.IsBoundedEngel 2 G) :
    (Nat.card G : ℝ) ≤ (192 : ℝ) ^ m * ((n : ℝ) - 1) :=
  (isBoundedEngel_two_or_card_le_of_satisfiesWordProperty hmn hw).resolve_left hG

/-- If a finite group `G` satisfies `satisfiesWordProperty G (FreeGroup.engelWord 2) m n` with
`m ≤ n` and `(192 : ℝ) ^ m * ((n : ℝ) - 1) < (Nat.card G : ℝ)`, then `G` is `2`-Engel, nilpotent,
and has nilpotency class at most `3`. -/
theorem nilpotencyClass_le_three_of_engelTwo_card_gt
    {G : Type u} [Group G] [Finite G] {m n : ℕ} (hmn : m ≤ n)
    (hw : satisfiesWordProperty G (FreeGroup.engelWord 2) m n)
    (hgt : (192 : ℝ) ^ m * ((n : ℝ) - 1) < (Nat.card G : ℝ)) :
    Group.IsBoundedEngel 2 G ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 3 := by
  have h2 : Group.IsBoundedEngel 2 G :=
    (isBoundedEngel_two_or_card_le_of_satisfiesWordProperty hmn hw).resolve_right
      (not_le_of_gt hgt)
  exact ⟨h2, h2.isNilpotent_of_two, h2.nilpotencyClass_le_three⟩

/-- **Existential constant order dichotomy for the `2`-Engel word**: there exists `τ : ℝ` with
`0 < τ` (namely `τ = 192`) such that for every `m ≤ n` and every finite group `G` in universe `u`
satisfying `satisfiesWordProperty G (FreeGroup.engelWord 2) m n`, either
`Group.SatisfiesIdentity G (FreeGroup.engelWord 2)` or
`(Nat.card G : ℝ) ≤ τ ^ m * ((n : ℝ) - 1)`. -/
theorem exists_const_engelTwo_or_card_le :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {G : Type u} [Group G] [Finite G] {m n : ℕ}, m ≤ n →
      satisfiesWordProperty G (FreeGroup.engelWord 2) m n →
      Group.SatisfiesIdentity G (FreeGroup.engelWord 2) ∨
        (Nat.card G : ℝ) ≤ τ ^ m * ((n : ℝ) - 1) :=
  ⟨192, by norm_num, fun hmn hw ↦ engelTwo_or_card_le_explicit hmn hw⟩

/-- Joint non-vacuity check in the non-`2`-Engel regime on `Equiv.Perm (Fin 3)` at
`(m, n) = (2, 5)`: `Equiv.Perm (Fin 3)` has order `6`, fails the `2`-Engel identity, satisfies the
`(2, 5)`-`2`-Engel word property, has `wordProb = 2 / 3 ≤ 95 / 96`, and satisfies
`(Nat.card G : ℝ) ≤ 192 ^ 2 * 4`. -/
theorem perm_fin_three_engelTwo_nonvacuity :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      1 ≤ 2 ∧ 2 ≤ 5 ∧
      ¬ Group.SatisfiesIdentity (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) ∧
      ¬ Group.IsBoundedEngel 2 (Equiv.Perm (Fin 3)) ∧
      satisfiesWordProperty (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) 2 5 ∧
      Group.wordProb (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) = 2 / 3 ∧
      (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ≤ (192 : ℝ) ^ 2 * ((5 : ℝ) - 1) := by
  have hnv := perm_fin_three_wordProperty_nonvacuity
  have hnb : ¬ Group.IsBoundedEngel 2 (Equiv.Perm (Fin 3)) :=
    mt (Group.satisfiesIdentity_engelWord_iff 2).mpr hnv.2.2.1
  have hbound :
      (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ≤ (192 : ℝ) ^ 2 * ((5 : ℝ) - 1) :=
    card_le_of_satisfiesWordProperty_engelTwo_of_not_isBoundedEngel (by decide) hnv.2.2.2.2.2 hnb
  exact ⟨hnv.1, by decide, by decide, hnv.2.2.1, hnb, hnv.2.2.2.2.2,
    Equiv.Perm.wordProb_engelWord_two_fin_three, hbound⟩

/-- Joint non-vacuity check in the `2`-Engel regime on `DihedralGroup 4` of order `8`:
`DihedralGroup 4` is `2`-Engel, satisfies `wordProb = 1` and the `(m, n)`-`2`-Engel property for all
`1 ≤ m` and `1 ≤ n`, while failing the order bound `(8 : ℝ) ≤ 192 ^ 1 * (1 - 1) = 0` at
`(m, n) = (1, 1)` (confirming the necessity of the `SatisfiesIdentity` disjunct). -/
theorem dihedral_four_engelTwo_witness :
    Nat.card (DihedralGroup 4) = 8 ∧
      Group.IsBoundedEngel 2 (DihedralGroup 4) ∧
      Group.SatisfiesIdentity (DihedralGroup 4) (FreeGroup.engelWord 2) ∧
      Group.wordProb (DihedralGroup 4) (FreeGroup.engelWord 2) = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        satisfiesWordProperty (DihedralGroup 4) (FreeGroup.engelWord 2) m n) ∧
      ¬ ((Nat.card (DihedralGroup 4) : ℝ) ≤ (192 : ℝ) ^ 1 * ((1 : ℝ) - 1)) := by
  have h2 : Group.IsBoundedEngel 2 (DihedralGroup 4) := DihedralGroup.instIsBoundedEngelTwoFour
  have hsat : Group.SatisfiesIdentity (DihedralGroup 4) (FreeGroup.engelWord 2) :=
    h2.satisfiesIdentity_engelWord
  refine ⟨DihedralGroup.nat_card, h2, hsat, DihedralGroup.wordProb_engelWord_two_four,
    fun m n hm hn ↦ satisfiesIdentity_satisfiesWordProperty hsat hm hn, ?_⟩
  rw [DihedralGroup.nat_card]
  norm_num

/-- Class-`3` non-`2`-Engel gap witness on `DihedralGroup 8` of order `16`:
`(⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥`, `¬ Group.IsBoundedEngel 2`,
`wordProb = 3 / 4`, and `wordProb ≤ 95 / 96`. -/
theorem dihedral_eight_engelTwo_nonvacuity :
    (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ ∧
      ¬ Group.IsBoundedEngel 2 (DihedralGroup 8) ∧
      ¬ Group.SatisfiesIdentity (DihedralGroup 8) (FreeGroup.engelWord 2) ∧
      Group.wordProb (DihedralGroup 8) (FreeGroup.engelWord 2) = 3 / 4 ∧
      Group.wordProb (DihedralGroup 8) (FreeGroup.engelWord 2) ≤ 95 / 96 :=
  ⟨DihedralGroup.lowerCentralSeries_three_eight,
   DihedralGroup.not_isBoundedEngel_two_eight,
   mt (Group.satisfiesIdentity_engelWord_iff 2).mp DihedralGroup.not_isBoundedEngel_two_eight,
   DihedralGroup.wordProb_engelWord_two_eight,
   Group.wordProb_engelWord_two_le_of_not_isBoundedEngel DihedralGroup.not_isBoundedEngel_two_eight⟩

end Papers.arxiv_2201_13244

end
