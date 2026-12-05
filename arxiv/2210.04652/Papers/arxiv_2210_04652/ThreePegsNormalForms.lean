module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Frank Drewes, "Optimal
   Strategies for Static Black-Peg AB Game With Two and Three Pegs", arXiv:2210.04652 (v1),
   https://arxiv.org/abs/2210.04652v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2210_04652.Preliminaries


/-!
# Three-Peg Multiplicity Profiles and Normal-Form Lemmas

This file formalizes peg-multiplicity profiles, missing-color bounds, two-peg multiplicity-one
normal forms, and `(1, 1, 1)`-question bounds for feasible strategies in the Static Black-Peg AB
Game with `p = 3` pegs and `c ≥ 5` colors, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_04652.spec111`, `Papers.arxiv_2210_04652.spec11Star`,
  `Papers.arxiv_2210_04652.spec1Star1`, `Papers.arxiv_2210_04652.specStar11`,
  `Papers.arxiv_2210_04652.spec11Ge2`, `Papers.arxiv_2210_04652.spec1Ge21`,
  `Papers.arxiv_2210_04652.specGe211`, `Papers.arxiv_2210_04652.twoOneQuestions`:
  peg-multiplicity profiles for `p = 3` and the combined finset of `(1, 1, ≥2)`-, `(1, ≥2, 1)`-,
  and `(≥2, 1, 1)`-questions.
* `Papers.arxiv_2210_04652.lem2a_missingColors_card_le_one`,
  `Papers.arxiv_2210_04652.lem2b_not_areDisjointInPegs_11Star`,
  `Papers.arxiv_2210_04652.lem2c_three_11Star_normal_form`,
  `Papers.arxiv_2210_04652.lem2d_three_11Star_exists_full_peg`,
  `Papers.arxiv_2210_04652.lem2e_card_11Star_le_three`,
  `Papers.arxiv_2210_04652.lem2f_missing_ne_and_mem`,
  `Papers.arxiv_2210_04652.lem2g_two_11Star_normal_form`: missing-color and two-peg
  multiplicity-one normal-form bounds, together with peg-pair symmetric theorems for `{0, 2}` and
  `{1, 2}`.
* `Papers.arxiv_2210_04652.lem3a_no_extra_star_of_two_111`,
  `Papers.arxiv_2210_04652.lem3b_card_111_le_two`,
  `Papers.arxiv_2210_04652.lem3c_no_extra_star_of_one_111_and_all_missing`,
  `Papers.arxiv_2210_04652.lem3d_card_111_le_one_of_all_missing`: bounds on `(1, 1, 1)`-questions
  and exclusion of additional two-peg multiplicity-one questions.

## Source correspondence

* Section 4.3 (`\label{ssec-three-pegs-opt}`, Lemma 2 `\label{lem2}`, `\label{item2a}`–
  `\label{item2g}`): `lem2a_missingColors_card_le_one` through `lem2g_two_Star11_normal_form`
  (covering `{0, 1}`, `{0, 2}`, and `{1, 2}` peg pairs).
* Section 4.3 (Lemma 3 `\label{lem3}`, `\label{item3a}`–`\label{item3d}`):
  `lem3a_no_extra_star_of_two_111` through `lem3d_card_111_le_one_of_all_missing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

/-! ### Three-Peg Multiplicity Specifications -/

/-- The `(1, 1, 1)` peg-multiplicity specification for `p = 3`. -/
@[expose] def spec111 : Fin 3 → PegSpec := fun _ ↦ .exact 1

/-- The `(1, 1, ⋆)` peg-multiplicity specification for `p = 3`. -/
@[expose] def spec11Star : Fin 3 → PegSpec
  | ⟨0, _⟩ => .exact 1 | ⟨1, _⟩ => .exact 1 | ⟨2, _⟩ => .star

/-- The `(1, ⋆, 1)` peg-multiplicity specification for `p = 3`. -/
@[expose] def spec1Star1 : Fin 3 → PegSpec
  | ⟨0, _⟩ => .exact 1 | ⟨1, _⟩ => .star | ⟨2, _⟩ => .exact 1

/-- The `(⋆, 1, 1)` peg-multiplicity specification for `p = 3`. -/
@[expose] def specStar11 : Fin 3 → PegSpec
  | ⟨0, _⟩ => .star | ⟨1, _⟩ => .exact 1 | ⟨2, _⟩ => .exact 1

/-- The `(1, 1, ≥2)` peg-multiplicity specification for `p = 3`. -/
@[expose] def spec11Ge2 : Fin 3 → PegSpec
  | ⟨0, _⟩ => .exact 1 | ⟨1, _⟩ => .exact 1 | ⟨2, _⟩ => .atLeast 2

/-- The `(1, ≥2, 1)` peg-multiplicity specification for `p = 3`. -/
@[expose] def spec1Ge21 : Fin 3 → PegSpec
  | ⟨0, _⟩ => .exact 1 | ⟨1, _⟩ => .atLeast 2 | ⟨2, _⟩ => .exact 1

/-- The `(≥2, 1, 1)` peg-multiplicity specification for `p = 3`. -/
@[expose] def specGe211 : Fin 3 → PegSpec
  | ⟨0, _⟩ => .atLeast 2 | ⟨1, _⟩ => .exact 1 | ⟨2, _⟩ => .exact 1

@[simp] lemma spec111_apply (i : Fin 3) : spec111 i = .exact 1 := rfl
@[simp] lemma spec11Star_zero : spec11Star 0 = .exact 1 := rfl
@[simp] lemma spec11Star_one : spec11Star 1 = .exact 1 := rfl
@[simp] lemma spec11Star_two : spec11Star 2 = .star := rfl
@[simp] lemma spec1Star1_zero : spec1Star1 0 = .exact 1 := rfl
@[simp] lemma spec1Star1_one : spec1Star1 1 = .star := rfl
@[simp] lemma spec1Star1_two : spec1Star1 2 = .exact 1 := rfl
@[simp] lemma specStar11_zero : specStar11 0 = .star := rfl
@[simp] lemma specStar11_one : specStar11 1 = .exact 1 := rfl
@[simp] lemma specStar11_two : specStar11 2 = .exact 1 := rfl
@[simp] lemma spec11Ge2_zero : spec11Ge2 0 = .exact 1 := rfl
@[simp] lemma spec11Ge2_one : spec11Ge2 1 = .exact 1 := rfl
@[simp] lemma spec11Ge2_two : spec11Ge2 2 = .atLeast 2 := rfl
@[simp] lemma spec1Ge21_zero : spec1Ge21 0 = .exact 1 := rfl
@[simp] lemma spec1Ge21_one : spec1Ge21 1 = .atLeast 2 := rfl
@[simp] lemma spec1Ge21_two : spec1Ge21 2 = .exact 1 := rfl
@[simp] lemma specGe211_zero : specGe211 0 = .atLeast 2 := rfl
@[simp] lemma specGe211_one : specGe211 1 = .exact 1 := rfl
@[simp] lemma specGe211_two : specGe211 2 = .exact 1 := rfl

/-- The finset of distinct questions in `S` that have multiplicity `1` on two pegs and multiplicity
at least `2` on the remaining peg, i.e., `(1, 1, ≥2)`-, `(1, ≥2, 1)`-, or `(≥2, 1, 1)`-questions.
-/
@[expose] def twoOneQuestions {c : ℕ} (S : Strategy 3 c) : Finset (Codeword 3 c) :=
  typedQuestions S spec11Ge2 ∪ typedQuestions S spec1Ge21 ∪ typedQuestions S specGe211

lemma twoOneQuestions_def {c : ℕ} (S : Strategy 3 c) :
    twoOneQuestions S =
      typedQuestions S spec11Ge2 ∪ typedQuestions S spec1Ge21 ∪ typedQuestions S specGe211 := rfl

@[simp] lemma mem_twoOneQuestions_iff {c : ℕ} {S : Strategy 3 c} {q : Codeword 3 c} :
    q ∈ twoOneQuestions S ↔
      q ∈ typedQuestions S spec11Ge2 ∨
        q ∈ typedQuestions S spec1Ge21 ∨
        q ∈ typedQuestions S specGe211 := by
  rw [twoOneQuestions_def, Finset.mem_union, Finset.mem_union, or_assoc]

private lemma disjoint_of_exact_atLeast {c : ℕ} {S : Strategy 3 c}
    {spec₁ spec₂ : Fin 3 → PegSpec} {i : Fin 3}
    (h₁ : spec₁ i = .exact 1) (h₂ : spec₂ i = .atLeast 2) :
    Disjoint (typedQuestions S spec₁) (typedQuestions S spec₂) := by
  rw [Finset.disjoint_left]; intro q hq₁ hq₂
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq₁ hq₂
  have m₁ := hq₁.2 i; have m₂ := hq₂.2 i
  rw [h₁, matches_exact] at m₁; rw [h₂, matches_atLeast] at m₂; omega

lemma disjoint_typedQuestions_11Ge2_1Ge21 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec11Ge2) (typedQuestions S spec1Ge21) :=
  disjoint_of_exact_atLeast (i := 1) rfl rfl

lemma disjoint_typedQuestions_11Ge2_Ge211 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec11Ge2) (typedQuestions S specGe211) :=
  disjoint_of_exact_atLeast (i := 0) rfl rfl

lemma disjoint_typedQuestions_1Ge21_Ge211 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec1Ge21) (typedQuestions S specGe211) :=
  disjoint_of_exact_atLeast (i := 0) rfl rfl

/-- The cardinality of `twoOneQuestions S` is the sum of the cardinalities of its three disjoint
typed-question components. -/
lemma card_twoOneQuestions_eq {c : ℕ} (S : Strategy 3 c) :
    (twoOneQuestions S).card =
      (typedQuestions S spec11Ge2).card +
        (typedQuestions S spec1Ge21).card +
        (typedQuestions S specGe211).card := by
  rw [twoOneQuestions_def, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact disjoint_typedQuestions_11Ge2_1Ge21 S
  · exact Finset.disjoint_union_left.mpr
      ⟨disjoint_typedQuestions_11Ge2_Ge211 S, disjoint_typedQuestions_1Ge21_Ge211 S⟩

lemma subset_11Star_of_111 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec111 ⊆ typedQuestions S spec11Star := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => hq.2 1 | 2 => trivial⟩

lemma subset_1Star1_of_111 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec111 ⊆ typedQuestions S spec1Star1 := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => trivial | 2 => hq.2 2⟩

lemma subset_Star11_of_111 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec111 ⊆ typedQuestions S specStar11 := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => trivial | 1 => hq.2 1 | 2 => hq.2 2⟩

lemma subset_11Star_of_11Ge2 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec11Ge2 ⊆ typedQuestions S spec11Star := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => hq.2 1 | 2 => trivial⟩

lemma subset_1Star1_of_1Ge21 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec1Ge21 ⊆ typedQuestions S spec1Star1 := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => trivial | 2 => hq.2 2⟩

lemma subset_Star11_of_Ge211 {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S specGe211 ⊆ typedQuestions S specStar11 := fun _ hq ↦ by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq ⊢
  exact ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => trivial | 1 => hq.2 1 | 2 => hq.2 2⟩

lemma disjoint_typedQuestions_111_11Ge2 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec111) (typedQuestions S spec11Ge2) :=
  disjoint_of_exact_atLeast (i := 2) rfl rfl

lemma disjoint_typedQuestions_111_1Ge21 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec111) (typedQuestions S spec1Ge21) :=
  disjoint_of_exact_atLeast (i := 1) rfl rfl

lemma disjoint_typedQuestions_111_Ge211 {c : ℕ} (S : Strategy 3 c) :
    Disjoint (typedQuestions S spec111) (typedQuestions S specGe211) :=
  disjoint_of_exact_atLeast (i := 0) rfl rfl

lemma typedQuestions_spec11Star_eq_union {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec11Star = typedQuestions S spec111 ∪ typedQuestions S spec11Ge2 := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_)
    (Finset.union_subset (subset_11Star_of_111 S) (subset_11Star_of_11Ge2 S))
  rw [Finset.mem_union, mem_typedQuestions_iff, mem_typedQuestions_iff, isTypedQuestion_iff,
    isTypedQuestion_iff]
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq
  have hpos : 1 ≤ pegColorCount S 2 (q 2) := pegColorCount_pos_of_mem hq.1 2
  by_cases h1 : pegColorCount S 2 (q 2) = 1
  · exact Or.inl ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => hq.2 1 | 2 => h1⟩
  · exact Or.inr ⟨hq.1, fun ⟨i, hi⟩ ↦ match i with
      | 0 => hq.2 0 | 1 => hq.2 1
      | 2 => by have : (⟨2, hi⟩ : Fin 3) = 2 := rfl; rw [this]; change 2 ≤ _; omega⟩

lemma typedQuestions_spec1Star1_eq_union {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S spec1Star1 = typedQuestions S spec111 ∪ typedQuestions S spec1Ge21 := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_)
    (Finset.union_subset (subset_1Star1_of_111 S) (subset_1Star1_of_1Ge21 S))
  rw [Finset.mem_union, mem_typedQuestions_iff, mem_typedQuestions_iff, isTypedQuestion_iff,
    isTypedQuestion_iff]
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq
  have hpos : 1 ≤ pegColorCount S 1 (q 1) := pegColorCount_pos_of_mem hq.1 1
  by_cases h1 : pegColorCount S 1 (q 1) = 1
  · exact Or.inl ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => hq.2 0 | 1 => h1 | 2 => hq.2 2⟩
  · exact Or.inr ⟨hq.1, fun ⟨i, hi⟩ ↦ match i with
      | 0 => hq.2 0
      | 1 => by have : (⟨1, hi⟩ : Fin 3) = 1 := rfl; rw [this]; change 2 ≤ _; omega
      | 2 => hq.2 2⟩

lemma typedQuestions_specStar11_eq_union {c : ℕ} (S : Strategy 3 c) :
    typedQuestions S specStar11 = typedQuestions S spec111 ∪ typedQuestions S specGe211 := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_)
    (Finset.union_subset (subset_Star11_of_111 S) (subset_Star11_of_Ge211 S))
  rw [Finset.mem_union, mem_typedQuestions_iff, mem_typedQuestions_iff, isTypedQuestion_iff,
    isTypedQuestion_iff]
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq
  have hpos : 1 ≤ pegColorCount S 0 (q 0) := pegColorCount_pos_of_mem hq.1 0
  by_cases h1 : pegColorCount S 0 (q 0) = 1
  · exact Or.inl ⟨hq.1, fun ⟨i, _⟩ ↦ match i with | 0 => h1 | 1 => hq.2 1 | 2 => hq.2 2⟩
  · exact Or.inr ⟨hq.1, fun ⟨i, hi⟩ ↦ match i with
      | 0 => by have : (⟨0, hi⟩ : Fin 3) = 0 := rfl; rw [this]; change 2 ≤ _; omega
      | 1 => hq.2 1 | 2 => hq.2 2⟩

/-! ### Peg Symmetries, Permutations, and Indistinguishable Secrets -/

lemma spec111_comp (π : Equiv.Perm (Fin 3)) : spec111 ∘ π = spec111 := rfl

private lemma spec_eq {s₁ s₂ : Fin 3 → PegSpec}
    (h0 : s₁ 0 = s₂ 0) (h1 : s₁ 1 = s₂ 1) (h2 : s₁ 2 = s₂ 2) : s₁ = s₂ := by
  ext ⟨i, _⟩; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

/-- Peg transposition swapping pegs `1` and `2`. -/
@[expose] def perm1Star1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
/-- Cyclic peg permutation `0 ↦ 1 ↦ 2 ↦ 0`. -/
@[expose] def permStar11 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
/-- Peg transposition swapping pegs `0` and `1`. -/
@[expose] def permSwap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

@[simp] lemma perm1Star1_zero : perm1Star1 0 = 0 := by decide
@[simp] lemma perm1Star1_one : perm1Star1 1 = 2 := by decide
@[simp] lemma perm1Star1_two : perm1Star1 2 = 1 := by decide
lemma perm1Star1_symm : perm1Star1.symm = perm1Star1 := Equiv.symm_swap 1 2
@[simp] lemma permStar11_zero : permStar11 0 = 1 := by decide
@[simp] lemma permStar11_one : permStar11 1 = 2 := by decide
@[simp] lemma permStar11_two : permStar11 2 = 0 := by decide
@[simp] lemma permStar11_symm_zero : permStar11.symm 0 = 2 := by decide
@[simp] lemma permStar11_symm_one : permStar11.symm 1 = 0 := by decide
@[simp] lemma permStar11_symm_two : permStar11.symm 2 = 1 := by decide
@[simp] lemma permSwap01_zero : permSwap01 0 = 1 := by decide
@[simp] lemma permSwap01_one : permSwap01 1 = 0 := by decide
@[simp] lemma permSwap01_two : permSwap01 2 = 2 := by decide
lemma permSwap01_symm : permSwap01.symm = permSwap01 := Equiv.symm_swap 0 1

@[simp] lemma s11S_p1 : spec11Star ∘ perm1Star1 = spec1Star1 := spec_eq rfl rfl rfl
@[simp] lemma s11S_p1s : spec11Star ∘ perm1Star1.symm = spec1Star1 := spec_eq rfl rfl rfl
@[simp] lemma s11S_p2s : spec11Star ∘ permStar11.symm = specStar11 := spec_eq rfl rfl rfl
@[simp] lemma s11S_sw : spec11Star ∘ permSwap01.symm = spec11Star := spec_eq rfl rfl rfl
@[simp] lemma s11G_p1s : spec11Ge2 ∘ perm1Star1.symm = spec1Ge21 := spec_eq rfl rfl rfl
@[simp] lemma s1G1_p1s : spec1Ge21 ∘ perm1Star1.symm = spec11Ge2 := spec_eq rfl rfl rfl
@[simp] lemma sG11_p1s : specGe211 ∘ perm1Star1.symm = specGe211 := spec_eq rfl rfl rfl
@[simp] lemma s11G_p2s : spec11Ge2 ∘ permStar11.symm = specGe211 := spec_eq rfl rfl rfl
@[simp] lemma s1G1_p2s : spec1Ge21 ∘ permStar11.symm = spec11Ge2 := spec_eq rfl rfl rfl
@[simp] lemma sG11_p2s : specGe211 ∘ permStar11.symm = spec1Ge21 := spec_eq rfl rfl rfl
@[simp] lemma s11G_p2 : spec11Ge2 ∘ permStar11 = spec1Ge21 := spec_eq rfl rfl rfl
@[simp] lemma s1G1_p2 : spec1Ge21 ∘ permStar11 = specGe211 := spec_eq rfl rfl rfl
@[simp] lemma sG11_p2 : specGe211 ∘ permStar11 = spec11Ge2 := spec_eq rfl rfl rfl
@[simp] lemma s11G_sw : spec11Ge2 ∘ permSwap01.symm = spec11Ge2 := spec_eq rfl rfl rfl
@[simp] lemma s1G1_sw : spec1Ge21 ∘ permSwap01.symm = specGe211 := spec_eq rfl rfl rfl
@[simp] lemma sG11_sw : specGe211 ∘ permSwap01.symm = spec1Ge21 := spec_eq rfl rfl rfl

private lemma map_permutePegs_symm_map {c : ℕ} (π : Equiv.Perm (Fin 3))
    (T : Finset (Codeword 3 c)) :
    (T.map ⟨permutePegs π, permutePegs_injective π⟩).map
        ⟨permutePegs π.symm, permutePegs_injective π.symm⟩ = T := by
  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
    fun hx ↦ ⟨permutePegs π x, ⟨x, hx, rfl⟩, permutePegs_symm_apply π x⟩⟩

lemma mem_twoOneQuestions_exists_peg {c : ℕ} {S : Strategy 3 c} {q : Codeword 3 c} :
    q ∈ twoOneQuestions S ↔
      q ∈ S ∧ ∃ k : Fin 3, 2 ≤ pegColorCount S k (q k) ∧
        ∀ i : Fin 3, i ≠ k → pegColorCount S i (q i) = 1 := by
  rw [mem_twoOneQuestions_iff, mem_typedQuestions_iff, mem_typedQuestions_iff,
    mem_typedQuestions_iff, isTypedQuestion_iff, isTypedQuestion_iff, isTypedQuestion_iff]
  constructor
  · rintro (⟨hq, h⟩ | ⟨hq, h⟩ | ⟨hq, h⟩)
    · refine ⟨hq, 2, by simpa using h 2, fun ⟨i, _⟩ hik ↦ ?_⟩
      match i with | 0 => simpa using h 0 | 1 => simpa using h 1 | 2 => exact (hik rfl).elim
    · refine ⟨hq, 1, by simpa using h 1, fun ⟨i, _⟩ hik ↦ ?_⟩
      match i with | 0 => simpa using h 0 | 1 => exact (hik rfl).elim | 2 => simpa using h 2
    · refine ⟨hq, 0, by simpa using h 0, fun ⟨i, _⟩ hik ↦ ?_⟩
      match i with | 0 => exact (hik rfl).elim | 1 => simpa using h 1 | 2 => simpa using h 2
  · rintro ⟨hq, ⟨k, _⟩, hge, h1⟩
    match k with
    | 0 => refine Or.inr (Or.inr ⟨hq, fun ⟨i, _⟩ ↦ match i with
        | 0 => by simpa using hge
        | 1 => h1 1 (by simp [Fin.ext_iff]) | 2 => h1 2 (by simp [Fin.ext_iff])⟩)
    | 1 => refine Or.inr (Or.inl ⟨hq, fun ⟨i, _⟩ ↦ match i with
        | 0 => h1 0 (by simp [Fin.ext_iff]) | 1 => by simpa using hge
        | 2 => h1 2 (by simp [Fin.ext_iff])⟩)
    | 2 => refine Or.inl ⟨hq, fun ⟨i, _⟩ ↦ match i with
        | 0 => h1 0 (by simp [Fin.ext_iff]) | 1 => h1 1 (by simp [Fin.ext_iff])
        | 2 => by simpa using hge⟩

lemma twoOneQuestions_permutePegsStrategy {c : ℕ} (π : Equiv.Perm (Fin 3)) (S : Strategy 3 c) :
    twoOneQuestions (permutePegsStrategy π S) =
      (twoOneQuestions S).map ⟨permutePegs π, permutePegs_injective π⟩ := by
  ext q; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h; rw [mem_twoOneQuestions_exists_peg] at h; rcases h with ⟨hqS, k, hge, h1⟩
    refine ⟨permutePegs π.symm q, ?_, permutePegs_apply_symm π q⟩
    have hq0 : permutePegs π.symm q ∈ S := by
      rw [← mem_permutePegsStrategy_iff π, permutePegs_apply_symm]; exact hqS
    exact mem_twoOneQuestions_exists_peg.mpr ⟨hq0, π k, by simpa using hge, fun i hi ↦ by
      simpa using h1 (π.symm i) (fun heq ↦ hi (by simpa using congrArg π heq))⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    rw [mem_twoOneQuestions_exists_peg] at hq₀ ⊢; rcases hq₀ with ⟨hqS, k, hge, h1⟩
    exact ⟨(mem_permutePegsStrategy_iff π S q₀).mpr hqS, π.symm k, by simpa using hge,
      fun i hi ↦ by simpa using h1 (π i) (fun heq ↦ hi (by simpa using congrArg π.symm heq))⟩

@[simp] lemma card_twoOneQuestions_permutePegsStrategy {c : ℕ} (π : Equiv.Perm (Fin 3))
    (S : Strategy 3 c) :
    (twoOneQuestions (permutePegsStrategy π S)).card = (twoOneQuestions S).card := by
  rw [twoOneQuestions_permutePegsStrategy, Finset.card_map]

@[simp] lemma card_twoOneQuestions_relabelStrategy {c : ℕ} (σ : Equiv.Perm (Fin c))
    (S : Strategy 3 c) :
    (twoOneQuestions (relabelStrategy σ S)).card = (twoOneQuestions S).card := by
  simp [card_twoOneQuestions_eq]

private lemma exists_color_notMem {c : ℕ} (B : Finset (Fin c)) (hB : B.card < c) :
    ∃ x : Fin c, x ∉ B := by
  by_contra h; push Not at h
  have hcard : B.card = c := by simp [Finset.eq_univ_iff_forall.mpr h]
  omega

private lemma exists_two_colors_notMem {c : ℕ} (B : Finset (Fin c)) (hB : B.card + 1 < c) :
    ∃ x y : Fin c, x ≠ y ∧ x ∉ B ∧ y ∉ B := by
  obtain ⟨x, hx⟩ := exists_color_notMem B (by omega)
  obtain ⟨y, hy⟩ := exists_color_notMem (insert x B) (by
    rw [Finset.card_insert_of_notMem hx]; omega)
  rw [Finset.mem_insert, not_or] at hy
  exact ⟨x, y, Ne.symm hy.1, hx, hy.2⟩

private lemma exists_perm_two {c : ℕ} {a b u v : Fin c} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin c), σ a = u ∧ σ b = v := by
  let σ₁ : Equiv.Perm (Fin c) := Equiv.swap a u
  have hb : σ₁ b ≠ u := fun h ↦ hab (σ₁.injective (by simpa [σ₁] using h.symm))
  let σ₂ : Equiv.Perm (Fin c) := Equiv.swap (σ₁ b) v
  exact ⟨σ₁.trans σ₂, by simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hb.symm huv], by simp [σ₂]⟩

private lemma exists_perm_three {c : ℕ} {a b d u v w : Fin c}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ σ : Equiv.Perm (Fin c), σ a = u ∧ σ b = v ∧ σ d = w := by
  obtain ⟨σ₀, ha, hb⟩ := exists_perm_two hab huv
  have hdu : σ₀ d ≠ u := fun h ↦ had (σ₀.injective (ha.trans h.symm))
  have hdv : σ₀ d ≠ v := fun h ↦ hbd (σ₀.injective (hb.trans h.symm))
  let σ₁ : Equiv.Perm (Fin c) := Equiv.swap (σ₀ d) w
  refine ⟨σ₀.trans σ₁, ?_, ?_, by simp [σ₁]⟩
  · simp [ha, σ₁, Equiv.swap_apply_of_ne_of_ne hdu.symm huw]
  · simp [hb, σ₁, Equiv.swap_apply_of_ne_of_ne hdv.symm hvw]

/-- Color `col` does not appear on peg `i` in any question of `S` outside `A`. -/
def AvoidsOutside {c : ℕ} (S : Strategy 3 c) (A : Finset (Codeword 3 c)) (i : Fin 3)
    (col : Fin c) : Prop :=
  ∀ q ∈ S, q ∉ A → q i ≠ col

lemma avoidsOutside_of_missing {c : ℕ} {S : Strategy 3 c} (A : Finset (Codeword 3 c))
    {i : Fin 3} {col : Fin c} (h : col ∈ missingColors S i) :
    AvoidsOutside S A i col :=
  fun q hq _ ↦ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp h) q hq

private lemma avoidsOutside_of_once {c : ℕ} {S : Strategy 3 c} {A : Finset (Codeword 3 c)}
    {i : Fin 3} {col : Fin c} {q₀ : Codeword 3 c} (hA : q₀ ∈ A) (hq₀ : q₀ ∈ S)
    (h1 : pegColorCount S i (q₀ i) = 1) (hcol : col = q₀ i) :
    AvoidsOutside S A i col := by
  subst hcol; intro q hq hnotA
  exact ne_of_pegColorCount_eq_one hq₀ hq (fun heq ↦ hnotA (heq ▸ hA)) h1

lemma avoids_of_typed {c : ℕ} {S : Strategy 3 c} {A : Finset (Codeword 3 c)}
    {spec : Fin 3 → PegSpec} {q₀ : Codeword 3 c} {i : Fin 3} {col : Fin c}
    (hA : q₀ ∈ A) (hq₀ : q₀ ∈ typedQuestions S spec) (hsp : spec i = .exact 1)
    (hcol : col = q₀ i) : AvoidsOutside S A i col := by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq₀
  have h1 := hq₀.2 i
  rw [hsp, matches_exact] at h1
  exact avoidsOutside_of_once hA hq₀.1 h1 hcol

lemma ne_of_typed_exact_one {c : ℕ} {S : Strategy 3 c} {spec₁ spec₂ : Fin 3 → PegSpec}
    {q₁ q₂ : Codeword 3 c} {i : Fin 3} (hq₁ : q₁ ∈ typedQuestions S spec₁)
    (hq₂ : q₂ ∈ typedQuestions S spec₂) (hne : q₁ ≠ q₂) (hsp : spec₁ i = .exact 1) :
    q₁ i ≠ q₂ i := by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq₁ hq₂
  have h1 := hq₁.2 i
  rw [hsp, matches_exact] at h1
  exact (ne_of_pegColorCount_eq_one hq₁.1 hq₂.1 hne h1).symm

lemma ne_of_typed_ge_two_exact_one {c : ℕ} {S : Strategy 3 c}
    {spec₁ spec₂ : Fin 3 → PegSpec} {q₁ q₂ : Codeword 3 c} {i : Fin 3}
    (hq₁ : q₁ ∈ typedQuestions S spec₁) (hq₂ : q₂ ∈ typedQuestions S spec₂)
    (hsp₁ : spec₁ i = .atLeast 2) (hsp₂ : spec₂ i = .exact 1) :
    q₁ i ≠ q₂ i := by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff] at hq₁ hq₂
  have h1 := hq₁.2 i; have h2 := hq₂.2 i
  rw [hsp₁, matches_atLeast] at h1
  rw [hsp₂, matches_exact] at h2
  intro heq; rw [heq] at h1; omega

/-- Reusable indistinguishability lemma: if two distinct secrets `s₁ ≠ s₂` receive identical
black-peg answers on a finset `A` and on every peg `i` either agree (`s₁ i = s₂ i`) or both avoid
all questions of `S` outside `A`, then `S` is not feasible. -/
private lemma not_isFeasible_of_collision {c : ℕ} {S : Strategy 3 c}
    (A : Finset (Codeword 3 c)) {s₁ s₂ : Codeword 3 c} (hne : s₁ ≠ s₂)
    (hA : ∀ q ∈ A, blackPegs q s₁ = blackPegs q s₂)
    (hOut : ∀ i : Fin 3,
      s₁ i = s₂ i ∨ (AvoidsOutside S A i (s₁ i) ∧ AvoidsOutside S A i (s₂ i))) :
    ¬ IsFeasible S := by
  refine not_isFeasible_of_ne_of_blackPegs_eq hne fun q hq ↦ ?_
  by_cases hmem : q ∈ A
  · exact hA q hmem
  · rw [blackPegs_three, blackPegs_three]
    have hpeg : ∀ i : Fin 3, (if q i = s₁ i then 1 else 0) = (if q i = s₂ i then 1 else 0) := by
      intro i
      rcases hOut i with heq | ⟨h₁, h₂⟩
      · rw [heq]
      · simp [h₁ q hq hmem, h₂ q hq hmem]
    rw [hpeg 0, hpeg 1, hpeg 2]

private lemma blackPegs_codeword3 {c : ℕ} (q : Codeword 3 c)
    (a b d : Fin c) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    blackPegs q (codeword3 a b d hab had hbd) =
      (if q 0 = a then 1 else 0) + (if q 1 = b then 1 else 0) +
        (if q 2 = d then 1 else 0) := by
  rw [blackPegs_three]
  congr 1

private lemma not_isFeasible_of_pair {c : ℕ} {S : Strategy 3 c}
    (A : Finset (Codeword 3 c)) {a₁ b₁ d₁ a₂ b₂ d₂ : Fin c}
    (hab₁ : a₁ ≠ b₁) (had₁ : a₁ ≠ d₁) (hbd₁ : b₁ ≠ d₁)
    (hab₂ : a₂ ≠ b₂) (had₂ : a₂ ≠ d₂) (hbd₂ : b₂ ≠ d₂) (ha : a₁ ≠ a₂)
    (hA : ∀ q ∈ A,
      (if q 0 = a₁ then 1 else 0) + (if q 1 = b₁ then 1 else 0) + (if q 2 = d₁ then 1 else 0) =
      (if q 0 = a₂ then 1 else 0) + (if q 1 = b₂ then 1 else 0) + (if q 2 = d₂ then 1 else 0))
    (h0₁ : AvoidsOutside S A 0 a₁) (h0₂ : AvoidsOutside S A 0 a₂)
    (h1₁ : AvoidsOutside S A 1 b₁) (h1₂ : AvoidsOutside S A 1 b₂)
    (h2₁ : AvoidsOutside S A 2 d₁) (h2₂ : AvoidsOutside S A 2 d₂) :
    ¬ IsFeasible S := by
  let s₁ := codeword3 a₁ b₁ d₁ hab₁ had₁ hbd₁
  let s₂ := codeword3 a₂ b₂ d₂ hab₂ had₂ hbd₂
  have hne : s₁ ≠ s₂ := fun h ↦ ha (by simpa [s₁, s₂] using congrArg (fun q ↦ q 0) h)
  refine not_isFeasible_of_collision A hne (fun q hq ↦ ?_) (fun ⟨j, _⟩ ↦ ?_)
  · rw [blackPegs_codeword3, blackPegs_codeword3]; exact hA q hq
  · match j with
    | 0 => exact Or.inr ⟨h0₁, h0₂⟩
    | 1 => exact Or.inr ⟨h1₁, h1₂⟩
    | 2 => exact Or.inr ⟨h2₁, h2₂⟩

lemma collide3 {c : ℕ} {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q₂ q₃ : Codeword 3 c} {a₁ b₁ d₁ a₂ b₂ d₂ : Fin c}
    (h0₁ : AvoidsOutside S {q₁, q₂, q₃} 0 a₁) (h0₂ : AvoidsOutside S {q₁, q₂, q₃} 0 a₂)
    (h1₁ : AvoidsOutside S {q₁, q₂, q₃} 1 b₁) (h1₂ : AvoidsOutside S {q₁, q₂, q₃} 1 b₂)
    (h2₁ : AvoidsOutside S {q₁, q₂, q₃} 2 d₁) (h2₂ : AvoidsOutside S {q₁, q₂, q₃} 2 d₂)
    (hab₁ : a₁ ≠ b₁ := by grind) (had₁ : a₁ ≠ d₁ := by grind) (hbd₁ : b₁ ≠ d₁ := by grind)
    (hab₂ : a₂ ≠ b₂ := by grind) (had₂ : a₂ ≠ d₂ := by grind) (hbd₂ : b₂ ≠ d₂ := by grind)
    (ha : a₁ ≠ a₂ := by grind)
    (hq₁ : (if q₁ 0 = a₁ then 1 else 0) + (if q₁ 1 = b₁ then 1 else 0) +
      (if q₁ 2 = d₁ then 1 else 0) = (if q₁ 0 = a₂ then 1 else 0) +
      (if q₁ 1 = b₂ then 1 else 0) + (if q₁ 2 = d₂ then 1 else 0) := by grind)
    (hq₂ : (if q₂ 0 = a₁ then 1 else 0) + (if q₂ 1 = b₁ then 1 else 0) +
      (if q₂ 2 = d₁ then 1 else 0) = (if q₂ 0 = a₂ then 1 else 0) +
      (if q₂ 1 = b₂ then 1 else 0) + (if q₂ 2 = d₂ then 1 else 0) := by grind)
    (hq₃ : (if q₃ 0 = a₁ then 1 else 0) + (if q₃ 1 = b₁ then 1 else 0) +
      (if q₃ 2 = d₁ then 1 else 0) = (if q₃ 0 = a₂ then 1 else 0) +
      (if q₃ 1 = b₂ then 1 else 0) + (if q₃ 2 = d₂ then 1 else 0) := by grind) : False := by
  refine not_isFeasible_of_pair {q₁, q₂, q₃} hab₁ had₁ hbd₁ hab₂ had₂ hbd₂ ha (fun q hq ↦ ?_)
    h0₁ h0₂ h1₁ h1₂ h2₁ h2₂ hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

lemma collide2 {c : ℕ} {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q₂ : Codeword 3 c} {a₁ b₁ d₁ a₂ b₂ d₂ : Fin c}
    (h0₁ : AvoidsOutside S {q₁, q₂} 0 a₁) (h0₂ : AvoidsOutside S {q₁, q₂} 0 a₂)
    (h1₁ : AvoidsOutside S {q₁, q₂} 1 b₁) (h1₂ : AvoidsOutside S {q₁, q₂} 1 b₂)
    (h2₁ : AvoidsOutside S {q₁, q₂} 2 d₁) (h2₂ : AvoidsOutside S {q₁, q₂} 2 d₂)
    (hab₁ : a₁ ≠ b₁ := by grind) (had₁ : a₁ ≠ d₁ := by grind) (hbd₁ : b₁ ≠ d₁ := by grind)
    (hab₂ : a₂ ≠ b₂ := by grind) (had₂ : a₂ ≠ d₂ := by grind) (hbd₂ : b₂ ≠ d₂ := by grind)
    (ha : a₁ ≠ a₂ := by grind)
    (hq₁ : (if q₁ 0 = a₁ then 1 else 0) + (if q₁ 1 = b₁ then 1 else 0) +
      (if q₁ 2 = d₁ then 1 else 0) = (if q₁ 0 = a₂ then 1 else 0) +
      (if q₁ 1 = b₂ then 1 else 0) + (if q₁ 2 = d₂ then 1 else 0) := by grind)
    (hq₂ : (if q₂ 0 = a₁ then 1 else 0) + (if q₂ 1 = b₁ then 1 else 0) +
      (if q₂ 2 = d₁ then 1 else 0) = (if q₂ 0 = a₂ then 1 else 0) +
      (if q₂ 1 = b₂ then 1 else 0) + (if q₂ 2 = d₂ then 1 else 0) := by grind) : False := by
  refine not_isFeasible_of_pair {q₁, q₂} hab₁ had₁ hbd₁ hab₂ had₂ hbd₂ ha (fun q hq ↦ ?_)
    h0₁ h0₂ h1₁ h1₂ h2₁ h2₂ hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> assumption

/-! ### Lemma 2: Missing Colors and Two-Peg Multiplicity-One Questions -/

/-- On each peg of a feasible `3`-peg strategy for `c ≥ 5` colors, at most one color is missing. -/
theorem lem2a_missingColors_card_le_one {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (i : Fin 3) : (missingColors S i).card ≤ 1 := by
  have hzero : ∀ {T : Strategy 3 c}, IsFeasible T → (missingColors T 0).card ≤ 1 := by
    intro T hT; rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_colors_notMem ({a, b} : Finset (Fin c)) (by
      have := Finset.card_le_two (a := a) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
    let s₁ := codeword3 a x y (Ne.symm hx.1) (Ne.symm hy.1) hxy
    let s₂ := codeword3 b x y (Ne.symm hx.2) (Ne.symm hy.2) hxy
    have hne : s₁ ≠ s₂ := fun h ↦ hab (by simpa [s₁, s₂] using congrArg (fun q ↦ q 0) h)
    refine not_isFeasible_of_collision ∅ hne (by simp) (fun ⟨j, _⟩ ↦ match j with
      | 0 => Or.inr ⟨avoidsOutside_of_missing ∅ ha, avoidsOutside_of_missing ∅ hb⟩
      | 1 => Or.inl rfl | 2 => Or.inl rfl) hT
  simpa using hzero ((isFeasible_permutePegsStrategy_iff (Equiv.swap 0 i) S).mpr hS)

/-- No feasible `3`-peg strategy for `c ≥ 5` contains two `(1, 1, ⋆)`-questions that are disjoint
in pegs `{0, 1}`. -/
theorem lem2b_not_areDisjointInPegs_11Star {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q₂ : Codeword 3 c}
    (hq₁ : q₁ ∈ typedQuestions S spec11Star) (hq₂ : q₂ ∈ typedQuestions S spec11Star) :
    ¬ AreDisjointInPegs ({0, 1} : Finset (Fin 3)) q₁ q₂ := by
  intro hdisj; rw [areDisjointInPegs_iff] at hdisj
  have h00 : q₁ 0 ≠ q₂ 0 := hdisj 0 (by simp) 0 (by simp)
  have h01 : q₁ 0 ≠ q₂ 1 := hdisj 0 (by simp) 1 (by simp)
  have h10 : q₁ 1 ≠ q₂ 0 := hdisj 1 (by simp) 0 (by simp)
  have h11 : q₁ 1 ≠ q₂ 1 := hdisj 1 (by simp) 1 (by simp)
  obtain ⟨x, hx⟩ := exists_color_notMem ({q₁ 0, q₁ 1, q₂ 0, q₂ 1} : Finset (Fin c)) (by
    have h1 := Finset.card_insert_le (q₁ 0) ({q₁ 1, q₂ 0, q₂ 1} : Finset (Fin c))
    have h2 := Finset.card_insert_le (q₁ 1) ({q₂ 0, q₂ 1} : Finset (Fin c))
    have h3 := Finset.card_le_two (a := q₂ 0) (b := q₂ 1); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  let s₁ := codeword3 (q₁ 0) (q₂ 1) x h01 (Ne.symm hx.1) (Ne.symm hx.2.2.2)
  let s₂ := codeword3 (q₂ 0) (q₁ 1) x h10.symm (Ne.symm hx.2.2.1) (Ne.symm hx.2.1)
  have hne : s₁ ≠ s₂ := fun h ↦ h00 (by simpa [s₁, s₂] using congrArg (fun q ↦ q 0) h)
  refine not_isFeasible_of_collision {q₁, q₂} hne ?_ (fun ⟨j, _⟩ ↦ match j with
    | 0 => Or.inr ⟨avoids_of_typed (by simp) hq₁ rfl rfl, avoids_of_typed (by simp) hq₂ rfl rfl⟩
    | 1 => Or.inr ⟨avoids_of_typed (by simp) hq₂ rfl rfl, avoids_of_typed (by simp) hq₁ rfl rfl⟩
    | 2 => Or.inl rfl) hS
  intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · simp [blackPegs_codeword3, s₁, s₂, h00, h11]
  · simp [blackPegs_codeword3, s₁, s₂, h00.symm, h11.symm]

/-- No feasible `3`-peg strategy for `c ≥ 5` contains two `(1, ⋆, 1)`-questions that are disjoint
in pegs `{0, 2}`. -/
theorem lem2b_not_areDisjointInPegs_1Star1 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q₂ : Codeword 3 c}
    (hq₁ : q₁ ∈ typedQuestions S spec1Star1) (hq₂ : q₂ ∈ typedQuestions S spec1Star1) :
    ¬ AreDisjointInPegs ({0, 2} : Finset (Fin 3)) q₁ q₂ := fun hdisj ↦ by
  refine lem2b_not_areDisjointInPegs_11Star hc
    ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
    (q₁ := permutePegs perm1Star1 q₁) (q₂ := permutePegs perm1Star1 q₂)
    (by simpa using mem_typedQuestions_iff.mp hq₁)
    (by simpa using mem_typedQuestions_iff.mp hq₂) fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact hdisj _ (by simp) _ (by simp)

/-- No feasible `3`-peg strategy for `c ≥ 5` contains two `(⋆, 1, 1)`-questions that are disjoint
in pegs `{1, 2}`. -/
theorem lem2b_not_areDisjointInPegs_Star11 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q₂ : Codeword 3 c}
    (hq₁ : q₁ ∈ typedQuestions S specStar11) (hq₂ : q₂ ∈ typedQuestions S specStar11) :
    ¬ AreDisjointInPegs ({1, 2} : Finset (Fin 3)) q₁ q₂ := fun hdisj ↦ by
  refine lem2b_not_areDisjointInPegs_11Star hc
    ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
    (q₁ := permutePegs permStar11 q₁) (q₂ := permutePegs permStar11 q₂)
    (by simpa using mem_typedQuestions_iff.mp hq₁)
    (by simpa using mem_typedQuestions_iff.mp hq₂) fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact hdisj _ (by simp) _ (by simp)

/-- Any three `(1, 1, ⋆)`-questions in a feasible `3`-peg strategy (`c ≥ 5`) can be brought by a
color permutation into the cyclic normal form `(0 | 1 | ⋆)`, `(1 | 2 | ⋆)`, `(2 | 0 | ⋆)`. -/
theorem lem2c_three_11Star_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S spec11Star) (hcard : T.card = 3) :
    ∃ (σ : Equiv.Perm (Fin c)) (q₁ q₂ q₃ : Codeword 3 c),
      T = {q₁, q₂, q₃} ∧
        relabelColors σ q₁ 0 = ⟨0, by omega⟩ ∧ relabelColors σ q₁ 1 = ⟨1, by omega⟩ ∧
        relabelColors σ q₂ 0 = ⟨1, by omega⟩ ∧ relabelColors σ q₂ 1 = ⟨2, by omega⟩ ∧
        relabelColors σ q₃ 0 = ⟨2, by omega⟩ ∧ relabelColors σ q₃ 1 = ⟨0, by omega⟩ := by
  obtain ⟨r₁, r₂, r₃, hr₁₂, hr₁₃, hr₂₃, rfl⟩ := Finset.card_eq_three.mp hcard
  have hm₁ : r₁ ∈ typedQuestions S spec11Star := hT (by simp)
  have hm₂ : r₂ ∈ typedQuestions S spec11Star := hT (by simp)
  have hm₃ : r₃ ∈ typedQuestions S spec11Star := hT (by simp)
  let c₀ : Fin c := ⟨0, by omega⟩; let c₁ : Fin c := ⟨1, by omega⟩; let c₂ : Fin c := ⟨2, by omega⟩
  have hc₀₁ : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
  have hc₀₂ : c₀ ≠ c₂ := by simp [c₀, c₂, Fin.ext_iff]
  have hc₁₂ : c₁ ≠ c₂ := by simp [c₁, c₂, Fin.ext_iff]
  have h1_12 : r₁ 1 ≠ r₂ 1 := ne_of_typed_exact_one hm₁ hm₂ hr₁₂ rfl
  have h1_13 : r₁ 1 ≠ r₃ 1 := ne_of_typed_exact_one hm₁ hm₃ hr₁₃ rfl
  have h1_23 : r₂ 1 ≠ r₃ 1 := ne_of_typed_exact_one hm₂ hm₃ hr₂₃ rfl
  obtain ⟨σ₀, hσ₁, hσ₂, hσ₃⟩ := exists_perm_three
    (ne_of_typed_exact_one (i := 0) hm₁ hm₂ hr₁₂ rfl)
    (ne_of_typed_exact_one (i := 0) hm₁ hm₃ hr₁₃ rfl)
    (ne_of_typed_exact_one (i := 0) hm₂ hm₃ hr₂₃ rfl) hc₀₁ hc₀₂ hc₁₂
  have hmem_peg1 : ∀ r ∈ ({r₁, r₂, r₃} : Finset (Codeword 3 c)),
      σ₀ (r 1) ∈ ({c₀, c₁, c₂} : Finset (Fin c)) := by
    intro r hr; by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hdisj_one : ∀ w : Codeword 3 c, w ∈ typedQuestions S spec11Star → r ≠ w →
        w 1 ≠ r 0 → σ₀ (w 0) ∈ ({c₀, c₁, c₂} : Finset (Fin c)) →
        r ∈ typedQuestions S spec11Star → False := fun w hw hrw hw1r0 hw0 hrS ↦ by
      refine lem2b_not_areDisjointInPegs_11Star hc hS hrS hw fun i hi j hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact ne_of_typed_exact_one hrS hw hrw rfl
      · exact hw1r0.symm
      · intro heq; rw [← heq] at hw0; simp only [Finset.mem_insert, Finset.mem_singleton] at hw0
        tauto
      · exact ne_of_typed_exact_one hrS hw hrw rfl
    have hdisj_pair : ∀ u v : Codeword 3 c,
        u ∈ typedQuestions S spec11Star → v ∈ typedQuestions S spec11Star →
        u 1 ≠ v 1 → r ≠ u → r ≠ v → σ₀ (u 0) ∈ ({c₀, c₁, c₂} : Finset (Fin c)) →
        σ₀ (v 0) ∈ ({c₀, c₁, c₂} : Finset (Fin c)) → r ∈ typedQuestions S spec11Star → False :=
      fun u v hu hv huv₁ hru hrv hu0 hv0 hrS ↦ by
        by_cases hu1r0 : u 1 = r 0
        · exact hdisj_one v hv hrv (fun hv1 ↦ huv₁ (hu1r0.trans hv1.symm)) hv0 hrS
        · exact hdisj_one u hu hru hu1r0 hu0 hrS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl
    · exact hdisj_pair r₂ r₃ hm₂ hm₃ h1_23 hr₁₂ hr₁₃ (by simp [hσ₂]) (by simp [hσ₃]) hm₁
    · exact hdisj_pair r₁ r₃ hm₁ hm₃ h1_13 hr₁₂.symm hr₂₃ (by simp [hσ₁]) (by simp [hσ₃]) hm₂
    · exact hdisj_pair r₁ r₂ hm₁ hm₂ h1_12 hr₁₃.symm hr₂₃.symm (by simp [hσ₁]) (by simp [hσ₂]) hm₃
  have hp₁ := hmem_peg1 r₁ (by simp); have hp₂ := hmem_peg1 r₂ (by simp)
  have hp₃ := hmem_peg1 r₃ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂ hp₃
  have hne1 : σ₀ (r₁ 1) ≠ c₀ := hσ₁ ▸ σ₀.injective.ne (r₁.injective.ne (by decide))
  have hne2 : σ₀ (r₂ 1) ≠ c₁ := hσ₂ ▸ σ₀.injective.ne (r₂.injective.ne (by decide))
  have hne3 : σ₀ (r₃ 1) ≠ c₂ := hσ₃ ▸ σ₀.injective.ne (r₃.injective.ne (by decide))
  have hd12 := σ₀.injective.ne h1_12; have hd13 := σ₀.injective.ne h1_13
  have hd23 := σ₀.injective.ne h1_23
  rcases hp₁ with h | h1c1 | h1c2
  · exact (hne1 h).elim
  · have h3c0 : σ₀ (r₃ 1) = c₀ := by rcases hp₃ with h | h | h <;> grind
    have h2c2 : σ₀ (r₂ 1) = c₂ := by rcases hp₂ with h | h | h <;> grind
    exact ⟨σ₀, r₁, r₂, r₃, rfl, hσ₁, h1c1, hσ₂, h2c2, hσ₃, h3c0⟩
  · have h2c0 : σ₀ (r₂ 1) = c₀ := by rcases hp₂ with h | h | h <;> grind
    have h3c1 : σ₀ (r₃ 1) = c₁ := by rcases hp₃ with h | h | h <;> grind
    refine ⟨σ₀.trans (Equiv.swap c₁ c₂), r₁, r₃, r₂, by rw [Finset.pair_comm r₂ r₃], ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · simp [hσ₁, Equiv.swap_apply_of_ne_of_ne hc₀₁ hc₀₂]; rfl
    · simp [h1c2]; rfl
    · simp [hσ₃]; rfl
    · simp [h3c1]; rfl
    · simp [hσ₂]; rfl
    · simp [h2c0, Equiv.swap_apply_of_ne_of_ne hc₀₁ hc₀₂]; rfl

/-- Any three `(1, ⋆, 1)`-questions in a feasible `3`-peg strategy (`c ≥ 5`) can be brought by a
color permutation into the cyclic normal form `(0 | ⋆ | 1)`, `(1 | ⋆ | 2)`, `(2 | ⋆ | 0)`. -/
theorem lem2c_three_1Star1_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S spec1Star1) (hcard : T.card = 3) :
    ∃ (σ : Equiv.Perm (Fin c)) (q₁ q₂ q₃ : Codeword 3 c),
      T = {q₁, q₂, q₃} ∧
        relabelColors σ q₁ 0 = ⟨0, by omega⟩ ∧ relabelColors σ q₁ 2 = ⟨1, by omega⟩ ∧
        relabelColors σ q₂ 0 = ⟨1, by omega⟩ ∧ relabelColors σ q₂ 2 = ⟨2, by omega⟩ ∧
        relabelColors σ q₃ 0 = ⟨2, by omega⟩ ∧ relabelColors σ q₃ 2 = ⟨0, by omega⟩ := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs perm1Star1, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy perm1Star1 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p1s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨σ, q₁, q₂, q₃, hTeq, h10, h11, h20, h21, h30, h31⟩ :=
    lem2c_three_11Star_normal_form hc
      ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS) hT' (by simpa using hcard)
  refine ⟨σ, permutePegs perm1Star1.symm q₁, permutePegs perm1Star1.symm q₂,
    permutePegs perm1Star1.symm q₃, ?_,
    by simpa [perm1Star1_symm] using h10, by simpa [perm1Star1_symm] using h11,
    by simpa [perm1Star1_symm] using h20, by simpa [perm1Star1_symm] using h21,
    by simpa [perm1Star1_symm] using h30, by simpa [perm1Star1_symm] using h31⟩
  have hmap := congrArg (Finset.map ⟨permutePegs perm1Star1.symm,
    permutePegs_injective perm1Star1.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

/-- Any three `(⋆, 1, 1)`-questions in a feasible `3`-peg strategy (`c ≥ 5`) can be brought by a
color permutation into the cyclic normal form `(⋆ | 0 | 1)`, `(⋆ | 1 | 2)`, `(⋆ | 2 | 0)`. -/
theorem lem2c_three_Star11_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S specStar11) (hcard : T.card = 3) :
    ∃ (σ : Equiv.Perm (Fin c)) (q₁ q₂ q₃ : Codeword 3 c),
      T = {q₁, q₂, q₃} ∧
        relabelColors σ q₁ 1 = ⟨0, by omega⟩ ∧ relabelColors σ q₁ 2 = ⟨1, by omega⟩ ∧
        relabelColors σ q₂ 1 = ⟨1, by omega⟩ ∧ relabelColors σ q₂ 2 = ⟨2, by omega⟩ ∧
        relabelColors σ q₃ 1 = ⟨2, by omega⟩ ∧ relabelColors σ q₃ 2 = ⟨0, by omega⟩ := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs permStar11, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy permStar11 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p2s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨σ, q₁, q₂, q₃, hTeq, h10, h11, h20, h21, h30, h31⟩ :=
    lem2c_three_11Star_normal_form hc
      ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS) hT' (by simpa using hcard)
  refine ⟨σ, permutePegs permStar11.symm q₁, permutePegs permStar11.symm q₂,
    permutePegs permStar11.symm q₃, ?_,
    by simpa using h10, by simpa using h11,
    by simpa using h20, by simpa using h21,
    by simpa using h30, by simpa using h31⟩
  have hmap := congrArg (Finset.map ⟨permutePegs permStar11.symm,
    permutePegs_injective permStar11.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

/-- If `q` is a `(1, 1, ⋆)`-question of a feasible `3`-peg strategy (`c ≥ 5`), `q₃` is missing on
peg `0`, and `q₄` is missing on peg `1`, then `q₃ ≠ q₄` and `q 0 = q₄ ∨ q 1 = q₃`. -/
theorem lem2f_missing_ne_and_mem {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {q : Codeword 3 c} (hq : q ∈ typedQuestions S spec11Star)
    {q₃ q₄ : Fin c} (hq₃ : q₃ ∈ missingColors S 0) (hq₄ : q₄ ∈ missingColors S 1) :
    q₃ ≠ q₄ ∧ (q 0 = q₄ ∨ q 1 = q₃) := by
  have hqt := mem_typedQuestions_iff.mp hq
  have hq0_ne : q 0 ≠ q₃ := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hq₃) q hqt.1
  have hq1_ne : q 1 ≠ q₄ := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hq₄) q hqt.1
  have hor : q 0 = q₄ ∨ q 1 = q₃ := by
    by_contra hnot; push Not at hnot
    obtain ⟨x, hx⟩ := exists_color_notMem ({q 0, q 1, q₃, q₄} : Finset (Fin c)) (by
      have h1 := Finset.card_insert_le (q 0) ({q 1, q₃, q₄} : Finset (Fin c))
      have h2 := Finset.card_insert_le (q 1) ({q₃, q₄} : Finset (Fin c))
      have h3 := Finset.card_le_two (a := q₃) (b := q₄); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    let s₁ := codeword3 (q 0) q₄ x hnot.1 (Ne.symm hx.1) (Ne.symm hx.2.2.2)
    let s₂ := codeword3 q₃ (q 1) x hnot.2.symm (Ne.symm hx.2.2.1) (Ne.symm hx.2.1)
    have hne : s₁ ≠ s₂ := fun h ↦ hq0_ne (by simpa [s₁, s₂] using congrArg (fun r ↦ r 0) h)
    refine not_isFeasible_of_collision {q} hne ?_ (fun ⟨j, _⟩ ↦ ?_) hS
    · intro r hr; rw [Finset.mem_singleton.mp hr]
      simp [blackPegs_codeword3, s₁, s₂, hq0_ne, hq1_ne]
    · match j with
      | 0 => exact Or.inr ⟨avoids_of_typed (by simp) hq rfl rfl, avoidsOutside_of_missing {q} hq₃⟩
      | 1 => exact Or.inr ⟨avoidsOutside_of_missing {q} hq₄, avoids_of_typed (by simp) hq rfl rfl⟩
      | 2 => exact Or.inl rfl
  exact ⟨fun heq ↦ hor.elim (heq ▸ hq0_ne) (heq.symm ▸ hq1_ne), hor⟩

/-- If `q` is a `(1, ⋆, 1)`-question of a feasible `3`-peg strategy (`c ≥ 5`), `q₃` is missing on
peg `0`, and `q₄` is missing on peg `2`, then `q₃ ≠ q₄` and `q 0 = q₄ ∨ q 2 = q₃`. -/
theorem lem2f_missing_ne_and_mem_1Star1 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q : Codeword 3 c} (hq : q ∈ typedQuestions S spec1Star1)
    {q₃ q₄ : Fin c} (hq₃ : q₃ ∈ missingColors S 0) (hq₄ : q₄ ∈ missingColors S 2) :
    q₃ ≠ q₄ ∧ (q 0 = q₄ ∨ q 2 = q₃) := by
  have hq' : permutePegs perm1Star1 q ∈
      typedQuestions (permutePegsStrategy perm1Star1 S) spec11Star := by
    simpa using mem_typedQuestions_iff.mp hq
  simpa [perm1Star1_symm] using lem2f_missing_ne_and_mem hc
    ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS) hq'
    (by simpa [perm1Star1_symm] using hq₃) (by simpa [perm1Star1_symm] using hq₄)

/-- If `q` is a `(⋆, 1, 1)`-question of a feasible `3`-peg strategy (`c ≥ 5`), `q₃` is missing on
peg `1`, and `q₄` is missing on peg `2`, then `q₃ ≠ q₄` and `q 1 = q₄ ∨ q 2 = q₃`. -/
theorem lem2f_missing_ne_and_mem_Star11 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q : Codeword 3 c} (hq : q ∈ typedQuestions S specStar11)
    {q₃ q₄ : Fin c} (hq₃ : q₃ ∈ missingColors S 1) (hq₄ : q₄ ∈ missingColors S 2) :
    q₃ ≠ q₄ ∧ (q 1 = q₄ ∨ q 2 = q₃) := by
  have hq' : permutePegs permStar11 q ∈
      typedQuestions (permutePegsStrategy permStar11 S) spec11Star := by
    simpa using mem_typedQuestions_iff.mp hq
  simpa using lem2f_missing_ne_and_mem hc
    ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS) hq'
    (by simpa using hq₃) (by simpa using hq₄)

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains at least three `(1, 1, ⋆)`-questions, then
at least one of pegs `0` and `1` has no missing colors. -/
theorem lem2d_three_11Star_exists_full_peg {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h3 : 3 ≤ (typedQuestions S spec11Star).card) :
    missingColors S 0 = ∅ ∨ missingColors S 1 = ∅ := by
  by_contra hnot; push Not at hnot
  obtain ⟨a₀, ha₀⟩ := hnot.1; obtain ⟨b₀, hb₀⟩ := hnot.2
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨σ, q₁, q₂, q₃, hTeq, h10, h11, h20, _, _, h31⟩ :=
    lem2c_three_11Star_normal_form hc hS hT hcard
  have hq₁ : q₁ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  have hq₂ : q₂ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  have hq₃ : q₃ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  rcases (lem2f_missing_ne_and_mem hc hS hq₁ ha₀ hb₀).2 with hb | ha
  · exact pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hb₀) q₃
      (mem_typedQuestions_iff.mp hq₃).1 (σ.injective (by simpa [hb] using h31.trans h10.symm))
  · exact pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp ha₀) q₂
      (mem_typedQuestions_iff.mp hq₂).1 (σ.injective (by simpa [ha] using h20.trans h11.symm))

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains at least three `(1, ⋆, 1)`-questions, then
at least one of pegs `0` and `2` has no missing colors. -/
theorem lem2d_three_1Star1_exists_full_peg {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h3 : 3 ≤ (typedQuestions S spec1Star1).card) :
    missingColors S 0 = ∅ ∨ missingColors S 2 = ∅ := by
  have h3' : 3 ≤ (typedQuestions (permutePegsStrategy perm1Star1 S) spec11Star).card := by
    simpa using h3
  simpa [perm1Star1_symm] using lem2d_three_11Star_exists_full_peg hc
    ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS) h3'

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains at least three `(⋆, 1, 1)`-questions, then
at least one of pegs `1` and `2` has no missing colors. -/
theorem lem2d_three_Star11_exists_full_peg {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h3 : 3 ≤ (typedQuestions S specStar11).card) :
    missingColors S 1 = ∅ ∨ missingColors S 2 = ∅ := by
  have h3' : 3 ≤ (typedQuestions (permutePegsStrategy permStar11 S) spec11Star).card := by
    simpa using h3
  simpa using lem2d_three_11Star_exists_full_peg hc
    ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS) h3'

/-- Every feasible `3`-peg strategy (`c ≥ 5`) contains at most three `(1, 1, ⋆)`-questions. -/
theorem lem2e_card_11Star_le_three {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : (typedQuestions S spec11Star).card ≤ 3 := by
  by_contra hlt
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (n := 3) (by omega : 3 ≤
    (typedQuestions S spec11Star).card)
  obtain ⟨σ, q₁, q₂, q₃, hTeq, h10, h11, h20, _, _, h31⟩ :=
    lem2c_three_11Star_normal_form hc hS hT hcard
  have hsdiff : ((typedQuestions S spec11Star) \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨q₄, hq₄mem⟩ := hsdiff
  rw [Finset.mem_sdiff, hTeq] at hq₄mem; rcases hq₄mem with ⟨hq₄, hnotT⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
  have hq₁ : q₁ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  have hq₂ : q₂ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  have hq₃ : q₃ ∈ typedQuestions S spec11Star := hT (by simp [hTeq])
  have hq₂0_eq_q₁1 : q₂ 0 = q₁ 1 := σ.injective (by simpa using h20.trans h11.symm)
  have hq₃1_eq_q₁0 : q₃ 1 = q₁ 0 := σ.injective (by simpa using h31.trans h10.symm)
  refine lem2b_not_areDisjointInPegs_11Star hc hS hq₁ hq₄ fun i hi j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact ne_of_typed_exact_one hq₁ hq₄ (Ne.symm hnotT.1) rfl
  · exact hq₃1_eq_q₁0 ▸ ne_of_typed_exact_one hq₃ hq₄ (Ne.symm hnotT.2.2) rfl
  · exact hq₂0_eq_q₁1 ▸ ne_of_typed_exact_one hq₂ hq₄ (Ne.symm hnotT.2.1) rfl
  · exact ne_of_typed_exact_one hq₁ hq₄ (Ne.symm hnotT.1) rfl

/-- Every feasible `3`-peg strategy (`c ≥ 5`) contains at most three `(1, ⋆, 1)`-questions. -/
theorem lem2e_card_1Star1_le_three {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : (typedQuestions S spec1Star1).card ≤ 3 := by
  simpa using lem2e_card_11Star_le_three hc
    ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)

/-- Every feasible `3`-peg strategy (`c ≥ 5`) contains at most three `(⋆, 1, 1)`-questions. -/
theorem lem2e_card_Star11_le_three {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : (typedQuestions S specStar11).card ≤ 3 := by
  simpa using lem2e_card_11Star_le_three hc
    ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)

/-- Normal form for two `(1, 1, ⋆)`-questions in the presence of missing colors `q₁` on peg `0`
and `q₂` on peg `1` (`c ≥ 5`): up to color permutation and question ordering, `q₁ ↦ 2`, `q₂ ↦ 0`,
and the two questions have `(peg 0, peg 1)` entries `(0, 1)` and `(1, 2)`. -/
theorem lem2g_two_11Star_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S spec11Star) (hcard : T.card = 2)
    {q₁ q₂ : Fin c} (hq₁ : q₁ ∈ missingColors S 0) (hq₂ : q₂ ∈ missingColors S 1) :
    ∃ (σ : Equiv.Perm (Fin c)) (r₁ r₂ : Codeword 3 c),
      T = {r₁, r₂} ∧ σ q₁ = ⟨2, by omega⟩ ∧ σ q₂ = ⟨0, by omega⟩ ∧
        relabelColors σ r₁ 0 = ⟨0, by omega⟩ ∧ relabelColors σ r₁ 1 = ⟨1, by omega⟩ ∧
        relabelColors σ r₂ 0 = ⟨1, by omega⟩ ∧ relabelColors σ r₂ 1 = ⟨2, by omega⟩ := by
  obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hcard
  have hm₁ : u₁ ∈ typedQuestions S spec11Star := hT (by simp)
  have hm₂ : u₂ ∈ typedQuestions S spec11Star := hT (by simp)
  obtain ⟨hq₁₂, hor₁⟩ := lem2f_missing_ne_and_mem hc hS hm₁ hq₁ hq₂
  obtain ⟨_, hor₂⟩ := lem2f_missing_ne_and_mem hc hS hm₂ hq₁ hq₂
  have hex : ∃ r₁ r₂ : Codeword 3 c,
      ({u₁, u₂} : Finset (Codeword 3 c)) = {r₁, r₂} ∧ r₁ ≠ r₂ ∧
        r₁ ∈ typedQuestions S spec11Star ∧ r₂ ∈ typedQuestions S spec11Star ∧
        r₁ 0 = q₂ ∧ r₂ 1 = q₁ := by
    rcases hor₁ with h10 | h11 <;> rcases hor₂ with h20 | h21
    · exact (ne_of_typed_exact_one hm₁ hm₂ hu₁₂ rfl (h10.trans h20.symm)).elim
    · exact ⟨u₁, u₂, rfl, hu₁₂, hm₁, hm₂, h10, h21⟩
    · exact ⟨u₂, u₁, Finset.pair_comm u₁ u₂, hu₁₂.symm, hm₂, hm₁, h20, h11⟩
    · exact (ne_of_typed_exact_one hm₁ hm₂ hu₁₂ rfl (h11.trans h21.symm)).elim
  obtain ⟨r₁, r₂, hTeq, hr₁₂, hrm₁, hrm₂, hr₁0, hr₂1⟩ := hex
  have hmid : r₁ 1 = r₂ 0 := by
    by_contra hne_mid
    refine lem2b_not_areDisjointInPegs_11Star hc hS hrm₁ hrm₂ fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ne_of_typed_exact_one hrm₁ hrm₂ hr₁₂ rfl
    · rw [hr₁0, hr₂1]; exact hq₁₂.symm
    · exact hne_mid
    · exact ne_of_typed_exact_one hrm₁ hrm₂ hr₁₂ rfl
  have hq₂_ne_m : q₂ ≠ r₁ 1 := hr₁0 ▸ r₁.injective.ne (by decide)
  have hm_ne_q₁ : r₁ 1 ≠ q₁ := hmid.symm ▸ hr₂1 ▸ r₂.injective.ne (by decide)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three hq₂_ne_m hq₁₂.symm hm_ne_q₁
    (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩)
    (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin c) ≠ ⟨2, by omega⟩)
    (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin c) ≠ ⟨2, by omega⟩)
  exact ⟨σ, r₁, r₂, hTeq, hσ2, hσ0, by simpa [hr₁0] using hσ0, hσ1,
    by simpa [← hmid] using hσ1, by simpa [hr₂1] using hσ2⟩

/-- Normal form for two `(1, ⋆, 1)`-questions in the presence of missing colors `q₁` on peg `0`
and `q₂` on peg `2` (`c ≥ 5`): up to color permutation and question ordering, `q₁ ↦ 2`, `q₂ ↦ 0`,
and the two questions have `(peg 0, peg 2)` entries `(0, 1)` and `(1, 2)`. -/
theorem lem2g_two_1Star1_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S spec1Star1) (hcard : T.card = 2)
    {q₁ q₂ : Fin c} (hq₁ : q₁ ∈ missingColors S 0) (hq₂ : q₂ ∈ missingColors S 2) :
    ∃ (σ : Equiv.Perm (Fin c)) (r₁ r₂ : Codeword 3 c),
      T = {r₁, r₂} ∧ σ q₁ = ⟨2, by omega⟩ ∧ σ q₂ = ⟨0, by omega⟩ ∧
        relabelColors σ r₁ 0 = ⟨0, by omega⟩ ∧ relabelColors σ r₁ 2 = ⟨1, by omega⟩ ∧
        relabelColors σ r₂ 0 = ⟨1, by omega⟩ ∧ relabelColors σ r₂ 2 = ⟨2, by omega⟩ := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs perm1Star1, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy perm1Star1 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p1s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨σ, r₁, r₂, hTeq, hσ1, hσ2, h10, h11, h20, h21⟩ :=
    lem2g_two_11Star_normal_form hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      hT' (by simpa using hcard)
      (by simpa [perm1Star1_symm] using hq₁) (by simpa [perm1Star1_symm] using hq₂)
  refine ⟨σ, permutePegs perm1Star1.symm r₁, permutePegs perm1Star1.symm r₂, ?_, hσ1, hσ2,
    by simpa [perm1Star1_symm] using h10, by simpa [perm1Star1_symm] using h11,
    by simpa [perm1Star1_symm] using h20, by simpa [perm1Star1_symm] using h21⟩
  have hmap := congrArg (Finset.map ⟨permutePegs perm1Star1.symm,
    permutePegs_injective perm1Star1.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

/-- Normal form for two `(⋆, 1, 1)`-questions in the presence of missing colors `q₁` on peg `1`
and `q₂` on peg `2` (`c ≥ 5`): up to color permutation and question ordering, `q₁ ↦ 2`, `q₂ ↦ 0`,
and the two questions have `(peg 1, peg 2)` entries `(0, 1)` and `(1, 2)`. -/
theorem lem2g_two_Star11_normal_form {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {T : Finset (Codeword 3 c)}
    (hT : T ⊆ typedQuestions S specStar11) (hcard : T.card = 2)
    {q₁ q₂ : Fin c} (hq₁ : q₁ ∈ missingColors S 1) (hq₂ : q₂ ∈ missingColors S 2) :
    ∃ (σ : Equiv.Perm (Fin c)) (r₁ r₂ : Codeword 3 c),
      T = {r₁, r₂} ∧ σ q₁ = ⟨2, by omega⟩ ∧ σ q₂ = ⟨0, by omega⟩ ∧
        relabelColors σ r₁ 1 = ⟨0, by omega⟩ ∧ relabelColors σ r₁ 2 = ⟨1, by omega⟩ ∧
        relabelColors σ r₂ 1 = ⟨1, by omega⟩ ∧ relabelColors σ r₂ 2 = ⟨2, by omega⟩ := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs permStar11, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy permStar11 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p2s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨σ, r₁, r₂, hTeq, hσ1, hσ2, h10, h11, h20, h21⟩ :=
    lem2g_two_11Star_normal_form hc ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
      hT' (by simpa using hcard) (by simpa using hq₁) (by simpa using hq₂)
  refine ⟨σ, permutePegs permStar11.symm r₁, permutePegs permStar11.symm r₂, ?_, hσ1, hσ2,
    by simpa using h10, by simpa using h11, by simpa using h20, by simpa using h21⟩
  have hmap := congrArg (Finset.map ⟨permutePegs permStar11.symm,
    permutePegs_injective permStar11.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

/-! ### Lemma 3: Bounds on `(1, 1, 1)`-Questions -/

private lemma lem3a_cycle_contradiction {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {H₁ H₂ H₃ : Codeword 3 c}
    (hH₁ : H₁ ∈ typedQuestions S spec111) (hH₂ : H₂ ∈ typedQuestions S spec111)
    (hH₃ : H₃ ∈ typedQuestions S spec11Star) (hH₁₂ : H₁ ≠ H₂)
    {u v w : Fin c} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h10 : H₁ 0 = u) (h11 : H₁ 1 = v)
    (h20 : H₂ 0 = v) (h21 : H₂ 1 = w)
    (h30 : H₃ 0 = w) (h31 : H₃ 1 = u) : False := by
  have hH₂_2 : H₂ 2 = u := by
    by_contra hne
    refine lem2b_not_areDisjointInPegs_1Star1 hc hS
      (subset_1Star1_of_111 S hH₁) (subset_1Star1_of_111 S hH₂) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [h10, h20]; exact huv
    · rw [h10]; exact Ne.symm hne
    · rw [h20]; exact h11 ▸ H₁.injective.ne (by decide)
    · exact ne_of_typed_exact_one hH₁ hH₂ hH₁₂ rfl
  have hH₁_2 : H₁ 2 = w := by
    by_contra hne
    refine lem2b_not_areDisjointInPegs_Star11 hc hS
      (subset_Star11_of_111 S hH₁) (subset_Star11_of_111 S hH₂) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [h11, h21]; exact hvw
    · rw [h11, hH₂_2]; exact huv.symm
    · rw [h21]; exact hne
    · rw [hH₂_2]; exact h10 ▸ H₁.injective.ne (by decide)
  have hH₃_2_ne_w : H₃ 2 ≠ w := h30 ▸ H₃.injective.ne (by decide)
  have hH₃_2_ne_u : H₃ 2 ≠ u := h31 ▸ H₃.injective.ne (by decide)
  let A : Finset (Codeword 3 c) := {H₁, H₂, H₃}
  refine not_isFeasible_of_pair A huv.symm hvw huw hvw.symm huw.symm huv.symm hvw (fun q hq ↦ ?_)
    (avoids_of_typed (by simp [A]) hH₂ rfl h20.symm)
    (avoids_of_typed (by simp [A]) hH₃ rfl h30.symm)
    (avoids_of_typed (by simp [A]) hH₃ rfl h31.symm)
    (avoids_of_typed (by simp [A]) hH₁ rfl h11.symm)
    (avoids_of_typed (by simp [A]) hH₁ rfl hH₁_2.symm)
    (avoids_of_typed (by simp [A]) hH₂ rfl hH₂_2.symm) hS
  simp only [A, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> grind

lemma three_11Star_cycle {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {T : Finset (Codeword 3 c)} (hT : T ⊆ typedQuestions S spec11Star) (hcard : T.card = 3) :
    ∃ (r₁ r₂ r₃ : Codeword 3 c) (u v w : Fin c),
      T = {r₁, r₂, r₃} ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        r₁ 0 = u ∧ r₁ 1 = v ∧ r₂ 0 = v ∧ r₂ 1 = w ∧ r₃ 0 = w ∧ r₃ 1 = u := by
  obtain ⟨σ, r₁, r₂, r₃, hTeq, h10, h11, h20, h21, h30, h31⟩ :=
    lem2c_three_11Star_normal_form hc hS hT hcard
  let u := σ.symm ⟨0, by omega⟩; let v := σ.symm ⟨1, by omega⟩; let w := σ.symm ⟨2, by omega⟩
  have huv : u ≠ v := σ.symm.injective.ne (by simp [Fin.ext_iff])
  have huw : u ≠ w := σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hvw : v ≠ w := σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hr10 : r₁ 0 = u := by simpa [u] using congrArg σ.symm h10
  have hr11 : r₁ 1 = v := by simpa [v] using congrArg σ.symm h11
  have hr20 : r₂ 0 = v := by simpa [v] using congrArg σ.symm h20
  have hr21 : r₂ 1 = w := by simpa [w] using congrArg σ.symm h21
  have hr30 : r₃ 0 = w := by simpa [w] using congrArg σ.symm h30
  have hr31 : r₃ 1 = u := by simpa [u] using congrArg σ.symm h31
  exact ⟨r₁, r₂, r₃, u, v, w, hTeq,
    fun h ↦ huv (hr10 ▸ hr20 ▸ congrArg (fun x ↦ x 0) h),
    fun h ↦ huw (hr10 ▸ hr30 ▸ congrArg (fun x ↦ x 0) h),
    fun h ↦ hvw (hr20 ▸ hr30 ▸ congrArg (fun x ↦ x 0) h),
    huv, huw, hvw, hr10, hr11, hr20, hr21, hr30, hr31⟩

lemma three_11Star_pinned {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q₂ q₃ : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec11Star)
    (hq₂ : q₂ ∈ typedQuestions S spec11Star) (hq₃ : q₃ ∈ typedQuestions S spec11Star)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ (r₂ r₃ : Codeword 3 c) (u v w : Fin c),
      ({q₂, q₃} : Finset (Codeword 3 c)) = {r₂, r₃} ∧ r₂ ≠ r₃ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        q₁ 0 = u ∧ q₁ 1 = v ∧ r₂ 0 = v ∧ r₂ 1 = w ∧ r₃ 0 = w ∧ r₃ 1 = u := by
  let T : Finset (Codeword 3 c) := {q₁, q₂, q₃}
  have hT : T ⊆ typedQuestions S spec11Star := by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  obtain ⟨r₁, r₂, r₃, u, v, w, hTeq, hr12, hr13, hr23, huv, huw, hvw,
    hr10, hr11, hr20, hr21, hr30, hr31⟩ := three_11Star_cycle hc hS hT hcard
  have hmem : q₁ ∈ ({r₁, r₂, r₃} : Finset (Codeword 3 c)) := by rw [← hTeq]; simp [T]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · refine ⟨r₂, r₃, u, v, w, ?_, hr23, huv, huw, hvw, hr10, hr11, hr20, hr21, hr30, hr31⟩
    have her := congrArg (fun U : Finset (Codeword 3 c) ↦ U.erase q₁) hTeq
    simpa [T, h12, h13, hr12, hr13] using her
  · refine ⟨r₃, r₁, v, w, u, ?_, hr13.symm, hvw, huv.symm, huw.symm,
      hr20, hr21, hr30, hr31, hr10, hr11⟩
    have hTeq' : T = {q₁, r₃, r₁} := by
      ext x; have := congrArg (x ∈ ·) hTeq; simp only [Finset.mem_insert,
        Finset.mem_singleton] at this ⊢; tauto
    have her := congrArg (fun U : Finset (Codeword 3 c) ↦ U.erase q₁) hTeq'
    simpa [T, h12, h13, hr23, hr12.symm] using her
  · refine ⟨r₁, r₂, w, u, v, ?_, hr12, huw.symm, hvw.symm, huv,
      hr30, hr31, hr10, hr11, hr20, hr21⟩
    have hTeq' : T = {q₁, r₁, r₂} := by
      ext x; have := congrArg (x ∈ ·) hTeq; simp only [Finset.mem_insert,
        Finset.mem_singleton] at this ⊢; tauto
    have her := congrArg (fun U : Finset (Codeword 3 c) ↦ U.erase q₁) hTeq'
    simpa [T, h12, h13, hr13.symm, hr23.symm] using her

lemma three_1Star1_cycle {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {T : Finset (Codeword 3 c)} (hT : T ⊆ typedQuestions S spec1Star1) (hcard : T.card = 3) :
    ∃ (r₁ r₂ r₃ : Codeword 3 c) (u v w : Fin c),
      T = {r₁, r₂, r₃} ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        r₁ 0 = u ∧ r₁ 2 = v ∧ r₂ 0 = v ∧ r₂ 2 = w ∧ r₃ 0 = w ∧ r₃ 2 = u := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs perm1Star1, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy perm1Star1 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p1s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨r₁, r₂, r₃, u, v, w, hTeq, hr12, hr13, hr23, huv, huw, hvw,
    h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_cycle hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS) hT'
      (by simpa using hcard)
  refine ⟨permutePegs perm1Star1.symm r₁, permutePegs perm1Star1.symm r₂,
    permutePegs perm1Star1.symm r₃, u, v, w, ?_,
    (permutePegs_injective _).ne hr12, (permutePegs_injective _).ne hr13,
    (permutePegs_injective _).ne hr23, huv, huw, hvw,
    by simpa [perm1Star1_symm] using h10, by simpa [perm1Star1_symm] using h11,
    by simpa [perm1Star1_symm] using h20, by simpa [perm1Star1_symm] using h21,
    by simpa [perm1Star1_symm] using h30, by simpa [perm1Star1_symm] using h31⟩
  have hmap := congrArg (Finset.map ⟨permutePegs perm1Star1.symm,
    permutePegs_injective perm1Star1.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

lemma three_Star11_cycle {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {T : Finset (Codeword 3 c)} (hT : T ⊆ typedQuestions S specStar11) (hcard : T.card = 3) :
    ∃ (r₁ r₂ r₃ : Codeword 3 c) (u v w : Fin c),
      T = {r₁, r₂, r₃} ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        r₁ 1 = u ∧ r₁ 2 = v ∧ r₂ 1 = v ∧ r₂ 2 = w ∧ r₃ 1 = w ∧ r₃ 2 = u := by
  let emb : Codeword 3 c ↪ Codeword 3 c := ⟨permutePegs permStar11, permutePegs_injective _⟩
  have hT' : T.map emb ⊆ typedQuestions (permutePegsStrategy permStar11 S) spec11Star := by
    rw [typedQuestions_permutePegsStrategy, s11S_p2s]; exact Finset.map_subset_map.mpr hT
  obtain ⟨r₁, r₂, r₃, u, v, w, hTeq, hr12, hr13, hr23, huv, huw, hvw,
    h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_cycle hc ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS) hT'
      (by simpa using hcard)
  refine ⟨permutePegs permStar11.symm r₁, permutePegs permStar11.symm r₂,
    permutePegs permStar11.symm r₃, u, v, w, ?_,
    (permutePegs_injective _).ne hr12, (permutePegs_injective _).ne hr13,
    (permutePegs_injective _).ne hr23, huv, huw, hvw,
    by simpa using h10, by simpa using h11, by simpa using h20, by simpa using h21,
    by simpa using h30, by simpa using h31⟩
  have hmap := congrArg (Finset.map ⟨permutePegs permStar11.symm,
    permutePegs_injective permStar11.symm⟩) hTeq
  rw [map_permutePegs_symm_map] at hmap; simpa using hmap

private lemma lem3a_11Star {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q₂ q : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec111)
    (hq₂ : q₂ ∈ typedQuestions S spec111) (hq₁₂ : q₁ ≠ q₂)
    (hq : q ∈ typedQuestions S spec11Star) : q = q₁ ∨ q = q₂ := by
  by_contra hnot; push Not at hnot
  obtain ⟨r₂, r₃, u, v, w, hpair, hr23, huv, huw, hvw, hr10, hr11, hr20, hr21, hr30, hr31⟩ :=
    three_11Star_pinned hc hS hq (subset_11Star_of_111 S hq₁) (subset_11Star_of_111 S hq₂)
      hnot.1 hnot.2 hq₁₂
  have hr₂_111 : r₂ ∈ typedQuestions S spec111 := by
    have hm : r₂ ∈ ({q₁, q₂} : Finset (Codeword 3 c)) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hr₃_111 : r₃ ∈ typedQuestions S spec111 := by
    have hm : r₃ ∈ ({q₁, q₂} : Finset (Codeword 3 c)) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  exact lem3a_cycle_contradiction hc hS hr₂_111 hr₃_111 hq hr23
    hvw huv.symm huw.symm hr20 hr21 hr30 hr31 hr10 hr11

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains two distinct `(1, 1, 1)`-questions `q₁` and
`q₂`, then it contains no other `(⋆, 1, 1)`-, `(1, ⋆, 1)`-, or `(1, 1, ⋆)`-questions. -/
theorem lem3a_no_extra_star_of_two_111 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q₂ q : Codeword 3 c}
    (hq₁ : q₁ ∈ typedQuestions S spec111) (hq₂ : q₂ ∈ typedQuestions S spec111) (hq₁₂ : q₁ ≠ q₂)
    (hq : q ∈ typedQuestions S specStar11 ∪ typedQuestions S spec1Star1 ∪
      typedQuestions S spec11Star) :
    q = q₁ ∨ q = q₂ := by
  simp only [Finset.mem_union] at hq; rcases hq with (hq | hq) | hq
  · simpa using lem3a_11Star hc ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
      (q := permutePegs permStar11 q)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₁)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₂)
      ((permutePegs_injective permStar11).ne hq₁₂)
      (by simpa using mem_typedQuestions_iff.mp hq)
  · simpa using lem3a_11Star hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      (q := permutePegs perm1Star1 q)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₁)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₂)
      ((permutePegs_injective perm1Star1).ne hq₁₂)
      (by simpa using mem_typedQuestions_iff.mp hq)
  · exact lem3a_11Star hc hS hq₁ hq₂ hq₁₂ hq

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains at least two `(1, 1, 1)`-questions, then
`twoOneQuestions S = ∅`. -/
lemma twoOneQuestions_eq_empty_of_two_111 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h2 : 2 ≤ (typedQuestions S spec111).card) :
    twoOneQuestions S = ∅ := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨q₁, q₂, hq₁₂, rfl⟩ := Finset.card_eq_two.mp hcard
  have hq₁ : q₁ ∈ typedQuestions S spec111 := hT (by simp)
  have hq₂ : q₂ ∈ typedQuestions S spec111 := hT (by simp)
  rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
  have hstar : q ∈ typedQuestions S specStar11 ∪ typedQuestions S spec1Star1 ∪
      typedQuestions S spec11Star := by
    rw [mem_twoOneQuestions_iff] at hq; simp only [Finset.mem_union]
    rcases hq with h | h | h
    · exact Or.inr (subset_11Star_of_11Ge2 S h)
    · exact Or.inl (Or.inr (subset_1Star1_of_1Ge21 S h))
    · exact Or.inl (Or.inl (subset_Star11_of_Ge211 S h))
  have hor := lem3a_no_extra_star_of_two_111 hc hS hq₁ hq₂ hq₁₂ hstar
  have h111 : q ∈ typedQuestions S spec111 := by rcases hor with rfl | rfl <;> assumption
  rw [mem_twoOneQuestions_iff] at hq; rcases hq with h | h | h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_11Ge2 S) h111 h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_1Ge21 S) h111 h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_Ge211 S) h111 h

/-- Every feasible `3`-peg strategy (`c ≥ 5`) contains at most two `(1, 1, 1)`-questions. -/
theorem lem3b_card_111_le_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : (typedQuestions S spec111).card ≤ 2 := by
  by_contra hlt
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (n := 3) (by omega : 3 ≤
    (typedQuestions S spec111).card)
  obtain ⟨q₁, q₂, q₃, hq₁₂, hq₁₃, hq₂₃, rfl⟩ := Finset.card_eq_three.mp hcard
  have hq₁ : q₁ ∈ typedQuestions S spec111 := hT (by simp)
  have hq₂ : q₂ ∈ typedQuestions S spec111 := hT (by simp)
  have hq₃ : q₃ ∈ typedQuestions S spec111 := hT (by simp)
  exact (lem3a_11Star hc hS hq₁ hq₂ hq₁₂ (subset_11Star_of_111 S hq₃)).elim hq₁₃.symm hq₂₃.symm

private lemma lem3c_ordered_contradiction {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q₃ : Codeword 3 c}
    (hq₁ : q₁ ∈ typedQuestions S spec111) (hq₃ : q₃ ∈ typedQuestions S spec11Star)
    {m₀ m₁ m₂ u : Fin c}
    (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1) (hm₂ : m₂ ∈ missingColors S 2)
    (hm₀₁ : m₀ ≠ m₁) (hm₁u : m₁ ≠ u) (hu₀ : u ≠ m₀)
    (h10 : q₁ 0 = m₁) (h11 : q₁ 1 = u) (h30 : q₃ 0 = u) (h31 : q₃ 1 = m₀) : False := by
  obtain ⟨_, hor12⟩ := lem2f_missing_ne_and_mem_1Star1 hc hS (subset_1Star1_of_111 S hq₁) hm₀ hm₂
  obtain ⟨hm₁₂, hor23⟩ :=
    lem2f_missing_ne_and_mem_Star11 hc hS (subset_Star11_of_111 S hq₁) hm₁ hm₂
  have h12 : q₁ 2 = m₀ := hor12.resolve_left (h10 ▸ hm₁₂)
  have hu_eq_m₂ : u = m₂ := (h11 ▸ hor23).resolve_right (h12 ▸ hm₀₁)
  have h32_ne_u : q₃ 2 ≠ u := h30 ▸ q₃.injective.ne (by decide)
  have h32_ne_m₀ : q₃ 2 ≠ m₀ := h31 ▸ q₃.injective.ne (by decide)
  exact collide2 hS (q₁ := q₁) (q₂ := q₃)
    (avoids_of_typed (by simp) hq₃ rfl h30.symm) (avoids_of_typed (by simp) hq₁ rfl h10.symm)
    (avoidsOutside_of_missing _ hm₁) (avoids_of_typed (by simp) hq₃ rfl h31.symm)
    (avoids_of_typed (by simp) hq₁ rfl h12.symm)
    (avoidsOutside_of_missing _ (hu_eq_m₂.symm ▸ hm₂))

private lemma lem3c_11Star {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec111)
    (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty)
    (hq : q ∈ typedQuestions S spec11Star) : q = q₁ := by
  by_contra hne
  obtain ⟨m₀, hm₀⟩ := hmiss 0; obtain ⟨m₁, hm₁⟩ := hmiss 1; obtain ⟨m₂, hm₂⟩ := hmiss 2
  let T : Finset (Codeword 3 c) := {q₁, q}
  have hT : T ⊆ typedQuestions S spec11Star := by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact subset_11Star_of_111 S hq₁
    · exact hq
  obtain ⟨σ, r₁, r₂, hTeq, hσ0, hσ1, h10, h11, h20, h21⟩ :=
    lem2g_two_11Star_normal_form hc hS hT (Finset.card_pair (Ne.symm hne)) hm₀ hm₁
  let u := σ.symm ⟨1, by omega⟩
  have hm₀_eq : σ.symm ⟨2, by omega⟩ = m₀ := σ.symm_apply_eq.mpr hσ0.symm
  have hm₁_eq : σ.symm ⟨0, by omega⟩ = m₁ := σ.symm_apply_eq.mpr hσ1.symm
  have hm₀₁ : m₀ ≠ m₁ := hm₀_eq ▸ hm₁_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hm₁u : m₁ ≠ u := hm₁_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hu₀ : u ≠ m₀ := hm₀_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hr10 : r₁ 0 = m₁ := by simpa [hm₁_eq] using congrArg σ.symm h10
  have hr11 : r₁ 1 = u := by simpa [u] using congrArg σ.symm h11
  have hr20 : r₂ 0 = u := by simpa [u] using congrArg σ.symm h20
  have hr21 : r₂ 1 = m₀ := by simpa [hm₀_eq] using congrArg σ.symm h21
  have hq₁_mem : q₁ ∈ ({r₁, r₂} : Finset (Codeword 3 c)) := by rw [← hTeq]; simp [T]
  have hq_mem : q ∈ ({r₁, r₂} : Finset (Codeword 3 c)) := by rw [← hTeq]; simp [T]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_mem hq_mem
  rcases hq₁_mem with rfl | rfl
  · rcases hq_mem with rfl | rfl
    · exact hne rfl
    · exact lem3c_ordered_contradiction hc hS hq₁ hq hm₀ hm₁ hm₂ hm₀₁ hm₁u hu₀
        hr10 hr11 hr20 hr21
  · rcases hq_mem with rfl | rfl
    · exact lem3c_ordered_contradiction hc
        ((isFeasible_permutePegsStrategy_iff permSwap01 S).mpr hS)
        (q₁ := permutePegs permSwap01 q₁) (q₃ := permutePegs permSwap01 q)
        (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₁)
        (by simpa using mem_typedQuestions_iff.mp hq) (m₀ := m₁) (m₁ := m₀) (m₂ := m₂) (u := u)
        (by simpa [permSwap01_symm] using hm₁) (by simpa [permSwap01_symm] using hm₀)
        (by simpa [permSwap01_symm] using hm₂) hm₀₁.symm hu₀.symm hm₁u.symm
        (by simpa using hr21) (by simpa using hr20) (by simpa using hr11) (by simpa using hr10)
    · exact hne rfl

/-- If a feasible `3`-peg strategy (`c ≥ 5`) has a `(1, 1, 1)`-question `q₁` and at least one
missing color on each of the three pegs, then every `(⋆, 1, 1)`-, `(1, ⋆, 1)`-, or
`(1, 1, ⋆)`-question in `S` equals `q₁`. -/
theorem lem3c_no_extra_star_of_one_111_and_all_missing {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ q : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec111)
    (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty)
    (hq : q ∈ typedQuestions S specStar11 ∪ typedQuestions S spec1Star1 ∪
      typedQuestions S spec11Star) :
    q = q₁ := by
  simp only [Finset.mem_union] at hq; rcases hq with (hq | hq) | hq
  · exact permutePegs_injective permStar11 <| lem3c_11Star hc
      ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₁)
      (fun i ↦ by rw [missingColors_permutePegsStrategy]; exact hmiss _)
      (by simpa using mem_typedQuestions_iff.mp hq)
  · exact permutePegs_injective perm1Star1 <| lem3c_11Star hc
      ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      (by simpa [spec111_comp] using mem_typedQuestions_iff.mp hq₁)
      (fun i ↦ by rw [missingColors_permutePegsStrategy]; exact hmiss _)
      (by simpa using mem_typedQuestions_iff.mp hq)
  · exact lem3c_11Star hc hS hq₁ hmiss hq

/-- In a feasible `3`-peg strategy (`c ≥ 5`) with a `(1, 1, 1)`-question and missing colors on all
three pegs, `twoOneQuestions S = ∅`. -/
lemma twoOneQuestions_eq_empty_of_one_111_and_all_missing {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {q₁ : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec111)
    (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty) :
    twoOneQuestions S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
  have hstar : q ∈ typedQuestions S specStar11 ∪ typedQuestions S spec1Star1 ∪
      typedQuestions S spec11Star := by
    rw [mem_twoOneQuestions_iff] at hq; simp only [Finset.mem_union]
    rcases hq with h | h | h
    · exact Or.inr (subset_11Star_of_11Ge2 S h)
    · exact Or.inl (Or.inr (subset_1Star1_of_1Ge21 S h))
    · exact Or.inl (Or.inl (subset_Star11_of_Ge211 S h))
  have h111 : q ∈ typedQuestions S spec111 :=
    lem3c_no_extra_star_of_one_111_and_all_missing hc hS hq₁ hmiss hstar ▸ hq₁
  rw [mem_twoOneQuestions_iff] at hq; rcases hq with h | h | h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_11Ge2 S) h111 h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_1Ge21 S) h111 h
  · exact Finset.disjoint_left.mp (disjoint_typedQuestions_111_Ge211 S) h111 h

/-- In a feasible `3`-peg strategy (`c ≥ 5`) with missing colors on all three pegs,
`(typedQuestions S spec111).card ≤ 1`. -/
theorem lem3d_card_111_le_one_of_all_missing {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty) :
    (typedQuestions S spec111).card ≤ 1 := by
  rw [Finset.card_le_one]; intro q₁ hq₁ q₂ hq₂
  exact (lem3c_11Star hc hS hq₁ hmiss (subset_11Star_of_111 S hq₂)).symm

end Papers.arxiv_2210_04652
