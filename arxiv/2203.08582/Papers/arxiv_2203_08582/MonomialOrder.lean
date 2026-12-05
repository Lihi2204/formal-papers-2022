module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "On some
   properties of $\omega$-uniqueness in tensor complementarity problem", arXiv:2203.08582,
   https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, and A. K. Das,
"On some properties of ω-uniqueness in tensor complementarity problem", arXiv:2203.08582 (v1),
https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Basic

/-!
# Monomial Orderings, MGLO Basis Enumeration, and Tensor Contraction Coefficient Matrix

Formalization of lexicographic order (`>_{lex}`), graded lexicographic order (`>_{grlex}`),
modified graded lexicographic order (`>_{mglo}`), homogeneous degree-`(m - 1)` multi-indices,
and the monomial-basis representation `A x^{m-1} = C *ᵥ y` of cubic tensor vector contractions
from A. Dutta, R. Deb, and A. K. Das, *On some properties of ω-uniqueness in tensor
complementarity problem* (`arXiv:2203.08582v1`), proved under standard Lean axioms.

## Main declarations

* **Lexicographic order**: `CubicTensor.LexGt`, `CubicTensor.lexGt_def`, `CubicTensor.lexGt_iff`,
  `CubicTensor.instDecidableRelLexGt`, `CubicTensor.lexGt_iff_toLex_lt`,
  `CubicTensor.lexGt_irrefl`, `CubicTensor.lexGt_asymm`, `CubicTensor.lexGt_trans`,
  `CubicTensor.lexGt_trichotomous`, `CubicTensor.lexGt_example_one`,
  `CubicTensor.lexGt_example_two`, `CubicTensor.lexGt_single_of_lt`.
* **Graded lexicographic order**: `CubicTensor.GrlexGt`, `CubicTensor.grlexGt_def`,
  `CubicTensor.grlexGt_iff`, `CubicTensor.instDecidableRelGrlexGt`, `CubicTensor.grlexGt_irrefl`,
  `CubicTensor.grlexGt_asymm`, `CubicTensor.grlexGt_trans`, `CubicTensor.grlexGt_trichotomous`,
  `CubicTensor.grlexGt_example_one`, `CubicTensor.grlexGt_example_two`,
  `CubicTensor.grlexGt_example_three`.
* **Modified graded lexicographic order**: `CubicTensor.IsPurePower`,
  `CubicTensor.isPurePower_def`, `CubicTensor.isPurePower_iff`,
  `CubicTensor.instDecidablePredIsPurePower`, `CubicTensor.HasAtLeastTwoNonzero`,
  `CubicTensor.hasAtLeastTwoNonzero_def`, `CubicTensor.hasAtLeastTwoNonzero_iff`,
  `CubicTensor.instDecidablePredHasAtLeastTwoNonzero`,
  `CubicTensor.hasAtLeastTwoNonzero_iff_not_isPurePower`, `CubicTensor.isPurePower_single`,
  `CubicTensor.MgloGt`, `CubicTensor.mgloGt_def`, `CubicTensor.mgloGt_iff`,
  `CubicTensor.instDecidableRelMgloGt`, `CubicTensor.mgloGt_irrefl`, `CubicTensor.mgloGt_asymm`,
  `CubicTensor.mgloGt_trans`, `CubicTensor.mgloGt_trichotomous`,
  `CubicTensor.instIsStrictTotalOrderMgloGt`, `CubicTensor.mgloGt_example_one`,
  `CubicTensor.mgloGt_example_two`, `CubicTensor.mgloGt_example_three`,
  `CubicTensor.mgloGt_example_four`.
* **Homogeneous multi-indices and MGLO basis enumeration**: `CubicTensor.HomogExponent`,
  `CubicTensor.homogExponent_def`, `CubicTensor.instDecidableEqHomogExponent`,
  `CubicTensor.instFintypeHomogExponent`, `CubicTensor.instIsStrictTotalOrderHomogExponent`,
  `CubicTensor.monomialCount`, `CubicTensor.monomialCount_def`,
  `CubicTensor.monomialCount_eq_choose`, `CubicTensor.le_monomialCount`,
  `CubicTensor.monomialCount_two`, `CubicTensor.lt_monomialCount`,
  `CubicTensor.mgloBasisEquiv`, `CubicTensor.mgloBasisEquiv_lt_iff`,
  `CubicTensor.mgloBasisEquiv_castLE`, `CubicTensor.hasAtLeastTwoNonzero_mgloBasisEquiv_of_le`.
* **Monomial lift and contraction coefficient matrix**: `CubicTensor.evalMonomial`,
  `CubicTensor.evalMonomial_def`, `CubicTensor.evalMonomial_nonneg`,
  `CubicTensor.evalMonomial_single`, `CubicTensor.monomialLift`, `CubicTensor.monomialLift_def`,
  `CubicTensor.monomialLift_apply`, `CubicTensor.monomialLift_castLE`,
  `CubicTensor.monomialLift_nonneg`, `CubicTensor.monomialCoeff`,
  `CubicTensor.monomialCoeff_def`, `CubicTensor.monomialCoeff_apply`,
  `CubicTensor.monomialCoeff_single_eq`, `CubicTensor.vecContract_eq_sum_monomialCoeff`,
  `CubicTensor.coeffMatrix`, `CubicTensor.coeffMatrix_def`, `CubicTensor.coeffMatrix_apply`,
  `CubicTensor.coeffMatrix_castLE`, `CubicTensor.coeffMatrix_mulVec_monomialLift`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 2 (`Preliminaries`):
  - Definition 2.1 and Examples 1–3 (`document.tex`, lines 132–140): `CubicTensor.LexGt`,
    `CubicTensor.lexGt_iff_toLex_lt`, strict linear order properties,
    `CubicTensor.lexGt_example_one`, `CubicTensor.lexGt_example_two`,
    `CubicTensor.lexGt_single_of_lt`.
  - Definition 2.2 and Examples 1–3 (`document.tex`, lines 141–152): `CubicTensor.GrlexGt`,
    strict linear order properties, `CubicTensor.grlexGt_example_one`,
    `CubicTensor.grlexGt_example_two`, `CubicTensor.grlexGt_example_three`.
* `arXiv:2203.08582v1`, Section 3.1 (`Auxiliary matrix formation`):
  - Homogeneous polynomial expansion (`document.tex`, lines 560–583):
    `CubicTensor.HomogExponent`, `CubicTensor.monomialCount`,
    `CubicTensor.monomialCount_eq_choose`, `CubicTensor.evalMonomial`,
    `CubicTensor.monomialCoeff`, `CubicTensor.vecContract_eq_sum_monomialCoeff`.
  - Definition 3.3 (`document.tex`, lines 585–608): `CubicTensor.IsPurePower`,
    `CubicTensor.HasAtLeastTwoNonzero`, `CubicTensor.hasAtLeastTwoNonzero_iff_not_isPurePower`,
    `CubicTensor.MgloGt`, strict linear order properties.
  - Example 3.6 (`document.tex`, lines 609–617): `CubicTensor.mgloGt_example_one`,
    `CubicTensor.mgloGt_example_two`, `CubicTensor.mgloGt_example_three`,
    `CubicTensor.mgloGt_example_four`.
  - Subsection 3.1.1 (`Auxiliary matrix`, `document.tex`, lines 620–624):
    `CubicTensor.mgloBasisEquiv`, `CubicTensor.mgloBasisEquiv_lt_iff`,
    `CubicTensor.mgloBasisEquiv_castLE`, `CubicTensor.monomialLift`, `CubicTensor.coeffMatrix`,
    `CubicTensor.coeffMatrix_castLE`, `CubicTensor.coeffMatrix_mulVec_monomialLift`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open CubicTensor

namespace Papers.arxiv_2203_08582

namespace CubicTensor

/-! ### Section 1: Lexicographic order -/

section LexOrder

/-- Strict lexicographic dominance `α >_{lex} β` on multi-indices `Fin n → ℕ`: the leftmost
nonzero entry of the integer difference vector `α - β` is strictly positive. -/
def LexGt {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, (∀ j < i, (α j : ℤ) - (β j : ℤ) = 0) ∧ 0 < (α i : ℤ) - (β i : ℤ)

/-- Definitional expansion of `CubicTensor.LexGt`. -/
theorem lexGt_def {n : ℕ} (α β : Fin n → ℕ) :
    LexGt α β =
      (∃ i : Fin n, (∀ j < i, (α j : ℤ) - (β j : ℤ) = 0) ∧ 0 < (α i : ℤ) - (β i : ℤ)) :=
  rfl

@[simp, grind =]
theorem lexGt_iff {n : ℕ} (α β : Fin n → ℕ) :
    LexGt α β ↔ ∃ i : Fin n, (∀ j < i, (α j : ℤ) - (β j : ℤ) = 0) ∧ 0 < (α i : ℤ) - (β i : ℤ) :=
  Iff.rfl

/-- Decidability of `CubicTensor.LexGt` on `Fin n → ℕ`. -/
instance instDecidableRelLexGt {n : ℕ} : DecidableRel (@LexGt n) :=
  fun α β ↦ inferInstanceAs
    (Decidable (∃ i : Fin n, (∀ j < i, (α j : ℤ) - (β j : ℤ) = 0) ∧ 0 < (α i : ℤ) - (β i : ℤ)))

/-- `LexGt α β` is equivalent to `toLex β < toLex α` in Mathlib's lexicographic order `Pi.Lex`. -/
theorem lexGt_iff_toLex_lt {n : ℕ} {α β : Fin n → ℕ} :
    LexGt α β ↔ toLex β < toLex α := by
  rw [lexGt_iff]
  refine ⟨fun ⟨i, hzero, hpos⟩ ↦ ⟨i, fun j hj ↦ ?_, ?_⟩,
    fun ⟨i, heq, hlt⟩ ↦ ⟨i, fun j hj ↦ ?_, ?_⟩⟩
  · change β j = α j; have h := hzero j hj; omega
  · change β i < α i; omega
  · have h : β j = α j := heq j hj; omega
  · have h : β i < α i := hlt; omega

/-- `LexGt` is irreflexive. -/
theorem lexGt_irrefl {n : ℕ} (α : Fin n → ℕ) : ¬ LexGt α α := by
  rw [lexGt_iff_toLex_lt]; exact lt_irrefl (toLex α)

/-- `LexGt` is asymmetric. -/
theorem lexGt_asymm {n : ℕ} {α β : Fin n → ℕ} (h : LexGt α β) : ¬ LexGt β α := by
  rw [lexGt_iff_toLex_lt] at h ⊢; exact lt_asymm h

/-- `LexGt` is transitive. -/
theorem lexGt_trans {n : ℕ} {α β γ : Fin n → ℕ} (h₁ : LexGt α β) (h₂ : LexGt β γ) :
    LexGt α γ := by
  rw [lexGt_iff_toLex_lt] at h₁ h₂ ⊢; exact lt_trans h₂ h₁

/-- `LexGt` is trichotomous on `Fin n → ℕ`. -/
theorem lexGt_trichotomous {n : ℕ} (α β : Fin n → ℕ) :
    LexGt α β ∨ α = β ∨ LexGt β α := by
  simp only [lexGt_iff_toLex_lt]
  rcases lt_trichotomy (toLex β) (toLex α) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (congrArg ofLex heq.symm))
  · exact Or.inr (Or.inr hgt)

/-- Concrete lexicographic comparison `(1, 2, 0) >_{lex} (0, 3, 4)`. -/
theorem lexGt_example_one : LexGt ![1, 2, 0] ![0, 3, 4] := by decide

/-- Concrete lexicographic comparison `(3, 2, 4) >_{lex} (3, 2, 1)`. -/
theorem lexGt_example_two : LexGt ![3, 2, 4] ![3, 2, 1] := by decide

private lemma lexGt_single_of_lt_of_pos {n : ℕ} {i j : Fin n} (hij : i < j) {d : ℕ}
    (hd : 0 < d) : LexGt (Pi.single i d) (Pi.single j d) := by
  refine ⟨i, fun k hki ↦ ?_, ?_⟩
  · have hki_ne : k ≠ i := hki.ne
    have hkj_ne : k ≠ j := (hki.trans hij).ne
    simp [Pi.single_eq_of_ne hki_ne, Pi.single_eq_of_ne hkj_ne]
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne]
    omega

/-- Standard basis multi-indices satisfy `e_i >_{lex} e_j` whenever `i < j`, corresponding to
`x_1 >_{lex} x_2 >_{lex} ⋯ >_{lex} x_n`. -/
theorem lexGt_single_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    LexGt (Pi.single i 1) (Pi.single j 1) :=
  lexGt_single_of_lt_of_pos hij Nat.one_pos

end LexOrder

/-! ### Section 2: Graded lexicographic order -/

section GrlexOrder

/-- Strict graded lexicographic dominance `α >_{grlex} β` on `Fin n → ℕ`: either the total degree
`∑ i, α i` strictly exceeds `∑ i, β i`, or the total degrees agree and `LexGt α β`. -/
def GrlexGt {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  (∑ i, β i < ∑ i, α i) ∨ (∑ i, α i = ∑ i, β i ∧ LexGt α β)

/-- Definitional expansion of `CubicTensor.GrlexGt`. -/
theorem grlexGt_def {n : ℕ} (α β : Fin n → ℕ) :
    GrlexGt α β = ((∑ i, β i < ∑ i, α i) ∨ (∑ i, α i = ∑ i, β i ∧ LexGt α β)) := rfl

@[simp, grind =] theorem grlexGt_iff {n : ℕ} (α β : Fin n → ℕ) :
    GrlexGt α β ↔ (∑ i, β i < ∑ i, α i) ∨ (∑ i, α i = ∑ i, β i ∧ LexGt α β) := Iff.rfl

/-- Decidability of `CubicTensor.GrlexGt` on `Fin n → ℕ`. -/
instance instDecidableRelGrlexGt {n : ℕ} : DecidableRel (@GrlexGt n) :=
  fun α β ↦ inferInstanceAs
    (Decidable ((∑ i, β i < ∑ i, α i) ∨ (∑ i, α i = ∑ i, β i ∧ LexGt α β)))

/-- `GrlexGt` is irreflexive. -/
theorem grlexGt_irrefl {n : ℕ} (α : Fin n → ℕ) : ¬ GrlexGt α α := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact lt_irrefl _ hlt
  · exact lexGt_irrefl α hlex

/-- `GrlexGt` is asymmetric. -/
theorem grlexGt_asymm {n : ℕ} {α β : Fin n → ℕ} (h : GrlexGt α β) : ¬ GrlexGt β α := by
  rcases h with hlt | ⟨heq, hlex⟩
  · rintro (hlt' | ⟨heq', _⟩)
    · exact lt_asymm hlt hlt'
    · omega
  · rintro (hlt' | ⟨_, hlex'⟩)
    · omega
    · exact lexGt_asymm hlex hlex'

/-- `GrlexGt` is transitive. -/
theorem grlexGt_trans {n : ℕ} {α β γ : Fin n → ℕ} (h₁ : GrlexGt α β) (h₂ : GrlexGt β γ) :
    GrlexGt α γ := by
  rcases h₁ with hlt₁ | ⟨heq₁, hlex₁⟩
  · rcases h₂ with hlt₂ | ⟨heq₂, _⟩
    · exact Or.inl (lt_trans hlt₂ hlt₁)
    · exact Or.inl (heq₂ ▸ hlt₁)
  · rcases h₂ with hlt₂ | ⟨heq₂, hlex₂⟩
    · exact Or.inl (heq₁ ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, lexGt_trans hlex₁ hlex₂⟩

/-- `GrlexGt` is trichotomous on `Fin n → ℕ`. -/
theorem grlexGt_trichotomous {n : ℕ} (α β : Fin n → ℕ) :
    GrlexGt α β ∨ α = β ∨ GrlexGt β α := by
  rcases lt_trichotomy (∑ i, β i) (∑ i, α i) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lexGt_trichotomous α β with hlex | rfl | hlex
    · exact Or.inl (Or.inr ⟨heq.symm, hlex⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq, hlex⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Concrete graded lexicographic comparison `(1, 2, 3) >_{grlex} (3, 2, 0)`. -/
theorem grlexGt_example_one : GrlexGt ![1, 2, 3] ![3, 2, 0] := by decide

/-- Concrete graded lexicographic comparison `(1, 2, 4) >_{grlex} (1, 1, 5)`. -/
theorem grlexGt_example_two : GrlexGt ![1, 2, 4] ![1, 1, 5] := by decide

/-- Graded lexicographic chain on quadratic monomials in three variables:
`x_1^2 >_{grlex} x_1 x_2 >_{grlex} x_1 x_3 >_{grlex} x_2^2 >_{grlex} x_2 x_3 >_{grlex} x_3^2`. -/
theorem grlexGt_example_three :
    GrlexGt ![2, 0, 0] ![1, 1, 0] ∧
      GrlexGt ![1, 1, 0] ![1, 0, 1] ∧
      GrlexGt ![1, 0, 1] ![0, 2, 0] ∧
      GrlexGt ![0, 2, 0] ![0, 1, 1] ∧
      GrlexGt ![0, 1, 1] ![0, 0, 2] := by
  decide

end GrlexOrder

/-! ### Section 3: Modified graded lexicographic order -/

section MgloOrder

/-- A multi-index `α : Fin n → ℕ` is a pure power if every coordinate equals either the total
degree `∑ j, α j` or `0` (equivalently, at most one coordinate is nonzero). -/
def IsPurePower {n : ℕ} (α : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, α i = (∑ j, α j) ∨ α i = 0

/-- Definitional expansion of `CubicTensor.IsPurePower`. -/
theorem isPurePower_def {n : ℕ} (α : Fin n → ℕ) :
    IsPurePower α = (∀ i : Fin n, α i = (∑ j, α j) ∨ α i = 0) := rfl

@[simp, grind =] theorem isPurePower_iff {n : ℕ} (α : Fin n → ℕ) :
    IsPurePower α ↔ ∀ i : Fin n, α i = (∑ j, α j) ∨ α i = 0 := Iff.rfl

/-- Decidability of `CubicTensor.IsPurePower` on `Fin n → ℕ`. -/
instance instDecidablePredIsPurePower {n : ℕ} : DecidablePred (@IsPurePower n) :=
  fun α ↦ inferInstanceAs (Decidable (∀ i : Fin n, α i = (∑ j, α j) ∨ α i = 0))

/-- A multi-index `α : Fin n → ℕ` has at least two nonzero coordinates. -/
def HasAtLeastTwoNonzero {n : ℕ} (α : Fin n → ℕ) : Prop :=
  2 ≤ (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card

/-- Definitional expansion of `CubicTensor.HasAtLeastTwoNonzero`. -/
theorem hasAtLeastTwoNonzero_def {n : ℕ} (α : Fin n → ℕ) :
    HasAtLeastTwoNonzero α = (2 ≤ (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card) := rfl

@[simp, grind =] theorem hasAtLeastTwoNonzero_iff {n : ℕ} (α : Fin n → ℕ) :
    HasAtLeastTwoNonzero α ↔ 2 ≤ (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card := Iff.rfl

/-- Decidability of `CubicTensor.HasAtLeastTwoNonzero` on `Fin n → ℕ`. -/
instance instDecidablePredHasAtLeastTwoNonzero {n : ℕ} :
    DecidablePred (@HasAtLeastTwoNonzero n) :=
  fun α ↦ inferInstanceAs (Decidable (2 ≤ (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card))

/-- A multi-index has at least two nonzero entries if and only if it is not a pure power. -/
theorem hasAtLeastTwoNonzero_iff_not_isPurePower {n : ℕ} {α : Fin n → ℕ} :
    HasAtLeastTwoNonzero α ↔ ¬ IsPurePower α := by
  rw [hasAtLeastTwoNonzero_iff,
    show (2 ≤ (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card) ↔
      1 < (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card by omega,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases hp a with hsum | hzero
    · have hle : α a + α b ≤ ∑ j : Fin n, α j := by
        rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ a)]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hab.symm,
            Finset.mem_univ b⟩)) (α a)
      omega
    · exact ha hzero
  · intro hnp
    rw [isPurePower_iff] at hnp
    push Not at hnp
    rcases hnp with ⟨a, hna, ha0⟩
    have hex : ∃ b : Fin n, b ≠ a ∧ α b ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hna ?_
      rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ a),
        Finset.sum_eq_zero fun b hb ↦ hall b (Finset.mem_erase.mp hb).1, add_zero]
    rcases hex with ⟨b, hba, hb0⟩
    exact ⟨a, b, by simp [ha0], by simp [hb0], hba.symm⟩

/-- Every single-coordinate multi-index `Pi.single k d` is a pure power. -/
theorem isPurePower_single {n : ℕ} (k : Fin n) (d : ℕ) : IsPurePower (Pi.single k d) := by
  intro i
  by_cases hik : i = k
  · subst hik
    exact Or.inl (by simp)
  · exact Or.inr (by simp [Pi.single_eq_of_ne hik])

/-- Modified graded lexicographic dominance `α >_{mglo} β` on `Fin n → ℕ`: pure powers are ordered
by `LexGt`, every pure power strictly dominates every multi-index with at least two nonzero
entries, and multi-indices with at least two nonzero entries are ordered by `GrlexGt`. -/
def MgloGt {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  (IsPurePower α ∧ IsPurePower β ∧ LexGt α β) ∨
    (IsPurePower α ∧ HasAtLeastTwoNonzero β) ∨
    (HasAtLeastTwoNonzero α ∧ HasAtLeastTwoNonzero β ∧ GrlexGt α β)

/-- Definitional expansion of `CubicTensor.MgloGt`. -/
theorem mgloGt_def {n : ℕ} (α β : Fin n → ℕ) :
    MgloGt α β =
      ((IsPurePower α ∧ IsPurePower β ∧ LexGt α β) ∨
        (IsPurePower α ∧ HasAtLeastTwoNonzero β) ∨
        (HasAtLeastTwoNonzero α ∧ HasAtLeastTwoNonzero β ∧ GrlexGt α β)) :=
  rfl

@[simp, grind =]
theorem mgloGt_iff {n : ℕ} (α β : Fin n → ℕ) :
    MgloGt α β ↔
      (IsPurePower α ∧ IsPurePower β ∧ LexGt α β) ∨
        (IsPurePower α ∧ HasAtLeastTwoNonzero β) ∨
        (HasAtLeastTwoNonzero α ∧ HasAtLeastTwoNonzero β ∧ GrlexGt α β) :=
  Iff.rfl

/-- Decidability of `CubicTensor.MgloGt` on `Fin n → ℕ`. -/
instance instDecidableRelMgloGt {n : ℕ} : DecidableRel (@MgloGt n) :=
  fun α β ↦ inferInstanceAs
    (Decidable ((IsPurePower α ∧ IsPurePower β ∧ LexGt α β) ∨
      (IsPurePower α ∧ HasAtLeastTwoNonzero β) ∨
      (HasAtLeastTwoNonzero α ∧ HasAtLeastTwoNonzero β ∧ GrlexGt α β)))

/-- `MgloGt` is irreflexive. -/
theorem mgloGt_irrefl {n : ℕ} (α : Fin n → ℕ) : ¬ MgloGt α α := by
  rintro (⟨_, _, hlex⟩ | ⟨hp, htwo⟩ | ⟨_, _, hgr⟩)
  · exact lexGt_irrefl α hlex
  · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo hp
  · exact grlexGt_irrefl α hgr

/-- `MgloGt` is asymmetric. -/
theorem mgloGt_asymm {n : ℕ} {α β : Fin n → ℕ} (h : MgloGt α β) : ¬ MgloGt β α := by
  rcases h with ⟨hpα, hpβ, hlex⟩ | ⟨hpα, htwoβ⟩ | ⟨htwoα, htwoβ, hgr⟩
  · rintro (⟨_, _, hlex'⟩ | ⟨_, htwoα⟩ | ⟨htwoβ, _, _⟩)
    · exact lexGt_asymm hlex hlex'
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoα hpα
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ hpβ
  · rintro (⟨hpβ, _, _⟩ | ⟨hpβ, _⟩ | ⟨_, htwoα, _⟩)
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ hpβ
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ hpβ
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoα hpα
  · rintro (⟨hpβ, _, _⟩ | ⟨hpβ, _⟩ | ⟨_, _, hgr'⟩)
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ hpβ
    · exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ hpβ
    · exact grlexGt_asymm hgr hgr'

/-- `MgloGt` is transitive. -/
theorem mgloGt_trans {n : ℕ} {α β γ : Fin n → ℕ} (h₁ : MgloGt α β) (h₂ : MgloGt β γ) :
    MgloGt α γ := by
  rcases h₁ with ⟨hpα, hpβ, hlex₁⟩ | ⟨hpα, htwoβ⟩ | ⟨htwoα, htwoβ, hgr₁⟩
  · rcases h₂ with ⟨_, hpγ, hlex₂⟩ | ⟨_, htwoγ⟩ | ⟨htwoβ, _, _⟩
    · exact Or.inl ⟨hpα, hpγ, lexGt_trans hlex₁ hlex₂⟩
    · exact Or.inr (Or.inl ⟨hpα, htwoγ⟩)
    · exact absurd hpβ (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ)
  · rcases h₂ with ⟨hpβ, _, _⟩ | ⟨hpβ, _⟩ | ⟨_, htwoγ, _⟩
    · exact absurd hpβ (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ)
    · exact absurd hpβ (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ)
    · exact Or.inr (Or.inl ⟨hpα, htwoγ⟩)
  · rcases h₂ with ⟨hpβ, _, _⟩ | ⟨hpβ, _⟩ | ⟨_, htwoγ, hgr₂⟩
    · exact absurd hpβ (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ)
    · exact absurd hpβ (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwoβ)
    · exact Or.inr (Or.inr ⟨htwoα, htwoγ, grlexGt_trans hgr₁ hgr₂⟩)

/-- `MgloGt` is trichotomous on `Fin n → ℕ`. -/
theorem mgloGt_trichotomous {n : ℕ} (α β : Fin n → ℕ) :
    MgloGt α β ∨ α = β ∨ MgloGt β α := by
  by_cases hpα : IsPurePower α
  · by_cases hpβ : IsPurePower β
    · rcases lexGt_trichotomous α β with hlex | rfl | hlex
      · exact Or.inl (Or.inl ⟨hpα, hpβ, hlex⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hpβ, hpα, hlex⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hpα, hasAtLeastTwoNonzero_iff_not_isPurePower.mpr hpβ⟩))
  · have htwoα := hasAtLeastTwoNonzero_iff_not_isPurePower.mpr hpα
    by_cases hpβ : IsPurePower β
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpβ, htwoα⟩)))
    · have htwoβ := hasAtLeastTwoNonzero_iff_not_isPurePower.mpr hpβ
      rcases grlexGt_trichotomous α β with hgr | rfl | hgr
      · exact Or.inl (Or.inr (Or.inr ⟨htwoα, htwoβ, hgr⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htwoβ, htwoα, hgr⟩)))

/-- Concrete MGLO comparison `(2, 0, 0) >_{mglo} (0, 2, 0)` between pure powers. -/
theorem mgloGt_example_one : MgloGt ![2, 0, 0] ![0, 2, 0] := by decide

/-- Pure powers precede mixed multi-indices in MGLO even of smaller total degree:
`(2, 0, 0) >_{mglo} (2, 1, 0)` whereas `(2, 1, 0) >_{grlex} (2, 0, 0)`. -/
theorem mgloGt_example_two :
    MgloGt ![2, 0, 0] ![2, 1, 0] ∧ GrlexGt ![2, 1, 0] ![2, 0, 0] := by
  decide

/-- Concrete MGLO comparison `(2, 2, 0) >_{mglo} (2, 1, 1)` between mixed multi-indices. -/
theorem mgloGt_example_three : MgloGt ![2, 2, 0] ![2, 1, 1] := by decide

/-- MGLO chain on quadratic monomials in three variables:
`x_1^2 >_{mglo} x_2^2 >_{mglo} x_3^2 >_{mglo} x_1 x_2 >_{mglo} x_1 x_3 >_{mglo} x_2 x_3`. -/
theorem mgloGt_example_four :
    MgloGt ![2, 0, 0] ![0, 2, 0] ∧
      MgloGt ![0, 2, 0] ![0, 0, 2] ∧
      MgloGt ![0, 0, 2] ![1, 1, 0] ∧
      MgloGt ![1, 1, 0] ![1, 0, 1] ∧
      MgloGt ![1, 0, 1] ![0, 1, 1] := by
  decide

end MgloOrder

/-! ### Section 4: Homogeneous degree-`(m - 1)` multi-indices and MGLO basis enumeration -/

section HomogBasis

/-- The finite type of multi-indices `α : Fin n → ℕ` of total degree `m - 1`, indexing
homogeneous degree-`(m - 1)` monomials in `n` variables. -/
def HomogExponent (m n : ℕ) : Type := {α : Fin n → ℕ // ∑ i, α i = m - 1}

/-- Definitional expansion of `CubicTensor.HomogExponent`. -/
theorem homogExponent_def (m n : ℕ) :
    HomogExponent m n = {α : Fin n → ℕ // ∑ i, α i = m - 1} := rfl

/-- Decidable equality on `CubicTensor.HomogExponent m n`. -/
instance instDecidableEqHomogExponent (m n : ℕ) : DecidableEq (HomogExponent m n) :=
  inferInstanceAs (DecidableEq {α : Fin n → ℕ // ∑ i, α i = m - 1})

/-- Finite enumeration instance for `CubicTensor.HomogExponent m n`. -/
instance instFintypeHomogExponent (m n : ℕ) : Fintype (HomogExponent m n) :=
  show Fintype {α : Fin n → ℕ // ∑ i, α i = m - 1} from
    { elems :=
        ((Finset.univ : Finset (Fin n → Fin (m - 1 + 1))).map
          ⟨fun f i ↦ (f i).val, fun f g h ↦
            funext fun i ↦ Fin.ext (show (f i).val = (g i).val from congrFun h i)⟩).subtype
          fun (α : Fin n → ℕ) ↦ ∑ i, α i = m - 1
      complete α := by
        rw [Finset.mem_subtype, Finset.mem_map]
        exact ⟨fun i ↦ ⟨α.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq α.2)⟩,
          Finset.mem_univ _, rfl⟩ }

/-- Number of homogeneous degree-`(m - 1)` monomials in `n` variables. -/
def monomialCount (m n : ℕ) : ℕ :=
  Fintype.card (HomogExponent m n)

/-- Definitional expansion of `CubicTensor.monomialCount`. -/
theorem monomialCount_def (m n : ℕ) :
    monomialCount m n = Fintype.card (HomogExponent m n) :=
  rfl

private def homogOneEquiv (n : ℕ) : HomogExponent 1 n ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by simp⟩
  left_inv α := Subtype.ext (funext fun i ↦
    ((Finset.sum_eq_zero_iff.mp α.2) i (Finset.mem_univ i)).symm)
  right_inv _ := rfl

private def homogFinOneEquiv (d : ℕ) : HomogExponent (d + 1) 1 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ d, by simp⟩
  left_inv α := Subtype.ext (funext fun i ↦ by
    fin_cases i
    exact (by simpa using α.2 : α.1 0 = d).symm)
  right_inv _ := rfl

private def homogSplitEquiv (d k : ℕ) :
    HomogExponent (d + 2) (k + 2) ≃
      HomogExponent (d + 2) (k + 1) ⊕ HomogExponent (d + 1) (k + 2) where
  toFun α :=
    if h0 : α.1 0 = 0 then
      Sum.inl ⟨Fin.tail α.1, by
        have h := α.2
        rw [Fin.sum_univ_succ, h0, zero_add] at h
        exact h⟩
    else
      Sum.inr ⟨Function.update α.1 0 (α.1 0 - 1), by
        have h := α.2
        rw [Fin.sum_univ_succ] at h ⊢
        simp only [Function.update_self]
        have htail : (∑ i : Fin (k + 1), Function.update α.1 0 (α.1 0 - 1) i.succ) =
            ∑ i : Fin (k + 1), α.1 i.succ :=
          Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]
        omega⟩
  invFun s :=
    match s with
    | Sum.inl β => ⟨Fin.cons 0 β.1, by simp [Fin.sum_univ_succ, β.2]⟩
    | Sum.inr β => ⟨Function.update β.1 0 (β.1 0 + 1), by
        have h := β.2
        rw [Fin.sum_univ_succ] at h ⊢
        simp only [Function.update_self]
        have htail : (∑ i : Fin (k + 1), Function.update β.1 0 (β.1 0 + 1) i.succ) =
            ∑ i : Fin (k + 1), β.1 i.succ :=
          Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]
        omega⟩
  left_inv α := by
    by_cases h0 : α.1 0 = 0
    · simp only [h0, ↓reduceDIte]
      refine Subtype.ext (funext fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => simp [h0]
      | succ j => rfl
    · simp only [h0, ↓reduceDIte]
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i = 0
      · subst hi
        simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hi]
  right_inv s := by
    rcases s with β | β
    · simp only [Fin.cons_zero, ↓reduceDIte, Fin.tail_cons]
      exact congrArg Sum.inl (Subtype.ext rfl)
    · have hne : Function.update β.1 0 (β.1 0 + 1) 0 ≠ 0 := by simp
      simp only [hne, ↓reduceDIte]
      refine congrArg Sum.inr (Subtype.ext (funext fun i ↦ ?_))
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Function.update_of_ne hi]

private lemma card_homog_succ_eq_choose :
    ∀ d k : ℕ, Fintype.card (HomogExponent (d + 1) (k + 1)) = Nat.choose (d + k) k
  | 0, k => by
    rw [Fintype.card_congr (homogOneEquiv (k + 1)), Fintype.card_unit, zero_add, Nat.choose_self]
  | d + 1, 0 => by
    rw [Fintype.card_congr (homogFinOneEquiv (d + 1)), Fintype.card_unit, Nat.choose_zero_right]
  | d + 1, k + 1 => by
    have heq : Fintype.card (HomogExponent (d + 2) (k + 2)) =
        Fintype.card (HomogExponent (d + 2) (k + 1)) +
          Fintype.card (HomogExponent (d + 1) (k + 2)) := by
      rw [Fintype.card_congr (homogSplitEquiv d k), Fintype.card_sum]
    rw [heq, card_homog_succ_eq_choose (d + 1) k, card_homog_succ_eq_choose d (k + 1),
      show d + 1 + (k + 1) = (d + k + 1) + 1 by omega, Nat.choose_succ_succ,
      show d + 1 + k = d + k + 1 by omega, show d + (k + 1) = d + k + 1 by omega]

/-- Stars-and-bars formula: for `2 ≤ m` and `1 ≤ n`, the number of homogeneous degree-`(m - 1)`
monomials in `n` variables equals `Nat.choose (m + n - 2) (n - 1)`. -/
theorem monomialCount_eq_choose {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    monomialCount m n = Nat.choose (m + n - 2) (n - 1) := by
  rw [monomialCount_def, show m = m - 1 + 1 by omega, show n = n - 1 + 1 by omega,
    card_homog_succ_eq_choose (m - 1) (n - 1)]
  congr 1; omega

private def purePowerHomogEmbedding {m n : ℕ} (hm : 2 ≤ m) :
    Fin n ↪ HomogExponent m n where
  toFun k := ⟨Pi.single k (m - 1), by simp⟩
  inj' k₁ k₂ h := by
    by_contra hne
    have hk := congrFun (congrArg Subtype.val h) k₁
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hk
    omega

/-- For `2 ≤ m`, there are at least `n` homogeneous degree-`(m - 1)` monomials in `n` variables
(corresponding to the pure powers `x_1^{m-1}, …, x_n^{m-1}`). -/
theorem le_monomialCount {m n : ℕ} (hm : 2 ≤ m) : n ≤ monomialCount m n := by
  simpa [monomialCount_def] using Fintype.card_le_of_injective _ (purePowerHomogEmbedding hm).inj'

/-- For order `m = 2`, the number of homogeneous degree-1 monomials in `n` variables is `n`. -/
theorem monomialCount_two (n : ℕ) : monomialCount 2 n = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [monomialCount_def]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
  · rw [monomialCount_eq_choose (le_refl 2) hn, show 2 + n - 2 = n by omega,
      ← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]

/-- For `3 ≤ m` and `2 ≤ n`, the number of homogeneous degree-`(m - 1)` monomials strictly
exceeds `n`. -/
theorem lt_monomialCount {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) : n < monomialCount m n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let α₀ : Fin n → ℕ := fun i ↦ if i = i₀ then m - 2 else if i = i₁ then 1 else 0
  have hsum : ∑ i : Fin n, α₀ i = m - 1 := by
    rw [← Finset.add_sum_erase Finset.univ α₀ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) α₀
        (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, α₀ x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases Finset.mem_erase.mp hi with ⟨hi₁, hi'⟩
        rcases Finset.mem_erase.mp hi' with ⟨hi₀, _⟩
        simp [α₀, hi₀, hi₁]
    simp only [α₀, ↓reduceIte, hi₀₁.symm, hrest, add_zero]
    omega
  have htwo : HasAtLeastTwoNonzero α₀ := by
    rw [hasAtLeastTwoNonzero_iff,
      show (2 ≤ (Finset.univ.filter fun i : Fin n ↦ α₀ i ≠ 0).card) ↔
        1 < (Finset.univ.filter fun i : Fin n ↦ α₀ i ≠ 0).card by omega,
      Finset.one_lt_card_iff]
    refine ⟨i₀, i₁, ?_, ?_, hi₀₁⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, α₀, ↓reduceIte]; omega
    · simp [α₀, hi₀₁.symm]
  have hm2 : 2 ≤ m := by omega
  let x₀ : HomogExponent m n := ⟨α₀, hsum⟩
  let s : Finset (HomogExponent m n) :=
    (Finset.univ : Finset (Fin n)).map (purePowerHomogEmbedding hm2)
  have hnotmem : x₀ ∉ s := by
    rw [Finset.mem_map]
    rintro ⟨k, _, hk⟩
    have hval : Pi.single k (m - 1) = α₀ := congrArg Subtype.val hk
    exact hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo (hval ▸ isPurePower_single k (m - 1))
  have hlt : s.card < (Finset.univ : Finset (HomogExponent m n)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s, fun heq ↦ hnotmem (heq ▸ Finset.mem_univ x₀)⟩)
  simpa [s, monomialCount_def] using hlt

/-- Strict total order instance for `MgloGt` on `Fin n → ℕ`. -/
instance instIsStrictTotalOrderMgloGt {n : ℕ} : IsStrictTotalOrder (Fin n → ℕ) MgloGt where
  irrefl := mgloGt_irrefl
  trans _ _ _ := mgloGt_trans
  trichotomous a b hab hba := by
    rcases mgloGt_trichotomous a b with h | heq | h
    · exact absurd h hab
    · exact heq
    · exact absurd h hba

/-- Strict total order on `HomogExponent m n` induced by `MgloGt`. -/
instance instIsStrictTotalOrderHomogExponent (m n : ℕ) :
    IsStrictTotalOrder (HomogExponent m n) (fun a b ↦ MgloGt a.1 b.1) where
  irrefl a := mgloGt_irrefl a.1
  trans _ _ _ := mgloGt_trans
  trichotomous a b hab hba := Subtype.ext <| by
    rcases mgloGt_trichotomous a.1 b.1 with h | heq | h
    · exact absurd h hab
    · exact heq
    · exact absurd h hba

/-- Canonical bijection enumerating `HomogExponent m n` in strictly `>_{mglo}`-descending order. -/
noncomputable def mgloBasisEquiv (m n : ℕ) :
    Fin (monomialCount m n) ≃ HomogExponent m n :=
  (@Fintype.orderIsoFinOfCardEq (HomogExponent m n)
    (linearOrderOfSTO (fun a b : HomogExponent m n ↦ MgloGt a.1 b.1))
    inferInstance (monomialCount m n) rfl).toEquiv

/-- Two indices satisfy `j₁ < j₂` if and only if the `j₁`-th MGLO basis multi-index strictly
dominates the `j₂`-th MGLO basis multi-index under `MgloGt`. -/
theorem mgloBasisEquiv_lt_iff {m n : ℕ} {j₁ j₂ : Fin (monomialCount m n)} :
    j₁ < j₂ ↔ MgloGt (mgloBasisEquiv m n j₁).1 (mgloBasisEquiv m n j₂).1 :=
  (@OrderIso.lt_iff_lt _ _ inferInstance
    (linearOrderOfSTO (fun a b : HomogExponent m n ↦ MgloGt a.1 b.1)).toPreorder
    (@Fintype.orderIsoFinOfCardEq (HomogExponent m n)
      (linearOrderOfSTO (fun a b : HomogExponent m n ↦ MgloGt a.1 b.1))
      inferInstance (monomialCount m n) rfl) j₁ j₂).symm

private lemma eq_single_of_isPurePower_homog {m n : ℕ} (hm : 2 ≤ m) (α : HomogExponent m n)
    (hp : IsPurePower α.1) : ∃ k : Fin n, α.1 = Pi.single k (m - 1) := by
  have hex : ∃ k : Fin n, α.1 k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := α.2
    rw [Finset.sum_eq_zero fun k _ ↦ hall k] at hsum
    omega
  rcases hex with ⟨k, hk0⟩
  refine ⟨k, funext fun i ↦ ?_⟩
  rcases hp k with hksum | hkzero
  · rw [α.2] at hksum
    by_cases hik : i = k
    · subst hik; simp [hksum]
    · have hrest : ∑ j ∈ Finset.univ.erase k, α.1 j = 0 := by
        have htot := α.2
        rw [← Finset.add_sum_erase Finset.univ α.1 (Finset.mem_univ k), hksum] at htot
        omega
      have hi0 := (Finset.sum_eq_zero_iff.mp hrest) i
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      simp [Pi.single_eq_of_ne hik, hi0]
  · exact absurd hkzero hk0

/-- For `2 ≤ m`, the first `n` entries of `mgloBasisEquiv m n` are the pure-power multi-indices
`Pi.single k (m - 1)` for `k : Fin n` in canonical variable order. -/
theorem mgloBasisEquiv_castLE {m n : ℕ} (hm : 2 ≤ m) (k : Fin n) :
    (mgloBasisEquiv m n (Fin.castLE (le_monomialCount hm) k)).1 = Pi.single k (m - 1) := by
  let pk : HomogExponent m n := purePowerHomogEmbedding hm k
  let j := (mgloBasisEquiv m n).symm pk
  have hej : mgloBasisEquiv m n j = pk := (mgloBasisEquiv m n).apply_symm_apply pk
  suffices hjval : j.val = k.val by
    have hjeq : j = Fin.castLE (le_monomialCount hm) k := Fin.ext hjval
    rw [← hjeq, hej]
    rfl
  have hcard₁ : (Finset.univ.filter fun β : HomogExponent m n ↦ MgloGt β.1 pk.1).card = j.val := by
    have hmap : (Finset.univ.filter fun j' : Fin (monomialCount m n) ↦ j' < j).map
        (mgloBasisEquiv m n).toEmbedding =
        Finset.univ.filter fun β : HomogExponent m n ↦ MgloGt β.1 pk.1 := by
      ext β
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      refine ⟨fun ⟨j', hj', hβ⟩ ↦ ?_, fun hmglo ↦ ?_⟩
      · rw [← hβ, ← hej]
        exact mgloBasisEquiv_lt_iff.mp hj'
      · refine ⟨(mgloBasisEquiv m n).symm β, ?_, (mgloBasisEquiv m n).apply_symm_apply β⟩
        rw [mgloBasisEquiv_lt_iff, (mgloBasisEquiv m n).apply_symm_apply, hej]
        exact hmglo
    rw [← hmap, Finset.card_map,
      show (Finset.univ.filter fun j' : Fin (monomialCount m n) ↦ j' < j) = Finset.Iio j by
        ext; simp,
      Fin.card_Iio]
  have hcard₂ : (Finset.univ.filter fun β : HomogExponent m n ↦ MgloGt β.1 pk.1).card = k.val := by
    have hmap : (Finset.univ.filter fun i : Fin n ↦ i < k).map (purePowerHomogEmbedding hm) =
        Finset.univ.filter fun β : HomogExponent m n ↦ MgloGt β.1 pk.1 := by
      ext β
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hik, hβ⟩ ↦ ?_, fun hmglo ↦ ?_⟩
      · rw [← hβ]
        exact Or.inl ⟨isPurePower_single i (m - 1), isPurePower_single k (m - 1),
          lexGt_single_of_lt_of_pos hik (by omega)⟩
      · have hp_pk : IsPurePower pk.1 := isPurePower_single k (m - 1)
        have hpβ : IsPurePower β.1 := by
          rcases hmglo with ⟨hp, _, _⟩ | ⟨_, htwo⟩ | ⟨_, htwo, _⟩
          · exact hp
          · exact absurd hp_pk (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo)
          · exact absurd hp_pk (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo)
        rcases eq_single_of_isPurePower_homog hm β hpβ with ⟨i, hi⟩
        have hlex : LexGt (Pi.single i (m - 1)) (Pi.single k (m - 1)) := by
          rcases hmglo with ⟨_, _, hl⟩ | ⟨_, htwo⟩ | ⟨_, htwo, _⟩
          · rwa [hi] at hl
          · exact absurd hp_pk (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo)
          · exact absurd hp_pk (hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo)
        have hik : i < k := by
          rcases lt_trichotomy i k with hlt | rfl | hgt
          · exact hlt
          · exact absurd hlex (lexGt_irrefl _)
          · exact absurd hlex (lexGt_asymm (lexGt_single_of_lt_of_pos hgt (by omega)))
        exact ⟨i, hik, Subtype.ext hi.symm⟩
    rw [← hmap, Finset.card_map,
      show (Finset.univ.filter fun i : Fin n ↦ i < k) = Finset.Iio k by ext; simp,
      Fin.card_Iio]
  exact hcard₁.symm.trans hcard₂

/-- For `2 ≤ m`, every MGLO basis multi-index at position `n ≤ j.val` has at least two nonzero
coordinates. -/
theorem hasAtLeastTwoNonzero_mgloBasisEquiv_of_le {m n : ℕ} (hm : 2 ≤ m)
    {j : Fin (monomialCount m n)} (hj : n ≤ j.val) :
    HasAtLeastTwoNonzero (mgloBasisEquiv m n j).1 := by
  rw [hasAtLeastTwoNonzero_iff_not_isPurePower]
  intro hp
  rcases eq_single_of_isPurePower_homog hm (mgloBasisEquiv m n j) hp with ⟨k, hk⟩
  have hjeq : mgloBasisEquiv m n j = mgloBasisEquiv m n (Fin.castLE (le_monomialCount hm) k) :=
    Subtype.ext (hk.trans (mgloBasisEquiv_castLE hm k).symm)
  have hfin := (mgloBasisEquiv m n).injective hjeq
  have hklt := k.isLt
  have hjval : j.val = k.val := congrArg Fin.val hfin
  omega

end HomogBasis

/-! ### Section 5: Monomial evaluation, monomial lift, and contraction coefficient matrix -/

section CoeffMatrix

/-- Evaluation `x^α = ∏ i, x i ^ α i` of the monomial with exponent vector `α : Fin n → ℕ` at
`x : Fin n → ℝ`. -/
def evalMonomial {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, x i ^ α i

/-- Definitional expansion of `CubicTensor.evalMonomial`. -/
theorem evalMonomial_def {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) :
    evalMonomial x α = ∏ i : Fin n, x i ^ α i :=
  rfl

/-- Every monomial evaluates nonnegatively on the nonnegative orthant `∀ i, 0 ≤ x i`. -/
theorem evalMonomial_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (α : Fin n → ℕ) :
    0 ≤ evalMonomial x α :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) (α i)

/-- Evaluation of a pure-power monomial `Pi.single k d` yields `x k ^ d`. -/
@[simp, grind =]
theorem evalMonomial_single {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (d : ℕ) :
    evalMonomial x (Pi.single k d) = x k ^ d := by
  rw [evalMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Pi.single_eq_same,
    Finset.prod_eq_one fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1],
    mul_one]

/-- The lifted degree-`(m - 1)` monomial vector `y ∈ ℝ^N` associated to `x ∈ ℝ^n` in MGLO basis
order. -/
noncomputable def monomialLift (m : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin (monomialCount m n) → ℝ :=
  fun j ↦ evalMonomial x (mgloBasisEquiv m n j).1

/-- Definitional expansion of `CubicTensor.monomialLift`. -/
theorem monomialLift_def (m : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    monomialLift m x = fun j ↦ evalMonomial x (mgloBasisEquiv m n j).1 :=
  rfl

@[simp, grind =]
theorem monomialLift_apply (m : ℕ) {n : ℕ} (x : Fin n → ℝ) (j : Fin (monomialCount m n)) :
    monomialLift m x j = evalMonomial x (mgloBasisEquiv m n j).1 :=
  rfl

/-- For `2 ≤ m`, the `k`-th leading coordinate (`k < n`) of `monomialLift m x` equals
`x k ^ (m - 1)`. -/
theorem monomialLift_castLE {m n : ℕ} (hm : 2 ≤ m) (x : Fin n → ℝ) (k : Fin n) :
    monomialLift m x (Fin.castLE (le_monomialCount hm) k) = x k ^ (m - 1) := by
  rw [monomialLift_apply, mgloBasisEquiv_castLE hm k, evalMonomial_single]

/-- If `x` has nonnegative coordinates, then every coordinate of `monomialLift m x` is
nonnegative. -/
theorem monomialLift_nonneg {m n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : Fin (monomialCount m n)) : 0 ≤ monomialLift m x j :=
  evalMonomial_nonneg hx _

/-- Coefficient `C_α^i` of the monomial `x^α` in the `i`-th component of `A x^{m-1}`, summing
all entries `A idx` with `idx 0 = i` whose tail multi-index `(idx 1, …, idx (m - 1))` has
coordinate multiplicities `α`. -/
def monomialCoeff {m n : ℕ} (A : CubicTensor m n ℝ) (i : Fin n) (α : Fin n → ℕ) : ℝ :=
  if hm : 0 < m then
    ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧
          (∀ k : Fin n, ((Finset.univ.erase ⟨0, hm⟩).filter fun l ↦ idx l = k).card = α k) then
        A idx
      else 0
  else 0

/-- Definitional expansion of `CubicTensor.monomialCoeff`. -/
theorem monomialCoeff_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    monomialCoeff A = fun i α ↦
      if hm : 0 < m then
        ∑ idx : Fin m → Fin n,
          if idx ⟨0, hm⟩ = i ∧
              (∀ k : Fin n,
                ((Finset.univ.erase ⟨0, hm⟩).filter fun l ↦ idx l = k).card = α k) then
            A idx
          else 0
      else 0 :=
  rfl

@[simp, grind =]
theorem monomialCoeff_apply {m n : ℕ} (A : CubicTensor m n ℝ) (i : Fin n) (α : Fin n → ℕ) :
    monomialCoeff A i α =
      if hm : 0 < m then
        ∑ idx : Fin m → Fin n,
          if idx ⟨0, hm⟩ = i ∧
              (∀ k : Fin n,
                ((Finset.univ.erase ⟨0, hm⟩).filter fun l ↦ idx l = k).card = α k) then
            A idx
          else 0
      else 0 :=
  rfl

/-- For `2 ≤ m`, the coefficient of the pure power `x_k^{m-1}` in `(A x^{m-1})_i` is the single
entry `A (i, k, …, k)`. -/
theorem monomialCoeff_single_eq {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i k : Fin n) :
    monomialCoeff A i (Pi.single k (m - 1)) = A (fun l ↦ if l.val = 0 then i else k) := by
  have hm₀ : 0 < m := Nat.zero_lt_two.trans_le hm
  let idx₀ : Fin m → Fin n := fun l ↦ if l.val = 0 then i else k
  simp only [monomialCoeff_apply, hm₀, ↓reduceDIte]
  rw [Finset.sum_eq_single idx₀]
  · have hcond : idx₀ ⟨0, hm₀⟩ = i ∧
        ∀ c : Fin n, ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx₀ l = c).card =
          (Pi.single k (m - 1) : Fin n → ℕ) c := by
      refine ⟨by simp [idx₀], fun c ↦ ?_⟩
      by_cases hck : c = k
      · subst hck
        have hfilt : ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx₀ l = c) =
            Finset.univ.erase ⟨0, hm₀⟩ :=
          Finset.filter_eq_self.mpr fun l hl ↦ by
            have hne : l.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hl).1 (Fin.ext hv)
            simp [idx₀, hne]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Pi.single_eq_same]
      · have hfilt : ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx₀ l = c) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun l hl ↦ by
            have hne : l.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hl).1 (Fin.ext hv)
            simpa [idx₀, hne] using Ne.symm hck
        rw [hfilt, Finset.card_empty, Pi.single_eq_of_ne hck]
    split_ifs with h
    · rfl
    · exact absurd hcond h
  · intro idx _ hne
    split_ifs with hcond
    · exfalso
      apply hne
      funext l
      by_cases hl : l.val = 0
      · rw [show l = ⟨0, hm₀⟩ from Fin.ext hl, hcond.1]
        simp [idx₀]
      · simp only [idx₀, hl, ↓reduceIte]
        by_contra hlk
        have hc0 := hcond.2 (idx l)
        rw [Pi.single_eq_of_ne hlk, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
        exact hc0 (Finset.mem_erase.mpr ⟨fun e ↦ hl (congrArg Fin.val e), Finset.mem_univ l⟩) rfl
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Homogeneous monomial expansion of tensor contraction: for `1 ≤ m`, `(A x^{m-1})_i` equals
`∑ α : HomogExponent m n, monomialCoeff A i α.1 * evalMonomial x α.1`. -/
theorem vecContract_eq_sum_monomialCoeff {m n : ℕ} (hm : 1 ≤ m) (A : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    A.vecContract x i = ∑ α : HomogExponent m n, monomialCoeff A i α.1 * evalMonomial x α.1 := by
  have hm₀ : 0 < m := hm
  let s : Finset (Fin m) := Finset.univ.erase ⟨0, hm₀⟩
  let tailExp (idx : Fin m → Fin n) : HomogExponent m n :=
    ⟨fun k ↦ (s.filter fun l ↦ idx l = k).card, by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := idx) (s := s) (t := Finset.univ) (fun l _ ↦ Finset.mem_univ (idx l))
      rw [← hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]⟩
  have hprod (idx : Fin m → Fin n) :
      ∏ l ∈ s, x (idx l) = evalMonomial x (tailExp idx).1 := by
    rw [evalMonomial_def, ← Finset.prod_fiberwise_of_maps_to
      (g := idx) (f := fun l ↦ x (idx l)) (fun l _ ↦ Finset.mem_univ (idx l))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    calc
      ∏ l ∈ s with idx l = k, x (idx l) = ∏ _l ∈ s with idx _l = k, x k :=
        Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
      _ = x k ^ (tailExp idx).1 k := Finset.prod_const (x k)
  rw [vecContract_apply_of_pos hm₀]
  simp only [monomialCoeff_apply, hm₀, ↓reduceDIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have heq_iff (α : HomogExponent m n) :
      (∀ k : Fin n, (s.filter fun l ↦ idx l = k).card = α.1 k) ↔ tailExp idx = α :=
    ⟨fun h ↦ Subtype.ext (funext h), fun h k ↦ congrFun (congrArg Subtype.val h) k⟩
  simp_rw [show ∀ k : Fin n, ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx l = k) =
      s.filter fun l ↦ idx l = k from fun _ ↦ rfl, heq_iff, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (tailExp idx)]
  · by_cases hi : idx ⟨0, hm₀⟩ = i
    · simp only [hi, and_self, ↓reduceIte]
      exact congrArg (A idx * ·) (hprod idx)
    · simp [hi]
  · intro α _ hne
    simp [hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The `n × N` coefficient matrix `C` associated to `A : CubicTensor m n ℝ` with columns ordered
by `mgloBasisEquiv m n`. -/
noncomputable def coeffMatrix {m n : ℕ} (A : CubicTensor m n ℝ) :
    Matrix (Fin n) (Fin (monomialCount m n)) ℝ :=
  Matrix.of fun i j ↦ monomialCoeff A i (mgloBasisEquiv m n j).1

/-- Definitional expansion of `CubicTensor.coeffMatrix`. -/
theorem coeffMatrix_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    coeffMatrix A = Matrix.of fun i j ↦ monomialCoeff A i (mgloBasisEquiv m n j).1 :=
  rfl

@[simp, grind =]
theorem coeffMatrix_apply {m n : ℕ} (A : CubicTensor m n ℝ) (i : Fin n)
    (j : Fin (monomialCount m n)) :
    coeffMatrix A i j = monomialCoeff A i (mgloBasisEquiv m n j).1 :=
  rfl

/-- For `2 ≤ m`, the `(i, k)` entry (`k < n`) in the leading `n × n` block of `coeffMatrix A`
equals `A (i, k, …, k)`. -/
theorem coeffMatrix_castLE {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i k : Fin n) :
    coeffMatrix A i (Fin.castLE (le_monomialCount hm) k) =
      A (fun l ↦ if l.val = 0 then i else k) := by
  rw [coeffMatrix_apply, mgloBasisEquiv_castLE hm k, monomialCoeff_single_eq hm A i k]

/-- Matrix-vector identity `coeffMatrix A *ᵥ monomialLift m x = A.vecContract x` for `1 ≤ m`. -/
theorem coeffMatrix_mulVec_monomialLift {m n : ℕ} (hm : 1 ≤ m) (A : CubicTensor m n ℝ)
    (x : Fin n → ℝ) : coeffMatrix A *ᵥ monomialLift m x = A.vecContract x := by
  funext i
  rw [Matrix.mulVec, dotProduct, vecContract_eq_sum_monomialCoeff hm A x i,
    ← Equiv.sum_comp (mgloBasisEquiv m n) (fun α ↦ monomialCoeff A i α.1 * evalMonomial x α.1)]
  rfl

end CoeffMatrix

end CubicTensor

end arxiv_2203_08582

end Papers
