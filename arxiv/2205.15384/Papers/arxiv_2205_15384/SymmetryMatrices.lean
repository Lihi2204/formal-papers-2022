module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2205_15384.LowDimensionsCriteria

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Proper Symmetry Matrices and Equivalence of Algebraic Classes

This module formalizes the ten proper symmetry involutions `G₁, …, G₁₀ ∈ GL₄(ℤ)`, the quartic
embedding symmetry conditions defining `\widetilde{𝔄₃}`, the relation classes `CF₁, …, CF₁₀` and
their `GL₄(ℤ)`-orbit classes `\overline{CF}₁, …, \overline{CF}₁₀`, the matrix characterization of
`CFᵢ`, and the equivalence between `\overline{CF}ᵢ` and the ten algebraic conditions of the main
proper symmetry theorem, following Sections 2, 5, and 6 of I. A. Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.HasQuarticSymmetryEmbeddings`: quartic/dihedral real-embedding
  relations `σ₃(K) = K`, `σ₄(K) = σ₂(K)`, `σ₃² = id`, and `σ₄ = σ₂ ∘ σ₃`.
* `Papers.arxiv_2205_15384.fourthCoordOfPair`, `Papers.arxiv_2205_15384.SatisfiesTraceSumRel`,
  and `Papers.arxiv_2205_15384.SatisfiesRelationPair`: the ten coordinate and trace-sum relation
  pairs `ℜ₁, …, ℜ₁₀`.
* `Papers.arxiv_2205_15384.IsTildeAlgebraicCF3`, `Papers.arxiv_2205_15384.InCFClass`, and
  `Papers.arxiv_2205_15384.InCFOrbitClass`: the classes `\widetilde{𝔄₃}`, `CF₁, …, CF₁₀`, and
  `\overline{CF}₁, …, \overline{CF}₁₀`.
* `Papers.arxiv_2205_15384.properSymMatrix` and `Papers.arxiv_2205_15384.properSymMatrix_sq`:
  the ten involutive matrices `G₁, …, G₁₀ ∈ GL₄(ℤ)`.
* `Papers.arxiv_2205_15384.inCFClass_iff_isProperSymmetry_properSymMatrix`: characterization of
  `CFᵢ` via proper symmetry `Gᵢ` of permutation order `2`.
* `Papers.arxiv_2205_15384.SatisfiesTheoremProperCond` and
  `Papers.arxiv_2205_15384.satisfiesTheoremProperCond_iff_inCFOrbitClass`: equivalence between
  the `(i + 1)`-th algebraic condition of the main theorem and membership in `\overline{CF}_{i+1}`.

## Source correspondence

* Section 2, conditions `(1)`–`(10)` of :
  `HasQuarticSymmetryEmbeddings`, `fourthCoordOfPair`, `SatisfiesTraceSumRel`,
  `SatisfiesTheoremProperCond`.
* Section 5, `\widetilde{𝔄₃}`, `ℜ₁`–`ℜ₁₀`, `CF₁`–`CF₁₀`,
  `G₁`–`G₁₀`, and Lemma 6: `IsTildeAlgebraicCF3`,
  `SatisfiesRelationPair`, `InCFClass`, `properSymMatrix`, `properSymMatrix_sq`,
  `inCFClass_iff_isProperSymmetry_properSymMatrix`.
* Section 6, `\overline{CF}₁`–`\overline{CF}₁₀` and Lemma 7: `InCFOrbitClass`,
  `satisfiesTheoremProperCond_iff_inCFOrbitClass`, `InCFOrbitClass.exists_isProperSymmetry`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### The ten involutive proper symmetry matrices `G₁, …, G₁₀ ∈ GL₄(ℤ)` -/

private def mkInvolutionGL4 (M : Matrix (Fin 4) (Fin 4) ℤ) (h : M * M = 1) :
    Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  glOfIntInv M M h h

/-- The ten involutive matrices `G₁, …, G₁₀ ∈ GL₄(ℤ)` (indexed by `i : Fin 10`) representing
proper symmetries of 3-dimensional algebraic continued fractions in the classes `CF₁, …, CF₁₀`. -/
def properSymMatrix (i : Fin 10) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  match i with
  | ⟨0, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]]) (by decide)
  | ⟨1, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![1, -1, -1, -1], ![0, 1, 0, 0]]) (by decide)
  | ⟨2, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![2, -1, -1, -1], ![0, 1, 0, 0]]) (by decide)
  | ⟨3, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 1]]) (by decide)
  | ⟨4, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -2], ![0, 0, 0, 1]]) (by decide)
  | ⟨5, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![1, 0, -1, -2], ![0, 0, 0, 1]]) (by decide)
  | ⟨6, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![3, 0, -1, -2], ![0, 0, 0, 1]]) (by decide)
  | ⟨7, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![1, 0, -1, -1], ![0, 0, 0, 1]]) (by decide)
  | ⟨8, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -1], ![0, 0, 0, 1]]) (by decide)
  | ⟨9, _⟩ => mkInvolutionGL4
      (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 4], ![2, -1, -1, -2], ![0, 0, 0, -1]]) (by decide)

@[simp, grind =]
theorem properSymMatrix_zero_val :
    (properSymMatrix 0).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_one_val :
    (properSymMatrix 1).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![1, -1, -1, -1], ![0, 1, 0, 0]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_two_val :
    (properSymMatrix 2).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![2, -1, -1, -1], ![0, 1, 0, 0]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_three_val :
    (properSymMatrix 3).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_four_val :
    (properSymMatrix 4).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -2], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_five_val :
    (properSymMatrix 5).1 =
      Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![1, 0, -1, -2], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_six_val :
    (properSymMatrix 6).1 =
      Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![3, 0, -1, -2], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_seven_val :
    (properSymMatrix 7).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![1, 0, -1, -1], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_eight_val :
    (properSymMatrix 8).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -1], ![0, 0, 0, 1]] := by
  rfl

@[simp, grind =]
theorem properSymMatrix_nine_val :
    (properSymMatrix 9).1 =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 4], ![2, -1, -1, -2], ![0, 0, 0, -1]] := by
  rfl

/-- Every matrix `properSymMatrix i` (`i : Fin 10`) is an involution in `GL₄(ℤ)`. -/
@[simp, grind =]
theorem properSymMatrix_sq (i : Fin 10) : properSymMatrix i ^ 2 = 1 := by
  rw [sq]
  apply Units.ext
  change (properSymMatrix i).1 * (properSymMatrix i).1 = 1
  fin_cases i <;> decide

/-- The inverse of `properSymMatrix i` in `GL₄(ℤ)` is `properSymMatrix i` itself. -/
@[simp, grind =]
theorem properSymMatrix_inv (i : Fin 10) : (properSymMatrix i)⁻¹ = properSymMatrix i := by
  apply inv_eq_of_mul_eq_one_right
  simpa [sq] using properSymMatrix_sq i

private theorem properSymMatrix_ne_one_and_ne_neg_one (i : Fin 10) :
    properSymMatrix i ≠ 1 ∧ properSymMatrix i ≠ -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h11 := congr_arg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℤ ↦ g.1 1 1) h
    have h33 := congr_arg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℤ ↦ g.1 3 3) h
    fin_cases i
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h33 (by decide)
  · have h00 := congr_arg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℤ ↦ g.1 0 0) h
    fin_cases i <;> exact absurd h00 (by decide)

private theorem properSymMatrix_row_zero (i : Fin 10) (j : Fin 4) :
    (properSymMatrix i).1 0 j = if j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem exists_reindex_of_fpf_involution (π : Equiv.Perm (Fin 4))
    (hsq : π ^ 2 = 1) (hfpf : ∀ j, π j ≠ j) :
    ∃ p : Equiv.Perm (Fin 4),
      p 0 = 0 ∧ π (p 0) = p 2 ∧ π (p 1) = p 3 := by
  have hinv : ∀ j, π (π j) = j := fun j ↦ by
    change (π * π) j = (1 : Equiv.Perm (Fin 4)) j
    rw [← sq, hsq]
  generalize h0 : π 0 = j₀
  fin_cases j₀
  · exact absurd h0 (hfpf 0)
  · dsimp at h0
    refine ⟨Equiv.swap 1 2, by decide, ?_, ?_⟩
    · change π 0 = 1
      exact h0
    · change π 2 = 3
      have h10 : π 1 = 0 := by rw [← h0, hinv 0]
      generalize h2 : π 2 = j₂
      fin_cases j₂
      · exact absurd (π.injective (h2.trans h10.symm)) (by decide)
      · exact absurd (π.injective (h2.trans h0.symm)) (by decide)
      · exact absurd h2 (hfpf 2)
      · rfl
  · dsimp at h0
    refine ⟨1, rfl, h0, ?_⟩
    change π 1 = 3
    have h20 : π 2 = 0 := by rw [← h0, hinv 0]
    generalize h1 : π 1 = j₁
    fin_cases j₁
    · exact absurd (π.injective (h1.trans h20.symm)) (by decide)
    · exact absurd h1 (hfpf 1)
    · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    · rfl
  · dsimp at h0
    refine ⟨Equiv.swap 2 3, by decide, ?_, ?_⟩
    · change π 0 = 3
      exact h0
    · change π 1 = 2
      have h30 : π 3 = 0 := by rw [← h0, hinv 0]
      generalize h1 : π 1 = j₁
      fin_cases j₁
      · exact absurd (π.injective (h1.trans h30.symm)) (by decide)
      · exact absurd h1 (hfpf 1)
      · rfl
      · exact absurd (π.injective (h1.trans h0.symm)) (by decide)

noncomputable section

/-! ### Quartic embedding symmetry conditions and the ten relation pairs -/

/-- An enumeration `σ : Fin 4 ≃ (K →+* ℝ)` of all real embeddings of an intermediate field
`K : IntermediateField ℚ ℝ` (with `σ 0 = id`, `σ 1 = σ₂`, `σ 2 = σ₃`, `σ 3 = σ₄`) satisfies the
quartic/dihedral symmetry relations `σ₃(K) = K`, `σ₄(K) = σ₂(K)`, `σ₃² = id`, and `σ₄ = σ₂ ∘ σ₃`. -/
def HasQuarticSymmetryEmbeddings (K : IntermediateField ℚ ℝ)
    (σ : Fin 4 ≃ (K →+* ℝ)) : Prop :=
  σ 0 = K.val.toRingHom ∧
  Set.range (σ 2) = (K : Set ℝ) ∧
  Set.range (σ 3) = Set.range (σ 1) ∧
  ∃ τ : K →+* K,
    (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
    τ.comp τ = RingHom.id K ∧
    (σ 1).comp τ = σ 3

/-- Unfolding lemma for `HasQuarticSymmetryEmbeddings`. -/
theorem hasQuarticSymmetryEmbeddings_def (K : IntermediateField ℚ ℝ)
    (σ : Fin 4 ≃ (K →+* ℝ)) :
    HasQuarticSymmetryEmbeddings K σ =
      (σ 0 = K.val.toRingHom ∧
        Set.range (σ 2) = (K : Set ℝ) ∧
        Set.range (σ 3) = Set.range (σ 1) ∧
        ∃ τ : K →+* K,
          (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
          τ.comp τ = RingHom.id K ∧
          (σ 1).comp τ = σ 3) := by
  rfl

@[simp, grind =]
theorem hasQuarticSymmetryEmbeddings_iff {K : IntermediateField ℚ ℝ}
    {σ : Fin 4 ≃ (K →+* ℝ)} :
    HasQuarticSymmetryEmbeddings K σ ↔
      σ 0 = K.val.toRingHom ∧
      Set.range (σ 2) = (K : Set ℝ) ∧
      Set.range (σ 3) = Set.range (σ 1) ∧
      ∃ τ : K →+* K,
        (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
        τ.comp τ = RingHom.id K ∧
        (σ 1).comp τ = σ 3 := by
  rfl

/-- Fourth coordinate formula `γ(ω, ω')` in the `(i + 1)`-th proper symmetry relation (`i : Fin 10`)
as a rational linear combination of `1`, `ω`, and `ω'`. -/
def fourthCoordOfPair (i : Fin 10) (ω ω' : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => ω'
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => (ω + ω') / 2
  | ⟨5, _⟩ | ⟨6, _⟩ => (ω + ω' + 1) / 2
  | ⟨9, _⟩ => (ω' - ω) / 4

/-- Unfolding lemma for `fourthCoordOfPair`. -/
theorem fourthCoordOfPair_def (i : Fin 10) (ω ω' : ℝ) :
    fourthCoordOfPair i ω ω' =
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => ω'
      | ⟨3, _⟩ | ⟨4, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => (ω + ω') / 2
      | ⟨5, _⟩ | ⟨6, _⟩ => (ω + ω' + 1) / 2
      | ⟨9, _⟩ => (ω' - ω) / 4 := by
  rfl

@[simp, grind =]
theorem fourthCoordOfPair_zero (ω ω' : ℝ) : fourthCoordOfPair 0 ω ω' = ω' := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_one (ω ω' : ℝ) : fourthCoordOfPair 1 ω ω' = ω' := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_two (ω ω' : ℝ) : fourthCoordOfPair 2 ω ω' = ω' := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_three (ω ω' : ℝ) : fourthCoordOfPair 3 ω ω' = (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_four (ω ω' : ℝ) : fourthCoordOfPair 4 ω ω' = (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_five (ω ω' : ℝ) : fourthCoordOfPair 5 ω ω' = (ω + ω' + 1) / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_six (ω ω' : ℝ) : fourthCoordOfPair 6 ω ω' = (ω + ω' + 1) / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_seven (ω ω' : ℝ) : fourthCoordOfPair 7 ω ω' = (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_eight (ω ω' : ℝ) : fourthCoordOfPair 8 ω ω' = (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem fourthCoordOfPair_nine (ω ω' : ℝ) : fourthCoordOfPair 9 ω ω' = (ω' - ω) / 4 := by rfl

/-- Trace-sum relation on `ψ + ψ'` in terms of `ω + ω'` for index `i : Fin 10`. -/
def SatisfiesTraceSumRel (i : Fin 10) (ω ω' ψ ψ' : ℝ) : Prop :=
  match i with
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => ψ + ψ' = -(ω + ω')
  | ⟨1, _⟩ => ψ + ψ' = 1 - (ω + ω')
  | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => ψ + ψ' = 2 - (ω + ω')
  | ⟨7, _⟩ => ψ + ψ' = 1 - (ω + ω') / 2
  | ⟨8, _⟩ | ⟨9, _⟩ => ψ + ψ' = 2 - (ω + ω') / 2

/-- Unfolding lemma for `SatisfiesTraceSumRel`. -/
theorem satisfiesTraceSumRel_def (i : Fin 10) (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel i ω ω' ψ ψ' =
      match i with
      | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => ψ + ψ' = -(ω + ω')
      | ⟨1, _⟩ => ψ + ψ' = 1 - (ω + ω')
      | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => ψ + ψ' = 2 - (ω + ω')
      | ⟨7, _⟩ => ψ + ψ' = 1 - (ω + ω') / 2
      | ⟨8, _⟩ | ⟨9, _⟩ => ψ + ψ' = 2 - (ω + ω') / 2 := by
  rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_zero (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 0 ω ω' ψ ψ' ↔ ψ + ψ' = -(ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_one (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 1 ω ω' ψ ψ' ↔ ψ + ψ' = 1 - (ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_two (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 2 ω ω' ψ ψ' ↔ ψ + ψ' = 2 - (ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_three (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 3 ω ω' ψ ψ' ↔ ψ + ψ' = -(ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_four (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 4 ω ω' ψ ψ' ↔ ψ + ψ' = 2 - (ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_five (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 5 ω ω' ψ ψ' ↔ ψ + ψ' = -(ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_six (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 6 ω ω' ψ ψ' ↔ ψ + ψ' = 2 - (ω + ω') := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_seven (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 7 ω ω' ψ ψ' ↔ ψ + ψ' = 1 - (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_eight (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 8 ω ω' ψ ψ' ↔ ψ + ψ' = 2 - (ω + ω') / 2 := by rfl

@[simp, grind =]
theorem satisfiesTraceSumRel_nine (ω ω' ψ ψ' : ℝ) :
    SatisfiesTraceSumRel 9 ω ω' ψ ψ' ↔ ψ + ψ' = 2 - (ω + ω') / 2 := by rfl

/-- Combined relation pair `ℜ_{i+1}` (`i : Fin 10`) for `(α, β, γ)` and the images `(α', β')` under
the involution `σ₃`. -/
def SatisfiesRelationPair (i : Fin 10) (α α' β β' γ : ℝ) : Prop :=
  SatisfiesTraceSumRel i α α' β β' ∧ γ = fourthCoordOfPair i α α'

/-- Unfolding lemma for `SatisfiesRelationPair`. -/
theorem satisfiesRelationPair_def (i : Fin 10) (α α' β β' γ : ℝ) :
    SatisfiesRelationPair i α α' β β' γ =
      (SatisfiesTraceSumRel i α α' β β' ∧ γ = fourthCoordOfPair i α α') := by
  rfl

@[simp, grind =]
theorem satisfiesRelationPair_iff {i : Fin 10} {α α' β β' γ : ℝ} :
    SatisfiesRelationPair i α α' β β' γ ↔
      SatisfiesTraceSumRel i α α' β β' ∧ γ = fourthCoordOfPair i α α' := by
  rfl

/-! ### Classes `\widetilde{𝔄₃}`, `CF₁, …, CF₁₀`, and `\overline{CF}₁, …, \overline{CF}₁₀` -/

/-- Membership in `\widetilde{𝔄₃}`: an algebraic 3-dimensional continued fraction `CF(l) ∈ 𝔄₃` whose
associated quartic field `K = ℚ(α, β, γ)` (for `(1, α, β, γ) ∈ l 0`) admits an ordering of its real
embeddings satisfying `HasQuarticSymmetryEmbeddings`. -/
def IsTildeAlgebraicCF3 (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) : Prop :=
  IsAlgebraicCF l ∧
    ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
      let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
      ∃ σ : Fin 4 ≃ (K →+* ℝ), HasQuarticSymmetryEmbeddings K σ

/-- Unfolding lemma for `IsTildeAlgebraicCF3`. -/
theorem isTildeAlgebraicCF3_def (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) :
    IsTildeAlgebraicCF3 l =
      (IsAlgebraicCF l ∧
        ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
          let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
          ∃ σ : Fin 4 ≃ (K →+* ℝ), HasQuarticSymmetryEmbeddings K σ) := by
  rfl

@[simp, grind =]
theorem isTildeAlgebraicCF3_iff {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} :
    IsTildeAlgebraicCF3 l ↔
      IsAlgebraicCF l ∧
        ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
          let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
          ∃ σ : Fin 4 ≃ (K →+* ℝ), HasQuarticSymmetryEmbeddings K σ := by
  rfl

/-- Membership in the class `CF_{i+1}` (`i : Fin 10`): an algebraic 3-dimensional continued fraction
in `\widetilde{𝔄₃}` whose normalized generator `(1, α, β, γ) ∈ l 0` satisfies the `(i + 1)`-th
relation pair `ℜ_{i+1}` with respect to `σ₃ = σ 2`. -/
def InCFClass (i : Fin 10) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) : Prop :=
  IsAlgebraicCF l ∧
    ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
      let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
      ∃ σ : Fin 4 ≃ (K →+* ℝ),
        HasQuarticSymmetryEmbeddings K σ ∧
        SatisfiesRelationPair i α
          (σ 2 ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩)
          β
          (σ 2 ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩)
          γ

/-- Unfolding lemma for `InCFClass`. -/
theorem inCFClass_def (i : Fin 10) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) :
    InCFClass i l =
      (IsAlgebraicCF l ∧
        ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
          let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
          ∃ σ : Fin 4 ≃ (K →+* ℝ),
            HasQuarticSymmetryEmbeddings K σ ∧
            SatisfiesRelationPair i α
              (σ 2 ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩)
              β
              (σ 2 ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩)
              γ) := by
  rfl

@[simp, grind =]
theorem inCFClass_iff {i : Fin 10} {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} :
    InCFClass i l ↔
      IsAlgebraicCF l ∧
        ∃ α β γ : ℝ, (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 ∧
          let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
          ∃ σ : Fin 4 ≃ (K →+* ℝ),
            HasQuarticSymmetryEmbeddings K σ ∧
            SatisfiesRelationPair i α
              (σ 2 ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩)
              β
              (σ 2 ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩)
              γ := by
  rfl

/-- Every continued fraction in `InCFClass i` belongs to `IsTildeAlgebraicCF3`. -/
theorem InCFClass.isTildeAlgebraicCF3 {i : Fin 10} {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (h : InCFClass i l) : IsTildeAlgebraicCF3 l := by
  rcases h with ⟨hl, α, β, γ, hmem, σ, hσ, _⟩
  exact ⟨hl, α, β, γ, hmem, σ, hσ⟩

/-- Membership in the `GL₄(ℤ)`-orbit class `\overline{CF}_{i+1}` (`i : Fin 10`): an algebraic
3-dimensional continued fraction `CF(l) ∈ 𝔄₃` admitting `X ∈ GL₄(ℤ)` such that
`mapLineFamily X l ∈ CF_{i+1}`. -/
def InCFOrbitClass (i : Fin 10) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) : Prop :=
  IsAlgebraicCF l ∧
    ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ, InCFClass i (mapLineFamily X l)

/-- Unfolding lemma for `InCFOrbitClass`. -/
theorem inCFOrbitClass_def (i : Fin 10) (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) :
    InCFOrbitClass i l =
      (IsAlgebraicCF l ∧
        ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ, InCFClass i (mapLineFamily X l)) := by
  rfl

@[simp, grind =]
theorem inCFOrbitClass_iff {i : Fin 10} {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} :
    InCFOrbitClass i l ↔
      IsAlgebraicCF l ∧
        ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ, InCFClass i (mapLineFamily X l) := by
  rfl

/-! ### Characterization of `CF₁, …, CF₁₀` via `properSymMatrix` -/

private theorem glLinearEquiv_properSymMatrix_zero_coord (i : Fin 10) (v : Fin 4 → ℝ) :
    glLinearEquiv (properSymMatrix i) v 0 = v 0 := by
  rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp [properSymMatrix_row_zero]

private theorem glLinearEquiv_properSymMatrix_vec_eq_iff (i : Fin 10) (a b c a' b' c' : ℝ) :
    glLinearEquiv (properSymMatrix i) (![1, a, b, c] : Fin 4 → ℝ) = ![1, a', b', c'] ↔
      SatisfiesTraceSumRel i a a' b b' ∧
        c = fourthCoordOfPair i a a' ∧
        c' = fourthCoordOfPair i a' a := by
  have hvec_iff :
      glLinearEquiv (properSymMatrix i) (![1, a, b, c] : Fin 4 → ℝ) = ![1, a', b', c'] ↔
        glLinearEquiv (properSymMatrix i) (![1, a, b, c] : Fin 4 → ℝ) 1 = a' ∧
        glLinearEquiv (properSymMatrix i) (![1, a, b, c] : Fin 4 → ℝ) 2 = b' ∧
        glLinearEquiv (properSymMatrix i) (![1, a, b, c] : Fin 4 → ℝ) 3 = c' := by
    constructor
    · intro h
      exact ⟨congr_fun h 1, congr_fun h 2, congr_fun h 3⟩
    · rintro ⟨h1, h2, h3⟩
      ext r
      fin_cases r
      · exact glLinearEquiv_properSymMatrix_zero_coord i ![1, a, b, c]
      · exact h1
      · exact h2
      · exact h3
  rw [hvec_iff]
  fin_cases i <;>
    (dsimp [properSymMatrix, mkInvolutionGL4, fourthCoordOfPair, SatisfiesTraceSumRel]
     simp only [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
       Fin.isValue, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val, glOfIntInv_val, Matrix.of_apply]
     norm_num
     constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩))

private theorem fourthCoordOfPair_tau_eq {K : IntermediateField ℚ ℝ}
    (τ : K →+* K) (hτ_sq : τ.comp τ = RingHom.id K) (i : Fin 10) (α : K) {γ : K}
    (hγ : (γ : ℝ) = fourthCoordOfPair i (α : ℝ) (τ α : ℝ)) :
    (τ γ : ℝ) = fourthCoordOfPair i (τ α : ℝ) (α : ℝ) := by
  have hτ2 : τ (τ α) = α := RingHom.congr_fun hτ_sq α
  rcases i with ⟨v, hv⟩
  interval_cases v
  · dsimp [fourthCoordOfPair] at hγ ⊢; rw [Subtype.ext hγ, hτ2]
  · dsimp [fourthCoordOfPair] at hγ ⊢; rw [Subtype.ext hγ, hτ2]
  · dsimp [fourthCoordOfPair] at hγ ⊢; rw [Subtype.ext hγ, hτ2]
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α + 1) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_one, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α + 1) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_one, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (α + τ α) / 2 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_add, map_ofNat, hτ2]; rfl
  · dsimp [fourthCoordOfPair] at hγ ⊢
    have hγK : γ = (τ α - α) / 4 := K.val.injective hγ
    rw [hγK]; simp only [map_div₀, map_sub, map_ofNat, hτ2]; rfl

private theorem range_vec3_eq_set (α β γ : ℝ) :
    Set.range (![α, β, γ] : Fin 3 → ℝ) = ({α, β, γ} : Set ℝ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem eigenbasis_transport_eq {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    {α β γ : ℝ} {K₀ K : IntermediateField ℚ ℝ} (hK : K₀ = K)
    (hα₀ : α ∈ K₀) (hβ₀ : β ∈ K₀) (hγ₀ : γ ∈ K₀)
    (hα : α ∈ K) (hβ : β ∈ K) (hγ : γ ∈ K)
    (h : NumberField K₀ ∧ NumberField.IsTotallyReal K₀ ∧ Module.finrank ℚ K₀ = 4 ∧
      (∃ b : Module.Basis (Fin 4) ℚ K₀, ∀ j, (b j : ℝ) = (![1, α, β, γ] : Fin 4 → ℝ) j) ∧
      ∃ σ : Fin 4 ≃ (K₀ →+* ℝ),
        σ 0 = K₀.val.toRingHom ∧
        ∀ j : Fin 4,
          l j = Submodule.span ℝ {![1, σ j ⟨α, hα₀⟩, σ j ⟨β, hβ₀⟩, σ j ⟨γ, hγ₀⟩]}) :
    NumberField K ∧ NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = 4 ∧
      (∃ b : Module.Basis (Fin 4) ℚ K, ∀ j, (b j : ℝ) = (![1, α, β, γ] : Fin 4 → ℝ) j) ∧
      ∃ σ : Fin 4 ≃ (K →+* ℝ),
        σ 0 = K.val.toRingHom ∧
        ∀ j : Fin 4,
          l j = Submodule.span ℝ {![1, σ j ⟨α, hα⟩, σ j ⟨β, hβ⟩, σ j ⟨γ, hγ⟩]} := by
  subst hK
  exact h

private theorem eigenbasis_of_isAlgebraicCF_four {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : IsAlgebraicCF l) {α β γ : ℝ} (hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    NumberField K ∧ NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = 4 ∧
      LinearIndependent ℚ (![1, α, β, γ] : Fin 4 → ℝ) ∧
      (∃ b : Module.Basis (Fin 4) ℚ K, ∀ j, (b j : ℝ) = (![1, α, β, γ] : Fin 4 → ℝ) j) ∧
      ∃ σ : Fin 4 ≃ (K →+* ℝ),
        σ 0 = K.val.toRingHom ∧
        ∀ j : Fin 4,
          l j = Submodule.span ℝ
            {![1, σ j ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩,
              σ j ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩,
              σ j ⟨γ, IntermediateField.subset_adjoin _ _ (by simp)⟩]} := by
  intro K
  rcases hl with ⟨A, hA, hAl⟩
  have hAl_pair := isEigenspaceFamily_iff.mp hAl
  have hcons_eq : (Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) : Fin 4 → ℝ) = ![1, α, β, γ] := by
    ext j; fin_cases j <;> rfl
  have hcons_mem : (Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) : Fin 4 → ℝ) ∈ l 0 :=
    hcons_eq.symm ▸ hαβγ
  have hv_ne : (![1, α, β, γ] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
    simpa using congr_fun h0 0
  obtain ⟨μ₀, hAv₀⟩ := exists_eigenvalue_of_mem_invt_line A
    ((isSpanningLineFamily_iff.mp hAl_pair.1).1 0) (hAl_pair.2 0) hαβγ hv_ne
  have hli : LinearIndependent ℚ (![1, α, β, γ] : Fin 4 → ℝ) :=
    linearIndependent_rat_of_eigenvector_isHyperbolicGL hA hv_ne hAv₀
  obtain ⟨hNF₀, hTR₀, hdeg₀, ⟨b₀, hb₀⟩, σ₀, hσ₀_0, hσ₀_l⟩ :=
    eigenbasis_of_isHyperbolicGL hA hAl hcons_mem
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ))
  have hK_eq : K₀ = K := congr_arg (IntermediateField.adjoin ℚ) (range_vec3_eq_set α β γ)
  have hα₀ : α ∈ K₀ := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have hβ₀ : β ∈ K₀ := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hγ₀ : γ ∈ K₀ := IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
  have hb₀' : ∀ j, (b₀ j : ℝ) = (![1, α, β, γ] : Fin 4 → ℝ) j := fun j ↦ by
    rw [hb₀ j, hcons_eq]
  have hσ₀_l' : ∀ j : Fin 4,
      l j = Submodule.span ℝ {![1, σ₀ j ⟨α, hα₀⟩, σ₀ j ⟨β, hβ₀⟩, σ₀ j ⟨γ, hγ₀⟩]} := fun j ↦ by
    rw [hσ₀_l j]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    ext r
    fin_cases r <;> rfl
  obtain ⟨hNF, hTR, hdeg, hb, hσ⟩ := eigenbasis_transport_eq hK_eq hα₀ hβ₀ hγ₀
    (IntermediateField.subset_adjoin _ _ (by simp))
    (IntermediateField.subset_adjoin _ _ (by simp))
    (IntermediateField.subset_adjoin _ _ (by simp))
    ⟨hNF₀, hTR₀, hdeg₀, ⟨b₀, hb₀'⟩, σ₀, hσ₀_0, hσ₀_l'⟩
  exact ⟨hNF, hTR, hdeg, hli, hb, hσ⟩

/-- For an algebraic 3-dimensional continued fraction `CF(l) ∈ 𝔄₃` and any `i : Fin 10`,
`CF(l) ∈ CF_{i+1}` if and only if `properSymMatrix i` is a proper symmetry of `CF(l)` whose
induced line permutation has order `2`. -/
theorem inCFClass_iff_isProperSymmetry_properSymMatrix
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) (i : Fin 10) :
    InCFClass i l ↔
      ∃ hproper : IsProperSymmetry hl (properSymMatrix i),
        orderOf (permOfSym hl ⟨properSymMatrix i, hproper.1.1⟩) = 2 := by
  constructor
  · rintro ⟨_, α, β, γ, hαβγ, σK, hσK, hrel⟩
    obtain ⟨_, _, _, _, _, σl, hσl0, hσl_lines⟩ := eigenbasis_of_isAlgebraicCF_four hl hαβγ
    let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let αK : K := ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let βK : K := ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let γK : K := ⟨γ, IntermediateField.subset_adjoin _ _ (by simp)⟩
    rcases hσK with ⟨hσK0, _, _, τ, hτ_coe, hτ_sq, _⟩
    have hτ_inv : ∀ x : K, τ (τ x) = x := fun x ↦ RingHom.congr_fun hτ_sq x
    let vK : Fin 4 → K := ![1, αK, βK, γK]
    let w : (K →+* ℝ) → (Fin 4 → ℝ) := fun φ r ↦ φ (vK r)
    have hw_eq : ∀ φ : K →+* ℝ, w φ = ![1, φ αK, φ βK, φ γK] := fun φ ↦ by
      ext r; fin_cases r <;> simp [w, vK]
    have hG_v0 : glLinearEquiv (properSymMatrix i) (w K.val.toRingHom) =
        w (K.val.toRingHom.comp τ) := by
      rw [hw_eq, hw_eq]
      have hK_apply : ∀ x : K, K.val.toRingHom x = (x : ℝ) := fun _ ↦ rfl
      have hcomp_apply : ∀ x : K, (K.val.toRingHom.comp τ) x = (τ x : ℝ) := fun _ ↦ rfl
      simp only [hK_apply, hcomp_apply]
      rw [glLinearEquiv_properSymMatrix_vec_eq_iff]
      have htr : SatisfiesTraceSumRel i α (τ αK : ℝ) β (τ βK : ℝ) := by
        rw [hτ_coe αK, hτ_coe βK]
        exact hrel.1
      have hγ_eq : (γK : ℝ) = fourthCoordOfPair i (αK : ℝ) (τ αK : ℝ) := by
        rw [hτ_coe αK]
        exact hrel.2
      exact ⟨htr, hγ_eq, fourthCoordOfPair_tau_eq τ hτ_sq i αK hγ_eq⟩
    have hG_vK : ∀ r : Fin 4, ∑ s : Fin 4, ((properSymMatrix i).1 r s : K) * vK s = τ (vK r) := by
      intro r
      apply K.val.injective
      have hr := congr_fun hG_v0 r
      simpa [glLinearEquiv_apply, Matrix.mulVec, dotProduct, w] using hr
    have hG_w : ∀ φ : K →+* ℝ, glLinearEquiv (properSymMatrix i) (w φ) = w (φ.comp τ) := by
      intro φ
      ext r
      have hr := congr_arg φ (hG_vK r)
      simpa [glLinearEquiv_apply, Matrix.mulVec, dotProduct, w] using hr
    let π : Equiv.Perm (Fin 4) :=
      { toFun := fun j ↦ σl.symm ((σl j).comp τ)
        invFun := fun j ↦ σl.symm ((σl j).comp τ)
        left_inv := fun j ↦ by
          have hcomp : ((σl j).comp τ).comp τ = σl j := by
            rw [RingHom.comp_assoc, hτ_sq, RingHom.comp_id]
          simp [hcomp]
        right_inv := fun j ↦ by
          have hcomp : ((σl j).comp τ).comp τ = σl j := by
            rw [RingHom.comp_assoc, hτ_sq, RingHom.comp_id]
          simp [hcomp] }
    have hline_w : ∀ j : Fin 4, l j = Submodule.span ℝ {w (σl j)} := fun j ↦ by
      rw [hσl_lines j, hw_eq]
    have hmap_l : ∀ j : Fin 4,
        Submodule.map (glLinearEquiv (properSymMatrix i)).toLinearMap (l j) = l (π j) := by
      intro j
      rw [hline_w j, hline_w (π j), Submodule.map_span, Set.image_singleton]
      change Submodule.span ℝ {glLinearEquiv (properSymMatrix i) (w (σl j))} =
        Submodule.span ℝ {w (σl (π j))}
      have hπj : σl (π j) = (σl j).comp τ := σl.apply_symm_apply _
      rw [hG_w (σl j), hπj]
    have hG_sym : properSymMatrix i ∈ symGroup l := mem_symGroup_of_exists_perm ⟨π, hmap_l⟩
    have hperm_eq : permOfSym hl ⟨properSymMatrix i, hG_sym⟩ = π :=
      permOfSym_eq_of_forall_map_eq hl ⟨properSymMatrix i, hG_sym⟩ hmap_l
    have hπ0_ne : π 0 ≠ 0 := by
      intro h0
      have h1 : σl (π 0) = σl 0 := congr_arg σl h0
      have h2 : (σl 0).comp τ = σl 0 := (σl.apply_symm_apply _).symm.trans h1
      have h3 : σK 2 = σK 0 := by
        rw [hσK0]
        ext x
        have hx := RingHom.congr_fun h2 x
        rw [hσl0] at hx
        exact (hτ_coe x).symm.trans hx
      exact (by decide : (2 : Fin 4) ≠ 0) (σK.injective h3)
    have hπ_ne_one : π ≠ 1 := fun h1 ↦ hπ0_ne (congr_arg (fun f : Equiv.Perm (Fin 4) ↦ f 0) h1)
    have hπ_sq : π ^ 2 = 1 := by
      rw [sq]
      ext1 j
      exact π.left_inv j
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord : orderOf (permOfSym hl ⟨properSymMatrix i, hG_sym⟩) = 2 := by
      rw [hperm_eq, orderOf_eq_prime_iff]
      exact ⟨hπ_sq, hπ_ne_one⟩
    have hpal : IsPalindromicSymmetry hl (properSymMatrix i) :=
      (isPalindromicSymmetry_iff hl _).mpr ⟨hG_sym, hperm_eq ▸ hπ_ne_one⟩
    rcases hl with ⟨A, hA, hAl⟩
    have hspan : IsSpanningLineFamily l := (isEigenspaceFamily_iff.mp hAl).1
    let u : Fin 4 → (Fin 4 → ℝ) := fun j ↦ w (σl j)
    have hu : ∀ j : Fin 4, u j ∈ l j ∧ u j ≠ 0 := fun j ↦ by
      refine ⟨?_, fun h0 ↦ by simpa [u, hw_eq] using congr_fun h0 0⟩
      rw [hline_w j]
      exact Submodule.subset_span rfl
    let bR : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := hspan.basisOfVectors u hu
    have hbR_apply : ∀ j, bR j = u j := fun j ↦ hspan.basisOfVectors_apply u hu j
    let x₀ : Fin 4 → ℝ := ∑ j : Fin 4, u j
    have hx₀_fix : glLinearEquiv (properSymMatrix i) x₀ = x₀ := by
      simp only [x₀, map_sum]
      have hstep : ∀ j : Fin 4, glLinearEquiv (properSymMatrix i) (u j) = u (π j) := fun j ↦ by
        dsimp [u]
        rw [hG_w (σl j), ← σl.apply_symm_apply ((σl j).comp τ)]
        rfl
      simp_rw [hstep]
      exact Equiv.sum_comp π u
    have hx₀_pos : ∀ j : Fin 4, 0 < bR.repr x₀ j := fun j ↦ by
      have hsum : x₀ = ∑ k : Fin 4, (1 : ℝ) • bR k := by
        simp [x₀, hbR_apply]
      rw [hsum]
      have hrep := congr_fun (bR.repr_sum_self fun _ : Fin 4 ↦ (1 : ℝ)) j
      change bR.repr (∑ k : Fin 4, (1 : ℝ) • bR k) j = 1 at hrep
      rw [hrep]
      exact zero_lt_one
    obtain ⟨x, hx_cf, hx_fix⟩ := exists_fixed_point_on_sail_of_eigenvec_one (by decide : 0 < 4)
      ⟨A, hA, hAl⟩ hG_sym hx₀_fix ⟨bR, fun j ↦ by rw [hbR_apply]; exact (hu j).1, hx₀_pos⟩
    have hproper : IsProperSymmetry ⟨A, hA, hAl⟩ (properSymMatrix i) :=
      (isProperSymmetry_iff ⟨A, hA, hAl⟩ _).mpr ⟨hpal, x, hx_cf, hx_fix⟩
    exact ⟨hproper, hord⟩
  · rintro ⟨hproper, hord⟩
    have hG_sym : properSymMatrix i ∈ symGroup l := hproper.1.1
    rcases hl with ⟨A, hA, hAl⟩
    have hl' : IsAlgebraicCF l := ⟨A, hA, hAl⟩
    obtain ⟨α_vec, hα_vec⟩ := (existsUnique_cons_one_mem_line hA hAl 0).exists
    let α : ℝ := α_vec 0
    let β : ℝ := α_vec 1
    let γ : ℝ := α_vec 2
    have hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0 := by
      convert hα_vec using 1
      ext r; fin_cases r <;> rfl
    obtain ⟨hNF, _, hdeg, _, ⟨bK, hbK⟩, σl, hσl0, hσl_lines⟩ :=
      eigenbasis_of_isAlgebraicCF_four hl' hαβγ
    let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let _ : FiniteDimensional ℚ K := hNF.to_finiteDimensional
    let αK : K := ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let βK : K := ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let γK : K := ⟨γ, IntermediateField.subset_adjoin _ _ (by simp)⟩
    have hbK_eq : ∀ r : Fin 4, bK r = (![1, αK, βK, γK] : Fin 4 → K) r := fun r ↦ by
      apply K.val.injective
      change (bK r : ℝ) = ((![1, αK, βK, γK] : Fin 4 → K) r : ℝ)
      rw [hbK r]
      fin_cases r <;> rfl
    let w : (K →+* ℝ) → (Fin 4 → ℝ) := fun φ r ↦ φ (bK r)
    have hw_eq : ∀ φ : K →+* ℝ, w φ = ![1, φ αK, φ βK, φ γK] := fun φ ↦ by
      ext r; rw [show w φ r = φ (bK r) from rfl, hbK_eq r]; fin_cases r <;> simp
    have hline_w : ∀ j : Fin 4, l j = Submodule.span ℝ {w (σl j)} := fun j ↦ by
      rw [hσl_lines j, hw_eq]
    let π : Equiv.Perm (Fin 4) := permOfSym hl' ⟨properSymMatrix i, hG_sym⟩
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hπ_sq : π ^ 2 = 1 := (orderOf_eq_prime_iff.mp hord).1
    have hG_act : ∀ j : Fin 4, glLinearEquiv (properSymMatrix i) (w (σl j)) = w (σl (π j)) := by
      intro j
      have hmem : glLinearEquiv (properSymMatrix i) (w (σl j)) ∈ l (π j) := by
        rw [← map_eq_apply_permOfSym hl' ⟨properSymMatrix i, hG_sym⟩ j, hline_w j]
        exact Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hline_w (π j), Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨μ, hμ⟩
      have hμ1 : μ = 1 := by
        have h0 := congr_fun hμ 0
        rw [glLinearEquiv_properSymMatrix_zero_coord] at h0
        simpa [hw_eq] using h0
      rw [← hμ, hμ1, one_smul]
    have hfpf : ∀ j : Fin 4, π j ≠ j := by
      intro j hj
      have hGv : glLinearEquiv (properSymMatrix i) (w (σl j)) = (1 : ℝ) • w (σl j) := by
        rw [one_smul, hG_act j, hj]
      have hw_mem : w (σl j) ∈ l j := by rw [hline_w j]; exact Submodule.subset_span rfl
      have hw_ne : w (σl j) ≠ 0 := fun h0 ↦ by simpa [hw_eq] using congr_fun h0 0
      exact rational_eigen_ne (by decide : 0 < 4) hl'
        (properSymMatrix_ne_one_and_ne_neg_one i) j hw_mem hw_ne hGv ⟨1, Rat.cast_one⟩
    obtain ⟨p, hp0, hπ0, hπ1⟩ := exists_reindex_of_fpf_involution π hπ_sq hfpf
    let σ : Fin 4 ≃ (K →+* ℝ) := p.trans σl
    have hσ0 : σ 0 = K.val.toRingHom := by
      simp only [σ, Equiv.trans_apply, hp0, hσl0]
      rfl
    have hG_02 : glLinearEquiv (properSymMatrix i) (w (σ 0)) = w (σ 2) := by
      simp only [σ, Equiv.trans_apply]
      rw [hG_act (p 0), hπ0]
    have hG_13 : glLinearEquiv (properSymMatrix i) (w (σ 1)) = w (σ 3) := by
      simp only [σ, Equiv.trans_apply]
      rw [hG_act (p 1), hπ1]
    have hrel_pair : SatisfiesRelationPair i α (σ 2 αK) β (σ 2 βK) γ := by
      have hvec : glLinearEquiv (properSymMatrix i) (![1, α, β, γ] : Fin 4 → ℝ) =
          ![1, σ 2 αK, σ 2 βK, σ 2 γK] := by
        have hw0 : w (σ 0) = ![1, α, β, γ] := by rw [hw_eq, hσ0]; rfl
        rw [← hw0, hG_02, hw_eq]
      obtain ⟨htr, hγ, _⟩ := (glLinearEquiv_properSymMatrix_vec_eq_iff i _ _ _ _ _ _).mp hvec
      exact ⟨htr, hγ⟩
    have hσ2_bK_mem : ∀ r : Fin 4, σ 2 (bK r) ∈ K := fun r ↦ by
      have hr := (congr_fun hG_02 r).symm
      rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct] at hr
      change w (σ 2) r ∈ K
      rw [hr]
      refine K.sum_mem fun s _ ↦ K.mul_mem (K.intCast_mem _) ?_
      have hs : w (σ 0) s = (bK s : ℝ) := by change (σ 0) (bK s) = (bK s : ℝ); rw [hσ0]; rfl
      rw [hs]
      exact (bK s).2
    have hσ2_mem : ∀ x : K, σ 2 x ∈ K := fun x ↦ by
      have hx_sum : x = ∑ r : Fin 4, bK.repr x r • bK r := (bK.sum_repr x).symm
      rw [hx_sum, map_sum]
      refine K.sum_mem fun r _ ↦ ?_
      have hsm : σ 2 (bK.repr x r • bK r) = algebraMap ℚ ℝ (bK.repr x r) * σ 2 (bK r) := by
        rw [Algebra.smul_def, map_mul]
        congr 1
        exact DFunLike.congr_fun (RingHom.ext_rat ((σ 2).comp (algebraMap ℚ K)) (algebraMap ℚ ℝ))
          (bK.repr x r)
      rw [hsm]
      exact K.mul_mem (K.algebraMap_mem _) (hσ2_bK_mem r)
    let τ : K →+* K :=
      { toFun := fun x ↦ ⟨σ 2 x, hσ2_mem x⟩
        map_one' := Subtype.ext (map_one (σ 2))
        map_mul' := fun x y ↦ Subtype.ext (map_mul (σ 2) x y)
        map_zero' := Subtype.ext (map_zero (σ 2))
        map_add' := fun x y ↦ Subtype.ext (map_add (σ 2) x y) }
    have hτ_coe : ∀ x : K, (τ x : ℝ) = σ 2 x := fun _ ↦ rfl
    have hτ_bK : ∀ r : Fin 4, τ (bK r) = ∑ s : Fin 4, ((properSymMatrix i).1 r s : K) * bK s := by
      intro r
      apply K.val.injective
      have hr := (congr_fun hG_02 r).symm
      have hs0 : ∀ s : Fin 4, w (σ 0) s = (bK s : ℝ) := fun s ↦ by
        change (σ 0) (bK s) = (bK s : ℝ)
        rw [hσ0]
        rfl
      simpa [hτ_coe, glLinearEquiv_apply, Matrix.mulVec, dotProduct, hs0] using hr
    have hG_20 : glLinearEquiv (properSymMatrix i) (w (σ 2)) = w (σ 0) := by
      rw [← hG_02, ← glLinearEquiv_mul_apply]
      have hsq : properSymMatrix i * properSymMatrix i = 1 := by
        simpa [sq] using properSymMatrix_sq i
      rw [hsq, glLinearEquiv_one, ContinuousLinearEquiv.refl_apply]
    have hτ_sq : τ.comp τ = RingHom.id K := by
      have halg : (τ.comp τ).toRatAlgHom = AlgHom.id ℚ K := by
        apply AlgHom.toLinearMap_injective
        apply bK.ext
        intro r
        apply K.val.injective
        change (τ (τ (bK r)) : ℝ) = (bK r : ℝ)
        rw [hτ_coe, hτ_bK r, map_sum]
        have hsum : (∑ s : Fin 4, σ 2 (((properSymMatrix i).1 r s : K) * bK s)) =
            glLinearEquiv (properSymMatrix i) (w (σ 2)) r := by
          simp [glLinearEquiv_apply, Matrix.mulVec, dotProduct, w]
        rw [hsum, hG_20]
        change (σ 0) (bK r) = (bK r : ℝ)
        rw [hσ0]
        rfl
      exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
    have hτ_surj : Function.Surjective τ := fun x ↦ ⟨τ x, RingHom.congr_fun hτ_sq x⟩
    have hrange_σ2 : Set.range (σ 2) = (K : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact hσ2_mem x
      · intro hy
        obtain ⟨x, hx⟩ := hτ_surj ⟨y, hy⟩
        exact ⟨x, congr_arg Subtype.val hx⟩
    have hσ1_comp_τ : (σ 1).comp τ = σ 3 := by
      have halg : ((σ 1).comp τ).toRatAlgHom = (σ 3).toRatAlgHom := by
        apply AlgHom.toLinearMap_injective
        apply bK.ext
        intro r
        change (σ 1) (τ (bK r)) = (σ 3) (bK r)
        rw [hτ_bK r, map_sum]
        have hsum : (∑ s : Fin 4, σ 1 (((properSymMatrix i).1 r s : K) * bK s)) =
            glLinearEquiv (properSymMatrix i) (w (σ 1)) r := by
          simp [glLinearEquiv_apply, Matrix.mulVec, dotProduct, w]
        rw [hsum, hG_13]
      exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
    have hrange_σ3 : Set.range (σ 3) = Set.range (σ 1) := by
      rw [← hσ1_comp_τ]
      change Set.range (σ 1 ∘ τ) = Set.range (σ 1)
      rw [Set.range_comp, Set.range_eq_univ.mpr hτ_surj, Set.image_univ]
    exact ⟨hl', α, β, γ, hαβγ, σ, ⟨hσ0, hrange_σ2, hrange_σ3, τ, hτ_coe, hτ_sq, hσ1_comp_τ⟩,
      hrel_pair⟩

/-- Every continued fraction in `InCFOrbitClass i` admits a proper symmetry in `GL₄(ℤ)`. -/
theorem InCFOrbitClass.exists_isProperSymmetry {i : Fin 10}
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) (h : InCFOrbitClass i l) :
    ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry hl G := by
  rcases h with ⟨_, X, hX⟩
  have hlX : IsAlgebraicCF (mapLineFamily X l) := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
  obtain ⟨hproperX, _⟩ := (inCFClass_iff_isProperSymmetry_properSymMatrix hlX i).mp hX
  refine ⟨X⁻¹ * properSymMatrix i * X, ?_⟩
  have heqv := isProperSymmetry_mapLineFamily_iff hl X (X⁻¹ * properSymMatrix i * X)
  have hconj : X * (X⁻¹ * properSymMatrix i * X) * X⁻¹ = properSymMatrix i := by group
  rw [hconj] at heqv
  exact heqv.mp hproperX

/-! ### Algebraic equivalence with `InCFOrbitClass` -/

/-- Condition `(i + 1)` (`i : Fin 10`) of the main 3-dimensional proper symmetry theorem for an
algebraic continued fraction `CF(l) ∈ 𝔄₃` with `(1, α, β, γ) ∈ l 0` and `K = ℚ(α, β, γ)`. -/
def SatisfiesTheoremProperCond (i : Fin 10) (α β γ : ℝ) : Prop :=
  let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  ∃ σ : Fin 4 ≃ (K →+* ℝ),
    HasQuarticSymmetryEmbeddings K σ ∧
    ∃ ω ψ : K,
      (minpoly ℚ ω).natDegree = 4 ∧
      (minpoly ℚ ψ).natDegree = 4 ∧
      VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), fourthCoordOfPair i (ω : ℝ) (σ 2 ω)] ∧
      SatisfiesTraceSumRel i (ω : ℝ) (σ 2 ω) (ψ : ℝ) (σ 2 ψ)

/-- Unfolding lemma for `SatisfiesTheoremProperCond`. -/
theorem satisfiesTheoremProperCond_def (i : Fin 10) (α β γ : ℝ) :
    SatisfiesTheoremProperCond i α β γ =
      (let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
        ∃ σ : Fin 4 ≃ (K →+* ℝ),
          HasQuarticSymmetryEmbeddings K σ ∧
          ∃ ω ψ : K,
            (minpoly ℚ ω).natDegree = 4 ∧
            (minpoly ℚ ψ).natDegree = 4 ∧
            VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), fourthCoordOfPair i (ω : ℝ) (σ 2 ω)] ∧
            SatisfiesTraceSumRel i (ω : ℝ) (σ 2 ω) (ψ : ℝ) (σ 2 ψ)) := by
  rfl

@[simp, grind =]
theorem satisfiesTheoremProperCond_iff {i : Fin 10} {α β γ : ℝ} :
    SatisfiesTheoremProperCond i α β γ ↔
      let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
      ∃ σ : Fin 4 ≃ (K →+* ℝ),
        HasQuarticSymmetryEmbeddings K σ ∧
        ∃ ω ψ : K,
          (minpoly ℚ ω).natDegree = 4 ∧
          (minpoly ℚ ψ).natDegree = 4 ∧
          VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), fourthCoordOfPair i (ω : ℝ) (σ 2 ω)] ∧
          SatisfiesTraceSumRel i (ω : ℝ) (σ 2 ω) (ψ : ℝ) (σ 2 ψ) := by
  rfl

private theorem adjoin_le_of_glLinearEquiv_eq_smul
    {X : Matrix.GeneralLinearGroup (Fin 4) ℤ} {μ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hμ : μ ≠ 0)
    (hX : glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) = μ • ![1, a₂, b₂, c₂]) :
    IntermediateField.adjoin ℚ ({a₂, b₂, c₂} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) := by
  let K₁ := IntermediateField.adjoin ℚ ({a₁, b₁, c₁} : Set ℝ)
  have hv₁_mem : ∀ s : Fin 4, (![1, a₁, b₁, c₁] : Fin 4 → ℝ) s ∈ K₁ := fun s ↦ by
    fin_cases s
    · exact K₁.one_mem
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  have hXv_mem : ∀ r : Fin 4, glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) r ∈ K₁ := fun r ↦ by
    rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct]
    exact K₁.sum_mem fun s _ ↦ K₁.mul_mem (K₁.intCast_mem _) (hv₁_mem s)
  have hμ_mem : μ ∈ K₁ := by
    have h0 : glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) 0 = μ := by
      simpa using congr_fun hX 0
    rw [← h0]
    exact hXv_mem 0
  have hμ_inv_mem : μ⁻¹ ∈ K₁ := K₁.inv_mem hμ_mem
  rw [IntermediateField.adjoin_le_iff]
  rintro y (rfl | rfl | rfl)
  · have h1 : μ * y ∈ K₁ := by
      have hc : glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) 1 = μ * y := by
        simpa using congr_fun hX 1
      rw [← hc]
      exact hXv_mem 1
    simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem hμ_inv_mem h1
  · have h2 : μ * y ∈ K₁ := by
      have hc : glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) 2 = μ * y := by
        simpa using congr_fun hX 2
      rw [← hc]
      exact hXv_mem 2
    simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem hμ_inv_mem h2
  · have h3 : μ * y ∈ K₁ := by
      have hc : glLinearEquiv X (![1, a₁, b₁, c₁] : Fin 4 → ℝ) 3 = μ * y := by
        simpa using congr_fun hX 3
      rw [← hc]
      exact hXv_mem 3
    simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem hμ_inv_mem h3

private theorem adjoin_eq_of_vecEquiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (heqv : VecEquiv (![1, a₁, b₁, c₁] : Fin 4 → ℝ) ![1, a₂, b₂, c₂]) :
    IntermediateField.adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) =
      IntermediateField.adjoin ℚ ({a₂, b₂, c₂} : Set ℝ) := by
  obtain ⟨X₂, μ₂, hμ₂, hX₂⟩ := vecEquiv_symm heqv
  obtain ⟨X₁, μ₁, hμ₁, hX₁⟩ := heqv
  exact le_antisymm (adjoin_le_of_glLinearEquiv_eq_smul hμ₂ hX₂)
    (adjoin_le_of_glLinearEquiv_eq_smul hμ₁ hX₁)

private theorem natDegree_minpoly_eq_four_or_fix_or_rat_sum
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdeg : Module.finrank ℚ K = 4)
    (τ : K →+* K) (x : K) :
    (minpoly ℚ x).natDegree = 4 ∨ (τ x : ℝ) = (x : ℝ) ∨ ∃ q : ℚ, (x : ℝ) + (τ x : ℝ) = q := by
  by_cases hd4 : (minpoly ℚ x).natDegree = 4
  · exact Or.inl hd4
  · right
    have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({x} : Set K)
    have hL_deg : Module.finrank ℚ L = (minpoly ℚ x).natDegree :=
      IntermediateField.adjoin.finrank hx_int
    have hmul : Module.finrank ℚ L * Module.finrank L K = 4 := by
      rw [Module.finrank_mul_finrank ℚ L K, hdeg]
    have hd_pos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hx_int
    have hd_12 : (minpoly ℚ x).natDegree = 1 ∨ (minpoly ℚ x).natDegree = 2 := by
      rw [hL_deg] at hmul
      generalize Module.finrank L K = k at hmul
      rcases k with _ | _ | _ | _ | _ | k
      · omega
      · omega
      · omega
      · omega
      · omega
      · nlinarith
    let p : Polynomial ℚ := minpoly ℚ x
    have hp_monic : p.Monic := minpoly.monic hx_int
    have hx_root : Polynomial.aeval (x : ℝ) p = 0 :=
      aeval_ringHom_eq_zero K.val.toRingHom (minpoly.aeval ℚ x)
    have hτx_root : Polynomial.aeval (τ x : ℝ) p = 0 := by
      have hτK : Polynomial.aeval (τ x) p = 0 := by
        change Polynomial.aeval (τ.toRatAlgHom x) p = 0
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval ℚ x, map_zero]
      exact aeval_ringHom_eq_zero K.val.toRingHom hτK
    rcases hd_12 with hd1 | hd2
    · left
      have hp_deg : p.natDegree = 1 := hd1
      have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · have hlead : p.coeff 1 = 1 := by rw [← hp_deg]; exact hp_monic.leadingCoeff
          simp [hlead]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X]
      rw [hp_eq] at hx_root hτx_root
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hx_root hτx_root
      linarith
    · by_cases heq : (τ x : ℝ) = (x : ℝ)
      · exact Or.inl heq
      · right
        have hp_deg : p.natDegree = 2 := hd2
        have hp_eq :
            p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
              Polynomial.C (p.coeff 0) := by
          ext n
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · have hlead : p.coeff 2 = 1 := by rw [← hp_deg]; exact hp_monic.leadingCoeff
            simp [hlead]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        rw [hp_eq] at hx_root hτx_root
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          eq_ratCast] at hx_root hτx_root
        have hfac : ((x : ℝ) - (τ x : ℝ)) * ((x : ℝ) + (τ x : ℝ) + (p.coeff 1 : ℝ)) = 0 := by
          linarith
        have hsum0 : (x : ℝ) + (τ x : ℝ) + (p.coeff 1 : ℝ) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm heq))
        exact ⟨-p.coeff 1, by push_cast; linarith⟩

private theorem not_rat_sum_and_not_fix_of_relationPair (i : Fin 10) {ω ω' ψ ψ' γ : ℝ}
    (hli : LinearIndependent ℚ (![1, ω, ψ, γ] : Fin 4 → ℝ))
    (hrel : SatisfiesRelationPair i ω ω' ψ ψ' γ) :
    ω' ≠ ω ∧ (¬ ∃ q : ℚ, ω + ω' = q) ∧ ψ' ≠ ψ ∧ (¬ ∃ q : ℚ, ψ + ψ' = q) := by
  have hrel_zero : ∀ c₀ c₁ c₂ c₃ : ℚ,
      (c₀ : ℝ) * 1 + (c₁ : ℝ) * ω + (c₂ : ℝ) * ψ + (c₃ : ℝ) * γ = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₀ c₁ c₂ c₃ h0
    let c : Fin 4 → ℚ := ![c₀, c₁, c₂, c₃]
    have hsum : ∑ r : Fin 4, c r • (![1, ω, ψ, γ] : Fin 4 → ℝ) r = 0 := by
      rw [Fin.sum_univ_four]
      simpa [c, Algebra.smul_def] using h0
    have hall := Fintype.linearIndependent_iff.mp hli c hsum
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  have hnot_ω_eq : ω' ≠ ω := by
    intro heq
    have hγ := hrel.2
    rw [heq] at hγ
    fin_cases i
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero (-1) (-2) 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-1) (-2) 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 (-1) 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero 0 0 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
  have hnot_ω_sum : ¬ ∃ q : ℚ, ω + ω' = q := by
    rintro ⟨q, hq⟩
    have hγ := hrel.2
    fin_cases i
    · exact absurd (hrel_zero (-q) 1 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero (-q) 1 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero (-q) 1 0 1
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 one_ne_zero
    · exact absurd (hrel_zero (-q) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-q) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-(q + 1)) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-(q + 1)) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-q) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-q) 0 0 2
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
    · exact absurd (hrel_zero (-q) 2 0 4
        (by dsimp [fourthCoordOfPair] at hγ; push_cast; linarith)).2.2.2 (by norm_num)
  have hnot_ψ_sum : ¬ ∃ q : ℚ, ψ + ψ' = q := by
    rintro ⟨q, hq⟩
    apply hnot_ω_sum
    have htr := hrel.1
    fin_cases i
    · exact ⟨-q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨1 - q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨2 - q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨-q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨2 - q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨-q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨2 - q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨2 - 2 * q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨4 - 2 * q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
    · exact ⟨4 - 2 * q, by dsimp [SatisfiesTraceSumRel] at htr; push_cast; linarith⟩
  have hnot_ψ_eq : ψ' ≠ ψ := by
    intro heq
    rcases hrel with ⟨htr, hγ⟩
    rw [heq] at htr
    fin_cases i
    · exact absurd (hrel_zero 0 1 2 1
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-1) 1 2 1
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-2) 1 2 1
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero 0 0 2 2
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-2) 0 2 2
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-1) 0 2 2
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-3) 0 2 2
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-1) 0 2 1
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-2) 0 2 1
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
    · exact absurd (hrel_zero (-2) 1 2 2
        (by dsimp [SatisfiesTraceSumRel, fourthCoordOfPair] at htr hγ; push_cast; linarith)).2.2.1
        (by norm_num)
  exact ⟨hnot_ω_eq, hnot_ω_sum, hnot_ψ_eq, hnot_ψ_sum⟩

private theorem inCFClass_of_field_eq {i : Fin 10} {l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl' : IsAlgebraicCF l') {ωR ψR γR : ℝ} (hmem : (![1, ωR, ψR, γR] : Fin 4 → ℝ) ∈ l' 0)
    {K K' : IntermediateField ℚ ℝ} (hK : K' = K)
    (hK'_def : K' = IntermediateField.adjoin ℚ ({ωR, ψR, γR} : Set ℝ))
    {σ : Fin 4 ≃ (K →+* ℝ)} (hσ : HasQuarticSymmetryEmbeddings K σ)
    {ω ψ : K} (hωR : (ω : ℝ) = ωR) (hψR : (ψ : ℝ) = ψR)
    (hγR : γR = fourthCoordOfPair i ωR (σ 2 ω))
    (htr : SatisfiesTraceSumRel i ωR (σ 2 ω) ψR (σ 2 ψ)) :
    InCFClass i l' := by
  subst hK
  subst hK'_def
  refine ⟨hl', ωR, ψR, γR, hmem, σ, hσ, ?_⟩
  have hω_eq :
      (⟨ωR, IntermediateField.subset_adjoin _ _ (by simp)⟩ :
        IntermediateField.adjoin ℚ ({ωR, ψR, γR} : Set ℝ)) = ω :=
    Subtype.ext hωR.symm
  have hψ_eq :
      (⟨ψR, IntermediateField.subset_adjoin _ _ (by simp)⟩ :
        IntermediateField.adjoin ℚ ({ωR, ψR, γR} : Set ℝ)) = ψ :=
    Subtype.ext hψR.symm
  rw [hω_eq, hψ_eq]
  exact ⟨htr, hγR⟩

private theorem satisfiesTheoremProperCond_of_field_eq (i : Fin 10) (α β γ ωR ψR γR : ℝ)
    {K K' : IntermediateField ℚ ℝ} (hK : K = K')
    (hK_def : K = IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ))
    {σ' : Fin 4 ≃ (K' →+* ℝ)} (hσ' : HasQuarticSymmetryEmbeddings K' σ')
    {ω' ψ' : K'} (hω_deg : (minpoly ℚ ω').natDegree = 4)
    (hψ_deg : (minpoly ℚ ψ').natDegree = 4)
    (hωR : (ω' : ℝ) = ωR) (hψR : (ψ' : ℝ) = ψR)
    (hγR : γR = fourthCoordOfPair i ωR (σ' 2 ω'))
    (heqv : VecEquiv (![1, α, β, γ] : Fin 4 → ℝ) ![1, ωR, ψR, γR])
    (htr : SatisfiesTraceSumRel i ωR (σ' 2 ω') ψR (σ' 2 ψ')) :
    SatisfiesTheoremProperCond i α β γ := by
  subst hK
  rw [satisfiesTheoremProperCond_iff, ← hK_def]
  refine ⟨σ', hσ', ω', ψ', hω_deg, hψ_deg, ?_, ?_⟩
  · rwa [hωR, hψR, ← hγR]
  · rwa [hωR, hψR]

/-- For an algebraic 3-dimensional continued fraction `CF(l) ∈ 𝔄₃` with `(1, α, β, γ) ∈ l 0` and
any `i : Fin 10`, condition `SatisfiesTheoremProperCond i α β γ` holds if and only if
`CF(l)` belongs to `InCFOrbitClass i`. -/
theorem satisfiesTheoremProperCond_iff_inCFOrbitClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0) (i : Fin 10) :
    SatisfiesTheoremProperCond i α β γ ↔ InCFOrbitClass i l := by
  constructor
  · rintro ⟨σ, hσ, ω, ψ, _, _, heqv, htr⟩
    let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let γR : ℝ := fourthCoordOfPair i (ω : ℝ) (σ 2 ω)
    have hKK' : K = IntermediateField.adjoin ℚ ({(ω : ℝ), (ψ : ℝ), γR} : Set ℝ) :=
      adjoin_eq_of_vecEquiv heqv
    rcases heqv with ⟨X, μ, hμ, hX⟩
    have hlX : IsAlgebraicCF (mapLineFamily X l) := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
    have hmemX : (![1, (ω : ℝ), (ψ : ℝ), γR] : Fin 4 → ℝ) ∈ mapLineFamily X l 0 := by
      have h1 : glLinearEquiv X (![1, α, β, γ] : Fin 4 → ℝ) ∈ mapLineFamily X l 0 := by
        rw [mapLineFamily_apply]
        exact Submodule.mem_map_of_mem hαβγ
      rw [hX] at h1
      have h2 := Submodule.smul_mem (mapLineFamily X l 0) μ⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
    refine ⟨hl, X, inCFClass_of_field_eq hlX hmemX hKK'.symm rfl hσ rfl rfl rfl htr⟩
  · rintro ⟨_, X, hX_cf⟩
    rcases hX_cf with ⟨hlX, ωR, ψR, γR, hmemX, σ', hσ', hrel⟩
    let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let K' := IntermediateField.adjoin ℚ ({ωR, ψR, γR} : Set ℝ)
    obtain ⟨hNF', _, hdeg', hli', _, _⟩ := eigenbasis_of_isAlgebraicCF_four hlX hmemX
    let _ : NumberField K' := hNF'
    let ω' : K' := ⟨ωR, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let ψ' : K' := ⟨ψR, IntermediateField.subset_adjoin _ _ (by simp)⟩
    rcases hσ' with ⟨hσ'0, hrange2, hrange3, τ, hτ_coe, hτ_sq, hcomp⟩
    have hσ' : HasQuarticSymmetryEmbeddings K' σ' :=
      ⟨hσ'0, hrange2, hrange3, τ, hτ_coe, hτ_sq, hcomp⟩
    have hrel' : SatisfiesRelationPair i ωR (τ ω' : ℝ) ψR (τ ψ' : ℝ) γR := by
      rw [hτ_coe ω', hτ_coe ψ']
      exact hrel
    obtain ⟨hnot_ω_eq, hnot_ω_sum, hnot_ψ_eq, hnot_ψ_sum⟩ :=
      not_rat_sum_and_not_fix_of_relationPair i hli' hrel'
    have hω_deg : (minpoly ℚ ω').natDegree = 4 := by
      rcases natDegree_minpoly_eq_four_or_fix_or_rat_sum hdeg' τ ω' with hd | hfix | hsum
      · exact hd
      · exact absurd hfix hnot_ω_eq
      · exact absurd hsum hnot_ω_sum
    have hψ_deg : (minpoly ℚ ψ').natDegree = 4 := by
      rcases natDegree_minpoly_eq_four_or_fix_or_rat_sum hdeg' τ ψ' with hd | hfix | hsum
      · exact hd
      · exact absurd hfix hnot_ψ_eq
      · exact absurd hsum hnot_ψ_sum
    have heqv : VecEquiv (![1, α, β, γ] : Fin 4 → ℝ) ![1, ωR, ψR, γR] := by
      rcases hlX with ⟨AX, _, hAXl⟩
      have hdim0 : Module.finrank ℝ (mapLineFamily X l 0) = 1 :=
        (isSpanningLineFamily_iff.mp (isEigenspaceFamily_iff.mp hAXl).1).1 0
      have hv'_ne : (![1, ωR, ψR, γR] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
        simpa using congr_fun h0 0
      have hspan0 : Submodule.span ℝ {(![1, ωR, ψR, γR] : Fin 4 → ℝ)} = mapLineFamily X l 0 :=
        span_singleton_eq_of_finrank_eq_one hdim0 hmemX hv'_ne
      have hXv_mem : glLinearEquiv X (![1, α, β, γ] : Fin 4 → ℝ) ∈ mapLineFamily X l 0 := by
        rw [mapLineFamily_apply]
        exact Submodule.mem_map_of_mem hαβγ
      rw [← hspan0, Submodule.mem_span_singleton] at hXv_mem
      rcases hXv_mem with ⟨μ, hμ_eq⟩
      have hμ_ne : μ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hμ_eq
        have hv0 := (glLinearEquiv X).map_eq_zero_iff.mp hμ_eq.symm
        simpa using congr_fun hv0 0
      exact ⟨X, μ, hμ_ne, hμ_eq.symm⟩
    have hKK' : K = K' := adjoin_eq_of_vecEquiv heqv
    exact satisfiesTheoremProperCond_of_field_eq i α β γ ωR ψR γR hKK' rfl hσ'
      hω_deg hψ_deg rfl rfl hrel.2 heqv hrel.1

end

end Papers.arxiv_2205_15384
