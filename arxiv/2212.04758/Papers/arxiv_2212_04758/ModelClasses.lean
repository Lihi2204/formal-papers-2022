module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2212_04758.Defs
import Mathlib.Tactic.FinCases

/-!
# Model Symmetry Matrices and Algebraic Continued-Fraction Classes

This module defines the model proper symmetry operators `\widetilde{G}_1` through
`\widetilde{G}_{10}` and `G'_1` through `G'_7`, the algebraic relation classes
`\widetilde{\mathbf{CF}}_i`, `\overline{\widetilde{\mathbf{CF}}_i}`, `\mathbf{CF}'_i`, and
`\overline{\mathbf{CF}'_i}`, the conditions of Theorems 3 and 4, and the open question of Section 2
from I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*
(`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.tildeGMatrix`, `Papers.arxiv_2212_04758.tildeG`
* `Papers.arxiv_2212_04758.primeGMatrix`, `Papers.arxiv_2212_04758.primeG`
* `Papers.arxiv_2212_04758.tildeGamma`, `Papers.arxiv_2212_04758.tildePsiSum`,
  `Papers.arxiv_2212_04758.TildeRelation`, `Papers.arxiv_2212_04758.IsTildeEmbeddingFamily`
* `Papers.arxiv_2212_04758.Theorem3Condition`, `Papers.arxiv_2212_04758.tildeA3`,
  `Papers.arxiv_2212_04758.tildeCFClass`, `Papers.arxiv_2212_04758.orbitTildeCFClass`
* `Papers.arxiv_2212_04758.Theorem4Condition`, `Papers.arxiv_2212_04758.primeA3`,
  `Papers.arxiv_2212_04758.primeCFClass`, `Papers.arxiv_2212_04758.orbitPrimeCFClass`
* `Papers.arxiv_2212_04758.PalindromicCyclicFieldQuestion`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 2 (, , and Question at
  `main.tex:246-292`), Section 5 (, `main.tex:2290-3189`), and
  Section 6 (, `main.tex:3832-3845`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix
open scoped IntermediateField

/-! ### Model symmetry matrices `\widetilde{G}_1..\widetilde{G}_{10}` and `G'_1..G'_7` -/

/-- Underlying `4 × 4` integer matrices of the ten model order-2 symmetry operators
`\widetilde{G}_1, \ldots, \widetilde{G}_{10}`. -/
@[expose] def tildeGMatrix (i : Fin 10) : Matrix (Fin 4) (Fin 4) ℤ :=
  match i with
  | ⟨0, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![1, -1, -1, -1], ![0, 1, 0, 0]]
  | ⟨2, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![2, -1, -1, -1], ![0, 1, 0, 0]]
  | ⟨3, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 1]]
  | ⟨4, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -2], ![0, 0, 0, 1]]
  | ⟨5, _⟩ => Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![1, 0, -1, -2], ![0, 0, 0, 1]]
  | ⟨6, _⟩ => Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![3, 0, -1, -2], ![0, 0, 0, 1]]
  | ⟨7, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![1, 0, -1, -1], ![0, 0, 0, 1]]
  | ⟨8, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -1], ![0, 0, 0, 1]]
  | ⟨9, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 4], ![2, -1, -1, -2], ![0, 0, 0, -1]]

/-- Definitional expansion of `tildeGMatrix`. -/
theorem tildeGMatrix_def (i : Fin 10) :
    tildeGMatrix i =
      match i with
      | ⟨0, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, -1, -1, -1], ![0, 1, 0, 0]]
      | ⟨1, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![1, -1, -1, -1], ![0, 1, 0, 0]]
      | ⟨2, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![2, -1, -1, -1], ![0, 1, 0, 0]]
      | ⟨3, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 1]]
      | ⟨4, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -2], ![0, 0, 0, 1]]
      | ⟨5, _⟩ => Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![1, 0, -1, -2], ![0, 0, 0, 1]]
      | ⟨6, _⟩ => Matrix.of ![![1, 0, 0, 0], ![-1, -1, 0, 2], ![3, 0, -1, -2], ![0, 0, 0, 1]]
      | ⟨7, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![1, 0, -1, -1], ![0, 0, 0, 1]]
      | ⟨8, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 2], ![2, 0, -1, -1], ![0, 0, 0, 1]]
      | ⟨9, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 4], ![2, -1, -1, -2], ![0, 0, 0, -1]] := by
  rfl

/-- Each `\widetilde{G}_i` is an involution (`\widetilde{G}_i^2 = I_4`). -/
theorem tildeGMatrix_mul_self (i : Fin 10) : tildeGMatrix i * tildeGMatrix i = 1 := by
  fin_cases i <;> decide

/-- The ten model order-2 symmetry operators
`\widetilde{G}_1, \ldots, \widetilde{G}_{10} ∈ GL_4(ℤ)`. -/
def tildeG (i : Fin 10) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨tildeGMatrix i, tildeGMatrix i, tildeGMatrix_mul_self i, tildeGMatrix_mul_self i⟩

@[simp]
theorem tildeG_val (i : Fin 10) : (tildeG i).1 = tildeGMatrix i := by rfl

@[simp]
theorem tildeG_sq (i : Fin 10) : tildeG i ^ 2 = 1 := by
  ext j k; simpa [sq] using congr_fun (congr_fun (tildeGMatrix_mul_self i) j) k

/-- Underlying `4 × 4` integer matrices of the seven model order-4 symmetry operators
`G'_1, \ldots, G'_7`. -/
@[expose] def primeGMatrix (i : Fin 7) : Matrix (Fin 4) (Fin 4) ℤ :=
  match i with
  | ⟨0, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, -1, -1, -1]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, -1, -1, -1]]
  | ⟨2, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![2, -1, -1, -1]]
  | ⟨3, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 2], ![0, 0, 0, -1]]
  | ⟨4, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 2], ![1, 0, 0, -1]]
  | ⟨5, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![-1, -1, 0, 2], ![1, 0, 0, -1]]
  | ⟨6, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![-1, -1, 0, 2], ![2, 0, 0, -1]]

/-- Definitional expansion of `primeGMatrix`. -/
theorem primeGMatrix_def (i : Fin 7) :
    primeGMatrix i =
      match i with
      | ⟨0, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, -1, -1, -1]]
      | ⟨1, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, -1, -1, -1]]
      | ⟨2, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![2, -1, -1, -1]]
      | ⟨3, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 2], ![0, 0, 0, -1]]
      | ⟨4, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 2], ![1, 0, 0, -1]]
      | ⟨5, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![-1, -1, 0, 2], ![1, 0, 0, -1]]
      | ⟨6, _⟩ => Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![-1, -1, 0, 2], ![2, 0, 0, -1]] := by
  rfl

/-- Each `(G'_i)^2` equals `\widetilde{G}_i` (`i = 1, \ldots, 7`). -/
theorem primeGMatrix_sq_eq_tildeGMatrix (i : Fin 7) :
    primeGMatrix i * primeGMatrix i = tildeGMatrix ⟨i.1, by omega⟩ := by
  fin_cases i <;> decide

private theorem primeGMatrix_mul_cube (i : Fin 7) :
    primeGMatrix i * (primeGMatrix i * (primeGMatrix i * primeGMatrix i)) = 1 := by
  fin_cases i <;> decide

private theorem primeGMatrix_cube_mul (i : Fin 7) :
    (primeGMatrix i * (primeGMatrix i * primeGMatrix i)) * primeGMatrix i = 1 := by
  fin_cases i <;> decide

/-- The seven model cyclic order-4 symmetry operators `G'_1, \ldots, G'_7 ∈ GL_4(ℤ)`. -/
def primeG (i : Fin 7) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨primeGMatrix i, primeGMatrix i * (primeGMatrix i * primeGMatrix i),
    primeGMatrix_mul_cube i, primeGMatrix_cube_mul i⟩

@[simp]
theorem primeG_val (i : Fin 7) : (primeG i).1 = primeGMatrix i := by rfl

@[simp]
theorem primeG_sq (i : Fin 7) : primeG i ^ 2 = tildeG ⟨i.1, by omega⟩ := by
  ext j k; simpa [sq] using congr_fun (congr_fun (primeGMatrix_sq_eq_tildeGMatrix i) j) k

/-! ### Algebraic relation classes `\widetilde{\mathbf{CF}}_i` and `\mathbf{CF}'_i` -/

/-- The fourth-coordinate affine combination `γ_i(ω, ω')` associated with `i : Fin 10`. -/
@[expose] noncomputable def tildeGamma (i : Fin 10) (ω ω' : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => ω'
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => (ω + ω') / 2
  | ⟨5, _⟩ | ⟨6, _⟩ => (ω + ω' + 1) / 2
  | ⟨9, _⟩ => (ω' - ω) / 4

/-- Definitional expansion of `tildeGamma`. -/
theorem tildeGamma_def (i : Fin 10) (ω ω' : ℝ) :
    tildeGamma i ω ω' =
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => ω'
      | ⟨3, _⟩ | ⟨4, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => (ω + ω') / 2
      | ⟨5, _⟩ | ⟨6, _⟩ => (ω + ω' + 1) / 2
      | ⟨9, _⟩ => (ω' - ω) / 4 := by rfl

/-- The conjugate-sum affine expression for `ψ + ψ'` associated with `i : Fin 10`. -/
@[expose] noncomputable def tildePsiSum (i : Fin 10) (ω ω' : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => -(ω + ω')
  | ⟨1, _⟩ => 1 - (ω + ω')
  | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => 2 - (ω + ω')
  | ⟨7, _⟩ => 1 - (ω + ω') / 2
  | ⟨8, _⟩ | ⟨9, _⟩ => 2 - (ω + ω') / 2

/-- Definitional expansion of `tildePsiSum`. -/
theorem tildePsiSum_def (i : Fin 10) (ω ω' : ℝ) :
    tildePsiSum i ω ω' =
      match i with
      | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => -(ω + ω')
      | ⟨1, _⟩ => 1 - (ω + ω')
      | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => 2 - (ω + ω')
      | ⟨7, _⟩ => 1 - (ω + ω') / 2
      | ⟨8, _⟩ | ⟨9, _⟩ => 2 - (ω + ω') / 2 := by rfl

/-- The pair of affine coordinate relations `β + β' = tildePsiSum i α α'` and
`γ = tildeGamma i α α'`. -/
def TildeRelation (i : Fin 10) (α β γ α' β' : ℝ) : Prop :=
  β + β' = tildePsiSum i α α' ∧ γ = tildeGamma i α α'

/-- Definitional expansion of `TildeRelation`. -/
theorem tildeRelation_def (i : Fin 10) (α β γ α' β' : ℝ) :
    TildeRelation i α β γ α' β' ↔ β + β' = tildePsiSum i α α' ∧ γ = tildeGamma i α α' := by rfl

/-- An embedding family `σ : Fin 4 → (K →+* ℝ)` on a quartic subfield `K ⊆ ℝ` is a tilde-embedding
family if `σ` enumerates all real embeddings of `K`, `σ 0` is the canonical inclusion, `σ 2` arises
from an involutive `ℚ`-automorphism `τ` of `K`, and `σ 3 = σ 1 ∘ τ`. -/
def IsTildeEmbeddingFamily (K : IntermediateField ℚ ℝ) (σ : Fin 4 → (K →+* ℝ)) : Prop :=
  Function.Bijective σ ∧
    σ 0 = K.val.toRingHom ∧
    Set.range (σ 2) = (K : Set ℝ) ∧
    Set.range (σ 3) = Set.range (σ 1) ∧
    ∃ τ : K ≃ₐ[ℚ] K,
      (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
      τ.trans τ = AlgEquiv.refl ∧
      σ 3 = (σ 1).comp τ.toRingHom

/-- Definitional expansion of `IsTildeEmbeddingFamily`. -/
theorem isTildeEmbeddingFamily_def (K : IntermediateField ℚ ℝ) (σ : Fin 4 → (K →+* ℝ)) :
    IsTildeEmbeddingFamily K σ ↔
      Function.Bijective σ ∧
        σ 0 = K.val.toRingHom ∧
        Set.range (σ 2) = (K : Set ℝ) ∧
        Set.range (σ 3) = Set.range (σ 1) ∧
        ∃ τ : K ≃ₐ[ℚ] K,
          (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
          τ.trans τ = AlgEquiv.refl ∧
          σ 3 = (σ 1).comp τ.toRingHom := by rfl

/-- Algebraic characterization of `(1, α, β, γ)` at index `i : Fin 10` in terms of a tilde-embedding
family on `ℚ(α, β, γ)` and degree-4 elements `ω, ψ`. -/
def Theorem3Condition (i : Fin 10) (α β γ : ℝ) : Prop :=
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  ∃ σ : Fin 4 → (K →+* ℝ), IsTildeEmbeddingFamily K σ ∧
    ∃ ω ψ : K,
      (minpoly ℚ (ω : ℝ)).degree = 4 ∧
      (minpoly ℚ (ψ : ℝ)).degree = 4 ∧
      VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), tildeGamma i (ω : ℝ) (σ 2 ω)] ∧
      (ψ : ℝ) + σ 2 ψ = tildePsiSum i (ω : ℝ) (σ 2 ω)

/-- Definitional expansion of `Theorem3Condition`. -/
theorem theorem3Condition_def (i : Fin 10) (α β γ : ℝ) :
    Theorem3Condition i α β γ ↔
      ∃ σ : Fin 4 → (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ),
        IsTildeEmbeddingFamily (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) σ ∧
        ∃ ω ψ : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ),
          (minpoly ℚ (ω : ℝ)).degree = 4 ∧
          (minpoly ℚ (ψ : ℝ)).degree = 4 ∧
          VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), tildeGamma i (ω : ℝ) (σ 2 ω)] ∧
          (ψ : ℝ) + σ 2 ψ = tildePsiSum i (ω : ℝ) (σ 2 ω) := by rfl

/-- The class `\widetilde{\mathfrak{A}_3}` of 3-dimensional algebraic continued fractions admitting
a tilde-embedding family on `ℚ(α, β, γ)`. -/
def tildeA3 : Set (Set (Fin 4 → ℝ)) :=
  { S | ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
      IsAlgebraicCF l ∧ S = continuedFraction l ∧
      ∃ σ : Fin 4 → (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ),
        IsTildeEmbeddingFamily (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) σ ∧
        ∀ k : Fin 4, l k = ℝ ∙ ![1,
          σ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩] }

/-- Membership characterization of `tildeA3`. -/
theorem mem_tildeA3_iff {S : Set (Fin 4 → ℝ)} :
    S ∈ tildeA3 ↔
      ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
        IsAlgebraicCF l ∧ S = continuedFraction l ∧
        ∃ σ : Fin 4 → (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ),
          IsTildeEmbeddingFamily (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) σ ∧
          ∀ k : Fin 4, l k = ℝ ∙ ![1,
            σ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
            σ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
            σ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩] := by rfl

/-- The model subclass `\widetilde{\mathbf{CF}_{i+1}} ⊆ \widetilde{\mathfrak{A}_3}` cut out by
`TildeRelation i`. -/
def tildeCFClass (i : Fin 10) : Set (Set (Fin 4 → ℝ)) :=
  { S | ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
      IsAlgebraicCF l ∧ S = continuedFraction l ∧
      ∃ σ : Fin 4 → (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ),
        IsTildeEmbeddingFamily (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) σ ∧
        (∀ k : Fin 4, l k = ℝ ∙ ![1,
          σ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩]) ∧
        TildeRelation i α β γ
          (σ 2 ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩)
          (σ 2 ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩) }

/-- Membership characterization of `tildeCFClass`. -/
theorem mem_tildeCFClass_iff {i : Fin 10} {S : Set (Fin 4 → ℝ)} :
    S ∈ tildeCFClass i ↔
      ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
        IsAlgebraicCF l ∧ S = continuedFraction l ∧
        ∃ σ : Fin 4 → (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ),
          IsTildeEmbeddingFamily (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) σ ∧
          (∀ k : Fin 4, l k = ℝ ∙ ![1,
            σ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
            σ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
            σ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩]) ∧
          TildeRelation i α β γ
            (σ 2 ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩)
            (σ 2 ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩) := by rfl

/-- The `GL_4(ℤ)`-orbit class `\overline{\widetilde{\mathbf{CF}_{i+1}}}` in `algebraicCFSet 3`. -/
def orbitTildeCFClass (i : Fin 10) : Set (Set (Fin 4 → ℝ)) :=
  { S ∈ algebraicCFSet 3 | ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ,
      glZLinearEquiv X '' S ∈ tildeCFClass i }

/-- Membership characterization of `orbitTildeCFClass`. -/
theorem mem_orbitTildeCFClass_iff {i : Fin 10} {S : Set (Fin 4 → ℝ)} :
    S ∈ orbitTildeCFClass i ↔
      S ∈ algebraicCFSet 3 ∧ ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ,
        glZLinearEquiv X '' S ∈ tildeCFClass i := by rfl

/-- Trace values `![0, 1, 2, 0, 2, 0, 2]` for the seven cyclic quartic model classes. -/
@[expose] def primeTraceVal : Fin 7 → ℚ :=
  ![0, 1, 2, 0, 2, 0, 2]

/-- Definitional expansion of `primeTraceVal`. -/
theorem primeTraceVal_def (i : Fin 7) :
    primeTraceVal i = (![0, 1, 2, 0, 2, 0, 2] : Fin 7 → ℚ) i := by rfl

/-- Algebraic characterization of `(1, α, β, γ)` at index `i : Fin 7` over a cyclic quartic Galois
extension `ℚ(α, β, γ) / ℚ`. -/
def Theorem4Condition (i : Fin 7) (α β γ : ℝ) : Prop :=
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  IsGalois ℚ K ∧
    ∃ σ : K ≃ₐ[ℚ] K,
      orderOf σ = 4 ∧ (∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ) ∧
      ∃ ω : K,
        (minpoly ℚ (ω : ℝ)).degree = 4 ∧
        VecEquiv ![1, α, β, γ]
          ![1, (ω : ℝ), (σ ω : ℝ), tildeGamma ⟨i.1, by omega⟩ (ω : ℝ) (σ (σ ω) : ℝ)] ∧
        (σ ω : ℝ) + (σ (σ (σ ω)) : ℝ) =
          tildePsiSum ⟨i.1, by omega⟩ (ω : ℝ) (σ (σ ω) : ℝ)

/-- Definitional expansion of `Theorem4Condition`. -/
theorem theorem4Condition_def (i : Fin 7) (α β γ : ℝ) :
    Theorem4Condition i α β γ ↔
      let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
      IsGalois ℚ K ∧
        ∃ σ : K ≃ₐ[ℚ] K,
          orderOf σ = 4 ∧ (∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ) ∧
          ∃ ω : K,
            (minpoly ℚ (ω : ℝ)).degree = 4 ∧
            VecEquiv ![1, α, β, γ]
              ![1, (ω : ℝ), (σ ω : ℝ), tildeGamma ⟨i.1, by omega⟩ (ω : ℝ) (σ (σ ω) : ℝ)] ∧
            (σ ω : ℝ) + (σ (σ (σ ω)) : ℝ) =
              tildePsiSum ⟨i.1, by omega⟩ (ω : ℝ) (σ (σ ω) : ℝ) := by rfl

/-- The class `\mathfrak{A}'_3` of 3-dimensional algebraic continued fractions whose associated
number field `ℚ(α, β, γ)` is a cyclic quartic Galois extension of `ℚ`. -/
def primeA3 : Set (Set (Fin 4 → ℝ)) :=
  { S | ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
      IsAlgebraicCF l ∧ S = continuedFraction l ∧
      IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
      ∃ σ : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ),
        orderOf σ = 4 ∧ (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
        ∀ k : Fin 4, l k = ℝ ∙ ![1,
          (((σ ^ k.1) ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
          (((σ ^ k.1) ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
          (((σ ^ k.1) ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ)] }

/-- Membership characterization of `primeA3`. -/
theorem mem_primeA3_iff {S : Set (Fin 4 → ℝ)} :
    S ∈ primeA3 ↔
      ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
        IsAlgebraicCF l ∧ S = continuedFraction l ∧
        IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        ∃ σ : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ),
          orderOf σ = 4 ∧ (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
          ∀ k : Fin 4, l k = ℝ ∙ ![1,
            (((σ ^ k.1) ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
            (((σ ^ k.1) ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
            (((σ ^ k.1) ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ)] := by rfl

/-- The model subclass `\mathbf{CF}'_{i+1} ⊆ \mathfrak{A}'_3` with prescribed conjugate coordinates
and trace `primeTraceVal i`. -/
def primeCFClass (i : Fin 7) : Set (Set (Fin 4 → ℝ)) :=
  { S | ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
      IsAlgebraicCF l ∧ S = continuedFraction l ∧
      IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
      ∃ σ : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ),
        orderOf σ = 4 ∧ (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
        (∀ k : Fin 4, l k = ℝ ∙ ![1,
          (((σ ^ k.1) ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
          (((σ ^ k.1) ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
          (((σ ^ k.1) ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ)]) ∧
        β = ((σ ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
          IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ) ∧
        γ = tildeGamma ⟨i.1, by omega⟩ α
          (((σ (σ ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩)) :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ) ∧
        Algebra.trace ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ))
          ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = primeTraceVal i }

/-- Membership characterization of `primeCFClass`. -/
theorem mem_primeCFClass_iff {i : Fin 7} {S : Set (Fin 4 → ℝ)} :
    S ∈ primeCFClass i ↔
      ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
        IsAlgebraicCF l ∧ S = continuedFraction l ∧
        IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        ∃ σ : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ),
          orderOf σ = 4 ∧ (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
          (∀ k : Fin 4, l k = ℝ ∙ ![1,
            (((σ ^ k.1) ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
            (((σ ^ k.1) ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ),
            (((σ ^ k.1) ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ)]) ∧
          β = ((σ ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
            IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ) ∧
          γ = tildeGamma ⟨i.1, by omega⟩ α
            (((σ (σ ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩)) :
              IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) : ℝ) ∧
          Algebra.trace ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ))
            ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = primeTraceVal i := by rfl

/-- The `GL_4(ℤ)`-orbit class `\overline{\mathbf{CF}'_{i+1}}` in `primeA3`. -/
def orbitPrimeCFClass (i : Fin 7) : Set (Set (Fin 4 → ℝ)) :=
  { S ∈ primeA3 | ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ,
      glZLinearEquiv X '' S ∈ primeCFClass i }

/-- Membership characterization of `orbitPrimeCFClass`. -/
theorem mem_orbitPrimeCFClass_iff {i : Fin 7} {S : Set (Fin 4 → ℝ)} :
    S ∈ orbitPrimeCFClass i ↔
      S ∈ primeA3 ∧ ∃ X : Matrix.GeneralLinearGroup (Fin 4) ℤ,
        glZLinearEquiv X '' S ∈ primeCFClass i := by rfl

/-- Open problem asking whether there exists a palindromic 3-dimensional algebraic continued
fraction whose associated field `ℚ(α, β, γ)` is a cyclic Galois extension of `ℚ` and which admits no
proper cyclic symmetry. -/
def PalindromicCyclicFieldQuestion : Prop :=
  ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
    IsAlgebraicCF l ∧ IsPalindromicCF l ∧ l 0 = ℝ ∙ ![1, α, β, γ] ∧
    IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
    IsCyclic (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
    ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G

/-- Definitional expansion of `PalindromicCyclicFieldQuestion`. -/
theorem palindromicCyclicFieldQuestion_def :
    PalindromicCyclicFieldQuestion ↔
      ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)) (α β γ : ℝ),
        IsAlgebraicCF l ∧ IsPalindromicCF l ∧ l 0 = ℝ ∙ ![1, α, β, γ] ∧
        IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        IsCyclic (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) ≃ₐ[ℚ]
          IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) ∧
        ¬ ∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperCyclicSymmetry l G := by rfl

end Papers.arxiv_2212_04758
