module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.MOLS
public import PaperLib.Combinatorics.SimpleGraph.BoxProductAchromatic

import Mathlib.Data.Fintype.Card

/-!
# Definitions for `arXiv:2207.01023`

Core paper definitions for Mirko Horňák, *"On the achromatic number of the Cartesian product of
two complete graphs"* (`arXiv:2207.01023`), expressed on canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.completeGraphBoxProd`: the Cartesian product $K_p \square K_q$.
- `Papers.arxiv_2207_01023.achrCompleteProd`: natural-number achromatic number
  $\mathrm{achr}(K_p \square K_q)$.
- `Papers.arxiv_2207_01023.MatClass`: the matrix class $\mathcal{M}(p, q, C)$.
- `Papers.arxiv_2207_01023.MatStarClass`: the row-complete matrix class $\mathcal{M}^*(p, q, C)$.
- `Papers.arxiv_2207_01023.IsMinColorFreq`: minimum color frequency in a matrix over $C$.
- `Papers.arxiv_2207_01023.IsProjectivePlaneOrder`: predicate asserting that $r \in \mathbb{N}$
  is the order of a finite projective plane.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Cartesian Products of Complete Graphs and Their Achromatic Number -/

/-- The Cartesian product $K_p \square K_q$ of complete graphs on `Fin p` and `Fin q`. -/
abbrev completeGraphBoxProd (p q : ℕ) : SimpleGraph (Fin p × Fin q) :=
  SimpleGraph.completeGraph (Fin p) □ SimpleGraph.completeGraph (Fin q)

/-- The achromatic number $\mathrm{achr}(K_p \square K_q)$ as a natural number. -/
noncomputable def achrCompleteProd (p q : ℕ) : ℕ :=
  (completeGraphBoxProd p q).achromaticNumber.toNat

/-- Definitional expansion of `achrCompleteProd`. -/
theorem achrCompleteProd_def (p q : ℕ) :
    achrCompleteProd p q = (completeGraphBoxProd p q).achromaticNumber.toNat := by
  rfl

/-- Casting `achrCompleteProd p q` to `ℕ∞` recovers the `ℕ∞`-valued `achromaticNumber`. -/
@[simp]
theorem natCast_achrCompleteProd (p q : ℕ) :
    (achrCompleteProd p q : ℕ∞) = (completeGraphBoxProd p q).achromaticNumber :=
  (completeGraphBoxProd p q).natCast_toNat_achromaticNumber

/-- Symmetry $\mathrm{achr}(K_p \square K_q) = \mathrm{achr}(K_q \square K_p)$. -/
theorem achrCompleteProd_comm (p q : ℕ) :
    achrCompleteProd p q = achrCompleteProd q p := by
  have h := SimpleGraph.achromaticNumber_completeGraph_boxProd_comm (Fin p) (Fin q)
  rw [← natCast_achrCompleteProd p q, ← natCast_achrCompleteProd q p] at h
  exact Nat.cast_injective h

/-! ### 2. Matrix Classes $\mathcal{M}(p, q, C)$ and $\mathcal{M}^*(p, q, C)$ -/

/-- The set $\mathcal{M}(p, q, C)$ of `p × q` matrices with entries in `C` whose rows and
columns have pairwise distinct entries and in which every pair of distinct colors in `C`
shares a row or a column. -/
def MatClass (p q : ℕ) {α : Type*} (C : Finset α) : Set (Fin p → Fin q → α) :=
  {M | (∀ i j, M i j ∈ C) ∧ SimpleGraph.IsProperBoxMatrix M ∧
    ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
      (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨
      (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂)}

/-- Definitional expansion of `MatClass`. -/
theorem matClass_def (p q : ℕ) {α : Type*} (C : Finset α) :
    MatClass p q C =
      {M | (∀ i j, M i j ∈ C) ∧ SimpleGraph.IsProperBoxMatrix M ∧
        ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
          (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨
          (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂)} := by
  rfl

/-- Membership characterization for `MatClass`. -/
@[simp, grind =]
theorem mem_matClass_iff {p q : ℕ} {α : Type*} {C : Finset α} {M : Fin p → Fin q → α} :
    M ∈ MatClass p q C ↔
      (∀ i j, M i j ∈ C) ∧ SimpleGraph.IsProperBoxMatrix M ∧
        ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
          (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨
          (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂) := by
  rfl

/-- The subset $\mathcal{M}^*(p, q, C) \subseteq \mathcal{M}(p, q, C)$ of matrices in which
every pair of distinct colors in `C` shares a row. -/
def MatStarClass (p q : ℕ) {α : Type*} (C : Finset α) : Set (Fin p → Fin q → α) :=
  {M | M ∈ MatClass p q C ∧
    ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂}

/-- Definitional expansion of `MatStarClass`. -/
theorem matStarClass_def (p q : ℕ) {α : Type*} (C : Finset α) :
    MatStarClass p q C =
      {M | M ∈ MatClass p q C ∧
        ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂} := by
  rfl

/-- Membership characterization for `MatStarClass`. -/
@[simp, grind =]
theorem mem_matStarClass_iff {p q : ℕ} {α : Type*} {C : Finset α} {M : Fin p → Fin q → α} :
    M ∈ MatStarClass p q C ↔
      M ∈ MatClass p q C ∧
        ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂ := by
  rfl

/-- Inclusion $\mathcal{M}^*(p, q, C) \subseteq \mathcal{M}(p, q, C)$. -/
theorem matStarClass_subset_matClass (p q : ℕ) {α : Type*} (C : Finset α) :
    MatStarClass p q C ⊆ MatClass p q C :=
  fun _ hM ↦ (mem_matStarClass_iff.mp hM).1

/-! ### 3. Minimum Color Frequency and Finite Projective Plane Orders -/

/-- `IsMinColorFreq C M l` asserts that `l` is the minimum frequency of colors from `C` in `M`. -/
def IsMinColorFreq {p q : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset α) (M : Fin p → Fin q → α) (l : ℕ) : Prop :=
  (∃ c ∈ C, SimpleGraph.boxMatrixFreq M c = l) ∧
    ∀ c ∈ C, l ≤ SimpleGraph.boxMatrixFreq M c

/-- Definitional expansion of `IsMinColorFreq`. -/
theorem isMinColorFreq_def {p q : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset α) (M : Fin p → Fin q → α) (l : ℕ) :
    IsMinColorFreq C M l =
      ((∃ c ∈ C, SimpleGraph.boxMatrixFreq M c = l) ∧
        ∀ c ∈ C, l ≤ SimpleGraph.boxMatrixFreq M c) := by
  rfl

/-- Logical characterization of `IsMinColorFreq`. -/
@[simp, grind =]
theorem isMinColorFreq_iff {p q : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset α) (M : Fin p → Fin q → α) (l : ℕ) :
    IsMinColorFreq C M l ↔
      (∃ c ∈ C, SimpleGraph.boxMatrixFreq M c = l) ∧
        ∀ c ∈ C, l ≤ SimpleGraph.boxMatrixFreq M c := by
  rfl

/-- `IsProjectivePlaneOrder r` means there exists a finite projective plane of order `r`,
recalled from `Configuration.ExistsFiniteProjectivePlane`. -/
abbrev IsProjectivePlaneOrder (r : ℕ) : Prop :=
  Configuration.ExistsFiniteProjectivePlane r

/-- Definitional expansion of `IsProjectivePlaneOrder`. -/
theorem isProjectivePlaneOrder_def (r : ℕ) :
    IsProjectivePlaneOrder r =
      (∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (_ : Configuration.ProjectivePlane P L),
        Configuration.ProjectivePlane.order P L = r) :=
  Configuration.existsFiniteProjectivePlane_def r

/-- Logical characterization of `IsProjectivePlaneOrder`. -/
theorem isProjectivePlaneOrder_iff (r : ℕ) :
    IsProjectivePlaneOrder r ↔
      ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (_ : Configuration.ProjectivePlane P L),
        Configuration.ProjectivePlane.order P L = r :=
  Configuration.existsFiniteProjectivePlane_iff

end Papers.arxiv_2207_01023
