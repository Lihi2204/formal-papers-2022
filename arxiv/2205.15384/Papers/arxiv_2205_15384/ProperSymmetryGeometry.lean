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

public import Papers.arxiv_2205_15384.ProperSymmetryEigenspaces

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Geometry of Proper Symmetries of 3-Dimensional Continued Fractions

This module formalizes Section 4 of I. A. Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`), under standard
Lean axioms:
- **Eleven `ℤ⁴`-lattice basis configurations (`MainLem2BasisCase`)**: the 11 candidate lattice
  basis conditions `(1)`–`(11)` from Lemma 5.
- **Equivariance under `GL₄(ℤ)`**: invariance of `IsZLatticeBasis` and `MainLem2BasisCase` under
  `glLinearEquiv P` for `P ∈ GL₄(ℤ)`.
- **Lemma 5**: for any proper symmetry `G` of an algebraic 3-dimensional
  continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` and its order-`2` reduction
  `F = reducedPalindromicSym hl G hG.1.1`, there exist four integer vectors
  `z₁, z₂, z₃, z₄ ∈ ℤ⁴` swapped in pairs `z₁ ↔ z₃`, `z₂ ↔ z₄` by `F` that satisfy at least one of
  the 11 `ℤ⁴`-basis conditions `(1)`–`(11)`.

## Main declarations

* `Papers.arxiv_2205_15384.MainLem2BasisCase`: the `11` lattice basis cases `(1)`–`(11)` of
  Lemma 5.
* `Papers.arxiv_2205_15384.isZLatticeBasis_glLinearEquiv` and
  `Papers.arxiv_2205_15384.mainLem2BasisCase_glLinearEquiv`: `GLₙ(ℤ)` / `GL₄(ℤ)` invariance of
  integer lattice bases and the 11 Lemma 5 basis configurations.
* `Papers.arxiv_2205_15384.exists_int_quadruple_of_isProperSymmetry`: existence of an `F`-swapped
  quadruple `z₁, z₂, z₃, z₄ ∈ ℤ⁴` satisfying `MainLem2BasisCase k` (Lemma 5, ).

## Source correspondence

* Section 4, Lemma 5, lines 571–795:
  `MainLem2BasisCase`, `exists_int_quadruple_of_isProperSymmetry`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Finite `GL₄(ℤ)` conjugation of binary upper-block involutions -/

private def upperBlockMat (b₀₀ b₀₁ b₁₀ b₁₁ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, b₀₀, b₀₁], ![0, 1, b₁₀, b₁₁], ![0, 0, -1, 0], ![0, 0, 0, -1]]

private def invCanon (r : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  match r with
  | ⟨0, _⟩ => upperBlockMat 0 0 0 0
  | ⟨1, _⟩ => upperBlockMat 1 0 0 0
  | ⟨2, _⟩ => upperBlockMat 1 0 0 1

private def binTarget (q : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Fin 3 :=
  match q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val with
  | 0, 0, 0, 0 => 0
  | 0, 0, 0, 1 => 1
  | 0, 0, 1, 0 => 1
  | 0, 0, 1, 1 => 1
  | 0, 1, 0, 0 => 1
  | 0, 1, 0, 1 => 1
  | 0, 1, 1, 0 => 2
  | 0, 1, 1, 1 => 2
  | 1, 0, 0, 0 => 1
  | 1, 0, 0, 1 => 2
  | 1, 0, 1, 0 => 1
  | 1, 0, 1, 1 => 2
  | 1, 1, 0, 0 => 1
  | 1, 1, 0, 1 => 2
  | 1, 1, 1, 0 => 2
  | _, _, _, _ => 1

private def binConjMat (q : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  match q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val with
  | 0, 0, 0, 0 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]
  | 0, 0, 0, 1 => ![![0, -1, 0, 0], ![-1, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]
  | 0, 0, 1, 0 => ![![0, -1, 0, 0], ![-1, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, -1, -1]]
  | 0, 0, 1, 1 => ![![0, -1, 0, 0], ![-1, -1, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, -1]]
  | 0, 1, 0, 0 => ![![-1, -1, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]
  | 0, 1, 0, 1 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]
  | 0, 1, 1, 0 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, -1, -1]]
  | 0, 1, 1, 1 => ![![-1, -1, 0, 0], ![-1, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, -1, -1]]
  | 1, 0, 0, 0 => ![![-1, -1, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, -1, -1]]
  | 1, 0, 0, 1 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 0]]
  | 1, 0, 1, 0 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, -1, -1]]
  | 1, 0, 1, 1 => ![![-1, -1, 0, 0], ![-1, 0, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, -1]]
  | 1, 1, 0, 0 => ![![-1, -1, 0, 1], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -1]]
  | 1, 1, 0, 1 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]
  | 1, 1, 1, 0 => ![![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
  | _, _, _, _ => ![![-1, -1, 0, 1], ![-1, 0, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, -1]]

private def binConjInv (q : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  match q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val with
  | 0, 0, 0, 0 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 1]]
  | 0, 0, 0, 1 => ![![1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 1]]
  | 0, 0, 1, 0 => ![![1, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, -1]]
  | 0, 0, 1, 1 => ![![1, -1, 0, -1], ![-1, 0, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]
  | 0, 1, 0, 0 => ![![-1, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 1]]
  | 0, 1, 0, 1 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 1]]
  | 0, 1, 1, 0 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, -1]]
  | 0, 1, 1, 1 => ![![0, -1, -1, 0], ![-1, 1, 1, 0], ![0, 0, 1, -1], ![0, 0, -1, 0]]
  | 1, 0, 0, 0 => ![![-1, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, -1]]
  | 1, 0, 0, 1 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 1]]
  | 1, 0, 1, 0 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, -1]]
  | 1, 0, 1, 1 => ![![0, -1, 0, -1], ![-1, 1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]
  | 1, 1, 0, 0 => ![![-1, 1, 0, -1], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]
  | 1, 1, 0, 1 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]
  | 1, 1, 1, 0 => ![![0, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
  | _, _, _, _ => ![![0, -1, 0, -1], ![-1, 1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]

private theorem binConj_mul_inv :
    ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2, binConjMat q * binConjInv q = 1 := by
  decide

private theorem binConj_inv_mul :
    ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2, binConjInv q * binConjMat q = 1 := by
  decide

private theorem binConj_eq_invCanon :
    ∀ q : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      binConjInv q *
          upperBlockMat (q.1.val : ℤ) (q.2.1.val : ℤ) (q.2.2.1.val : ℤ) (q.2.2.2.val : ℤ) *
          binConjMat q =
        invCanon (binTarget q) := by
  decide

private def wCanon1 (r : Fin 3) : Fin 4 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![1, 0, 1, 0]
  | ⟨1, _⟩ => ![0, 0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1, 0]

private def wCanon2 (r : Fin 3) : Fin 4 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![-1, 2, 0, 1]
  | ⟨1, _⟩ => ![0, 2, -1, 1]
  | ⟨2, _⟩ => ![0, 0, 0, 1]

private def wCanon3 (r : Fin 3) : Fin 4 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![1, 0, -1, 0]
  | ⟨1, _⟩ => ![1, 0, -1, 0]
  | ⟨2, _⟩ => ![1, 0, -1, 0]

private def wCanon4 (r : Fin 3) : Fin 4 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![-1, 2, 0, -1]
  | ⟨1, _⟩ => ![-1, 2, 1, -1]
  | ⟨2, _⟩ => ![0, 1, 0, -1]

private theorem invCanon_mulVec_w1 :
    ∀ r : Fin 3, invCanon r *ᵥ wCanon1 r = wCanon3 r := by decide

private theorem invCanon_mulVec_w2 :
    ∀ r : Fin 3, invCanon r *ᵥ wCanon2 r = wCanon4 r := by decide

private theorem invCanon_mulVec_w3 :
    ∀ r : Fin 3, invCanon r *ᵥ wCanon3 r = wCanon1 r := by decide

private theorem invCanon_mulVec_w4 :
    ∀ r : Fin 3, invCanon r *ᵥ wCanon4 r = wCanon2 r := by decide

private def basisMat0 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, -1, 1, 0], ![0, 2, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

private def basisMat0Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, -1, 1], ![0, 1, 0, -2]]

private theorem basisMat0_mul_inv : basisMat0 * basisMat0Inv = 1 := by decide
private theorem basisMat0_inv_mul : basisMat0Inv * basisMat0 = 1 := by decide

private def basisMat1 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 2, 0, 1], ![1, -1, -1, 0], ![0, 1, 0, 0]]

private def basisMat1Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 1], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, -2]]

private theorem basisMat1_mul_inv : basisMat1 * basisMat1Inv = 1 := by decide
private theorem basisMat1_inv_mul : basisMat1Inv * basisMat1 = 1 := by decide

private def basisMat2 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, -1, 0], ![0, 1, 0, -1]]

private def basisMat2Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

private theorem basisMat2_mul_inv : basisMat2 * basisMat2Inv = 1 := by decide
private theorem basisMat2_inv_mul : basisMat2Inv * basisMat2 = 1 := by decide

noncomputable section

/-! ### Eleven `ℤ⁴`-lattice basis configurations of Lemma 5 -/

/-- The `k`-th basis statement (`k : Fin 11`, corresponding to `(1)`–`(11)` of Lemma 5,
) for four vectors `z₁, z₂, z₃, z₄ ∈ ℝ⁴`. -/
def MainLem2BasisCase (k : Fin 11) (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) : Prop :=
  match k with
  | ⟨0, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)]
  | ⟨1, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, z₄]
  | ⟨2, _⟩ => IsZLatticeBasis
      ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₁ + z₄)]
  | ⟨3, _⟩ => IsZLatticeBasis
      ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)]
  | ⟨4, _⟩ => IsZLatticeBasis
      ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₂ + z₄)]
  | ⟨5, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)]
  | ⟨6, _⟩ => IsZLatticeBasis
      ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₂) + (4 : ℝ)⁻¹ • (z₁ + z₄ - z₃ - z₂)]
  | ⟨7, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₂ + z₄)]
  | ⟨8, _⟩ => IsZLatticeBasis
      ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
        (4 : ℝ)⁻¹ • z₁ + (2 : ℝ)⁻¹ • z₂ - (4 : ℝ)⁻¹ • z₃ + (2 : ℝ)⁻¹ • z₄]
  | ⟨9, _⟩ => IsZLatticeBasis
      ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
        (2 : ℝ)⁻¹ • z₁ + (4 : ℝ)⁻¹ • z₂ + (2 : ℝ)⁻¹ • z₄]
  | ⟨10, _⟩ => IsZLatticeBasis
      ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)]

/-- Unfolding lemma for `MainLem2BasisCase`. -/
theorem mainLem2BasisCase_def (k : Fin 11) (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase k z₁ z₂ z₃ z₄ =
      match k with
      | ⟨0, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)]
      | ⟨1, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, z₄]
      | ⟨2, _⟩ => IsZLatticeBasis
          ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₁ + z₄)]
      | ⟨3, _⟩ => IsZLatticeBasis
          ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)]
      | ⟨4, _⟩ => IsZLatticeBasis
          ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₂ + z₄)]
      | ⟨5, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)]
      | ⟨6, _⟩ => IsZLatticeBasis
          ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₂) + (4 : ℝ)⁻¹ • (z₁ + z₄ - z₃ - z₂)]
      | ⟨7, _⟩ => IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₂ + z₄)]
      | ⟨8, _⟩ => IsZLatticeBasis
          ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
            (4 : ℝ)⁻¹ • z₁ + (2 : ℝ)⁻¹ • z₂ - (4 : ℝ)⁻¹ • z₃ + (2 : ℝ)⁻¹ • z₄]
      | ⟨9, _⟩ => IsZLatticeBasis
          ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
            (2 : ℝ)⁻¹ • z₁ + (4 : ℝ)⁻¹ • z₂ + (2 : ℝ)⁻¹ • z₄]
      | ⟨10, _⟩ => IsZLatticeBasis
          ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `0` (case `(1)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_zero (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 0 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis ![z₁, z₂, z₃, (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `1` (case `(2)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_one (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 1 z₁ z₂ z₃ z₄ ↔ IsZLatticeBasis ![z₁, z₂, z₃, z₄] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `2` (case `(3)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_two (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 2 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₁ + z₄)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `3` (case `(4)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_three (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 3 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (4 : ℝ)⁻¹ • (z₁ + z₂ + z₃ + z₄)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `4` (case `(5)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_four (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 4 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃), (2 : ℝ)⁻¹ • (z₂ + z₄)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `5` (case `(6)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_five (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 5 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `6` (case `(7)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_six (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 6 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₁ + z₂) + (4 : ℝ)⁻¹ • (z₁ + z₄ - z₃ - z₂)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `7` (case `(8)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_seven (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 7 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis ![z₁, z₂, z₃, (2 : ℝ)⁻¹ • (z₂ + z₄)] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `8` (case `(9)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_eight (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 8 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
          (4 : ℝ)⁻¹ • z₁ + (2 : ℝ)⁻¹ • z₂ - (4 : ℝ)⁻¹ • z₃ + (2 : ℝ)⁻¹ • z₄] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `9` (case `(10)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_nine (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 9 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, z₂, (2 : ℝ)⁻¹ • (z₁ + z₃),
          (2 : ℝ)⁻¹ • z₁ + (4 : ℝ)⁻¹ • z₂ + (2 : ℝ)⁻¹ • z₄] := by
  rfl

/-- Evaluation of `MainLem2BasisCase` at `10` (case `(11)` of Lemma 5). -/
@[simp]
theorem mainLem2BasisCase_ten (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase 10 z₁ z₂ z₃ z₄ ↔
      IsZLatticeBasis
        ![z₁, (2 : ℝ)⁻¹ • (z₁ + z₂), z₃, (2 : ℝ)⁻¹ • (z₁ + z₃ + z₄ - z₂)] := by
  rfl

/-! ### `GLₙ(ℤ)` transport of `IsZLatticeBasis` and `MainLem2BasisCase` -/

private theorem isZLatticeBasis_glLinearEquiv_of_basis {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) ℤ)
    {v : Fin n → (Fin n → ℝ)} (hv : IsZLatticeBasis v) :
    IsZLatticeBasis (fun j ↦ glLinearEquiv P (v j)) := by
  rcases isZLatticeBasis_iff_exists_gl.mp hv with ⟨M, hM⟩
  refine isZLatticeBasis_iff_exists_gl.mpr ⟨P * M, fun j ↦ ?_⟩
  rw [hM j, glLinearEquiv_intCastVec]
  rfl

/-- `IsZLatticeBasis` is invariant under `glLinearEquiv P` for any `P ∈ GLₙ(ℤ)`. -/
theorem isZLatticeBasis_glLinearEquiv {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) ℤ) (v : Fin n → (Fin n → ℝ)) :
    IsZLatticeBasis (fun j ↦ glLinearEquiv P (v j)) ↔ IsZLatticeBasis v := by
  refine ⟨fun h ↦ ?_, isZLatticeBasis_glLinearEquiv_of_basis P⟩
  have hinv := isZLatticeBasis_glLinearEquiv_of_basis P⁻¹ h
  have heq : (fun j ↦ glLinearEquiv P⁻¹ (glLinearEquiv P (v j))) = v := by
    funext j
    rw [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one]
    rfl
  rwa [heq] at hinv

private theorem isZLatticeBasis_of_eq_glLinearEquiv
    (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) {u v : Fin 4 → (Fin 4 → ℝ)}
    (h : ∀ j : Fin 4, u j = glLinearEquiv P (v j)) :
    IsZLatticeBasis u ↔ IsZLatticeBasis v := by
  rw [funext h]
  exact isZLatticeBasis_glLinearEquiv P v

/-- Each of the 11 basis configurations `MainLem2BasisCase k` is invariant under
`glLinearEquiv P` for any `P ∈ GL₄(ℤ)`. -/
theorem mainLem2BasisCase_glLinearEquiv
    (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) (k : Fin 11)
    (z₁ z₂ z₃ z₄ : Fin 4 → ℝ) :
    MainLem2BasisCase k (glLinearEquiv P z₁) (glLinearEquiv P z₂)
        (glLinearEquiv P z₃) (glLinearEquiv P z₄) ↔
      MainLem2BasisCase k z₁ z₂ z₃ z₄ := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mainLem2BasisCase_zero, mainLem2BasisCase_one, mainLem2BasisCase_two,
      mainLem2BasisCase_three, mainLem2BasisCase_four, mainLem2BasisCase_five,
      mainLem2BasisCase_six, mainLem2BasisCase_seven, mainLem2BasisCase_eight,
      mainLem2BasisCase_nine, mainLem2BasisCase_ten]
  all_goals
    refine isZLatticeBasis_of_eq_glLinearEquiv P fun j ↦ ?_
    fin_cases j <;> simp [map_add, map_sub, map_smul]

/-! ### Normal-form reduction and Lemma 5 -/

private def upperShearMat (s₀₀ s₀₁ s₁₀ s₁₁ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, s₀₀, s₀₁], ![0, 1, s₁₀, s₁₁], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private theorem upperShearMat_mul_neg (s₀₀ s₀₁ s₁₀ s₁₁ : ℤ) :
    upperShearMat s₀₀ s₀₁ s₁₀ s₁₁ * upperShearMat (-s₀₀) (-s₀₁) (-s₁₀) (-s₁₁) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [upperShearMat]

private def upperShearGL (s₀₀ s₀₁ s₁₀ s₁₁ : ℤ) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  glOfIntInv
    (upperShearMat s₀₀ s₀₁ s₁₀ s₁₁)
    (upperShearMat (-s₀₀) (-s₀₁) (-s₁₀) (-s₁₁))
    (upperShearMat_mul_neg s₀₀ s₀₁ s₁₀ s₁₁)
    (by
      have h := upperShearMat_mul_neg (-s₀₀) (-s₀₁) (-s₁₀) (-s₁₁)
      simpa using h)

private theorem conj_upperShear_upperBlockMat (b₀₀ b₀₁ b₁₀ b₁₁ s₀₀ s₀₁ s₁₀ s₁₁ : ℤ) :
    ((upperShearGL s₀₀ s₀₁ s₁₀ s₁₁)⁻¹).1 *
        upperBlockMat b₀₀ b₀₁ b₁₀ b₁₁ *
        (upperShearGL s₀₀ s₀₁ s₁₀ s₁₁).1 =
      upperBlockMat (b₀₀ + 2 * s₀₀) (b₀₁ + 2 * s₀₁) (b₁₀ + 2 * s₁₀) (b₁₁ + 2 * s₁₁) := by
  change upperShearMat (-s₀₀) (-s₀₁) (-s₁₀) (-s₁₁) *
      upperBlockMat b₀₀ b₀₁ b₁₀ b₁₁ *
      upperShearMat s₀₀ s₀₁ s₁₀ s₁₁ = _
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [upperShearMat, upperBlockMat] <;> ring

private theorem eq_upperBlockMat_of_cols_fixed
    {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hcol0 : ∀ i : Fin 4, A i 0 = if i = 0 then 1 else 0)
    (hcol1 : ∀ i : Fin 4, A i 1 = if i = 1 then 1 else 0)
    (hsq : A * A = 1) (htr : Matrix.trace A = 0) (hdet : A.det = 1) :
    A = upperBlockMat (A 0 2) (A 0 3) (A 1 2) (A 1 3) := by
  have h00 : A 0 0 = 1 := by simpa using hcol0 0
  have h10 : A 1 0 = 0 := by simpa using hcol0 1
  have h20 : A 2 0 = 0 := by simpa using hcol0 2
  have h30 : A 3 0 = 0 := by simpa using hcol0 3
  have h01 : A 0 1 = 0 := by simpa using hcol1 0
  have h11 : A 1 1 = 1 := by simpa using hcol1 1
  have h21 : A 2 1 = 0 := by simpa using hcol1 2
  have h31 : A 3 1 = 0 := by simpa using hcol1 3
  have htrD : A 2 2 + A 3 3 = -2 := by
    have ht := htr
    rw [Matrix.trace, Fin.sum_univ_four] at ht
    simp only [Matrix.diag_apply, h00, h11] at ht
    omega
  have hdetD : A 2 2 * A 3 3 - A 2 3 * A 3 2 = 1 := by
    have hd := hdet
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four] at hd
    simp only [h00, h10, h20, h30, mul_zero, zero_mul, add_zero] at hd
    have hd1 : (A.submatrix Fin.succ Fin.succ).det = 1 := by simpa using hd
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_three] at hd1
    have hs0 : (A.submatrix Fin.succ Fin.succ) 0 0 = 1 := h11
    have hs1 : (A.submatrix Fin.succ Fin.succ) 1 0 = 0 := h21
    have hs2 : (A.submatrix Fin.succ Fin.succ) 2 0 = 0 := h31
    simp only [hs0, hs1, hs2, mul_zero, zero_mul, add_zero] at hd1
    have hd2 : ((A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det = 1 := by
      simpa using hd1
    rw [Matrix.det_fin_two] at hd2
    exact hd2
  have hsq22 : A 2 2 * A 2 2 + A 2 3 * A 3 2 = 1 := by
    have h := congr_fun (congr_fun hsq 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h
    simpa [h20, h21, Matrix.one_apply] using h
  have hd22 : A 2 2 = -1 := by
    have hsum : A 2 2 * (A 2 2 + A 3 3) = 2 := by linarith
    rw [htrD] at hsum
    omega
  have hd33 : A 3 3 = -1 := by omega
  have hd23 : A 2 3 = 0 := by
    have h := congr_fun (congr_fun hsq 2) 3
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h
    simp only [h20, h21, hd22, hd33, zero_mul, zero_add] at h
    have h0 : (1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3 = 0 := by decide
    rw [h0] at h
    omega
  have hd32 : A 3 2 = 0 := by
    have h := congr_fun (congr_fun hsq 3) 2
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h
    simp only [h30, h31, hd22, hd33, zero_mul, zero_add] at h
    have h0 : (1 : Matrix (Fin 4) (Fin 4) ℤ) 3 2 = 0 := by decide
    rw [h0] at h
    omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [upperBlockMat, h00, h10, h20, h30, h01, h11, h21, h31, hd22, hd33, hd23, hd32]

private theorem exists_conj_invCanon
    {F : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hF_sq : F ^ 2 = 1) (htr : Matrix.trace F.1 = 0) (hdet : F.1.det = 1) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 4) ℤ) (r : Fin 3),
      F.1 * P.1 = P.1 * invCanon r := by
  have hM_sq : F.1 * F.1 = 1 := by simpa [sq] using congr_arg Units.val hF_sq
  obtain ⟨bM, hbM0, hbM1⟩ := exists_zBasis_ker_sub_one_of_sq_eq_one_trace_zero hM_sq htr
  let Q : Matrix.GeneralLinearGroup (Fin 4) ℤ := glOfZBasis bM
  let F₁ : Matrix.GeneralLinearGroup (Fin 4) ℤ := Q⁻¹ * F * Q
  have hQ_col : ∀ j : Fin 4, Q.1 *ᵥ Pi.single j 1 = bM j := fun j ↦ by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, glOfZBasis_apply]
  have hinvQ : (Q⁻¹).1 * Q.1 = 1 := congr_arg Units.val (inv_mul_cancel Q)
  have hcol0 : ∀ i : Fin 4, F₁.1 i 0 = if i = 0 then 1 else 0 := by
    have h2 : F₁.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      calc F₁.1 *ᵥ Pi.single 0 1
          = ((Q⁻¹).1 * F.1) *ᵥ (Q.1 *ᵥ Pi.single 0 1) := by
            change ((Q⁻¹).1 * F.1 * Q.1) *ᵥ Pi.single 0 1 = _
            rw [← Matrix.mulVec_mulVec]
        _ = (Q⁻¹).1 *ᵥ (F.1 *ᵥ bM 0) := by rw [hQ_col 0, ← Matrix.mulVec_mulVec]
        _ = (Q⁻¹).1 *ᵥ (Q.1 *ᵥ Pi.single 0 1) := by rw [hbM0, ← hQ_col 0]
        _ = Pi.single 0 1 := by rw [Matrix.mulVec_mulVec, hinvQ, Matrix.one_mulVec]
    intro i
    have hi := congr_fun h2 i
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hi
    by_cases hi0 : i = 0
    · subst hi0; simpa using hi
    · simpa [hi0] using hi
  have hcol1 : ∀ i : Fin 4, F₁.1 i 1 = if i = 1 then 1 else 0 := by
    have h2 : F₁.1 *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
      calc F₁.1 *ᵥ Pi.single 1 1
          = ((Q⁻¹).1 * F.1) *ᵥ (Q.1 *ᵥ Pi.single 1 1) := by
            change ((Q⁻¹).1 * F.1 * Q.1) *ᵥ Pi.single 1 1 = _
            rw [← Matrix.mulVec_mulVec]
        _ = (Q⁻¹).1 *ᵥ (F.1 *ᵥ bM 1) := by rw [hQ_col 1, ← Matrix.mulVec_mulVec]
        _ = (Q⁻¹).1 *ᵥ (Q.1 *ᵥ Pi.single 1 1) := by rw [hbM1, ← hQ_col 1]
        _ = Pi.single 1 1 := by rw [Matrix.mulVec_mulVec, hinvQ, Matrix.one_mulVec]
    intro i
    have hi := congr_fun h2 i
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hi
    by_cases hi1 : i = 1
    · subst hi1; simpa using hi
    · simpa [hi1] using hi
  have hF₁_sq : F₁.1 * F₁.1 = 1 := by
    have h : F₁ * F₁ = 1 := by
      have hff : F * F = 1 := by rwa [← sq]
      calc F₁ * F₁ = Q⁻¹ * (F * F) * Q := by simp only [F₁]; group
        _ = 1 := by rw [hff]; group
    exact congr_arg Units.val h
  have hF₁_tr : Matrix.trace F₁.1 = 0 := by
    have hval : F₁.1 = (Q⁻¹).1 * F.1 * Q.1 := rfl
    have hinv : Q.1 * (Q⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel Q)
    rw [hval, Matrix.trace_mul_cycle, hinv, Matrix.one_mul, htr]
  have hF₁_det : F₁.1.det = 1 := by
    have hval : F₁.1 = (Q⁻¹).1 * F.1 * Q.1 := rfl
    have hinv : (Q⁻¹).1 * Q.1 = 1 := congr_arg Units.val (inv_mul_cancel Q)
    calc F₁.1.det = (Q⁻¹).1.det * F.1.det * Q.1.det := by
          rw [hval, Matrix.det_mul, Matrix.det_mul]
      _ = ((Q⁻¹).1.det * Q.1.det) * F.1.det := by ring
      _ = ((Q⁻¹).1 * Q.1).det * 1 := by rw [← Matrix.det_mul, hdet]
      _ = 1 := by rw [hinv, Matrix.det_one, one_mul]
  let b₀₀ := F₁.1 0 2
  let b₀₁ := F₁.1 0 3
  let b₁₀ := F₁.1 1 2
  let b₁₁ := F₁.1 1 3
  have hF₁_upper : F₁.1 = upperBlockMat b₀₀ b₀₁ b₁₀ b₁₁ :=
    eq_upperBlockMat_of_cols_fixed hcol0 hcol1 hF₁_sq hF₁_tr hF₁_det
  let S_gl := upperShearGL (-(b₀₀ / 2)) (-(b₀₁ / 2)) (-(b₁₀ / 2)) (-(b₁₁ / 2))
  let F₂ := S_gl⁻¹ * F₁ * S_gl
  let r₀₀ : Fin 2 := ⟨(b₀₀ % 2).toNat, by omega⟩
  let r₀₁ : Fin 2 := ⟨(b₀₁ % 2).toNat, by omega⟩
  let r₁₀ : Fin 2 := ⟨(b₁₀ % 2).toNat, by omega⟩
  let r₁₁ : Fin 2 := ⟨(b₁₁ % 2).toNat, by omega⟩
  have hr₀₀ : (r₀₀.val : ℤ) = b₀₀ + 2 * (-(b₀₀ / 2)) := by dsimp [r₀₀]; omega
  have hr₀₁ : (r₀₁.val : ℤ) = b₀₁ + 2 * (-(b₀₁ / 2)) := by dsimp [r₀₁]; omega
  have hr₁₀ : (r₁₀.val : ℤ) = b₁₀ + 2 * (-(b₁₀ / 2)) := by dsimp [r₁₀]; omega
  have hr₁₁ : (r₁₁.val : ℤ) = b₁₁ + 2 * (-(b₁₁ / 2)) := by dsimp [r₁₁]; omega
  have hF₂_upper :
      F₂.1 = upperBlockMat (r₀₀.val : ℤ) (r₀₁.val : ℤ) (r₁₀.val : ℤ) (r₁₁.val : ℤ) := by
    change (S_gl⁻¹).1 * F₁.1 * S_gl.1 = _
    rw [hF₁_upper, conj_upperShear_upperBlockMat, hr₀₀, hr₀₁, hr₁₀, hr₁₁]
  let q : Fin 2 × Fin 2 × Fin 2 × Fin 2 := (r₀₀, r₀₁, r₁₀, r₁₁)
  let P_bin : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
    glOfIntInv (binConjMat q) (binConjInv q) (binConj_mul_inv q) (binConj_inv_mul q)
  let P_tot : Matrix.GeneralLinearGroup (Fin 4) ℤ := Q * S_gl * P_bin
  have hcan : (P_tot⁻¹ * F * P_tot).1 = invCanon (binTarget q) := by
    have hgrp : P_tot⁻¹ * F * P_tot = P_bin⁻¹ * F₂ * P_bin := by
      simp only [P_tot, F₂, F₁]
      group
    rw [hgrp]
    change binConjInv q * F₂.1 * binConjMat q = invCanon (binTarget q)
    rw [hF₂_upper]
    exact binConj_eq_invCanon q
  refine ⟨P_tot, binTarget q, ?_⟩
  have hmul : F * P_tot = P_tot * (P_tot⁻¹ * F * P_tot) := by group
  have hval := congr_arg Units.val hmul
  simpa [Units.val_mul, hcan] using hval

private theorem mainLem2BasisCase_canon (r : Fin 3) :
    ∃ k : Fin 11,
      MainLem2BasisCase k
        (intCastVec (wCanon1 r)) (intCastVec (wCanon2 r))
        (intCastVec (wCanon3 r)) (intCastVec (wCanon4 r)) := by
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ⟨3, ?_⟩
    rw [mainLem2BasisCase_three, isZLatticeBasis_iff_exists_gl]
    refine ⟨glOfIntInv basisMat0 basisMat0Inv basisMat0_mul_inv basisMat0_inv_mul, fun j ↦ ?_⟩
    change _ = intCastVec (fun i ↦ basisMat0 i j)
    fin_cases j <;> ext i <;> fin_cases i <;>
      norm_num [wCanon1, wCanon2, wCanon3, wCanon4, basisMat0, intCastVec_apply]
  · refine ⟨0, ?_⟩
    rw [mainLem2BasisCase_zero, isZLatticeBasis_iff_exists_gl]
    refine ⟨glOfIntInv basisMat1 basisMat1Inv basisMat1_mul_inv basisMat1_inv_mul, fun j ↦ ?_⟩
    change _ = intCastVec (fun i ↦ basisMat1 i j)
    fin_cases j <;> ext i <;> fin_cases i <;>
      norm_num [wCanon1, wCanon2, wCanon3, wCanon4, basisMat1, intCastVec_apply]
  · refine ⟨1, ?_⟩
    rw [mainLem2BasisCase_one, isZLatticeBasis_iff_exists_gl]
    refine ⟨glOfIntInv basisMat2 basisMat2Inv basisMat2_mul_inv basisMat2_inv_mul, fun j ↦ ?_⟩
    change _ = intCastVec (fun i ↦ basisMat2 i j)
    fin_cases j <;> ext i <;> fin_cases i <;>
      norm_num [wCanon1, wCanon2, wCanon3, wCanon4, basisMat2, intCastVec_apply]

/-- Lemma 5: for any proper symmetry `G` of an algebraic 3-dimensional
continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` and its order-`2` proper reduction
`F = reducedPalindromicSym hl G hG.1.1`, there exist four integer vectors
`z₁, z₂, z₃, z₄ ∈ ℤ⁴` such that `F(z₁) = z₃`, `F(z₂) = z₄`, `F(z₃) = z₁`, `F(z₄) = z₂`, and
at least one of the 11 `ℤ⁴`-lattice basis assertions `MainLem2BasisCase k` (`k : Fin 11`) holds. -/
theorem exists_int_quadruple_of_isProperSymmetry
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hG : IsProperSymmetry hl G) :
    let F := reducedPalindromicSym hl G hG.1.1
    ∃ z₁ z₂ z₃ z₄ : Fin 4 → ℤ,
      glLinearEquiv F (intCastVec z₁) = intCastVec z₃ ∧
      glLinearEquiv F (intCastVec z₂) = intCastVec z₄ ∧
      glLinearEquiv F (intCastVec z₃) = intCastVec z₁ ∧
      glLinearEquiv F (intCastVec z₄) = intCastVec z₂ ∧
      ∃ k : Fin 11,
        MainLem2BasisCase k (intCastVec z₁) (intCastVec z₂) (intCastVec z₃) (intCastVec z₄) := by
  intro F
  have hF_prop : IsProperSymmetry hl F :=
    (isProperSymmetry_iff_reducedPalindromicSym hl hG.1).mp hG
  have hF_ord : orderOf (permOfSym hl ⟨F, hF_prop.1.1⟩) = 2 :=
    orderOf_permOfSym_reducedPalindromicSym_eq_two hl hG.1
  obtain ⟨hF_sq, htr, hdet, _⟩ := order_two_proper_invariants hl hF_prop hF_ord
  obtain ⟨P, r, hFP⟩ := exists_conj_invCanon hF_sq htr hdet
  obtain ⟨k, hk⟩ := mainLem2BasisCase_canon r
  let z₁ : Fin 4 → ℤ := P.1 *ᵥ wCanon1 r
  let z₂ : Fin 4 → ℤ := P.1 *ᵥ wCanon2 r
  let z₃ : Fin 4 → ℤ := P.1 *ᵥ wCanon3 r
  let z₄ : Fin 4 → ℤ := P.1 *ᵥ wCanon4 r
  have hact : ∀ u v : Fin 4 → ℤ, invCanon r *ᵥ u = v →
      glLinearEquiv F (intCastVec (P.1 *ᵥ u)) = intCastVec (P.1 *ᵥ v) := fun u v huv ↦ by
    rw [glLinearEquiv_intCastVec, Matrix.mulVec_mulVec, hFP, ← Matrix.mulVec_mulVec, huv]
  refine ⟨z₁, z₂, z₃, z₄,
    hact _ _ (invCanon_mulVec_w1 r),
    hact _ _ (invCanon_mulVec_w2 r),
    hact _ _ (invCanon_mulVec_w3 r),
    hact _ _ (invCanon_mulVec_w4 r),
    k, ?_⟩
  simp only [z₁, z₂, z₃, z₄, ← glLinearEquiv_intCastVec]
  exact (mainLem2BasisCase_glLinearEquiv P k _ _ _ _).mpr hk

end

end Papers.arxiv_2205_15384
