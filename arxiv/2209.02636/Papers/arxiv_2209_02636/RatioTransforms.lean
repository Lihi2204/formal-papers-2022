module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Progress in
   Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine
   Plane Skew Field", arXiv:2209.02636 (v1), https://arxiv.org/abs/2209.02636, DOI:
   https://doi.org/10.5269/bspm.68800. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Equiv

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ratios of Two and Three Points and Invariant Transforms on a Skew Field

Ratios of two and three collinear points on a line coordinatized by a skew field (`DivisionRing`),
elementary ratio identities, and invariance under inversion, natural translation, natural
dilatation, and Möbius transformations.

## Main declarations

- `Papers.«arxiv-2209.02636».ratio2`, `Papers.«arxiv-2209.02636».ratio3`:
  ratios `r(A : B) = B⁻¹ * A` of two points and `r(A, B; C) = (B - C)⁻¹ * (A - C)` of three
  points in a division ring.
- `Papers.«arxiv-2209.02636».inversion`, `Papers.«arxiv-2209.02636».natTranslation`,
  `Papers.«arxiv-2209.02636».natDilatation`, `Papers.«arxiv-2209.02636».mobius2`,
  `Papers.«arxiv-2209.02636».mobius3`:
  inversion `j_P`, natural translation `φ_P`, natural dilatation `δ_n`, and Möbius maps `m_B`,
  `μ_{B,C}`.
- `Papers.«arxiv-2209.02636».ratio2_natDilatation`, `Papers.«arxiv-2209.02636».ratio2_inversion`,
  `Papers.«arxiv-2209.02636».ratio2_mobius2`, `Papers.«arxiv-2209.02636».ratio3_natTranslation`,
  `Papers.«arxiv-2209.02636».ratio3_natDilatation`, `Papers.«arxiv-2209.02636».ratio3_inversion`,
  `Papers.«arxiv-2209.02636».ratio3_mobius3`,
  `Papers.«arxiv-2209.02636».ratio2_eq_ratio3_natTranslation`:
  all eight invariance theorems from Section 2 of the paper.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`):
  - Definition `ratio2points` (lines 274–282): `ratio2`.
  - Preliminary properties of 2-point ratios (lines 295–342): `ratio2_inv`, `ratio2_add_left`,
    `ratio2_mul_right`, `ratio2_mul_left`, `ratio2_bijective`.
  - Definition `ratiodef` (lines 344–350): `ratio3`.
  - Preliminary properties of 3-point ratios (lines 360–466): `ratio3_neg`, `ratio3_inv`,
    `ratio3_bijective`, `ratio3_inv_field`.
  - Definitions `inversion`, `nTr`, `nDil`, `mobius.transform.def` (lines 474–516):
    `inversion`, `natTranslation`, `natDilatation`, `mobius2`, `mobius3`.
  - Theorems 1–8 (Section 2, lines 519–697): `ratio2_natDilatation`, `ratio2_inversion`,
    `ratio2_mobius2`, `ratio3_natTranslation`, `ratio3_natDilatation`, `ratio3_inversion`,
    `ratio3_mobius3`, `ratio2_eq_ratio3_natTranslation`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

section RatioDefinitions

variable {K : Type*} [DivisionRing K]

/-- The ratio `r(A : B) = B⁻¹ * A` of two points `A, B` on a line coordinatized by a skew field. -/
def ratio2 (A B : K) : K :=
  B⁻¹ * A

/-- Definitional unfolding of `ratio2`. -/
lemma ratio2_def (A B : K) : ratio2 A B = B⁻¹ * A := rfl

/-- The ratio `r(A, B; C) = (B - C)⁻¹ * (A - C)` of three points `A, B, C` on a line
coordinatized by a skew field. -/
def ratio3 (A B C : K) : K :=
  (B - C)⁻¹ * (A - C)

/-- Definitional unfolding of `ratio3`. -/
lemma ratio3_def (A B C : K) : ratio3 A B C = (B - C)⁻¹ * (A - C) := rfl

/-- Left inversion map `j_P(A) = P * A` on a skew-field line. -/
def inversion (P A : K) : K :=
  P * A

/-- Definitional unfolding of `inversion`. -/
lemma inversion_def (P A : K) : inversion P A = P * A := rfl

/-- Natural translation `φ_P(A) = P + A` on a skew-field line. -/
def natTranslation (P A : K) : K :=
  P + A

/-- Definitional unfolding of `natTranslation`. -/
lemma natTranslation_def (P A : K) : natTranslation P A = P + A := rfl

/-- Natural dilatation `δ_n(A) = n • A = (n : K) * A` for `n : ℕ`. -/
def natDilatation (n : ℕ) (A : K) : K :=
  (n : K) * A

/-- Definitional unfolding of `natDilatation`. -/
lemma natDilatation_def (n : ℕ) (A : K) : natDilatation n A = (n : K) * A := rfl

/-- Möbius transformation for 2-point ratios `m_B(X) = r(X : B)`. -/
def mobius2 (B X : K) : K :=
  ratio2 X B

/-- Definitional unfolding of `mobius2`. -/
lemma mobius2_def (B X : K) : mobius2 B X = ratio2 X B := rfl

/-- Möbius transformation for 3-point ratios `μ_{B,C}(X) = r(X, B; C)`. -/
def mobius3 (B C X : K) : K :=
  ratio3 X B C

/-- Definitional unfolding of `mobius3`. -/
lemma mobius3_def (B C X : K) : mobius3 B C X = ratio3 X B C := rfl

end RatioDefinitions

section PreliminaryRatioProperties

variable {K : Type*} [DivisionRing K]

/-- Multiplicative inverse swaps the arguments of a 2-point ratio (`r(A : B)⁻¹ = r(B : A)`). -/
theorem ratio2_inv (A B : K) :
    (ratio2 A B)⁻¹ = ratio2 B A := by
  simp [ratio2_def, mul_inv_rev, inv_inv]

/-- Additivity of the 2-point ratio in its numerator (`r(A + B : C) = r(A : C) + r(B : C)`). -/
theorem ratio2_add_left (A B C : K) :
    ratio2 (A + B) C = ratio2 A C + ratio2 B C := by
  simp [ratio2_def, mul_add]

/-- Right multiplication rule for 2-point ratios (`r(A * B : C) = r(A : C) * B`). -/
theorem ratio2_mul_right (A B C : K) :
    ratio2 (A * B) C = ratio2 A C * B := by
  simp [ratio2_def, mul_assoc]

/-- Left multiplication rule in the denominator (`r(A : B * C) = C⁻¹ * r(A : B)`). -/
theorem ratio2_mul_left (A B C : K) :
    ratio2 A (B * C) = C⁻¹ * ratio2 A B := by
  simp [ratio2_def, mul_inv_rev, mul_assoc]

/-- For `B ≠ 0`, `X ↦ r(X : B)` is bijective with inverse `Y ↦ B * Y`. -/
theorem ratio2_bijective {B : K} (hB : B ≠ 0) :
    Function.Bijective (fun X : K ↦ ratio2 X B) := by
  refine ⟨fun X Y h ↦ ?_, fun Y ↦ ⟨B * Y, ?_⟩⟩
  · have h' : B * (B⁻¹ * X) = B * (B⁻¹ * Y) := congrArg (B * ·) h
    simpa [ratio2_def, ← mul_assoc, mul_inv_cancel₀ hB] using h'
  · simp [ratio2_def, ← mul_assoc, inv_mul_cancel₀ hB]

/-- Negating all three points leaves the 3-point ratio unchanged (`r(-A, -B; -C) = r(A, B; C)`). -/
theorem ratio3_neg (A B C : K) :
    ratio3 (-A) (-B) (-C) = ratio3 A B C := by
  have h1 : -B - -C = -(B - C) := by abel
  have h2 : -A - -C = -(A - C) := by abel
  simp only [ratio3_def, h1, h2, inv_neg, neg_mul_neg]

/-- Multiplicative inverse swaps the first two arguments of a 3-point ratio
(`r(A, B; C)⁻¹ = r(B, A; C)`). -/
theorem ratio3_inv (A B C : K) :
    (ratio3 A B C)⁻¹ = ratio3 B A C := by
  simp [ratio3_def, mul_inv_rev, inv_inv]

/-- For `B ≠ C`, `X ↦ r(X, B; C)` is bijective. -/
theorem ratio3_bijective {B C : K} (hBC : B ≠ C) :
    Function.Bijective (fun X : K ↦ ratio3 X B C) := by
  have hne : B - C ≠ 0 := sub_ne_zero.mpr hBC
  refine ⟨fun X Y h ↦ ?_, fun Y ↦ ⟨(B - C) * Y + C, ?_⟩⟩
  · have h' : (B - C) * ((B - C)⁻¹ * (X - C)) = (B - C) * ((B - C)⁻¹ * (Y - C)) :=
      congrArg ((B - C) * ·) h
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_left_inj] at h'
    exact h'
  · simp [ratio3_def, ← mul_assoc, inv_mul_cancel₀ hne]

/-- For nonzero points `A, B, C` in a skew field (`DivisionRing`),
`r(A⁻¹, B⁻¹; C⁻¹) = B * r(A, B; C) * A⁻¹` (Section 1, lines 435–436). -/
theorem ratio3_inv_points {A B C : K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    ratio3 A⁻¹ B⁻¹ C⁻¹ = B * ratio3 A B C * A⁻¹ := by
  have hden : B⁻¹ - C⁻¹ = -(C⁻¹ * (B - C) * B⁻¹) := by
    simp only [mul_sub, sub_mul, mul_assoc, mul_inv_cancel₀ hB, inv_mul_cancel₀ hC,
      one_mul, mul_one]
    abel
  have hnum : A⁻¹ - C⁻¹ = -(C⁻¹ * (A - C) * A⁻¹) := by
    simp only [mul_sub, sub_mul, mul_assoc, mul_inv_cancel₀ hA, inv_mul_cancel₀ hC,
      one_mul, mul_one]
    abel
  simp only [ratio3_def, hden, hnum, inv_neg, mul_inv_rev, inv_inv, neg_mul_neg]
  calc
    B * ((B - C)⁻¹ * C) * (C⁻¹ * (A - C) * A⁻¹)
        = B * (B - C)⁻¹ * (C * C⁻¹) * (A - C) * A⁻¹ := by simp only [mul_assoc]
    _ = B * (B - C)⁻¹ * 1 * (A - C) * A⁻¹ := by rw [mul_inv_cancel₀ hC]
    _ = B * ((B - C)⁻¹ * (A - C)) * A⁻¹ := by simp only [mul_one, mul_assoc]

/-- In a commutative field (Pappus plane), `r(A⁻¹, B⁻¹; C⁻¹) = r(A, B; C) * r(B, A; 0)`
(Section 1, lines 442–443). -/
theorem ratio3_inv_field {F : Type*} [Field F] {A B C : F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    ratio3 A⁻¹ B⁻¹ C⁻¹ = ratio3 A B C * ratio3 B A 0 := by
  rw [ratio3_inv_points hA hB hC]
  simp only [ratio3_def, sub_zero]
  ring

end PreliminaryRatioProperties

section InvariantTransforms

variable {K : Type*} [DivisionRing K]

/-- **Theorem 1** (Section 2, line 519): the ratio of 2 points is invariant under natural
dilatation `δ_n(X) = n * X` whenever `(n : K) ≠ 0`. -/
theorem ratio2_natDilatation {n : ℕ} (hn : (n : K) ≠ 0) (A B : K) :
    ratio2 (natDilatation n A) (natDilatation n B) = ratio2 A B := by
  simp only [ratio2_def, natDilatation_def, mul_inv_rev]
  calc
    B⁻¹ * (n : K)⁻¹ * ((n : K) * A) = B⁻¹ * ((n : K)⁻¹ * (n : K)) * A := by
      simp only [mul_assoc]
    _ = B⁻¹ * 1 * A := by rw [inv_mul_cancel₀ hn]
    _ = B⁻¹ * A := by rw [mul_one]

/-- **Theorem 2** (Section 2, line 538): the ratio of 2 points is invariant under left inversion
`j_P(X) = P * X` for any `P ≠ 0`. -/
theorem ratio2_inversion {P : K} (hP : P ≠ 0) (A B : K) :
    ratio2 (inversion P A) (inversion P B) = ratio2 A B := by
  simp only [ratio2_def, inversion_def, mul_inv_rev]
  calc
    B⁻¹ * P⁻¹ * (P * A) = B⁻¹ * (P⁻¹ * P) * A := by simp only [mul_assoc]
    _ = B⁻¹ * 1 * A := by rw [inv_mul_cancel₀ hP]
    _ = B⁻¹ * A := by rw [mul_one]

/-- **Theorem 3** (Section 2, line 558): the ratio of 2 points is invariant under the Möbius
transform `m_B(X) = r(X : B)` for `B ≠ 0`. -/
theorem ratio2_mobius2 {B : K} (hB : B ≠ 0) (A : K) :
    ratio2 (mobius2 B A) (mobius2 B B) = ratio2 A B := by
  have hmB : mobius2 B B = 1 := by simp [mobius2_def, ratio2_def, inv_mul_cancel₀ hB]
  rw [hmB]
  simp [ratio2_def, mobius2_def]

/-- **Theorem 4** (Section 2, line 580): the ratio of 3 points is invariant under natural
translation `φ_P(X) = P + X`. -/
theorem ratio3_natTranslation (P A B C : K) :
    ratio3 (natTranslation P A) (natTranslation P B) (natTranslation P C) = ratio3 A B C := by
  simp [ratio3_def, natTranslation_def, add_sub_add_left_eq_sub]

/-- **Theorem 5** (Section 2, line 600): the ratio of 3 points is invariant under natural
dilatation `δ_n(X) = n * X` whenever `(n : K) ≠ 0`. -/
theorem ratio3_natDilatation {n : ℕ} (hn : (n : K) ≠ 0) (A B C : K) :
    ratio3 (natDilatation n A) (natDilatation n B) (natDilatation n C) = ratio3 A B C := by
  simp only [ratio3_def, natDilatation_def, ← mul_sub, mul_inv_rev]
  calc
    (B - C)⁻¹ * (n : K)⁻¹ * ((n : K) * (A - C)) =
        (B - C)⁻¹ * ((n : K)⁻¹ * (n : K)) * (A - C) := by simp only [mul_assoc]
    _ = (B - C)⁻¹ * 1 * (A - C) := by rw [inv_mul_cancel₀ hn]
    _ = (B - C)⁻¹ * (A - C) := by rw [mul_one]

/-- **Theorem 6** (Section 2, line 625): the ratio of 3 points is invariant under left inversion
`j_P(X) = P * X` for any `P ≠ 0`. -/
theorem ratio3_inversion {P : K} (hP : P ≠ 0) (A B C : K) :
    ratio3 (inversion P A) (inversion P B) (inversion P C) = ratio3 A B C := by
  simp only [ratio3_def, inversion_def, ← mul_sub, mul_inv_rev]
  calc
    (B - C)⁻¹ * P⁻¹ * (P * (A - C)) =
        (B - C)⁻¹ * (P⁻¹ * P) * (A - C) := by simp only [mul_assoc]
    _ = (B - C)⁻¹ * 1 * (A - C) := by rw [inv_mul_cancel₀ hP]
    _ = (B - C)⁻¹ * (A - C) := by rw [mul_one]

/-- **Theorem 7** (Section 2, line 649): the ratio of 3 points is invariant under the Möbius
transform `μ_{B,C}(X) = r(X, B; C)` for `B ≠ C`. -/
theorem ratio3_mobius3 {B C : K} (hBC : B ≠ C) (A : K) :
    ratio3 (mobius3 B C A) (mobius3 B C B) (mobius3 B C C) = ratio3 A B C := by
  have hne : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have hμB : mobius3 B C B = 1 := by simp [mobius3_def, ratio3_def, inv_mul_cancel₀ hne]
  have hμC : mobius3 B C C = 0 := by simp [mobius3_def, ratio3_def]
  rw [hμB, hμC]
  simp [ratio3_def, mobius3_def]

/-- **Theorem 8** (Section 2, line 677): the 2-point ratio `r(A : B)` equals the 3-point ratio
`r(φ_P(A), φ_P(B); P)` under natural translation by `P`. -/
theorem ratio2_eq_ratio3_natTranslation (P A B : K) :
    ratio2 A B = ratio3 (natTranslation P A) (natTranslation P B) P := by
  simp [ratio2_def, ratio3_def, natTranslation_def]

end InvariantTransforms

section RingEquivPreservation

/-- Any ring isomorphism between division rings preserves 2-point ratios. -/
theorem RingEquiv.map_ratio2 {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B : K₁) :
    e (ratio2 A B) = ratio2 (e A) (e B) := by
  simp [ratio2_def, map_inv₀]

/-- Any ring isomorphism between division rings preserves 3-point ratios. -/
theorem RingEquiv.map_ratio3 {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B C : K₁) :
    e (ratio3 A B C) = ratio3 (e A) (e B) (e C) := by
  simp [ratio3_def, map_inv₀]

end RingEquivPreservation

end Papers.arxiv_2209_02636

end
