module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Six Adapted Families of Engel-Like Four-Dimensional Lie Algebras

Over a field `K`, an adapted basis `(y₁, y₂, y₃, y₄)` of an Engel-like 4-dimensional Lie algebra
satisfies `[y₁, y₂] = y₃` and `[y₁, y₃] = y₄`. Solving the Jacobi identity for the remaining 16
structure constants yields six families (`ourSolDep[1]` through `ourSolDep[6]` in Section 1 and
Appendix A of `engel-like-w3.tex`, `UKE-Engel-99.tex`, and the Maple transcripts
`Engel-try-out3..6.pdf`).

This module:
1. Defines the six adapted `StructConst4 K` families `type1Struct` through `type6Struct`, proves
   the Jacobi identity for each (`type1_isJacobi` .. `type6_isJacobi`), defines the corresponding
   coordinate Lie algebras `Type1Lie` .. `Type6Lie`, and establishes that each carries an
   Engel-like structure (`isEngelLike_type1` .. `isEngelLike_type6`).
2. Defines `type2PrintedStruct` for the printed Appendix A formula of `ourSolDep[2]` in
   `UKE-Engel-99.tex` (which contains two transcription errors in `[y₃, y₄]`), and proves that it
   violates the Jacobi identity whenever `(2 : K) ≠ 0`, `c144 ≠ 0`, `c144 ^ 2 + 4 * c143 ≠ 0`,
   and `c144 * c234 - c244 ≠ 0`, including an explicit witness over any field of characteristic
   distinct from `2`.
3. Proves `adapted_jacobi_classification`: over any field `K` with `(2 : K) ≠ 0`, the six families
   exhaust all adapted `StructConst4 K` satisfying the Jacobi identity.
-/

public section

namespace Papers.arxiv_2212_14495

section SixFamilies

variable {K : Type*} [Field K]

/-! ### Definitions of the Six Adapted Families -/

/-- Type 1 adapted structure constants (`ourSolDep[1]`), parameterized by
`(c143, c144, c234, c244)`. -/
def type1Struct (c143 c144 c234 c244 : K) : StructConst4 K where
  c12 := stdVec 2
  c13 := stdVec 3
  c14 := ![0, 0, c143, c144]
  c23 := ![0, 0, -c144 * c234 + c244, c234]
  c24 := ![0, 0, c143 * c234, c244]
  c34 := ![0, 0, 0, 0]

@[simp] lemma type1Struct_c12 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c12 = stdVec 2 := by unfold type1Struct; rfl
@[simp] lemma type1Struct_c13 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c13 = stdVec 3 := by unfold type1Struct; rfl
@[simp] lemma type1Struct_c14 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c14 = ![0, 0, c143, c144] := by unfold type1Struct; rfl
@[simp] lemma type1Struct_c23 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c23 = ![0, 0, -c144 * c234 + c244, c234] := by
  unfold type1Struct; rfl
@[simp] lemma type1Struct_c24 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c24 = ![0, 0, c143 * c234, c244] := by
  unfold type1Struct; rfl
@[simp] lemma type1Struct_c34 (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).c34 = ![0, 0, 0, 0] := by unfold type1Struct; rfl

/-- Type 2 adapted structure constants (corrected `ourSolDep[2]` matching Maple output),
parameterized by `(c143, c144, c234, c244)` with `(2 : K) ≠ 0` and `c144 ≠ 0`. -/
def type2Struct (c143 c144 c234 c244 : K) : StructConst4 K :=
  let D : K := c144 ^ 2 + 4 * c143
  let A : K := c144 * c234 - c244
  let B : K := c144 * c234 - 2 * c244
  { c12 := stdVec 2
    c13 := stdVec 3
    c14 := ![-D * B / 8, -D * c144 / 8, c143, c144]
    c23 := ![-D * A * B / (2 * c144 ^ 2), -D * A / (2 * c144), -A, c234]
    c24 := ![-D * B * c234 / 8, -D * c144 * c234 / 8,
      -(c144 ^ 3 * c234 + 2 * c143 * c144 * c234 - c144 ^ 2 * c244 - 4 * c143 * c244) / (2 * c144),
      c244]
    c34 := ![D ^ 2 * A * B / (8 * c144 ^ 2), D ^ 2 * A / (8 * c144),
      D * A / 4, -D * A / (2 * c144)] }

@[simp] lemma type2Struct_c12 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c12 = stdVec 2 := by unfold type2Struct; rfl
@[simp] lemma type2Struct_c13 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c13 = stdVec 3 := by unfold type2Struct; rfl
@[simp] lemma type2Struct_c14 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c14 =
      ![-(c144 ^ 2 + 4 * c143) * (c144 * c234 - 2 * c244) / 8,
        -(c144 ^ 2 + 4 * c143) * c144 / 8, c143, c144] := by unfold type2Struct; rfl
@[simp] lemma type2Struct_c23 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c23 =
      ![-(c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) * (c144 * c234 - 2 * c244) / (2 * c144 ^ 2),
        -(c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) / (2 * c144),
        -(c144 * c234 - c244), c234] := by unfold type2Struct; rfl
@[simp] lemma type2Struct_c24 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c24 =
      ![-(c144 ^ 2 + 4 * c143) * (c144 * c234 - 2 * c244) * c234 / 8,
        -(c144 ^ 2 + 4 * c143) * c144 * c234 / 8,
        -(c144 ^ 3 * c234 + 2 * c143 * c144 * c234 - c144 ^ 2 * c244 - 4 * c143 * c244) /
          (2 * c144),
        c244] := by unfold type2Struct; rfl
@[simp] lemma type2Struct_c34 (c143 c144 c234 c244 : K) :
    (type2Struct c143 c144 c234 c244).c34 =
      ![(c144 ^ 2 + 4 * c143) ^ 2 * (c144 * c234 - c244) * (c144 * c234 - 2 * c244) /
          (8 * c144 ^ 2),
        (c144 ^ 2 + 4 * c143) ^ 2 * (c144 * c234 - c244) / (8 * c144),
        (c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) / 4,
        -(c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) / (2 * c144)] := by unfold type2Struct; rfl

/-- Printed Appendix A formula for `ourSolDep[2]`, which agrees with `type2Struct` on
`c12, c13, c14, c23, c24` but has two transcription errors in `c34` (its first and fourth
coordinates). -/
def type2PrintedStruct (c143 c144 c234 c244 : K) : StructConst4 K :=
  let D : K := c144 ^ 2 + 4 * c143
  let A : K := c144 * c234 - c244
  { type2Struct c143 c144 c234 c244 with
    c34 := ![D ^ 2 * A * A / (8 * c144 ^ 2), D ^ 2 * A / (8 * c144),
      D * A / 4, D * A / (2 * c144)] }

@[simp] lemma type2PrintedStruct_c12 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c12 = stdVec 2 := by
  unfold type2PrintedStruct type2Struct; rfl
@[simp] lemma type2PrintedStruct_c13 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c13 = stdVec 3 := by
  unfold type2PrintedStruct type2Struct; rfl
@[simp] lemma type2PrintedStruct_c14 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c14 = (type2Struct c143 c144 c234 c244).c14 := by
  unfold type2PrintedStruct; rfl
@[simp] lemma type2PrintedStruct_c23 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c23 = (type2Struct c143 c144 c234 c244).c23 := by
  unfold type2PrintedStruct; rfl
@[simp] lemma type2PrintedStruct_c24 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c24 = (type2Struct c143 c144 c234 c244).c24 := by
  unfold type2PrintedStruct; rfl
@[simp] lemma type2PrintedStruct_c34 (c143 c144 c234 c244 : K) :
    (type2PrintedStruct c143 c144 c234 c244).c34 =
      ![(c144 ^ 2 + 4 * c143) ^ 2 * (c144 * c234 - c244) * (c144 * c234 - c244) / (8 * c144 ^ 2),
        (c144 ^ 2 + 4 * c143) ^ 2 * (c144 * c234 - c244) / (8 * c144),
        (c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) / 4,
        (c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) / (2 * c144)] := by
  unfold type2PrintedStruct; rfl

/-- Type 3 adapted structure constants (`ourSolDep[3]`), parameterized by
`(c142, c143, c144, c244)` with `c144 ≠ 0`. -/
def type3Struct (c142 c143 c144 c244 : K) : StructConst4 K where
  c12 := stdVec 2
  c13 := stdVec 3
  c14 := ![-c142 * c244 / c144, c142, c143, c144]
  c23 := ![0, 0, 0, c244 / c144]
  c24 := ![-c142 * c244 ^ 2 / c144 ^ 2, c142 * c244 / c144, c143 * c244 / c144, c244]
  c34 := ![0, 0, 0, 0]

@[simp] lemma type3Struct_c12 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c12 = stdVec 2 := by unfold type3Struct; rfl
@[simp] lemma type3Struct_c13 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c13 = stdVec 3 := by unfold type3Struct; rfl
@[simp] lemma type3Struct_c14 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c14 = ![-c142 * c244 / c144, c142, c143, c144] := by
  unfold type3Struct; rfl
@[simp] lemma type3Struct_c23 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c23 = ![0, 0, 0, c244 / c144] := by
  unfold type3Struct; rfl
@[simp] lemma type3Struct_c24 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c24 =
      ![-c142 * c244 ^ 2 / c144 ^ 2, c142 * c244 / c144, c143 * c244 / c144, c244] := by
  unfold type3Struct; rfl
@[simp] lemma type3Struct_c34 (c142 c143 c144 c244 : K) :
    (type3Struct c142 c143 c144 c244).c34 = ![0, 0, 0, 0] := by unfold type3Struct; rfl

/-- Type 4 adapted structure constants (`ourSolDep[4]`), parameterized by `(c231, c234, c244)`. -/
def type4Struct (c231 c234 c244 : K) : StructConst4 K where
  c12 := stdVec 2
  c13 := stdVec 3
  c14 := ![0, 0, 0, 0]
  c23 := ![c231, 0, c244, c234]
  c24 := ![0, 0, 0, c244]
  c34 := ![0, 0, 0, 0]

@[simp] lemma type4Struct_c12 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c12 = stdVec 2 := by unfold type4Struct; rfl
@[simp] lemma type4Struct_c13 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c13 = stdVec 3 := by unfold type4Struct; rfl
@[simp] lemma type4Struct_c14 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c14 = ![0, 0, 0, 0] := by unfold type4Struct; rfl
@[simp] lemma type4Struct_c23 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c23 = ![c231, 0, c244, c234] := by unfold type4Struct; rfl
@[simp] lemma type4Struct_c24 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c24 = ![0, 0, 0, c244] := by unfold type4Struct; rfl
@[simp] lemma type4Struct_c34 (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).c34 = ![0, 0, 0, 0] := by unfold type4Struct; rfl

/-- Type 5 adapted structure constants (`ourSolDep[5]`), parameterized by `(c142, c143, c234)`. -/
def type5Struct (c142 c143 c234 : K) : StructConst4 K where
  c12 := stdVec 2
  c13 := stdVec 3
  c14 := ![-c142 * c234, c142, c143, 0]
  c23 := ![0, 0, 0, c234]
  c24 := ![-c142 * c234 ^ 2, c142 * c234, c143 * c234, 0]
  c34 := ![0, 0, 0, 0]

@[simp] lemma type5Struct_c12 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c12 = stdVec 2 := by unfold type5Struct; rfl
@[simp] lemma type5Struct_c13 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c13 = stdVec 3 := by unfold type5Struct; rfl
@[simp] lemma type5Struct_c14 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c14 = ![-c142 * c234, c142, c143, 0] := by
  unfold type5Struct; rfl
@[simp] lemma type5Struct_c23 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c23 = ![0, 0, 0, c234] := by unfold type5Struct; rfl
@[simp] lemma type5Struct_c24 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c24 =
      ![-c142 * c234 ^ 2, c142 * c234, c143 * c234, 0] := by unfold type5Struct; rfl
@[simp] lemma type5Struct_c34 (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).c34 = ![0, 0, 0, 0] := by unfold type5Struct; rfl

/-- Type 6 adapted structure constants (`ourSolDep[6]`), parameterized by
`(c143, c231, c234, c344)`. -/
def type6Struct (c143 c231 c234 c344 : K) : StructConst4 K where
  c12 := stdVec 2
  c13 := stdVec 3
  c14 := ![0, 0, c143, 0]
  c23 := ![c231, c344, 0, c234]
  c24 := ![0, 0, c143 * c234 + c344, 0]
  c34 := ![-c143 * c231, -c143 * c344, 0, c344]

@[simp] lemma type6Struct_c12 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c12 = stdVec 2 := by unfold type6Struct; rfl
@[simp] lemma type6Struct_c13 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c13 = stdVec 3 := by unfold type6Struct; rfl
@[simp] lemma type6Struct_c14 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c14 = ![0, 0, c143, 0] := by unfold type6Struct; rfl
@[simp] lemma type6Struct_c23 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c23 = ![c231, c344, 0, c234] := by
  unfold type6Struct; rfl
@[simp] lemma type6Struct_c24 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c24 = ![0, 0, c143 * c234 + c344, 0] := by
  unfold type6Struct; rfl
@[simp] lemma type6Struct_c34 (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).c34 = ![-c143 * c231, -c143 * c344, 0, c344] := by
  unfold type6Struct; rfl

/-! ### Explicit Scalar Jacobi System for Adapted Structure Constants -/

private lemma adapted_isJacobi_iff {c : StructConst4 K}
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) :
    c.IsJacobi ↔
      (-c.c14 0 * c.c23 3 + c.c24 0 = 0 ∧
       -c.c14 1 * c.c23 3 + c.c24 1 = 0 ∧
       -c.c14 2 * c.c23 3 - c.c23 1 + c.c24 2 = 0 ∧
       -c.c14 3 * c.c23 3 - c.c23 2 + c.c24 3 = 0) ∧
      (-c.c14 0 * c.c24 3 + c.c14 2 * c.c23 0 + c.c14 3 * c.c24 0 + c.c34 0 = 0 ∧
       -c.c14 1 * c.c24 3 + c.c14 2 * c.c23 1 + c.c14 3 * c.c24 1 + c.c34 1 = 0 ∧
       -c.c14 0 + c.c14 2 * c.c23 2 - c.c14 2 * c.c24 3 + c.c14 3 * c.c24 2 - c.c24 1 +
         c.c34 2 = 0 ∧
       c.c14 2 * c.c23 3 - c.c24 2 + c.c34 3 = 0) ∧
      (-c.c14 0 * c.c34 3 - c.c14 1 * c.c23 0 + c.c14 3 * c.c34 0 = 0 ∧
       -c.c14 1 * c.c23 1 - c.c14 1 * c.c34 3 + c.c14 3 * c.c34 1 = 0 ∧
       -c.c14 1 * c.c23 2 - c.c14 2 * c.c34 3 + c.c14 3 * c.c34 2 - c.c34 1 = 0 ∧
       -c.c14 0 - c.c14 1 * c.c23 3 - c.c34 2 = 0) ∧
      (c.c14 0 * c.c23 0 - c.c23 0 * c.c24 1 - c.c23 0 * c.c34 2 + c.c23 1 * c.c24 0 +
         c.c23 2 * c.c34 0 - c.c24 0 * c.c34 3 + c.c24 3 * c.c34 0 = 0 ∧
       c.c14 1 * c.c23 0 - c.c23 1 * c.c34 2 + c.c23 2 * c.c34 1 - c.c24 1 * c.c34 3 +
         c.c24 3 * c.c34 1 = 0 ∧
       c.c14 2 * c.c23 0 + c.c23 1 * c.c24 2 - c.c23 2 * c.c24 1 - c.c24 2 * c.c34 3 +
         c.c24 3 * c.c34 2 + c.c34 0 = 0 ∧
       c.c14 3 * c.c23 0 + c.c23 1 * c.c24 3 + c.c23 2 * c.c34 3 - c.c23 3 * c.c24 1 -
         c.c23 3 * c.c34 2 - c.c24 0 = 0) := by
  have hforall : ∀ P : Fin 4 → Prop, (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    intro P
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ k; fin_cases k <;> assumption
  rw [StructConst4.isJacobi_def]
  simp only [hforall, Pi.add_apply, StructConst4.bracket_apply,
    Pi.neg_apply, h12, h13, stdVec_apply]
  refine and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    (and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
      (and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
        (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))) <;>
    (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, one_mul, mul_one,
      neg_zero, sub_zero, zero_sub, zero_add, add_zero, neg_mul, neg_neg];
     constructor <;> intro h <;> linear_combination h)

/-! ### Jacobi Identity for the Six Families -/

/-- Type 1 adapted structure constants satisfy the Jacobi identity. -/
theorem type1_isJacobi (c143 c144 c234 c244 : K) :
    (type1Struct c143 c144 c234 c244).IsJacobi := by
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type1Struct_c14, type1Struct_c23, type1Struct_c24, type1Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

/-- Type 2 adapted structure constants satisfy the Jacobi identity whenever `(2 : K) ≠ 0` and
`c144 ≠ 0`. -/
theorem type2_isJacobi (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    (type2Struct c143 c144 c234 c244).IsJacobi := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 4 * 2 := by ring
    rw [this]; exact mul_ne_zero h4 h2
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type2Struct_c14, type2Struct_c23, type2Struct_c24, type2Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (field_simp [h2, h4, h8, hc144]; ring)

/-- Type 3 adapted structure constants satisfy the Jacobi identity whenever `c144 ≠ 0`. -/
theorem type3_isJacobi (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    (type3Struct c142 c143 c144 c244).IsJacobi := by
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type3Struct_c14, type3Struct_c23, type3Struct_c24, type3Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (field_simp [hc144]; ring)

/-- Type 4 adapted structure constants satisfy the Jacobi identity. -/
theorem type4_isJacobi (c231 c234 c244 : K) :
    (type4Struct c231 c234 c244).IsJacobi := by
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type4Struct_c14, type4Struct_c23, type4Struct_c24, type4Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

/-- Type 5 adapted structure constants satisfy the Jacobi identity. -/
theorem type5_isJacobi (c142 c143 c234 : K) :
    (type5Struct c142 c143 c234).IsJacobi := by
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type5Struct_c14, type5Struct_c23, type5Struct_c24, type5Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

/-- Type 6 adapted structure constants satisfy the Jacobi identity. -/
theorem type6_isJacobi (c143 c231 c234 c344 : K) :
    (type6Struct c143 c231 c234 c344).IsJacobi := by
  rw [adapted_isJacobi_iff rfl rfl]
  simp only [type6Struct_c14, type6Struct_c23, type6Struct_c24, type6Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

/-! ### Coordinate Lie Algebras and Engel-Like Property -/

/-- Coordinate 4-dimensional Lie algebra of Type 1 (`ourSolDep[1]`). -/
abbrev Type1Lie (c143 c144 c234 c244 : K) :=
  Lie4 (type1Struct c143 c144 c234 c244) (type1_isJacobi c143 c144 c234 c244)

/-- Coordinate 4-dimensional Lie algebra of Type 2 (corrected `ourSolDep[2]`). -/
abbrev Type2Lie (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :=
  Lie4 (type2Struct c143 c144 c234 c244) (type2_isJacobi c143 c144 c234 c244 h2 hc144)

/-- Coordinate 4-dimensional Lie algebra of Type 3 (`ourSolDep[3]`). -/
abbrev Type3Lie (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :=
  Lie4 (type3Struct c142 c143 c144 c244) (type3_isJacobi c142 c143 c144 c244 hc144)

/-- Coordinate 4-dimensional Lie algebra of Type 4 (`ourSolDep[4]`). -/
abbrev Type4Lie (c231 c234 c244 : K) :=
  Lie4 (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)

/-- Coordinate 4-dimensional Lie algebra of Type 5 (`ourSolDep[5]`). -/
abbrev Type5Lie (c142 c143 c234 : K) :=
  Lie4 (type5Struct c142 c143 c234) (type5_isJacobi c142 c143 c234)

/-- Coordinate 4-dimensional Lie algebra of Type 6 (`ourSolDep[6]`). -/
abbrev Type6Lie (c143 c231 c234 c344 : K) :=
  Lie4 (type6Struct c143 c231 c234 c344) (type6_isJacobi c143 c231 c234 c344)

/-- The canonical distribution on `Type1Lie` is Engel-like. -/
theorem isEngelLike_type1 (c143 c144 c234 c244 : K) :
    IsEngelLike K (Lie4.canonicalD (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-- The canonical distribution on `Type2Lie` is Engel-like. -/
theorem isEngelLike_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    IsEngelLike K (Lie4.canonicalD (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-- The canonical distribution on `Type3Lie` is Engel-like. -/
theorem isEngelLike_type3 (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    IsEngelLike K (Lie4.canonicalD (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-- The canonical distribution on `Type4Lie` is Engel-like. -/
theorem isEngelLike_type4 (c231 c234 c244 : K) :
    IsEngelLike K (Lie4.canonicalD (type4Struct c231 c234 c244)
      (type4_isJacobi c231 c234 c244)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-- The canonical distribution on `Type5Lie` is Engel-like. -/
theorem isEngelLike_type5 (c142 c143 c234 : K) :
    IsEngelLike K (Lie4.canonicalD (type5Struct c142 c143 c234)
      (type5_isJacobi c142 c143 c234)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-- The canonical distribution on `Type6Lie` is Engel-like. -/
theorem isEngelLike_type6 (c143 c231 c234 c344 : K) :
    IsEngelLike K (Lie4.canonicalD (type6Struct c143 c231 c234 c344)
      (type6_isJacobi c143 c231 c234 c344)) :=
  Lie4.isEngelLike_canonicalD _ rfl rfl

/-! ### Refutation of the Printed Appendix A Formula for `ourSolDep[2]` -/

/-- General refutation of the printed Appendix A formula for `ourSolDep[2]`: whenever
`(2 : K) ≠ 0`, `c144 ≠ 0`, `c144 ^ 2 + 4 * c143 ≠ 0`, and `c144 * c234 - c244 ≠ 0`, the Jacobi
identity fails on the `(y₁, y₂, y₄)` triple in the `y₄`-coordinate. -/
theorem type2PrintedStruct_not_isJacobi_of_ne_zero (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0)
    (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    ¬ (type2PrintedStruct c143 c144 c234 c244).IsJacobi := by
  intro hJ
  rw [adapted_isJacobi_iff rfl rfl] at hJ
  have h13_3 := hJ.2.1.2.2.2
  simp only [type2PrintedStruct_c14, type2PrintedStruct_c23, type2PrintedStruct_c24,
    type2PrintedStruct_c34, type2Struct_c14, type2Struct_c23, type2Struct_c24,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h13_3
  have hcalc : (c144 ^ 2 + 4 * c143) * (c144 * c234 - c244) = 0 := by
    field_simp [h2, hc144] at h13_3
    have h2' : (2 : K) * ((c144 ^ 2 + 4 * c143) * (c144 * c234 - c244)) = 0 := by
      linear_combination h13_3
    exact (mul_eq_zero.mp h2').resolve_left h2
  exact mul_ne_zero hD hA hcalc

/-- Concrete witness refuting `IsJacobi` for the printed Appendix A formula `type2PrintedStruct`
at `(c143, c144, c234, c244) = (0, 1, 1, 0)` over any field `K` with `(2 : K) ≠ 0`. -/
theorem type2PrintedStruct_not_isJacobi (h2 : (2 : K) ≠ 0) :
    ¬ (type2PrintedStruct (0 : K) 1 1 0).IsJacobi :=
  type2PrintedStruct_not_isJacobi_of_ne_zero 0 1 1 0 h2 one_ne_zero
    (by simp) (by simp)

/-- Non-vacuity witness at the same parameters `(0, 1, 1, 0)`: the corrected `type2Struct`
satisfies the Jacobi identity over any field `K` with `(2 : K) ≠ 0`. -/
theorem type2_isJacobi_witness (h2 : (2 : K) ≠ 0) :
    (type2Struct (0 : K) 1 1 0).IsJacobi :=
  type2_isJacobi 0 1 1 0 h2 one_ne_zero

/-! ### Exhaustiveness of the Six Families for Adapted Jacobi Solutions -/

omit [Field K] in
private lemma fin4_eq {u v : Fin 4 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k; fin_cases k <;> assumption

omit [Field K] in
private lemma structConst4_ext {c₁ c₂ : StructConst4 K}
    (h12 : c₁.c12 = c₂.c12) (h13 : c₁.c13 = c₂.c13)
    (h14 : c₁.c14 0 = c₂.c14 0 ∧ c₁.c14 1 = c₂.c14 1 ∧
      c₁.c14 2 = c₂.c14 2 ∧ c₁.c14 3 = c₂.c14 3)
    (h23 : c₁.c23 0 = c₂.c23 0 ∧ c₁.c23 1 = c₂.c23 1 ∧
      c₁.c23 2 = c₂.c23 2 ∧ c₁.c23 3 = c₂.c23 3)
    (h24 : c₁.c24 0 = c₂.c24 0 ∧ c₁.c24 1 = c₂.c24 1 ∧
      c₁.c24 2 = c₂.c24 2 ∧ c₁.c24 3 = c₂.c24 3)
    (h34 : c₁.c34 0 = c₂.c34 0 ∧ c₁.c34 1 = c₂.c34 1 ∧
      c₁.c34 2 = c₂.c34 2 ∧ c₁.c34 3 = c₂.c34 3) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  congr 1
  · exact fin4_eq h14.1 h14.2.1 h14.2.2.1 h14.2.2.2
  · exact fin4_eq h23.1 h23.2.1 h23.2.2.1 h23.2.2.2
  · exact fin4_eq h24.1 h24.2.1 h24.2.2.1 h24.2.2.2
  · exact fin4_eq h34.1 h34.2.1 h34.2.2.1 h34.2.2.2

/-- Exhaustive algebraic classification of adapted 4-dimensional Lie algebra structure constants:
over any field `K` with `(2 : K) ≠ 0`, every adapted `c : StructConst4 K` satisfying `c.IsJacobi`
belongs to one of the six families `type1Struct` through `type6Struct`. -/
theorem adapted_jacobi_classification {c : StructConst4 K} (h2 : (2 : K) ≠ 0)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) (hc : c.IsJacobi) :
    (∃ c143 c144 c234 c244, c = type1Struct c143 c144 c234 c244) ∨
    (∃ c143 c144 c234 c244, c144 ≠ 0 ∧ c = type2Struct c143 c144 c234 c244) ∨
    (∃ c142 c143 c144 c244, c144 ≠ 0 ∧ c = type3Struct c142 c143 c144 c244) ∨
    (∃ c231 c234 c244, c = type4Struct c231 c234 c244) ∨
    (∃ c142 c143 c234, c = type5Struct c142 c143 c234) ∨
    (∃ c143 c231 c234 c344, c = type6Struct c143 c231 c234 c344) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 4 * 2 := by ring
    rw [this]; exact mul_ne_zero h4 h2
  rw [adapted_isJacobi_iff h12 h13] at hc
  rcases hc with ⟨⟨j00, j01, j02, j03⟩, ⟨j10, j11, j12, j13⟩,
    ⟨j20, j21, j22, j23⟩, ⟨j30, j31, j32, j33⟩⟩
  set a0 := c.c14 0; set a1 := c.c14 1; set a2 := c.c14 2; set a3 := c.c14 3
  set b0 := c.c23 0; set b1 := c.c23 1; set b2 := c.c23 2; set b3 := c.c23 3
  set d0 := c.c24 0; set d1 := c.c24 1; set d2 := c.c24 2; set d3 := c.c24 3
  set e0 := c.c34 0; set e1 := c.c34 1; set e2 := c.c34 2; set e3 := c.c34 3
  -- Solve the 8 linear relations from J012 and J013
  have hd0 : d0 = a0 * b3 := by linear_combination j00
  have hd1 : d1 = a1 * b3 := by linear_combination j01
  have hd2 : d2 = a2 * b3 + b1 := by linear_combination j02
  have hb2 : b2 = -a3 * b3 + d3 := by linear_combination -j03
  have he3 : e3 = b1 := by linear_combination j13 + j02
  have he0 : e0 = a0 * (d3 - a3 * b3) - a2 * b0 := by
    linear_combination j10 - a3 * j00
  have he1 : e1 = a1 * (d3 - a3 * b3) - a2 * b1 := by
    linear_combination j11 - a3 * j01
  have he2 : e2 = a0 - a3 * b1 + a1 * b3 := by
    linear_combination j12 + a2 * j03 - a3 * j02 + j01
  -- Solve J023 k=3 for a0 (using 2 ≠ 0)
  have ha0_2 : 2 * a0 = -2 * a1 * b3 + a3 * b1 := by
    linear_combination -j23 - he2
  have ha0 : a0 = -a1 * b3 + a3 * b1 / 2 := by
    field_simp [h2]; linear_combination ha0_2
  -- Key reduced equations from J023 (k=1,2) and J123 (k=3)
  have hred1 : -a1 * a3 ^ 2 * b3 + a1 * a3 * d3 - 2 * a1 * b1 - a2 * a3 * b1 = 0 := by
    linear_combination j21 + a1 * he3 - a3 * he1
  have hred2 : 4 * a1 * a3 * b3 - 4 * a1 * d3 - a3 ^ 2 * b1 = 0 := by
    have htmp : a0 * a3 + 3 * a1 * a3 * b3 - 2 * a1 * d3 - a3 ^ 2 * b1 = 0 := by
      linear_combination j22 + a1 * hb2 + a2 * he3 - a3 * he2 + he1
    linear_combination 2 * htmp - a3 * ha0_2
  have hred7 : a3 * b0 - a3 * b1 * b3 + 2 * b1 * d3 = 0 := by
    linear_combination j33 - b2 * he3 + b3 * hd1 + b3 * he2 + hd0 - b1 * hb2 + b3 * ha0_2
  by_cases ha3 : a3 = 0
  · -- Case A: c144 = 0
    have h7A : 2 * (b1 * d3) = 0 := by linear_combination hred7 - (b0 - b1 * b3) * ha3
    have hb1d3 : b1 * d3 = 0 := (mul_eq_zero.mp h7A).resolve_left h2
    by_cases hb1 : b1 = 0
    · -- Subcase A1: a3 = 0, b1 = 0
      have ha0_A1 : a0 = -a1 * b3 := by rw [ha0, ha3, hb1]; ring
      have h0A1 : -a1 * b0 = 0 := by
        linear_combination j20 + a0 * he3 - e0 * ha3 + a0 * hb1
      have h2A1 : -4 * (a1 * d3) = 0 := by
        linear_combination hred2 - 4 * a1 * b3 * ha3 + a3 * b1 * ha3
      by_cases ha1 : a1 = 0
      · -- Subcase A1b: a3 = 0, b1 = 0, a1 = 0
        have ha0_0 : a0 = 0 := by rw [ha0_A1, ha1]; ring
        have h4A1b : -2 * (a2 * b0 * d3) = 0 := by
          have he2_0 : e2 = 0 := by rw [he2, ha0_0, ha3, ha1]; ring
          have hd1_0 : d1 = 0 := by rw [hd1, ha1]; ring
          have hb2_0 : b2 = d3 := by rw [hb2, ha3]; ring
          have he0_0 : e0 = -a2 * b0 := by rw [he0, ha0_0]; ring
          linear_combination j30 - b0 * ha0_0 + b0 * hd1_0 + b0 * he2_0 -
            b2 * he0_0 + d0 * he3 - d3 * he0_0 + a2 * b0 * hb2_0
        have hprod : a2 * b0 * d3 = 0 :=
          (mul_eq_zero.mp h4A1b).resolve_left (neg_ne_zero.mpr h2)
        rcases mul_eq_zero.mp hprod with hprod' | hd3_0
        · rcases mul_eq_zero.mp hprod' with ha2 | hb0
          · -- Type 4
            right; right; right; left
            refine ⟨b0, b3, d3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
            · exact ⟨ha0_0, ha1, ha2, ha3⟩
            · exact ⟨rfl, hb1, by change b2 = d3; rw [hb2, ha3]; ring, rfl⟩
            · exact ⟨by change d0 = 0; rw [hd0, ha0_0]; ring,
                by change d1 = 0; rw [hd1, ha1]; ring,
                by change d2 = 0; rw [hd2, ha2, hb1]; ring, rfl⟩
            · exact ⟨by change e0 = 0; rw [he0, ha0_0, ha2]; ring,
                by change e1 = 0; rw [he1, ha1, hb1]; ring,
                by change e2 = 0; rw [he2, ha0_0, ha3, ha1]; ring,
                by change e3 = 0; rw [he3, hb1]⟩
          · -- Type 1 (with c144 = 0)
            left
            refine ⟨a2, 0, b3, d3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
            · exact ⟨ha0_0, ha1, rfl, ha3⟩
            · exact ⟨hb0, hb1, by change b2 = -0 * b3 + d3; rw [hb2, ha3], rfl⟩
            · exact ⟨by change d0 = 0; rw [hd0, ha0_0]; ring,
                by change d1 = 0; rw [hd1, ha1]; ring,
                by change d2 = a2 * b3; rw [hd2, hb1]; ring, rfl⟩
            · exact ⟨by change e0 = 0; rw [he0, ha0_0, hb0]; ring,
                by change e1 = 0; rw [he1, ha1, hb1]; ring,
                by change e2 = 0; rw [he2, ha0_0, ha3, ha1]; ring,
                by change e3 = 0; rw [he3, hb1]⟩
        · -- Type 6 (with c344 = 0)
          right; right; right; right; right
          refine ⟨a2, b0, b3, 0, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
          · exact ⟨ha0_0, ha1, rfl, ha3⟩
          · exact ⟨rfl, hb1, by change b2 = 0; rw [hb2, ha3, hd3_0]; ring, rfl⟩
          · exact ⟨by change d0 = 0; rw [hd0, ha0_0]; ring,
              by change d1 = 0; rw [hd1, ha1]; ring,
              by change d2 = a2 * b3 + 0; rw [hd2, hb1], hd3_0⟩
          · exact ⟨by change e0 = -a2 * b0; rw [he0, ha0_0]; ring,
              by change e1 = -a2 * 0; rw [he1, ha1, hb1]; ring,
              by change e2 = 0; rw [he2, ha0_0, ha3, ha1]; ring,
              by change e3 = 0; rw [he3, hb1]⟩
      · -- Subcase A1a: a3 = 0, b1 = 0, a1 ≠ 0 -> Type 5
        have hb0 : b0 = 0 := by
          have : a1 * b0 = 0 := by linear_combination -h0A1
          exact (mul_eq_zero.mp this).resolve_left ha1
        have hd3_0 : d3 = 0 := by
          have : a1 * d3 = 0 := (mul_eq_zero.mp h2A1).resolve_left (neg_ne_zero.mpr h4)
          exact (mul_eq_zero.mp this).resolve_left ha1
        right; right; right; right; left
        refine ⟨a1, a2, b3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
        · exact ⟨ha0_A1, rfl, rfl, ha3⟩
        · exact ⟨hb0, hb1, by change b2 = 0; rw [hb2, ha3, hd3_0]; ring, rfl⟩
        · exact ⟨by change d0 = -a1 * b3 ^ 2; rw [hd0, ha0_A1]; ring,
            hd1, by change d2 = a2 * b3; rw [hd2, hb1]; ring, hd3_0⟩
        · exact ⟨by change e0 = 0; rw [he0, ha3, hd3_0, hb0]; ring,
            by change e1 = 0; rw [he1, ha3, hd3_0, hb1]; ring,
            by change e2 = 0; rw [he2, ha0_A1, ha3]; ring,
            by change e3 = 0; rw [he3, hb1]⟩
    · -- Subcase A2: a3 = 0, b1 ≠ 0 -> d3 = 0, a1 = 0 -> Type 6
      have hd3 : d3 = 0 := (mul_eq_zero.mp hb1d3).resolve_left hb1
      have ha1 : a1 = 0 := by
        have h1 : -2 * (a1 * b1) = 0 := by
          linear_combination hred1 + (a1 * a3 * b3 - a1 * d3 + a2 * b1) * ha3
        have h1' : a1 * b1 = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h2)
        exact (mul_eq_zero.mp h1').resolve_right hb1
      have ha0_0 : a0 = 0 := by rw [ha0, ha1, ha3]; ring
      right; right; right; right; right
      refine ⟨a2, b0, b3, b1, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
      · exact ⟨ha0_0, ha1, rfl, ha3⟩
      · exact ⟨rfl, rfl, by change b2 = 0; rw [hb2, ha3, hd3]; ring, rfl⟩
      · exact ⟨by change d0 = 0; rw [hd0, ha0_0]; ring,
          by change d1 = 0; rw [hd1, ha1]; ring, hd2, hd3⟩
      · exact ⟨by change e0 = -a2 * b0; rw [he0, ha0_0]; ring,
          by change e1 = -a2 * b1; rw [he1, ha1]; ring,
          by change e2 = 0; rw [he2, ha0_0, ha3, ha1]; ring, he3⟩
  · -- Case B: c144 ≠ 0
    have hb0 : b0 = b1 * (a3 * b3 - 2 * d3) / a3 := by
      field_simp [ha3]; linear_combination hred7
    by_cases hb1 : b1 = 0
    · -- Subcase B1: a3 ≠ 0, b1 = 0
      have hb0_0 : b0 = 0 := by rw [hb0, hb1]; ring
      have ha0_B1 : a0 = -a1 * b3 := by rw [ha0, hb1]; ring
      have h2B1 : 4 * (a1 * (a3 * b3 - d3)) = 0 := by
        linear_combination hred2 + a3 ^ 2 * hb1
      have hprod : a1 * (a3 * b3 - d3) = 0 := (mul_eq_zero.mp h2B1).resolve_left h4
      rcases mul_eq_zero.mp hprod with ha1 | hA0
      · -- Subcase B1a: a1 = 0 -> Type 1
        have ha0_0 : a0 = 0 := by rw [ha0_B1, ha1]; ring
        left
        refine ⟨a2, a3, b3, d3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
        · exact ⟨ha0_0, ha1, rfl, rfl⟩
        · exact ⟨hb0_0, hb1, hb2, rfl⟩
        · exact ⟨by change d0 = 0; rw [hd0, ha0_0]; ring,
            by change d1 = 0; rw [hd1, ha1]; ring,
            by change d2 = a2 * b3; rw [hd2, hb1]; ring, rfl⟩
        · exact ⟨by change e0 = 0; rw [he0, ha0_0, hb0_0]; ring,
            by change e1 = 0; rw [he1, ha1, hb1]; ring,
            by change e2 = 0; rw [he2, ha0_0, ha1, hb1]; ring,
            by change e3 = 0; rw [he3, hb1]⟩
      · -- Subcase B1b: a3 * b3 = d3 -> Type 3
        have hb3 : b3 = d3 / a3 := by
          field_simp [ha3]; linear_combination hA0
        right; right; left
        refine ⟨a1, a2, a3, d3, ha3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
        · simp only [type3Struct_c14, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          refine ⟨?_, rfl, rfl, rfl⟩
          change a0 = _; rw [ha0_B1, hb3]; field_simp [ha3]
        · simp only [type3Struct_c23, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          refine ⟨hb0_0, hb1, ?_, hb3⟩
          change b2 = _; rw [hb2, hb3]; field_simp [ha3]; ring
        · simp only [type3Struct_c24, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          refine ⟨?_, ?_, ?_, rfl⟩
          · change d0 = _; rw [hd0, ha0_B1, hb3]; field_simp [ha3]
          · change d1 = _; rw [hd1, hb3]; field_simp [ha3]
          · change d2 = _; rw [hd2, hb1, hb3]; field_simp [ha3]; ring
        · simp only [type3Struct_c34, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          refine ⟨?_, ?_, ?_, ?_⟩
          · change e0 = _; rw [he0, hb3, hb0_0]; field_simp [ha3]; ring
          · change e1 = _; rw [he1, hb3, hb1]; field_simp [ha3]; ring
          · change e2 = _; rw [he2, ha0_B1, hb1]; ring
          · change e3 = _; rw [he3, hb1]
    · -- Subcase B2: a3 ≠ 0, b1 ≠ 0 -> Type 2
      have ha1_eq : (8 * a1 + a3 * (a3 ^ 2 + 4 * a2)) * b1 = 0 := by
        linear_combination -4 * hred1 - a3 * hred2
      have ha1 : a1 = -(a3 ^ 2 + 4 * a2) * a3 / 8 := by
        have hlin : 8 * a1 + a3 * (a3 ^ 2 + 4 * a2) = 0 :=
          (mul_eq_zero.mp ha1_eq).resolve_right hb1
        field_simp [h8]; linear_combination hlin
      have hb1_eq : b1 = -(a3 ^ 2 + 4 * a2) * (a3 * b3 - d3) / (2 * a3) := by
        have hlin : a3 * (2 * a3 * b1 + (a3 ^ 2 + 4 * a2) * (a3 * b3 - d3)) = 0 := by
          have hlin1 : 8 * a1 = -(a3 ^ 2 + 4 * a2) * a3 := by
            rw [ha1]; field_simp [h8]
          linear_combination -2 * hred2 + (a3 * b3 - d3) * hlin1
        have hlin2 : 2 * a3 * b1 + (a3 ^ 2 + 4 * a2) * (a3 * b3 - d3) = 0 :=
          (mul_eq_zero.mp hlin).resolve_left ha3
        field_simp [h2, ha3]; linear_combination hlin2
      right; left
      refine ⟨a2, a3, b3, d3, ha3, structConst4_ext h12 h13 ?_ ?_ ?_ ?_⟩
      · simp only [type2Struct_c14, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        refine ⟨?_, ha1, rfl, rfl⟩
        change a0 = _; rw [ha0, ha1, hb1_eq]; field_simp [h2, h8, ha3]; ring
      · simp only [type2Struct_c23, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        refine ⟨?_, hb1_eq, ?_, rfl⟩
        · change b0 = _; rw [hb0, hb1_eq]; field_simp [h2, ha3]
        · change b2 = _; rw [hb2]; ring
      · simp only [type2Struct_c24, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        refine ⟨?_, ?_, ?_, rfl⟩
        · change d0 = _; rw [hd0, ha0, ha1, hb1_eq]; field_simp [h2, h8, ha3]; ring
        · change d1 = _; rw [hd1, ha1]; field_simp [h8]
        · change d2 = _; rw [hd2, hb1_eq]; field_simp [h2, ha3]; ring
      · simp only [type2Struct_c34, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        refine ⟨?_, ?_, ?_, ?_⟩
        · change e0 = _; rw [he0, ha0, ha1, hb0, hb1_eq]; field_simp [h2, h8, ha3]; ring
        · change e1 = _; rw [he1, ha1, hb1_eq]; field_simp [h2, h8, ha3]; ring
        · change e2 = _; rw [he2, ha0, ha1, hb1_eq]; field_simp [h2, h4, h8, ha3]; ring
        · change e3 = _; rw [he3, hb1_eq]

end SixFamilies

end Papers.arxiv_2212_14495
