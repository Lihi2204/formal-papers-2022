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

public import Papers.arxiv_2212_14495.SixTypes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Isomorphism Classification and Refutation of Theorem 4.1

This module establishes the exact isomorphism classification of the six adapted families of
4-dimensional Engel-like Lie algebras over any field `K` with `(2 : K) ≠ 0`:

1. **Universal generic isomorphism between Type 2 and Type 4**: constructs the invertible
   change-of-basis matrix `type2ToType4Matrix`, proves `type2_iso_type4` for every generic
   `Type2Lie` (`c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`), and proves the converse `type4_iso_type2`
   for every `Type4Lie` with `c244 ≠ 0`.
2. **Case 2 refutation and non-vacuity of Theorem 4.1 (`engel-like-w3.tex:1310-1313`)**: disproves
   the claim that the six families are generically pairwise non-isomorphic (`theorem_4_1_false`,
   `theorem_4_1_false_rat`) and supplies a simultaneous non-vacuity witness over `ℚ`
   (`theorem_4_1_nonvacuity`).
3. **Sharp 5-class classification**: computes `finrank (derivedSeries 1)`,
   `finrank (derivedSeries 2)`, and `IsUnimodular` across all six families and deduces
   `five_classes_pairwise_nonisomorphic`, separating `{Type 1}`, `{Type 2, Type 4}`, `{Type 3}`,
   `{Type 5}`, and `{Type 6}` on their generic loci using standard Lean axioms alone.
-/

public section

namespace Papers.arxiv_2212_14495

section Type2Type4Isomorphism

variable {K : Type*} [Field K]

omit [Field K] in
private lemma fin4_ext {u v : Fin 4 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k; fin_cases k <;> assumption

private lemma lie4_ext {c : StructConst4 K} {hc : c.IsJacobi} {x y : Lie4 c hc}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1)
    (h2 : x.val 2 = y.val 2) (h3 : x.val 3 = y.val 3) : x = y :=
  Lie4.ext (fin4_ext h0 h1 h2 h3)

private lemma four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by ring
  rw [this]; exact mul_ne_zero h2 h2

private lemma eight_ne_zero (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have : (8 : K) = 4 * 2 := by ring
  rw [this]; exact mul_ne_zero (four_ne_zero h2) h2

private lemma mulVec_stdVec (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    M.mulVec (stdVec j) = fun i ↦ M i j := by
  ext i; simp [Matrix.mulVec, dotProduct, stdVec_apply]

private lemma lt_fin4_cases {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3)
    (i j : Fin 4) (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)

/-- Explicit `4 × 4` change-of-basis matrix from `Type4Lie (-(c144^2 + 4*c143)/c144^2)
(1/(c144*c234 - c244)) 1` to `Type2Lie c143 c144 c234 c244`. Its columns are the images of the
Type 4 basis vectors expressed in the Type 2 basis. -/
def type2ToType4Matrix (c143 c144 c234 c244 : K) : Matrix (Fin 4) (Fin 4) K :=
  let D : K := c144 ^ 2 + 4 * c143
  let A : K := c144 * c234 - c244
  let B : K := c144 * c234 - 2 * c244
  Matrix.of
    ![![B / c144, 2 / c144, 0, A * D * B / c144 ^ 3],
      ![1, 0, 0, A * D * c144 / c144 ^ 3],
      ![0, 0, -2 / c144, A * 2 * c144 ^ 2 / c144 ^ 3],
      ![0, 0, 0, A * (-4 * c144) / c144 ^ 3]]

lemma type2ToType4Matrix_def (c143 c144 c234 c244 : K) :
    type2ToType4Matrix c143 c144 c234 c244 =
      Matrix.of
        ![![(c144 * c234 - 2 * c244) / c144, 2 / c144, 0,
            (c144 * c234 - c244) * (c144 ^ 2 + 4 * c143) * (c144 * c234 - 2 * c244) / c144 ^ 3],
          ![1, 0, 0, (c144 * c234 - c244) * (c144 ^ 2 + 4 * c143) * c144 / c144 ^ 3],
          ![0, 0, -2 / c144, (c144 * c234 - c244) * 2 * c144 ^ 2 / c144 ^ 3],
          ![0, 0, 0, (c144 * c234 - c244) * (-4 * c144) / c144 ^ 3]] := by
  unfold type2ToType4Matrix; rfl

/-- Closed-form determinant of `type2ToType4Matrix`. -/
theorem type2ToType4Matrix_det (c143 c144 c234 c244 : K) (hc144 : c144 ≠ 0) :
    (type2ToType4Matrix c143 c144 c234 c244).det =
      -16 * (c144 * c234 - c244) / c144 ^ 4 := by
  rw [Matrix.det_fin_four, type2ToType4Matrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp [hc144]; ring

/-- `type2ToType4Matrix` is invertible whenever `(2 : K) ≠ 0`, `c144 ≠ 0`, and
`c144 * c234 - c244 ≠ 0`. -/
theorem isUnit_det_type2ToType4Matrix (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    IsUnit (type2ToType4Matrix c143 c144 c234 c244).det := by
  rw [type2ToType4Matrix_det c143 c144 c234 c244 hc144, isUnit_iff_ne_zero]
  have h16 : (-16 : K) ≠ 0 := by
    have : (-16 : K) = -(2 * 2 * 2 * 2) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2)
  exact div_ne_zero (mul_ne_zero h16 hA) (pow_ne_zero 4 hc144)

private abbrev t4Of2 (c143 c144 c234 c244 : K) : StructConst4 K :=
  type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1

private lemma t24_col0 (c143 c144 c234 c244 : K) :
    (type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec 0) =
      ![(c144 * c234 - 2 * c244) / c144, 1, 0, 0] := by
  rw [mulVec_stdVec, type2ToType4Matrix_def]; exact fin4_ext rfl rfl rfl rfl

private lemma t24_col1 (c143 c144 c234 c244 : K) :
    (type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec 1) = ![2 / c144, 0, 0, 0] := by
  rw [mulVec_stdVec, type2ToType4Matrix_def]; exact fin4_ext rfl rfl rfl rfl

private lemma t24_col2 (c143 c144 c234 c244 : K) :
    (type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec 2) = ![0, 0, -2 / c144, 0] := by
  rw [mulVec_stdVec, type2ToType4Matrix_def]; exact fin4_ext rfl rfl rfl rfl

private lemma t24_col3 (c143 c144 c234 c244 : K) :
    (type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec 3) =
      ![(c144 * c234 - c244) * (c144 ^ 2 + 4 * c143) * (c144 * c234 - 2 * c244) / c144 ^ 3,
        (c144 * c234 - c244) * (c144 ^ 2 + 4 * c143) * c144 / c144 ^ 3,
        (c144 * c234 - c244) * 2 * c144 ^ 2 / c144 ^ 3,
        (c144 * c234 - c244) * (-4 * c144) / c144 ^ 3] := by
  rw [mulVec_stdVec, type2ToType4Matrix_def]; exact fin4_ext rfl rfl rfl rfl

private abbrev t24Br (c143 c144 c234 c244 : K) (i j : Fin 4) : Prop :=
  (type2Struct c143 c144 c234 c244).bracket
      ((type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec i))
      ((type2ToType4Matrix c143 c144 c234 c244).mulVec (stdVec j)) =
    (type2ToType4Matrix c143 c144 c234 c244).mulVec ((t4Of2 c143 c144 c234 c244).basisBracket i j)

private lemma t24_br01 (c143 c144 c234 c244 : K) : t24Br c143 c144 c234 c244 0 1 := by
  dsimp only [t24Br]; rw [t24_col0, t24_col1]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c12
  rw [type4Struct_c12, t24_col2]
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply, neg_div]

private lemma t24_br02 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    t24Br c143 c144 c234 c244 0 2 := by
  dsimp only [t24Br]; rw [t24_col0, t24_col2]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c13
  rw [type4Struct_c13, t24_col3]
  refine fin4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [StructConst4.bracket_apply, type2Struct_c13, type2Struct_c23, stdVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h2, hc144]; ring)

private lemma t24_br03 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    t24Br c143 c144 c234 c244 0 3 := by
  have h8 := eight_ne_zero h2; dsimp only [t24Br]; rw [t24_col0, t24_col3]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c14
  refine fin4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      type2Struct_c12, type2Struct_c13, type2Struct_c14, type2Struct_c23, type2Struct_c24,
      type4Struct_c14, stdVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    field_simp [h2, h8, hc144]; ring)

private lemma t24_br12 (c143 c144 c234 c244 : K) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    t24Br c143 c144 c234 c244 1 2 := by
  dsimp only [t24Br]; rw [t24_col1, t24_col2]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c23
  refine fin4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      type2Struct_c13, type4Struct_c23, type2ToType4Matrix_def, stdVec_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hc144, hA]; ring)

private lemma t24_br13 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    t24Br c143 c144 c234 c244 1 3 := by
  have h8 := eight_ne_zero h2; dsimp only [t24Br]; rw [t24_col1, t24_col3]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c24
  refine fin4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      type2Struct_c12, type2Struct_c13, type2Struct_c14, type4Struct_c24, type2ToType4Matrix_def,
      stdVec_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    field_simp [h8, hc144]; ring)

private lemma t24_br23 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    t24Br c143 c144 c234 c244 2 3 := by
  have h4 := four_ne_zero h2; have h8 :=
    eight_ne_zero h2; dsimp only [t24Br]; rw [t24_col2, t24_col3]
  change _ = (type2ToType4Matrix c143 c144 c234 c244).mulVec (t4Of2 c143 c144 c234 c244).c34
  refine fin4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      type2Struct_c13, type2Struct_c23, type2Struct_c34, type4Struct_c34, stdVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h2, h4, h8, hc144]; ring)

/-- Universal Lie algebra isomorphism from any generic `Type2Lie` (`c144 ≠ 0`,
`c144 * c234 - c244 ≠ 0`) to a `Type4Lie` algebra over any field `K` with `(2 : K) ≠ 0`. -/
noncomputable def type2_iso_type4 (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    Type2Lie c143 c144 c234 c244 h2 hc144 ≃ₗ⁅K⁆
      Type4Lie (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1 :=
  (Lie4.equivOfMatrix
    (type4_isJacobi (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
    (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    (type2ToType4Matrix c143 c144 c234 c244)
    (isUnit_det_type2ToType4Matrix c143 c144 c234 c244 h2 hc144 hA)
    (lt_fin4_cases
      (t24_br01 c143 c144 c234 c244) (t24_br02 c143 c144 c234 c244 h2 hc144)
      (t24_br03 c143 c144 c234 c244 h2 hc144) (t24_br12 c143 c144 c234 c244 hc144 hA)
      (t24_br13 c143 c144 c234 c244 h2 hc144) (t24_br23 c143 c144 c234 c244 h2 hc144))).symm

private def type4NormMat (c234 c244 : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of
    ![![1, 1 - c234 / c244, 0, 0], ![0, 1 / c244, 0, 0],
      ![0, 0, 1 / c244, 0], ![0, 0, 0, 1 / c244]]

private lemma type4NormMat_det (c234 c244 : K) (hc244 : c244 ≠ 0) :
    (type4NormMat c234 c244).det = 1 / c244 ^ 3 := by
  rw [Matrix.det_fin_four, type4NormMat]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp [hc244]; ring

private lemma type4NormMat_brackets (c231 c234 c244 : K) (hc244 : c244 ≠ 0)
    (i j : Fin 4) (hij : i < j) :
    (type4Struct c231 c234 c244).bracket ((type4NormMat c234 c244).mulVec (stdVec i))
        ((type4NormMat c234 c244).mulVec (stdVec j)) =
      (type4NormMat c234 c244).mulVec ((type4Struct (c231 / c244 ^ 2) 1 1).basisBracket i j) := by
  have hc0 : (type4NormMat c234 c244).mulVec (stdVec 0) = ![1, 0, 0, 0] := by
    rw [mulVec_stdVec, type4NormMat]; exact fin4_ext rfl rfl rfl rfl
  have hc1 : (type4NormMat c234 c244).mulVec (stdVec 1) = ![1 - c234 / c244, 1 / c244, 0, 0] := by
    rw [mulVec_stdVec, type4NormMat]; exact fin4_ext rfl rfl rfl rfl
  have hc2 : (type4NormMat c234 c244).mulVec (stdVec 2) = ![0, 0, 1 / c244, 0] := by
    rw [mulVec_stdVec, type4NormMat]; exact fin4_ext rfl rfl rfl rfl
  have hc3 : (type4NormMat c234 c244).mulVec (stdVec 3) = ![0, 0, 0, 1 / c244] := by
    rw [mulVec_stdVec, type4NormMat]; exact fin4_ext rfl rfl rfl rfl
  apply lt_fin4_cases (i := i) (j := j) (hij := hij)
  · rw [hc0, hc1]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c12
    rw [type4Struct_c12, hc2]; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply]
  · rw [hc0, hc2]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c13
    rw [type4Struct_c13, hc3]; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply]
  · rw [hc0, hc3]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c14
    refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  · rw [hc1, hc2]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c23
    refine fin4_ext ?_ ?_ ?_ ?_ <;> (
      simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        type4Struct_c13, type4Struct_c23, type4NormMat, stdVec_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hc244]; ring)
  · rw [hc1, hc3]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c24
    refine fin4_ext ?_ ?_ ?_ ?_ <;> (
      simp only [StructConst4.bracket_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        type4Struct_c14, type4Struct_c24, type4NormMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [hc244]; ring)
  · rw [hc2, hc3]; change _ = (type4NormMat c234 c244).mulVec (type4Struct _ 1 1).c34
    refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Rescaling and shifting `y₂` normalizes any `Type4Lie c231 c234 c244` with `c244 ≠ 0` to
`Type4Lie (c231 / c244 ^ 2) 1 1`. -/
noncomputable def type4_normalize_iso (c231 c234 c244 : K) (hc244 : c244 ≠ 0) :
    Type4Lie c231 c234 c244 ≃ₗ⁅K⁆ Type4Lie (c231 / c244 ^ 2) 1 1 :=
  (Lie4.equivOfMatrix (type4_isJacobi (c231 / c244 ^ 2) 1 1) (type4_isJacobi c231 c234 c244)
    (type4NormMat c234 c244)
    (by rw [type4NormMat_det c234 c244 hc244, isUnit_iff_ne_zero]
        exact div_ne_zero one_ne_zero (pow_ne_zero 3 hc244))
    (type4NormMat_brackets c231 c234 c244 hc244)).symm

private def lie4EquivOfEq {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi) (hc₂ : c₂.IsJacobi)
    (h : c₁ = c₂) : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂ :=
  { toFun := fun x ↦ ⟨x.val⟩, invFun := fun x ↦ ⟨x.val⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_lie' := by intro _ _; subst h; rfl }

/-- Converse universal isomorphism: every `Type4Lie c231 c234 c244` with `(2 : K) ≠ 0` and
`c244 ≠ 0` is isomorphic to an explicit `Type2Lie` algebra. -/
noncomputable def type4_iso_type2 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc244 : c244 ≠ 0) :
    Type4Lie c231 c234 c244 ≃ₗ⁅K⁆ Type2Lie (-(c231 / c244 ^ 2 + 1) / 4) 1 1 0 h2 one_ne_zero := by
  have h4 := four_ne_zero h2; have hA : (1 : K) * 1 - 0 ≠ 0 := by simp
  have hparam : type4Struct (c231 / c244 ^ 2) 1 1 =
      type4Struct (-((1 : K) ^ 2 + 4 * (-(c231 / c244 ^ 2 + 1) / 4)) / 1 ^ 2)
        (1 / (1 * 1 - 0)) 1 := by congr 1; · field_simp [h4, hc244]; ring
                                  · simp
  exact (type4_normalize_iso c231 c234 c244 hc244).trans ((lie4EquivOfEq _ _ hparam).trans
    (type2_iso_type4 (-(c231 / c244 ^ 2 + 1) / 4) 1 1 0 h2 one_ne_zero hA).symm)

end Type2Type4Isomorphism

section RefutationTheorem41

variable {K : Type*} [Field K]

/-- Case 2 refutation of Theorem 4.1 (`engel-like-w3.tex:1310-1313`) over any field `K` with
`(2 : K) ≠ 0`: every generic `Type2Lie` algebra (`c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`) is
isomorphic to a `Type4Lie` algebra with `c244' ≠ 0` and `c234' ≠ 0`. -/
theorem theorem_4_1_false (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    ∃ c231' c234' c244' : K, c244' ≠ 0 ∧ c234' ≠ 0 ∧
      Nonempty (Type2Lie c143 c144 c234 c244 h2 hc144 ≃ₗ⁅K⁆ Type4Lie c231' c234' c244') :=
  ⟨-(c144 ^ 2 + 4 * c143) / c144 ^ 2, 1 / (c144 * c234 - c244), 1,
    one_ne_zero, div_ne_zero one_ne_zero hA,
    ⟨type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA⟩⟩

private noncomputable def ratT2IsoT4 :
    Type2Lie (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero ≃ₗ⁅ℚ⁆ Type4Lie (-5 : ℚ) 1 1 :=
  (type2_iso_type4 (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero (by norm_num)).trans
    (lie4EquivOfEq _ _ (by congr 1 <;> norm_num))

/-- Concrete Case 2 refutation of Theorem 4.1 over `ℚ`: even when every parameter and generic
denominator of both Type 2 and Type 4 is nonzero, the two families overlap up to isomorphism. -/
theorem theorem_4_1_false_rat :
    ¬ (∀ (c143 c144 c234 c244 : ℚ) (h2 : (2 : ℚ) ≠ 0) (hc144 : c144 ≠ 0),
        c143 ≠ 0 → c234 ≠ 0 → c244 ≠ 0 →
        c144 ^ 2 + 4 * c143 ≠ 0 → c144 * c234 - c244 ≠ 0 →
        ∀ c231' c234' c244' : ℚ, c231' ≠ 0 → c234' ≠ 0 → c244' ≠ 0 →
          IsEmpty (Type2Lie c143 c144 c234 c244 h2 hc144 ≃ₗ⁅ℚ⁆
            Type4Lie c231' c234' c244')) := fun hclaim ↦
  (hclaim 1 1 2 1 (by norm_num) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (-5) 1 1 (by norm_num) (by norm_num) (by norm_num)).false
    ratT2IsoT4

/-- Unconditional non-vacuity witness over `ℚ`: all six Engel-like 4-dimensional Lie algebra
families are simultaneously inhabited at generic nonzero parameters with nonzero denominators,
and `Type2Lie 1 1 2 1 ≃ₗ⁅ℚ⁆ Type4Lie (-5) 1 1`. -/
theorem theorem_4_1_nonvacuity :
    IsEngelLike ℚ (Lie4.canonicalD (type1Struct (1 : ℚ) 1 1 1) (type1_isJacobi 1 1 1 1)) ∧
    IsEngelLike ℚ (Lie4.canonicalD (type2Struct (1 : ℚ) 1 2 1)
      (type2_isJacobi 1 1 2 1 (by norm_num) one_ne_zero)) ∧
    IsEngelLike ℚ (Lie4.canonicalD (type3Struct (1 : ℚ) 1 1 1)
      (type3_isJacobi 1 1 1 1 one_ne_zero)) ∧
    IsEngelLike ℚ (Lie4.canonicalD (type4Struct (-5 : ℚ) 1 1) (type4_isJacobi (-5) 1 1)) ∧
    IsEngelLike ℚ (Lie4.canonicalD (type5Struct (1 : ℚ) 1 1) (type5_isJacobi 1 1 1)) ∧
    IsEngelLike ℚ (Lie4.canonicalD (type6Struct (1 : ℚ) 1 1 1) (type6_isJacobi 1 1 1 1)) ∧
    Nonempty (Type2Lie (1 : ℚ) 1 2 1 (by norm_num) one_ne_zero ≃ₗ⁅ℚ⁆
      Type4Lie (-5 : ℚ) 1 1) :=
  ⟨isEngelLike_type1 1 1 1 1, isEngelLike_type2 1 1 2 1 (by norm_num) one_ne_zero,
    isEngelLike_type3 1 1 1 1 one_ne_zero, isEngelLike_type4 (-5) 1 1,
    isEngelLike_type5 1 1 1, isEngelLike_type6 1 1 1 1, ⟨ratT2IsoT4⟩⟩

end RefutationTheorem41

section InvariantHelpers

variable {K : Type*} [Field K]

private lemma bracket_mem_D1 {L : Type*} [LieRing L] [LieAlgebra K L] (x y : L) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K L 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]; exact LieSubmodule.lie_mem_lie trivial trivial

private lemma bracket_mem_D2 {L : Type*} [LieRing L] [LieAlgebra K L] {x y : L}
    (hx : x ∈ LieAlgebra.derivedSeries K L 1) (hy : y ∈ LieAlgebra.derivedSeries K L 1) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K L 2 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  exact LieSubmodule.lie_mem_lie hx hy

private lemma basisBracket_mem_D1 {c : StructConst4 K} (hc : c.IsJacobi) (i j : Fin 4) :
    (⟨c.basisBracket i j⟩ : Lie4 c hc) ∈ LieAlgebra.derivedSeries K (Lie4 c hc) 1 := by
  have h : (⟨c.basisBracket i j⟩ : Lie4 c hc) = ⁅(⟨stdVec i⟩ : Lie4 c hc), ⟨stdVec j⟩⁆ := by
    ext k; simp [StructConst4.bracket_stdVec]
  rw [h]; exact bracket_mem_D1 _ _

private lemma stdVec_two_mem_D1 {c : StructConst4 K} (hc : c.IsJacobi) (h12 : c.c12 = stdVec 2) :
    (⟨stdVec 2⟩ : Lie4 c hc) ∈ (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K _) := by
  rw [← h12]; exact basisBracket_mem_D1 hc 0 1

private lemma stdVec_three_mem_D1 {c : StructConst4 K} (hc : c.IsJacobi) (h13 : c.c13 = stdVec 3) :
    (⟨stdVec 3⟩ : Lie4 c hc) ∈ (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K _) := by
  rw [← h13]; exact basisBracket_mem_D1 hc 0 2

private lemma c14_mem_D1 {c : StructConst4 K} (hc : c.IsJacobi) :
    (⟨c.c14⟩ : Lie4 c hc) ∈ LieAlgebra.derivedSeries K (Lie4 c hc) 1 := basisBracket_mem_D1 hc 0 3

private lemma c23_mem_D1 {c : StructConst4 K} (hc : c.IsJacobi) :
    (⟨c.c23⟩ : Lie4 c hc) ∈ LieAlgebra.derivedSeries K (Lie4 c hc) 1 := basisBracket_mem_D1 hc 1 2

private lemma D1_le_of_bracket_mem {L : Type*} [LieRing L] [LieAlgebra K L]
    (S : Submodule K L) (hS : ∀ x y : L, ⁅x, y⁆ ∈ S) :
    (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ S := by
  let I : LieIdeal K L := { S with lie_mem := fun {x m} _ ↦ hS x m }
  have h : LieAlgebra.derivedSeries K L 1 ≤ I := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    exact fun x _ y _ ↦ hS x y
  exact h

private lemma finrank_D2_eq_zero_of {L : Type*} [LieRing L] [LieAlgebra K L]
    (P : L → Prop) (hP : ∀ x ∈ LieAlgebra.derivedSeries K L 1, P x)
    (hbr : ∀ x y : L, P x → P y → ⁅x, y⁆ = 0) :
    Module.finrank K (LieAlgebra.derivedSeries K L 2 : Submodule K L) = 0 := by
  have hbot : LieAlgebra.derivedSeries K L 2 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lie_eq_bot_iff]
    exact fun x hx y hy ↦ hbr x y (hP x hx) (hP y hy)
  rw [hbot]; exact finrank_bot K L

private lemma finrank_D2_pos_of {L : Type*} [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    {x y : L} (hx : x ∈ LieAlgebra.derivedSeries K L 1)
    (hy : y ∈ LieAlgebra.derivedSeries K L 1) (hne : ⁅x, y⁆ ≠ 0) :
    1 ≤ Module.finrank K (LieAlgebra.derivedSeries K L 2 : Submodule K L) := by
  have : 0 < Module.finrank K (LieAlgebra.derivedSeries K L 2 : Submodule K L) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨⁅x, y⁆, bracket_mem_D2 hx hy⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
  omega

private def hyperplane {c : StructConst4 K} (hc : c.IsJacobi) (a b : K) :
    Submodule K (Lie4 c hc) where
  carrier := {x : Lie4 c hc | a * x.val 0 + b * x.val 1 = 0}
  add_mem' := fun {x y} hx hy ↦ by
    change a * x.val 0 + b * x.val 1 = 0 at hx; change a * y.val 0 + b * y.val 1 = 0 at hy
    change a * (x.val 0 + y.val 0) + b * (x.val 1 + y.val 1) = 0; linear_combination hx + hy
  zero_mem' := by change a * 0 + b * 0 = 0; ring
  smul_mem' := fun r {x} hx ↦ by
    change a * x.val 0 + b * x.val 1 = 0 at hx
    change a * (r * x.val 0) + b * (r * x.val 1) = 0; linear_combination r * hx

private lemma D1_le_hyperplane {c : StructConst4 K} (hc : c.IsJacobi) (a b : K)
    (h12 : a * c.c12 0 + b * c.c12 1 = 0) (h13 : a * c.c13 0 + b * c.c13 1 = 0)
    (h14 : a * c.c14 0 + b * c.c14 1 = 0) (h23 : a * c.c23 0 + b * c.c23 1 = 0)
    (h24 : a * c.c24 0 + b * c.c24 1 = 0) (h34 : a * c.c34 0 + b * c.c34 1 = 0) :
    (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) ≤ hyperplane hc a b := by
  refine D1_le_of_bracket_mem _ fun x y ↦ ?_
  change a * c.bracket x.val y.val 0 + b * c.bracket x.val y.val 1 = 0
  simp only [StructConst4.bracket_apply]
  linear_combination (x.val 0 * y.val 1 - x.val 1 * y.val 0) * h12 +
    (x.val 0 * y.val 2 - x.val 2 * y.val 0) * h13 + (x.val 0 * y.val 3 - x.val 3 * y.val 0) * h14 +
    (x.val 1 * y.val 2 - x.val 2 * y.val 1) * h23 + (x.val 1 * y.val 3 - x.val 3 * y.val 1) * h24 +
    (x.val 2 * y.val 3 - x.val 3 * y.val 2) * h34

private lemma finrank_D1_eq_three {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) (a b : K) (hab : a ≠ 0 ∨ b ≠ 0)
    (hle : (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) ≤ hyperplane hc a b)
    {w : Fin 4 → K} (hw_mem : (⟨w⟩ : Lie4 c hc) ∈ LieAlgebra.derivedSeries K (Lie4 c hc) 1)
    (hw_ne : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) = 3 := by
  have hlt : hyperplane hc a b < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    rcases hab with ha | hb
    · have hm : (⟨stdVec 0⟩ : Lie4 c hc) ∈ hyperplane hc a b := by rw [htop]; trivial
      change a * stdVec 0 0 + b * stdVec 0 1 = 0 at hm
      simp only [stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hm
      exact ha (by linear_combination hm)
    · have hm : (⟨stdVec 1⟩ : Lie4 c hc) ∈ hyperplane hc a b := by rw [htop]; trivial
      change a * stdVec 1 0 + b * stdVec 1 1 = 0 at hm
      simp only [stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hm
      exact hb (by linear_combination hm)
  have hdim_lt : Module.finrank K (hyperplane hc a b) < 4 := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt; rw [finrank_top,
      Lie4.finrank] at h1; exact h1
  have hupper : Module.finrank K
      (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) ≤ 3 := by
    have := Submodule.finrank_mono hle; omega
  let v : Fin 3 → Lie4 c hc := ![⟨stdVec 2⟩, ⟨stdVec 3⟩, ⟨w⟩]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∀ k : Fin 4, g 0 * stdVec 2 k + g 1 * stdVec 3 k + g 2 * w k = 0 := fun k ↦ by
      simpa [v, Fin.sum_univ_three] using congrArg (fun z : Lie4 c hc ↦ z.val k) hg
    have h0 := hg' 0; have h1 := hg' 1; have h2 := hg' 2; have h3 := hg' 3
    simp only [stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
      zero_add, add_zero] at h0 h1 h2 h3
    have hg2 : g 2 = 0 := hw_ne.elim (fun hw0 ↦ (mul_eq_zero.mp h0).resolve_right hw0)
      (fun hw1 ↦ (mul_eq_zero.mp h1).resolve_right hw1)
    have hg0 : g 0 = 0 := by simpa [hg2] using h2
    have hg1 : g 1 = 0 := by simpa [hg2] using h3
    intro i; match i with | 0 => exact hg0 | 1 => exact hg1 | 2 => exact hg2
  have hsp : Submodule.span K (Set.range v) ≤
      (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact stdVec_two_mem_D1 hc h12
    | 1 => exact stdVec_three_mem_D1 hc h13
    | 2 => exact hw_mem
  have hlower : 3 ≤ Module.finrank K
      (LieAlgebra.derivedSeries K (Lie4 c hc) 1 : Submodule K (Lie4 c hc)) := by
    have hcard : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact hcard ▸ Submodule.finrank_mono hsp
  omega

private lemma adapted_trace_ad {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) (x : Lie4 c hc) :
    LinearMap.trace K (Lie4 c hc) (LieAlgebra.ad K (Lie4 c hc) x) =
      x.val 0 * c.c14 3 + x.val 1 * (c.c23 2 + c.c24 3) +
      x.val 2 * (-c.c23 1 + c.c34 3) + x.val 3 * (-c.c14 0 - c.c24 1 - c.c34 2) := by
  rw [Lie4.trace_ad hc x, Fin.sum_univ_four]
  simp only [StructConst4.bracket_apply, h12, h13, stdVec_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

private lemma not_unimod_of_c14_3_ne {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) (h : c.c14 3 ≠ 0) :
    ¬ IsUnimodular K (Lie4 c hc) := by
  rw [isUnimodular_def]; intro hu
  have htr := hu ⟨stdVec 0⟩; rw [adapted_trace_ad hc h12 h13] at htr
  simp only [stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at htr
  exact h (by linear_combination htr)

end InvariantHelpers

section SixFamilyInvariants

variable {K : Type*} [Field K]

/-! ### Type 1 Invariants -/

/-- For every `Type1Lie`, the derived algebra `D¹` has dimension `2` (`span {y₃, y₄}`). -/
theorem finrank_derivedSeries_one_type1 (c143 c144 c234 c244 : K) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type1Lie c143 c144 c234 c244) 1 :
      Submodule K (Type1Lie c143 c144 c234 c244)) = 2 := by
  let L := Type1Lie c143 c144 c234 c244
  let v : Fin 2 → L := ![⟨stdVec 2⟩, ⟨stdVec 3⟩]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg2 := congrArg (fun z : L ↦ z.val 2) hg; have hg3 := congrArg (fun z : L ↦ z.val 3) hg
    dsimp only [L, v] at hg2 hg3
    simp only [Fin.sum_univ_two, Lie4.val_add, Lie4.val_smul, Lie4.val_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at hg2 hg3
    intro i; match i with | 0 => exact hg2 | 1 => exact hg3
  have heq : (LieAlgebra.derivedSeries K L 1 : Submodule K L) = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · refine D1_le_of_bracket_mem _ fun x y ↦ ?_
      have hdec : ⁅x, y⁆ = (⁅x, y⁆.val 2) • (⟨stdVec 2⟩ : L) + (⁅x, y⁆.val 3) • (⟨stdVec 3⟩ : L) :=
        by dsimp only [L] at x y ⊢; exact lie4_ext (by simp [StructConst4.bracket_apply])
             (by simp [StructConst4.bracket_apply]) (by simp) (by simp)
      rw [hdec]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      match i with
      | 0 => exact stdVec_two_mem_D1 _ (type1Struct_c12 _ _ _ _)
      | 1 => exact stdVec_three_mem_D1 _ (type1Struct_c13 _ _ _ _)
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

/-- For every `Type1Lie`, the second derived ideal `D²` is trivial (`finrank = 0`). -/
theorem finrank_derivedSeries_two_type1 (c143 c144 c234 c244 : K) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type1Lie c143 c144 c234 c244) 2 :
      Submodule K (Type1Lie c143 c144 c234 c244)) = 0 := by
  let L := Type1Lie c143 c144 c234 c244
  have h0 := D1_le_hyperplane (type1_isJacobi c143 c144 c234 c244) 1 0
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have h1 := D1_le_hyperplane (type1_isJacobi c143 c144 c234 c244) 0 1
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine finrank_D2_eq_zero_of (fun x : L ↦ x.val 0 = 0 ∧ x.val 1 = 0)
    (fun x hx ↦ ⟨by simpa [hyperplane] using h0 hx, by simpa [hyperplane] using h1 hx⟩) ?_
  rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
  refine lie4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply, hx0, hx1, hy0, hy1]

/-- `Type1Lie` is non-unimodular whenever `c144 + 2 * c244 - c144 * c234 ≠ 0`
(since `tr(ad(y₁ + y₂)) = c144 + 2 * c244 - c144 * c234`). -/
theorem not_isUnimodular_type1 (c143 c144 c234 c244 : K)
    (h : c144 + 2 * c244 - c144 * c234 ≠ 0) : ¬ IsUnimodular K (Type1Lie c143 c144 c234 c244) := by
  rw [isUnimodular_def]; intro hu; have htr := hu ⟨![1, 1, 0, 0]⟩
  rw [adapted_trace_ad _ (type1Struct_c12 _ _ _ _) (type1Struct_c13 _ _ _ _)] at htr
  simp only [type1Struct_c14, type1Struct_c23, type1Struct_c24, type1Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons] at htr
  exact h (by linear_combination htr)

/-! ### Type 4 Invariants -/

/-- For `Type4Lie` with `c231 ≠ 0`, the derived algebra `D¹` has dimension `3`. -/
theorem finrank_derivedSeries_one_type4 (c231 c234 c244 : K) (hc231 : c231 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type4Lie c231 c234 c244) 1 :
      Submodule K (Type4Lie c231 c234 c244)) = 3 :=
  finrank_D1_eq_three _ (type4Struct_c12 _ _ _) (type4Struct_c13 _ _ _) 0 1 (Or.inr one_ne_zero)
    (D1_le_hyperplane _ 0 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (c23_mem_D1 _) (Or.inl (by simpa using hc231))

/-- For `Type4Lie` with `c231 ≠ 0`, the second derived ideal `D²` has dimension `1`
(`span {y₄}`). -/
theorem finrank_derivedSeries_two_type4 (c231 c234 c244 : K) (hc231 : c231 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type4Lie c231 c234 c244) 2 :
      Submodule K (Type4Lie c231 c234 c244)) = 1 := by
  let L := Type4Lie c231 c234 c244
  have hD1_le := D1_le_hyperplane (type4_isJacobi c231 c234 c244) 0 1
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  let S : Submodule K L := Submodule.span K {(⟨stdVec 3⟩ : L)}
  let I : LieIdeal K L := { S with
    lie_mem := fun {x m} hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨a, rfl⟩
      have hbr : ⁅x, a • (⟨stdVec 3⟩ : L)⁆ = (a * (x.val 1 * c244)) • (⟨stdVec 3⟩ : L) := by
        dsimp only [L] at x ⊢; refine lie4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply]
      rw [hbr]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl) }
  have hD2_eq : (LieAlgebra.derivedSeries K L 2 : Submodule K L) = S := by
    apply le_antisymm
    · have h : LieAlgebra.derivedSeries K L 2 ≤ I := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieSubmodule.lie_le_iff]
        intro x hx y hy
        have hx1 : x.val 1 = 0 := by simpa [hyperplane] using hD1_le hx
        have hy1 : y.val 1 = 0 := by simpa [hyperplane] using hD1_le hy
        have hbr : ⁅x, y⁆ = (x.val 0 * y.val 2 - x.val 2 * y.val 0) • (⟨stdVec 3⟩ : L) := by
          dsimp only [L] at x y hx1 hy1 ⊢
          refine lie4_ext ?_ ?_ ?_ ?_ <;> simp [StructConst4.bracket_apply, hx1, hy1]
        change ⁅x, y⁆ ∈ S; rw [hbr]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact h
    · rw [Submodule.span_singleton_le_iff_mem]
      have he3_eq : (⟨stdVec 3⟩ : L) =
          c231⁻¹ • ⁅(⟨(type4Struct c231 c234 c244).c23⟩ : L), ⟨stdVec 2⟩⁆ := by
        refine lie4_ext ?_ ?_ ?_ ?_ <;> (
          simp only [Lie4.val_smul, Lie4.val_lie, Pi.smul_apply, smul_eq_mul,
            StructConst4.bracket_apply, type4Struct_c12, type4Struct_c13, type4Struct_c14,
            type4Struct_c23, type4Struct_c24, type4Struct_c34, stdVec_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
            Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          field_simp [hc231]; ring)
      rw [he3_eq]
      exact (LieAlgebra.derivedSeries K L 2).smul_mem c231⁻¹
        (bracket_mem_D2 (basisBracket_mem_D1 _ 1 2) (stdVec_two_mem_D1 _ (type4Struct_c12 _ _ _)))
  rw [hD2_eq, finrank_span_singleton]
  intro h0; have h1 := congrArg (fun z : L ↦ z.val 3) h0; simp at h1

/-- `Type4Lie` is non-unimodular whenever `(2 : K) ≠ 0` and `c244 ≠ 0`
(since `tr(ad y₂) = 2 * c244 ≠ 0`). -/
theorem not_isUnimodular_type4 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc244 : c244 ≠ 0) :
    ¬ IsUnimodular K (Type4Lie c231 c234 c244) := by
  rw [isUnimodular_def]; intro hu; have htr := hu ⟨stdVec 1⟩
  rw [adapted_trace_ad _ (type4Struct_c12 _ _ _) (type4Struct_c13 _ _ _)] at htr
  simp only [type4Struct_c23, type4Struct_c24, stdVec_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
    ↓reduceIte] at htr
  exact mul_ne_zero h2 hc244 (by linear_combination htr)

/-! ### Type 2 Invariants -/

/-- For `Type2Lie` with `(2 : K) ≠ 0`, `c144 ≠ 0`, and `c144 ^ 2 + 4 * c143 ≠ 0`, the derived
algebra `D¹` has dimension `3`. -/
theorem finrank_derivedSeries_one_type2 (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type2Lie c143 c144 c234 c244 h2 hc144) 1 :
      Submodule K (Type2Lie c143 c144 c234 c244 h2 hc144)) = 3 := by
  have h8 := eight_ne_zero h2; let B : K := c144 * c234 - 2 * c244
  have hle : (LieAlgebra.derivedSeries K (Type2Lie c143 c144 c234 c244 h2 hc144) 1 :
      Submodule K (Type2Lie c143 c144 c234 c244 h2 hc144)) ≤
      hyperplane (type2_isJacobi c143 c144 c234 c244 h2 hc144) c144 (-B) := by
    refine D1_le_hyperplane _ c144 (-B) (by simp) (by simp) ?_ ?_ ?_ ?_
    all_goals
      simp only [type2Struct_c14, type2Struct_c23, type2Struct_c24, type2Struct_c34,
        Matrix.cons_val_zero, Matrix.cons_val_one, B]; field_simp [h2, h8, hc144]; ring
  have hc14_1 : (type2Struct c143 c144 c234 c244).c14 1 ≠ 0 := by
    simp only [type2Struct_c14, Matrix.cons_val_one]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hc144) h8
  exact finrank_D1_eq_three _ (type2Struct_c12 _ _ _ _) (type2Struct_c13 _ _ _ _)
    c144 (-B) (Or.inl hc144) hle (basisBracket_mem_D1 _ 0 3) (Or.inr hc14_1)

/-- For generic `Type2Lie` (`c144 ^ 2 + 4 * c143 ≠ 0` and `c144 * c234 - c244 ≠ 0`), the second
derived ideal `D²` has dimension `1` (by isomorphism with `Type4Lie`). -/
theorem finrank_derivedSeries_two_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type2Lie c143 c144 c234 c244 h2 hc144) 2 :
      Submodule K (Type2Lie c143 c144 c234 c244 h2 hc144)) = 1 := by
  rw [finrank_derivedSeries_eq K (type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA) 2]
  exact finrank_derivedSeries_two_type4 _ _ _
    (div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero 2 hc144))

/-- Corollary: `finrank D² ≥ 1` for generic `Type2Lie`. -/
theorem finrank_derivedSeries_two_type2_pos (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    1 ≤ Module.finrank K (LieAlgebra.derivedSeries K (Type2Lie c143 c144 c234 c244 h2 hc144) 2 :
      Submodule K (Type2Lie c143 c144 c234 c244 h2 hc144)) := by
  rw [finrank_derivedSeries_two_type2 c143 c144 c234 c244 h2 hc144 hD hA]

/-- Every `Type2Lie` is non-unimodular (`tr(ad y₁) = c144 ≠ 0`). -/
theorem not_isUnimodular_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) :
    ¬ IsUnimodular K (Type2Lie c143 c144 c234 c244 h2 hc144) :=
  not_unimod_of_c14_3_ne _ (type2Struct_c12 _ _ _ _) (type2Struct_c13 _ _ _ _)
    (by simpa [type2Struct_c14] using hc144)

/-! ### Type 3 Invariants -/

private lemma type3_D1_le (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    (LieAlgebra.derivedSeries K (Type3Lie c142 c143 c144 c244 hc144) 1 :
      Submodule K (Type3Lie c142 c143 c144 c244 hc144)) ≤
      hyperplane (type3_isJacobi c142 c143 c144 c244 hc144) c144 c244 := by
  refine D1_le_hyperplane _ c144 c244 (by simp) (by simp) ?_ (by simp) ?_ (by simp)
  all_goals
    simp only [type3Struct_c14, type3Struct_c24, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc144]; ring

/-- For `Type3Lie` with `c144 ≠ 0` and `c142 ≠ 0`, the derived algebra `D¹` has dimension `3`. -/
theorem finrank_derivedSeries_one_type3 (c142 c143 c144 c244 : K)
    (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type3Lie c142 c143 c144 c244 hc144) 1 :
      Submodule K (Type3Lie c142 c143 c144 c244 hc144)) = 3 :=
  finrank_D1_eq_three _ (type3Struct_c12 _ _ _ _) (type3Struct_c13 _ _ _ _)
    c144 c244 (Or.inl hc144) (type3_D1_le c142 c143 c144 c244 hc144)
    (c14_mem_D1 _) (Or.inr (by simpa using hc142))

/-- For every `Type3Lie`, the derived algebra `D¹` is abelian (`finrank D² = 0`). -/
theorem finrank_derivedSeries_two_type3 (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type3Lie c142 c143 c144 c244 hc144) 2 :
      Submodule K (Type3Lie c142 c143 c144 c244 hc144)) = 0 := by
  let L := Type3Lie c142 c143 c144 c244 hc144
  refine finrank_D2_eq_zero_of (fun x : L ↦ c144 * x.val 0 + c244 * x.val 1 = 0)
    (fun x hx ↦ type3_D1_le c142 c143 c144 c244 hc144 hx) ?_
  intro x y hx hy
  have hx0 : x.val 0 = -(c244 / c144) * x.val 1 := by field_simp [hc144]; linear_combination hx
  have hy0 : y.val 0 = -(c244 / c144) * y.val 1 := by field_simp [hc144]; linear_combination hy
  refine lie4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [Lie4.val_lie, Lie4.val_zero, Pi.zero_apply, StructConst4.bracket_apply,
      type3Struct_c12, type3Struct_c13, type3Struct_c14, type3Struct_c23, type3Struct_c24,
      type3Struct_c34, stdVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hx0, hy0]; field_simp [hc144]; ring)

/-- Every `Type3Lie` is non-unimodular (`tr(ad y₁) = c144 ≠ 0`). -/
theorem not_isUnimodular_type3 (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    ¬ IsUnimodular K (Type3Lie c142 c143 c144 c244 hc144) :=
  not_unimod_of_c14_3_ne _ (type3Struct_c12 _ _ _ _) (type3Struct_c13 _ _ _ _)
    (by simpa [type3Struct_c14] using hc144)

/-! ### Type 5 Invariants -/

private lemma type5_D1_le (c142 c143 c234 : K) :
    (LieAlgebra.derivedSeries K (Type5Lie c142 c143 c234) 1 :
      Submodule K (Type5Lie c142 c143 c234)) ≤
        hyperplane (type5_isJacobi c142 c143 c234) 1 c234 := by
  refine D1_le_hyperplane _ 1 c234 (by simp) (by simp) ?_ (by simp) ?_ (by simp)
  all_goals
    simp only [type5Struct_c14, type5Struct_c24, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- For `Type5Lie` with `c142 ≠ 0`, the derived algebra `D¹` has dimension `3`. -/
theorem finrank_derivedSeries_one_type5 (c142 c143 c234 : K) (hc142 : c142 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type5Lie c142 c143 c234) 1 :
      Submodule K (Type5Lie c142 c143 c234)) = 3 :=
  finrank_D1_eq_three _ (type5Struct_c12 _ _ _) (type5Struct_c13 _ _ _)
    1 c234 (Or.inl one_ne_zero) (type5_D1_le c142 c143 c234)
    (c14_mem_D1 _) (Or.inr (by simpa using hc142))

/-- For every `Type5Lie`, the derived algebra `D¹` is abelian (`finrank D² = 0`). -/
theorem finrank_derivedSeries_two_type5 (c142 c143 c234 : K) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type5Lie c142 c143 c234) 2 :
      Submodule K (Type5Lie c142 c143 c234)) = 0 := by
  let L := Type5Lie c142 c143 c234
  refine finrank_D2_eq_zero_of (fun x : L ↦ 1 * x.val 0 + c234 * x.val 1 = 0)
    (fun x hx ↦ type5_D1_le c142 c143 c234 hx) ?_
  intro x y hx hy
  have hx0 : x.val 0 = -c234 * x.val 1 := by linear_combination hx
  have hy0 : y.val 0 = -c234 * y.val 1 := by linear_combination hy
  refine lie4_ext ?_ ?_ ?_ ?_ <;> (
    simp only [Lie4.val_lie, Lie4.val_zero, Pi.zero_apply, StructConst4.bracket_apply,
      type5Struct_c12, type5Struct_c13, type5Struct_c14, type5Struct_c23, type5Struct_c24,
      type5Struct_c34, stdVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hx0, hy0]; ring)

/-- Every `Type5Lie` is unimodular. -/
theorem isUnimodular_type5 (c142 c143 c234 : K) : IsUnimodular K (Type5Lie c142 c143 c234) := by
  rw [isUnimodular_def]; intro x
  rw [adapted_trace_ad _ (type5Struct_c12 _ _ _) (type5Struct_c13 _ _ _)]
  simp only [type5Struct_c14, type5Struct_c23, type5Struct_c24, type5Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]; ring

/-! ### Type 6 Invariants -/

/-- For `Type6Lie` with `c231 ≠ 0 ∨ c344 ≠ 0`, the derived algebra `D¹` has dimension `3`. -/
theorem finrank_derivedSeries_one_type6 (c143 c231 c234 c344 : K) (h : c231 ≠ 0 ∨ c344 ≠ 0) :
    Module.finrank K (LieAlgebra.derivedSeries K (Type6Lie c143 c231 c234 c344) 1 :
      Submodule K (Type6Lie c143 c231 c234 c344)) = 3 := by
  have hle : (LieAlgebra.derivedSeries K (Type6Lie c143 c231 c234 c344) 1 :
      Submodule K (Type6Lie c143 c231 c234 c344)) ≤
      hyperplane (type6_isJacobi c143 c231 c234 c344) c344 (-c231) := by
    refine D1_le_hyperplane _ c344 (-c231) (by simp) (by simp) (by simp) ?_ (by simp) ?_
    all_goals
      simp only [type6Struct_c23, type6Struct_c34, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  exact finrank_D1_eq_three _ (type6Struct_c12 _ _ _ _) (type6Struct_c13 _ _ _ _) c344 (-c231)
    (h.elim (fun h1 ↦ Or.inr (neg_ne_zero.mpr h1)) Or.inl) hle (c23_mem_D1 _) (by simpa using h)

/-- For `Type6Lie` with `c231 ≠ 0 ∨ c344 ≠ 0`, the second derived ideal `D²` is nontrivial
(`finrank D² ≥ 1`). -/
theorem finrank_derivedSeries_two_type6_pos (c143 c231 c234 c344 : K) (h : c231 ≠ 0 ∨ c344 ≠ 0) :
    1 ≤ Module.finrank K (LieAlgebra.derivedSeries K (Type6Lie c143 c231 c234 c344) 2 :
      Submodule K (Type6Lie c143 c231 c234 c344)) := by
  let L := Type6Lie c143 c231 c234 c344
  have he2 : (⟨stdVec 2⟩ : L) ∈ LieAlgebra.derivedSeries K L 1 :=
    stdVec_two_mem_D1 _ (type6Struct_c12 _ _ _ _)
  rcases h with hc231 | hc344
  · have hc23 : (⟨(type6Struct c143 c231 c234 c344).c23⟩ : L) ∈ LieAlgebra.derivedSeries K L 1 :=
      basisBracket_mem_D1 _ 1 2
    refine finrank_D2_pos_of hc23 he2 ?_
    intro h0; have h3 := congrArg (fun z : L ↦ z.val 3) h0
    simp only [Lie4.val_lie, Lie4.val_zero, Pi.zero_apply, StructConst4.bracket_apply,
      type6Struct_c12, type6Struct_c13, type6Struct_c14, type6Struct_c23, type6Struct_c24,
      type6Struct_c34, stdVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] at h3
    exact hc231 (by linear_combination h3)
  · refine finrank_D2_pos_of he2 (stdVec_three_mem_D1 _ (type6Struct_c13 _ _ _ _)) ?_
    intro h0; have h3 := congrArg (fun z : L ↦ z.val 3) h0
    simp only [Lie4.val_lie, Lie4.val_zero, Pi.zero_apply, StructConst4.bracket_apply,
      type6Struct_c12, type6Struct_c13, type6Struct_c14, type6Struct_c23, type6Struct_c24,
      type6Struct_c34, stdVec_apply, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at h3
    exact hc344 (by linear_combination h3)

/-- Every `Type6Lie` is unimodular. -/
theorem isUnimodular_type6 (c143 c231 c234 c344 : K) :
    IsUnimodular K (Type6Lie c143 c231 c234 c344) := by
  rw [isUnimodular_def]; intro x
  rw [adapted_trace_ad _ (type6Struct_c12 _ _ _ _) (type6Struct_c13 _ _ _ _)]
  simp only [type6Struct_c14, type6Struct_c23, type6Struct_c24, type6Struct_c34,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]; ring

end SixFamilyInvariants

section FiveClassClassification

variable {K : Type*} [Field K]

private lemma isEmpty_of_D_ne {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] (n : ℕ)
    (h : Module.finrank K (LieAlgebra.derivedSeries K L₁ n : Submodule K L₁) ≠
      Module.finrank K (LieAlgebra.derivedSeries K L₂ n : Submodule K L₂)) :
    IsEmpty (L₁ ≃ₗ⁅K⁆ L₂) := ⟨fun e ↦ h (finrank_derivedSeries_eq K e n)⟩

private lemma isEmpty_of_unimod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] (h1 : ¬ IsUnimodular K L₁) (h2 : IsUnimodular K L₂) :
    IsEmpty (L₁ ≃ₗ⁅K⁆ L₂) := ⟨fun e ↦ h1 ((isUnimodular_iff K e).mpr h2)⟩

/-- Sharp 5-class Lie algebra classification of generic 4-dimensional Engel-like adapted families:
while `Type 2` and `Type 4` coincide generically (`type2_iso_type4`, `type4_iso_type2`), the five
classes `{Type 1}`, `{Type 2, Type 4}`, `{Type 3}`, `{Type 5}`, and `{Type 6}` are pairwise
non-isomorphic over every field `K` with `(2 : K) ≠ 0` (covering all 10 class pairs, with both
`Type 2` and `Type 4` explicitly separated from the other four classes). -/
theorem five_classes_pairwise_nonisomorphic (h2 : (2 : K) ≠ 0)
    (a143 a144 a234 a244 : K)
    (b143 b144 b234 b244 : K) (hb144 : b144 ≠ 0)
    (hbD : b144 ^ 2 + 4 * b143 ≠ 0) (hbA : b144 * b234 - b244 ≠ 0)
    (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0)
    (d231 d234 d244 : K) (hd231 : d231 ≠ 0) (hd244 : d244 ≠ 0)
    (e142 e143 e234 : K) (he142 : e142 ≠ 0)
    (f143 f231 f234 f344 : K) (hf : f231 ≠ 0 ∨ f344 ≠ 0) :
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type2Lie b143 b144 b234 b244 h2 hb144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type4Lie d231 d234 d244) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type3Lie c142 c143 c144 c244 hc144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type3Lie c142 c143 c144 c244 hc144) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type3Lie c142 c143 c144 c244 hc144) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type5Lie e142 e143 e234 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) := by
  have hD1_1 := finrank_derivedSeries_one_type1 a143 a144 a234 a244
  have hD1_2 := finrank_derivedSeries_one_type2 b143 b144 b234 b244 h2 hb144 hbD
  have hD1_3 := finrank_derivedSeries_one_type3 c142 c143 c144 c244 hc144 hc142
  have hD1_4 := finrank_derivedSeries_one_type4 d231 d234 d244 hd231
  have hD1_5 := finrank_derivedSeries_one_type5 e142 e143 e234 he142
  have hD1_6 := finrank_derivedSeries_one_type6 f143 f231 f234 f344 hf
  have hD2_2 := finrank_derivedSeries_two_type2 b143 b144 b234 b244 h2 hb144 hbD hbA
  have hD2_3 := finrank_derivedSeries_two_type3 c142 c143 c144 c244 hc144
  have hD2_4 := finrank_derivedSeries_two_type4 d231 d234 d244 hd231
  have hD2_5 := finrank_derivedSeries_two_type5 e142 e143 e234
  have hD2_6 := finrank_derivedSeries_two_type6_pos f143 f231 f234 f344 hf
  have hU_2 := not_isUnimodular_type2 b143 b144 b234 b244 h2 hb144
  have hU_3 := not_isUnimodular_type3 c142 c143 c144 c244 hc144
  have hU_4 := not_isUnimodular_type4 d231 d234 d244 h2 hd244
  exact ⟨isEmpty_of_D_ne 1 (by omega), isEmpty_of_D_ne 1 (by omega),
    isEmpty_of_D_ne 1 (by omega), isEmpty_of_D_ne 1 (by omega), isEmpty_of_D_ne 1 (by omega),
    isEmpty_of_D_ne 2 (by omega), isEmpty_of_unimod hU_2 (isUnimodular_type5 _ _ _),
    isEmpty_of_unimod hU_2 (isUnimodular_type6 _ _ _ _), isEmpty_of_D_ne 2 (by omega),
    isEmpty_of_unimod hU_4 (isUnimodular_type5 _ _ _),
    isEmpty_of_unimod hU_4 (isUnimodular_type6 _ _ _ _),
    isEmpty_of_unimod hU_3 (isUnimodular_type5 _ _ _),
    isEmpty_of_unimod hU_3 (isUnimodular_type6 _ _ _ _), isEmpty_of_D_ne 2 (by omega)⟩

end FiveClassClassification

end Papers.arxiv_2212_14495
