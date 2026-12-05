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

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.Complementarity.ColumnAdequate
public import Papers.arxiv_2203_08582.Preliminaries

/-!
# Column Adequate and Weak Column Adequate Tensors: Hierarchy, Inheritance, and Invariance

Formalization of column adequate tensors, weak column adequate tensors, structural inclusions
(`P`-tensor, column sufficient, positive semidefinite, `P₀`-tensor, and weak `P₀`-tensor
relations), principal sub-tensor inheritance, diagonal scaling invariance, permutation congruence
invariance, and concrete separation examples from A. Dutta, R. Deb, and A. K. Das, *On some
properties of ω-uniqueness in tensor complementarity problem* (`arXiv:2203.08582v1`), Section 3
(up to Subsection 3.1), proved under standard Lean axioms.

## Main declarations

* **Column adequate tensors and structural bridges (`CubicTensor`)**:
  `CubicTensor.IsColAdequate`, `CubicTensor.isColAdequate_def`, `CubicTensor.isColAdequate_iff`,
  `CubicTensor.isColAdequate_two_iff`, `CubicTensor.IsPTensor.isColAdequate`,
  `CubicTensor.isColAdequate_iff_signReversed_subset_ker`,
  `CubicTensor.IsColAdequate.isColSufficient`.
* **Column adequate witness tensors (`CubicTensor`)**:
  `CubicTensor.colAdequateNonPNonPsdTensor`,
  `CubicTensor.isColAdequate_colAdequateNonPNonPsdTensor`,
  `CubicTensor.not_isPTensor_colAdequateNonPNonPsdTensor`,
  `CubicTensor.not_isPosSemidef_colAdequateNonPNonPsdTensor`,
  `CubicTensor.pos_mul_vecContract_colAdequateNonPNonPsdTensor_three_halves`,
  `CubicTensor.nonSymmPsdColAdequateTensor`,
  `CubicTensor.not_isSymmetric_nonSymmPsdColAdequateTensor`,
  `CubicTensor.isPosSemidef_nonSymmPsdColAdequateTensor`,
  `CubicTensor.isColAdequate_nonSymmPsdColAdequateTensor`,
  `CubicTensor.not_isColAdequate_colSufficientNonAdequateTensor`,
  `CubicTensor.exists_isColSufficient_not_isColAdequate`.
* **Principal sub-tensor inheritance and matrix-tensor invariances (`CubicTensor`)**:
  `CubicTensor.IsColAdequate.principalSubtensor`,
  `CubicTensor.isColAdequate_biMatMul_diagonal_iff`,
  `CubicTensor.isColAdequate_biMatMul_permMatrix_iff`,
  `CubicTensor.isColAdequate_biMatMul_of_isPermutationMatrix_iff`.
* **`P₀`-tensor inclusion and non-adequate `P₀` witness (`CubicTensor`)**:
  `CubicTensor.IsColAdequate.isP0Tensor`, `CubicTensor.IsPosSemidef.isP0Tensor`,
  `CubicTensor.p0NonColAdequateTensor`, `CubicTensor.not_isSymmetric_p0NonColAdequateTensor`,
  `CubicTensor.isPosSemidef_p0NonColAdequateTensor`,
  `CubicTensor.isP0Tensor_p0NonColAdequateTensor`,
  `CubicTensor.not_isColAdequate_p0NonColAdequateTensor`,
  `CubicTensor.exists_isP0Tensor_not_isColAdequate`.
* **Weak column adequate tensors (`CubicTensor`)**:
  `CubicTensor.IsWeakColAdequate`, `CubicTensor.isWeakColAdequate_def`,
  `CubicTensor.isWeakColAdequate_iff`, `CubicTensor.weakColAdequateNonAdequateTensor`,
  `CubicTensor.isWeakColAdequate_weakColAdequateNonAdequateTensor`,
  `CubicTensor.not_isColAdequate_weakColAdequateNonAdequateTensor`,
  `CubicTensor.exists_isWeakColAdequate_not_isColAdequate`,
  `CubicTensor.isWeakColAdequate_iff_isColAdequate_of_even`,
  `CubicTensor.IsWeakColAdequate.isWeakP0Tensor`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 3 (`Main results`, `document.tex`, lines 278–556):
  - Definition 3.1 (`document.tex`, lines 278–280): `CubicTensor.IsColAdequate`,
    `CubicTensor.isColAdequate_two_iff`.
  - Remark 3.1 (`document.tex`, lines 282–285): `CubicTensor.IsPTensor.isColAdequate`.
  - Example 3.1 (`document.tex`, lines 287–336): `CubicTensor.colAdequateNonPNonPsdTensor`,
    `CubicTensor.isColAdequate_colAdequateNonPNonPsdTensor`,
    `CubicTensor.not_isPTensor_colAdequateNonPNonPsdTensor`,
    `CubicTensor.not_isPosSemidef_colAdequateNonPNonPsdTensor`,
    `CubicTensor.pos_mul_vecContract_colAdequateNonPNonPsdTensor_three_halves`.
  - Example 3.2 (`document.tex`, lines 338–359): `CubicTensor.nonSymmPsdColAdequateTensor`,
    `CubicTensor.not_isSymmetric_nonSymmPsdColAdequateTensor`,
    `CubicTensor.isPosSemidef_nonSymmPsdColAdequateTensor`,
    `CubicTensor.isColAdequate_nonSymmPsdColAdequateTensor`.
  - Remark 3.2 (`document.tex`, lines 361–363):
    `CubicTensor.isColAdequate_iff_signReversed_subset_ker`.
  - Theorem 3.1 (`document.tex`, lines 365–370): `CubicTensor.IsColAdequate.isColSufficient`.
  - Remark 3.3 and Example 3.3 (`document.tex`, lines 372–398):
    `CubicTensor.not_isColAdequate_colSufficientNonAdequateTensor`,
    `CubicTensor.exists_isColSufficient_not_isColAdequate` (with
    `CubicTensor.colSufficientNonAdequateTensor` from `Preliminaries`).
  - Theorem 3.2 (`document.tex`, lines 402–420): `CubicTensor.IsColAdequate.principalSubtensor`.
  - Theorem 3.3 (`document.tex`, lines 422–451):
    `CubicTensor.isColAdequate_biMatMul_diagonal_iff`.
  - Theorem 3.4 (`document.tex`, lines 455–481):
    `CubicTensor.isColAdequate_biMatMul_permMatrix_iff`,
    `CubicTensor.isColAdequate_biMatMul_of_isPermutationMatrix_iff` (using
    `Matrix.IsPermutationMatrix` from `PaperLib.LinearAlgebra.Matrix.NonnegCyclic`).
  - Theorem 3.5 (`document.tex`, lines 485–494): `CubicTensor.IsColAdequate.isP0Tensor` (alongside
    `CubicTensor.IsColSufficient.isP0Tensor` in `Preliminaries`).
  - Remark 3.4 and Example 3.4 (`document.tex`, lines 496–521):
    `CubicTensor.IsPosSemidef.isP0Tensor`, `CubicTensor.p0NonColAdequateTensor`,
    `CubicTensor.not_isSymmetric_p0NonColAdequateTensor`,
    `CubicTensor.isPosSemidef_p0NonColAdequateTensor`,
    `CubicTensor.isP0Tensor_p0NonColAdequateTensor`,
    `CubicTensor.not_isColAdequate_p0NonColAdequateTensor`,
    `CubicTensor.exists_isP0Tensor_not_isColAdequate`.
  - Definition 3.2 (`document.tex`, lines 524–526): `CubicTensor.IsWeakColAdequate`.
  - Example 3.5 (`document.tex`, lines 528–542):
    `CubicTensor.weakColAdequateNonAdequateTensor`,
    `CubicTensor.isWeakColAdequate_weakColAdequateNonAdequateTensor`,
    `CubicTensor.not_isColAdequate_weakColAdequateNonAdequateTensor`,
    `CubicTensor.exists_isWeakColAdequate_not_isColAdequate`.
  - Remark 3.5 (`document.tex`, lines 544–546):
    `CubicTensor.isWeakColAdequate_iff_isColAdequate_of_even`.
  - Theorem 3.6 (`document.tex`, lines 547–556): `CubicTensor.IsWeakColAdequate.isWeakP0Tensor`.

## Formalization Notes

* `arXiv:2203.08582v1`, Section 3, Example 3.1 (`document.tex`, lines 332–335): Both claimed
  conclusions — that the tensor `colAdequateNonPNonPsdTensor` is neither a `P`-tensor nor a
  positive semidefinite tensor — hold. However, the single vector `x = (1, -1.5)^T` cited there
  only witnesses failure of positive semidefiniteness (`A x^4 = -23 / 8 < 0`) while satisfying
  `x_1 (A x^3)_1 = 1 / 2 > 0`; failure of the `P`-tensor property is witnessed instead by any
  nonzero vector in the hyperplane `2 x_1 + x_2 = 0` such as `x = (1, -2)^T`, for which `A x^3 = 0`
  (`CubicTensor.not_isPTensor_colAdequateNonPNonPsdTensor`).
-/

@[expose] public section

open scoped Matrix
open CubicTensor Complementarity

namespace Papers.arxiv_2203_08582

namespace CubicTensor

/-! ### Private contraction helpers on low-order dimension-2 tensors -/

section Helpers

private lemma vec3_eq_iff {α : Type*} (a₁ b₁ c₁ a₂ b₂ c₂ : α) :
    (![a₁, b₁, c₁] : Fin 3 → α) = ![a₂, b₂, c₂] ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

private lemma vec4_eq_iff {α : Type*} (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    (![a₁, b₁, c₁, d₁] : Fin 4 → α) = ![a₂, b₂, c₂, d₂] ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rfl

private lemma vecContract_succ_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor (m + 1) n R) (x : Fin n → R) (i : Fin n) :
    A.vecContract x i = ∑ t : Fin m → Fin n, A (Fin.cons i t) * ∏ k : Fin m, x (t k) := by
  rw [vecContract_apply_of_pos (Nat.succ_pos m),
    ← Hypermatrix.contract_apply_of_pos (Nat.succ_pos m), Hypermatrix.contract_apply_succ]

private lemma vecContract_three_two_apply (A : CubicTensor 3 2 ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    A.vecContract x i = ∑ b : Fin 2, ∑ c : Fin 2, A ![i, b, c] * (x b * x c) := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun t ↦ (t 0, t 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [vecContract_succ_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hcons : Fin.cons i (e (b, c)) = ![i, b, c] := funext fun k ↦ by fin_cases k <;> rfl
  have hprod : (∏ k : Fin 2, x (e (b, c) k)) = x b * x c := by simp [e, Fin.prod_univ_two]
  rw [hcons, hprod]

private lemma vecContract_four_two_apply (A : CubicTensor 4 2 ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    A.vecContract x i =
      ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, A ![i, b, c, d] * (x b * x c * x d) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun t ↦ (t 0, t 1, t 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun t ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [vecContract_succ_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hcons : Fin.cons i (e (b, c, d)) = ![i, b, c, d] := funext fun k ↦ by fin_cases k <;> rfl
  have hprod : (∏ k : Fin 3, x (e (b, c, d) k)) = x b * x c * x d := by
    simp [e, Fin.prod_univ_three, mul_assoc]
  rw [hcons, hprod]

end Helpers

/-! ### Section 1: Column adequate tensors and basic characterizations -/

section ColumnAdequateBasics

/-- A real cubic tensor `A` is **column adequate** if whenever `x i * A.vecContract x i ≤ 0` for
every coordinate `i : Fin n`, we have `A.vecContract x = 0`. -/
def IsColAdequate {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0

theorem isColAdequate_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsColAdequate A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0 := Iff.rfl

@[simp, grind =]
theorem isColAdequate_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsColAdequate A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → A.vecContract x = 0 := Iff.rfl

/-- An order-`2` real cubic tensor is column adequate if and only if its associated matrix
`A.toMatrix` is column adequate. -/
theorem isColAdequate_two_iff {n : ℕ} (A : CubicTensor 2 n ℝ) :
    IsColAdequate A ↔ A.toMatrix.IsColAdequate := by
  simp_rw [isColAdequate_iff, Matrix.isColAdequate_iff, vecContract_two_eq_mulVec]

/-- Every `P`-tensor of order `m ≥ 2` is column adequate. -/
theorem IsPTensor.isColAdequate {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsPTensor) : IsColAdequate A := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact vecContract_zero hm A
  · obtain ⟨i, hi⟩ := (isPTensor_iff A).mp hA x hx0
    exact False.elim ((hx i).not_gt hi)

/-- Set-theoretic characterization of column adequacy: every vector whose sign is reversed by
`A.vecContract` belongs to the zero locus `{x | A.vecContract x = 0}`. -/
theorem isColAdequate_iff_signReversed_subset_ker {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsColAdequate A ↔
      {x : Fin n → ℝ | ∀ i, x i * A.vecContract x i ≤ 0} ⊆
        {x : Fin n → ℝ | A.vecContract x = 0} :=
  Iff.rfl

/-- Every column adequate tensor is column sufficient. -/
theorem IsColAdequate.isColSufficient {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsColAdequate A) : IsColSufficient A := by
  rw [isColSufficient_iff]
  intro x hx i
  rw [hA x hx, Pi.zero_apply, mul_zero]

end ColumnAdequateBasics

/-! ### Section 2: Concrete separation examples for column adequate tensors -/

section ColumnAdequateExamples

/-- Order-`4`, dimension-`2` real cubic tensor with nonzero entries `a_{0000} = 2`,
`a_{0001} = 1`, `a_{1011} = 4`, and `a_{1111} = 2`, which is column adequate yet neither a
`P`-tensor nor positive semidefinite. -/
def colAdequateNonPNonPsdTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 2
    else if idx = ![0, 0, 0, 1] then 1
    else if idx = ![1, 0, 1, 1] then 4
    else if idx = ![1, 1, 1, 1] then 2
    else 0

theorem colAdequateNonPNonPsdTensor_def :
    colAdequateNonPNonPsdTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 2
      else if idx = ![0, 0, 0, 1] then 1
      else if idx = ![1, 0, 1, 1] then 4
      else if idx = ![1, 1, 1, 1] then 2
      else 0 := rfl

@[simp, grind =]
theorem colAdequateNonPNonPsdTensor_apply (idx : Fin 4 → Fin 2) :
    colAdequateNonPNonPsdTensor idx =
      if idx = ![0, 0, 0, 0] then 2
      else if idx = ![0, 0, 0, 1] then 1
      else if idx = ![1, 0, 1, 1] then 4
      else if idx = ![1, 1, 1, 1] then 2
      else 0 := rfl

private lemma vecContract_colAdequateNonPNonPsdTensor (x : Fin 2 → ℝ) :
    colAdequateNonPNonPsdTensor.vecContract x =
      ![(2 * x 0 + x 1) * x 0 ^ 2, 2 * (2 * x 0 + x 1) * x 1 ^ 2] := by
  ext i
  rw [vecContract_four_two_apply]
  fin_cases i <;>
    (simp only [Fin.sum_univ_two, colAdequateNonPNonPsdTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num
     ring)

/-- `CubicTensor.colAdequateNonPNonPsdTensor` is column adequate. -/
theorem isColAdequate_colAdequateNonPNonPsdTensor :
    IsColAdequate colAdequateNonPNonPsdTensor := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  rw [vecContract_colAdequateNonPNonPsdTensor] at h0 h1 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  set s : ℝ := 2 * x 0 + x 1
  have hs0 : s * x 0 ^ 3 ≤ 0 := by linarith [show x 0 * (s * x 0 ^ 2) = s * x 0 ^ 3 by ring]
  have hs1 : s * x 1 ^ 3 ≤ 0 := by
    linarith [show x 1 * (2 * s * x 1 ^ 2) = 2 * (s * x 1 ^ 3) by ring]
  have hs_eq : s = 0 := by
    rcases lt_trichotomy s 0 with hneg | hzero | hpos
    · have hx0_nn : 0 ≤ x 0 := by
        by_contra hlt
        push Not at hlt
        have hc : 0 < s * x 0 ^ 3 :=
          mul_pos_of_neg_of_neg hneg ((Odd.pow_neg_iff (by decide : Odd 3)).mpr hlt)
        linarith
      have hx1_nn : 0 ≤ x 1 := by
        by_contra hlt
        push Not at hlt
        have hc : 0 < s * x 1 ^ 3 :=
          mul_pos_of_neg_of_neg hneg ((Odd.pow_neg_iff (by decide : Odd 3)).mpr hlt)
        linarith
      linarith [show s = 2 * x 0 + x 1 from rfl]
    · exact hzero
    · have hx0_np : x 0 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        linarith [mul_pos hpos (pow_pos hgt 3)]
      have hx1_np : x 1 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        linarith [mul_pos hpos (pow_pos hgt 3)]
      linarith [show s = 2 * x 0 + x 1 from rfl]
  ext i
  fin_cases i <;> simp [s, hs_eq] at *

/-- `CubicTensor.colAdequateNonPNonPsdTensor` is not a `P`-tensor. -/
theorem not_isPTensor_colAdequateNonPNonPsdTensor :
    ¬ colAdequateNonPNonPsdTensor.IsPTensor := by
  rw [isPTensor_iff]
  intro hP
  have hne : (![(1 : ℝ), -2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  obtain ⟨i, hi⟩ := hP ![1, -2] hne
  rw [vecContract_colAdequateNonPNonPsdTensor] at hi
  fin_cases i <;> norm_num at hi

/-- `CubicTensor.colAdequateNonPNonPsdTensor` is not positive semidefinite (witnessed at
`![1, -3 / 2]`). -/
theorem not_isPosSemidef_colAdequateNonPNonPsdTensor :
    ¬ IsPosSemidef colAdequateNonPNonPsdTensor := by
  rw [isPosSemidef_iff]
  intro hPsd
  let x : Fin 2 → ℝ := ![1, -3 / 2]
  have hne : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have hnn := hPsd x hne
  rw [← dotProduct_vecContract (by decide : 0 < 4), vecContract_colAdequateNonPNonPsdTensor,
    dotProduct, Fin.sum_univ_two] at hnn
  norm_num [x] at hnn

/-- At `x = ![1, -3 / 2]`, the first coordinate product `x 0 * (A x^3) 0` of
`CubicTensor.colAdequateNonPNonPsdTensor` is strictly positive (`1 / 2 > 0`), so `![1, -3 / 2]`
does not itself witness failure of the `P`-tensor condition at every coordinate. -/
theorem pos_mul_vecContract_colAdequateNonPNonPsdTensor_three_halves :
    0 < (![(1 : ℝ), -3 / 2] : Fin 2 → ℝ) 0 *
      colAdequateNonPNonPsdTensor.vecContract ![1, -3 / 2] 0 := by
  rw [vecContract_colAdequateNonPNonPsdTensor]
  norm_num

/-- Order-`4`, dimension-`2` real cubic tensor with nonzero entries `a_{0000} = 1`,
`a_{0001} = -1`, and `a_{1000} = 1`, which is non-symmetric, positive semidefinite, and column
adequate. -/
def nonSymmPsdColAdequateTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![0, 0, 0, 1] then -1
    else if idx = ![1, 0, 0, 0] then 1
    else 0

theorem nonSymmPsdColAdequateTensor_def :
    nonSymmPsdColAdequateTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 0, 0, 1] then -1
      else if idx = ![1, 0, 0, 0] then 1
      else 0 := rfl

@[simp, grind =]
theorem nonSymmPsdColAdequateTensor_apply (idx : Fin 4 → Fin 2) :
    nonSymmPsdColAdequateTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 0, 0, 1] then -1
      else if idx = ![1, 0, 0, 0] then 1
      else 0 := rfl

private lemma vecContract_nonSymmPsdColAdequateTensor (x : Fin 2 → ℝ) :
    nonSymmPsdColAdequateTensor.vecContract x = ![x 0 ^ 2 * (x 0 - x 1), x 0 ^ 3] := by
  ext i
  rw [vecContract_four_two_apply]
  fin_cases i <;>
    (simp only [Fin.sum_univ_two, nonSymmPsdColAdequateTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num
     ring)

private lemma homogForm_nonSymmPsdColAdequateTensor (x : Fin 2 → ℝ) :
    nonSymmPsdColAdequateTensor.homogForm x = x 0 ^ 4 := by
  rw [← dotProduct_vecContract (by decide : 0 < 4), vecContract_nonSymmPsdColAdequateTensor,
    dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `CubicTensor.nonSymmPsdColAdequateTensor` is not symmetric. -/
theorem not_isSymmetric_nonSymmPsdColAdequateTensor :
    ¬ nonSymmPsdColAdequateTensor.IsSymmetric := by
  rw [isSymmetric_iff]
  intro hSymm
  have heq := hSymm (Equiv.swap (0 : Fin 4) 3) ![0, 0, 0, 1]
  have hcomp : ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Equiv.swap (0 : Fin 4) 3) = ![1, 0, 0, 0] :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [hcomp] at heq
  simp only [nonSymmPsdColAdequateTensor_apply, vec4_eq_iff, Fin.isValue] at heq
  norm_num at heq

/-- `CubicTensor.nonSymmPsdColAdequateTensor` is positive semidefinite. -/
theorem isPosSemidef_nonSymmPsdColAdequateTensor :
    IsPosSemidef nonSymmPsdColAdequateTensor := by
  rw [isPosSemidef_iff]
  intro x _
  rw [homogForm_nonSymmPsdColAdequateTensor]
  positivity

/-- `CubicTensor.nonSymmPsdColAdequateTensor` is column adequate. -/
theorem isColAdequate_nonSymmPsdColAdequateTensor :
    IsColAdequate nonSymmPsdColAdequateTensor := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  rw [vecContract_nonSymmPsdColAdequateTensor] at h0 h1 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hpow4 : x 0 ^ 4 ≤ 0 := by
    linarith [show x 0 * (x 0 ^ 2 * (x 0 - x 1)) + x 1 * x 0 ^ 3 = x 0 ^ 4 by ring]
  have hx0 : x 0 = 0 :=
    (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (le_antisymm hpow4 (by positivity))
  ext i
  fin_cases i <;> simp [hx0]

/-- `CubicTensor.colSufficientNonAdequateTensor` is not column adequate. -/
theorem not_isColAdequate_colSufficientNonAdequateTensor :
    ¬ IsColAdequate colSufficientNonAdequateTensor := by
  intro hA
  obtain ⟨_, _, hsol, _, hne⟩ :=
    isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor
  rw [Complementarity.isTCPSolution_iff] at hsol
  have hle : ∀ i : Fin 2,
      (![(1 : ℝ), 0] : Fin 2 → ℝ) i * colSufficientNonAdequateTensor.vecContract ![1, 0] i ≤ 0 :=
    fun i ↦ by
      have hi := hsol.2.2 i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hi
      exact hi.le
  have hvec0 : colSufficientNonAdequateTensor.vecContract ![1, 0] = 0 := hA ![1, 0] hle
  rw [vecContract_zero (by decide : 2 ≤ 4) colSufficientNonAdequateTensor] at hne
  exact hne hvec0

/-- There exists an order-`4`, dimension-`2` real cubic tensor that is column sufficient yet not
column adequate. -/
theorem exists_isColSufficient_not_isColAdequate :
    ∃ A : CubicTensor 4 2 ℝ, IsColSufficient A ∧ ¬ IsColAdequate A :=
  ⟨colSufficientNonAdequateTensor,
    isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor.1,
    not_isColAdequate_colSufficientNonAdequateTensor⟩

end ColumnAdequateExamples

/-! ### Section 3: Principal sub-tensor inheritance and matrix-tensor invariances -/

section InheritanceAndInvariance

private noncomputable def extendZero {ι κ : Type*} (e : κ → ι) (x : κ → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : ∃ k : κ, e k = i then x h.choose else 0

private lemma extendZero_apply_eq {ι κ : Type*} {e : κ → ι} (he : Function.Injective e)
    (x : κ → ℝ) (k : κ) : extendZero e x (e k) = x k := by
  classical
  have hex : ∃ l : κ, e l = e k := ⟨k, rfl⟩
  simp only [extendZero, hex, ↓reduceDIte]
  exact congrArg x (he hex.choose_spec)

private lemma extendZero_apply_of_not_exists {ι κ : Type*} (e : κ → ι) (x : κ → ℝ) {i : ι}
    (hi : ¬ ∃ k : κ, e k = i) : extendZero e x i = 0 := by
  classical
  simp [extendZero, hi]

private lemma vecContract_extendZero_principalSubtensor {m n : ℕ} (A : CubicTensor m n ℝ)
    (J : Finset (Fin n)) (x : Fin J.card → ℝ) (r : Fin J.card) :
    A.vecContract (extendZero (fun t : Fin J.card ↦ J.orderEmbOfFin rfl t) x)
      (J.orderEmbOfFin rfl r) = (principalSubtensor A J).vecContract x r := by
  let e : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let y : Fin n → ℝ := extendZero (fun t : Fin J.card ↦ e t) x
  have hy_eq : ∀ t : Fin J.card, y (e t) = x t := fun t ↦ extendZero_apply_eq e.injective x t
  have hy_zero : ∀ j : Fin n, (¬ ∃ t : Fin J.card, e t = j) → y j = 0 := fun j hj ↦
    extendZero_apply_of_not_exists (fun t : Fin J.card ↦ e t) x hj
  by_cases hm : 0 < m
  · let k₀ : Fin m := ⟨0, hm⟩
    let s : Finset (Fin m) := Finset.univ.erase k₀
    let embIdx : (Fin m → Fin J.card) → (Fin m → Fin n) := fun idx k ↦ e (idx k)
    have hemb_inj : Function.Injective embIdx := fun idx₁ idx₂ h ↦
      funext fun k ↦ e.injective (congrFun h k)
    change A.vecContract y (e r) = (principalSubtensor A J).vecContract x r
    rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
    have hsub :
        (∑ jdx : Fin m → Fin n,
          if jdx k₀ = e r then A jdx * ∏ k ∈ s, y (jdx k) else 0) =
        ∑ jdx ∈ Finset.univ.image embIdx,
          if jdx k₀ = e r then A jdx * ∏ k ∈ s, y (jdx k) else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun jdx _ hjdx ↦ ?_).symm
      split_ifs with h0
      · have hex_not : ∃ k : Fin m, ¬ ∃ t : Fin J.card, e t = jdx k := by
          by_contra hall
          push Not at hall
          choose idx hidx using hall
          exact hjdx (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, funext hidx⟩)
        obtain ⟨k, hk_not⟩ := hex_not
        have hk_ne : k ≠ k₀ := fun hk0 ↦ hk_not ⟨r, (hk0 ▸ h0).symm⟩
        have hks : k ∈ s := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
        rw [Finset.prod_eq_zero hks (hy_zero (jdx k) hk_not), mul_zero]
      · rfl
    rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcond : (embIdx idx k₀ = e r) ↔ (idx k₀ = r) := e.injective.eq_iff
    have hprod : (∏ k ∈ s, y (embIdx idx k)) = ∏ k ∈ s, x (idx k) :=
      Finset.prod_congr rfl fun k _ ↦ hy_eq (idx k)
    by_cases hr : idx k₀ = r
    · have her : embIdx idx k₀ = e r := hcond.mpr hr
      have hr' : idx ⟨0, hm⟩ = r := hr
      simp only [her, hr', ↓reduceIte, principalSubtensor_apply]
      exact congrArg (A (embIdx idx) * ·) hprod
    · have hner : embIdx idx k₀ ≠ e r := mt hcond.mp hr
      have hr' : idx ⟨0, hm⟩ ≠ r := hr
      simp only [hner, hr', ↓reduceIte]
  · simp [vecContract_apply, hm]

/-- Every principal sub-tensor `principalSubtensor A J` of a column adequate tensor `A` is column
adequate. -/
theorem IsColAdequate.principalSubtensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsColAdequate A) (J : Finset (Fin n)) :
    IsColAdequate (principalSubtensor A J) := by
  intro x hx
  let e : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let y : Fin n → ℝ := extendZero (fun t : Fin J.card ↦ e t) x
  have hy : ∀ i : Fin n, y i * A.vecContract y i ≤ 0 := fun i ↦ by
    by_cases hi : ∃ r : Fin J.card, e r = i
    · obtain ⟨r, rfl⟩ := hi
      rw [show y (e r) = x r from extendZero_apply_eq e.injective x r,
        vecContract_extendZero_principalSubtensor A J x r]
      exact hx r
    · rw [show y i = 0 from extendZero_apply_of_not_exists (fun t : Fin J.card ↦ e t) x hi,
        zero_mul]
  have hAy : A.vecContract y = 0 := hA y hy
  ext r
  rw [Pi.zero_apply, ← vecContract_extendZero_principalSubtensor A J x r, hAy, Pi.zero_apply]

private lemma isColAdequate_biMatMul_diagonal {m n : ℕ} (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsColAdequate A) {p q : Fin n → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    IsColAdequate (biMatMul (Matrix.diagonal p) A (Matrix.diagonal q)) := by
  have hm0 : 0 < m := hm
  intro x hx
  let y : Fin n → ℝ := Matrix.diagonal q *ᵥ x
  have hy : ∀ i : Fin n, y i * A.vecContract y i ≤ 0 := fun i ↦ by
    have hpi : p i ≠ 0 := fun h0 ↦ by
      have := hpq i; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
    have hxi := hx i
    rw [biMatMul_vecContract hm0, Matrix.mulVec_diagonal] at hxi
    have hyi : y i = q i * x i := Matrix.mulVec_diagonal q x i
    have hmul : (p i * p i) * (y i * A.vecContract y i) ≤ 0 := by
      have hid : (p i * p i) * (y i * A.vecContract y i) =
          (p i * q i) * (x i * (p i * A.vecContract y i)) := by rw [hyi]; ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (hpq i).le hxi
    exact nonpos_of_mul_nonpos_right hmul (mul_self_pos.mpr hpi)
  have hAy : A.vecContract y = 0 := hA y hy
  rw [biMatMul_vecContract hm0, hAy, Matrix.mulVec_zero]

/-- Diagonal scaling invariance of column adequacy (`1 ≤ m`): for diagonal matrices
`Matrix.diagonal p` and `Matrix.diagonal q` with `0 < p i * q i` for all `i : Fin n`, `A` is
column adequate if and only if `biMatMul (Matrix.diagonal p) A (Matrix.diagonal q)` is column
adequate. -/
theorem isColAdequate_biMatMul_diagonal_iff {m n : ℕ} (hm : 1 ≤ m) (A : CubicTensor m n ℝ)
    {p q : Fin n → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    IsColAdequate A ↔ IsColAdequate (biMatMul (Matrix.diagonal p) A (Matrix.diagonal q)) := by
  refine ⟨fun hA ↦ isColAdequate_biMatMul_diagonal hm hA hpq, fun hB ↦ ?_⟩
  have hm0 : 0 < m := hm
  have hpq_inv : ∀ i, 0 < (p i)⁻¹ * (q i)⁻¹ := fun i ↦ by
    rw [← mul_inv]; exact inv_pos.mpr (hpq i)
  have hinv := isColAdequate_biMatMul_diagonal hm hB hpq_inv
  have hp_ne : ∀ i, p i ≠ 0 := fun i h0 ↦ by
    have := hpq i; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hq_ne : ∀ i, q i ≠ 0 := fun i h0 ↦ by
    have := hpq i; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hp_mul : Matrix.diagonal (fun i ↦ (p i)⁻¹) * Matrix.diagonal p = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    exact inv_mul_cancel₀ (hp_ne i)
  have hq_mul : Matrix.diagonal q * Matrix.diagonal (fun i ↦ (q i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    exact mul_inv_cancel₀ (hq_ne i)
  rwa [biMatMul_biMatMul hm0, hp_mul, hq_mul, biMatMul_one_one hm0] at hinv

private lemma isColAdequate_biMatMul_permMatrix {m n : ℕ} (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsColAdequate A) (σ : Equiv.Perm (Fin n)) :
    IsColAdequate (biMatMul (σ.permMatrix ℝ)ᵀ A (σ.permMatrix ℝ)) := by
  have hm0 : 0 < m := hm
  intro x hx
  let y : Fin n → ℝ := σ.permMatrix ℝ *ᵥ x
  have hy_apply : ∀ k : Fin n, y k = x (σ k) := fun k ↦ by
    simpa [y] using congrFun (Matrix.permMatrix_mulVec σ (v := x)) k
  have hy : ∀ k : Fin n, y k * A.vecContract y k ≤ 0 := fun k ↦ by
    have hxk := hx (σ k)
    rw [biMatMul_vecContract hm0, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec] at hxk
    simpa [Function.comp_apply, hy_apply k] using hxk
  have hAy : A.vecContract y = 0 := hA y hy
  rw [biMatMul_vecContract hm0, hAy, Matrix.mulVec_zero]

/-- Permutation congruence invariance of column adequacy (`1 ≤ m`): `A` is column adequate if and
only if `biMatMul (σ.permMatrix ℝ)ᵀ A (σ.permMatrix ℝ)` is column adequate. -/
theorem isColAdequate_biMatMul_permMatrix_iff {m n : ℕ} (hm : 1 ≤ m) (A : CubicTensor m n ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsColAdequate A ↔ IsColAdequate (biMatMul (σ.permMatrix ℝ)ᵀ A (σ.permMatrix ℝ)) := by
  refine ⟨fun hA ↦ isColAdequate_biMatMul_permMatrix hm hA σ, fun hB ↦ ?_⟩
  have hm0 : 0 < m := hm
  have hinv := isColAdequate_biMatMul_permMatrix hm hB σ⁻¹
  have hleft : ((σ⁻¹).permMatrix ℝ)ᵀ * (σ.permMatrix ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
      inv_inv, inv_mul_cancel, Matrix.permMatrix_one]
  have hright : σ.permMatrix ℝ * (σ⁻¹).permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  rwa [biMatMul_biMatMul hm0, hleft, hright, biMatMul_one_one hm0] at hinv

/-- For any permutation matrix `P : Matrix (Fin n) (Fin n) ℝ` and `1 ≤ m`, `A` is column adequate
if and only if `biMatMul Pᵀ A P` is column adequate. -/
theorem isColAdequate_biMatMul_of_isPermutationMatrix_iff {m n : ℕ} (hm : 1 ≤ m)
    (A : CubicTensor m n ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsPermutationMatrix) :
    IsColAdequate A ↔ (IsColAdequate (biMatMul Pᵀ A P)) := by
  obtain ⟨σ, rfl⟩ := hP
  exact isColAdequate_biMatMul_permMatrix_iff hm A σ

end InheritanceAndInvariance

/-! ### Section 4: Inclusion in `P₀`-tensors and counterexample to the converse -/

section P0Inclusion

/-- Every column adequate tensor is a `P₀`-tensor. -/
theorem IsColAdequate.isP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsColAdequate A) :
    IsP0Tensor A :=
  hA.isColSufficient.isP0Tensor

/-- Every positive semidefinite real cubic tensor is a `P₀`-tensor. -/
theorem IsPosSemidef.isP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsPosSemidef A) :
    IsP0Tensor A := by
  rw [isP0Tensor_iff]
  intro x hx
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  by_cases hm : 0 < m
  · by_contra hno
    push Not at hno
    have hle : ∀ i : Fin n, x i * A.vecContract x i ≤ 0 := fun i ↦ by
      by_cases hxi : x i = 0
      · simp [hxi]
      · exact (hno i hxi).le
    have hlt₀ : x i₀ * A.vecContract x i₀ < 0 := hno i₀ hi₀
    have hsum_neg : A.homogForm x < 0 := by
      rw [← dotProduct_vecContract hm, dotProduct,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ x i * A.vecContract x i) (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀, x i * A.vecContract x i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hle i
      linarith
    exact hsum_neg.not_ge ((isPosSemidef_iff A).mp hA x hx)
  · exact ⟨i₀, hi₀, by simp [vecContract_apply, hm]⟩

/-- Order-`4`, dimension-`2` real cubic tensor with nonzero entries `a_{0000} = 1`,
`a_{0111} = -1`, and `a_{1110} = 1`, which is non-symmetric, positive semidefinite, and a
`P₀`-tensor, yet fails to be column adequate. -/
def p0NonColAdequateTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![0, 1, 1, 1] then -1
    else if idx = ![1, 1, 1, 0] then 1
    else 0

theorem p0NonColAdequateTensor_def :
    p0NonColAdequateTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 1, 1, 0] then 1
      else 0 := rfl

@[simp, grind =]
theorem p0NonColAdequateTensor_apply (idx : Fin 4 → Fin 2) :
    p0NonColAdequateTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 1, 1, 0] then 1
      else 0 := rfl

private lemma vecContract_p0NonColAdequateTensor (x : Fin 2 → ℝ) :
    p0NonColAdequateTensor.vecContract x = ![x 0 ^ 3 - x 1 ^ 3, x 0 * x 1 ^ 2] := by
  ext i
  rw [vecContract_four_two_apply]
  fin_cases i <;>
    (simp only [Fin.sum_univ_two, p0NonColAdequateTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num
     ring)

private lemma homogForm_p0NonColAdequateTensor (x : Fin 2 → ℝ) :
    p0NonColAdequateTensor.homogForm x = x 0 ^ 4 := by
  rw [← dotProduct_vecContract (by decide : 0 < 4), vecContract_p0NonColAdequateTensor,
    dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `CubicTensor.p0NonColAdequateTensor` is not symmetric. -/
theorem not_isSymmetric_p0NonColAdequateTensor :
    ¬ p0NonColAdequateTensor.IsSymmetric := by
  rw [isSymmetric_iff]
  intro hSymm
  have heq := hSymm (Equiv.swap (0 : Fin 4) 3) ![0, 1, 1, 1]
  have hcomp : ((![0, 1, 1, 1] : Fin 4 → Fin 2) ∘ Equiv.swap (0 : Fin 4) 3) = ![1, 1, 1, 0] :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [hcomp] at heq
  simp only [p0NonColAdequateTensor_apply, vec4_eq_iff, Fin.isValue] at heq
  norm_num at heq

/-- `CubicTensor.p0NonColAdequateTensor` is positive semidefinite. -/
theorem isPosSemidef_p0NonColAdequateTensor :
    IsPosSemidef p0NonColAdequateTensor := by
  rw [isPosSemidef_iff]
  intro x _
  rw [homogForm_p0NonColAdequateTensor]
  positivity

/-- `CubicTensor.p0NonColAdequateTensor` is a `P₀`-tensor. -/
theorem isP0Tensor_p0NonColAdequateTensor :
    IsP0Tensor p0NonColAdequateTensor :=
  isPosSemidef_p0NonColAdequateTensor.isP0Tensor

/-- `CubicTensor.p0NonColAdequateTensor` is not column adequate. -/
theorem not_isColAdequate_p0NonColAdequateTensor :
    ¬ IsColAdequate p0NonColAdequateTensor := by
  intro hA
  have hx : ∀ i : Fin 2,
      (![(0 : ℝ), 1] : Fin 2 → ℝ) i * p0NonColAdequateTensor.vecContract ![0, 1] i ≤ 0 := by
    intro i
    rw [vecContract_p0NonColAdequateTensor]
    fin_cases i <;> norm_num
  have h0 := congrFun (hA ![0, 1] hx) 0
  rw [vecContract_p0NonColAdequateTensor] at h0
  norm_num at h0

/-- There exists an order-`4`, dimension-`2` real cubic tensor that is a `P₀`-tensor yet not
column adequate. -/
theorem exists_isP0Tensor_not_isColAdequate :
    ∃ A : CubicTensor 4 2 ℝ, IsP0Tensor A ∧ ¬ IsColAdequate A :=
  ⟨p0NonColAdequateTensor, isP0Tensor_p0NonColAdequateTensor,
    not_isColAdequate_p0NonColAdequateTensor⟩

end P0Inclusion

/-! ### Section 5: Weak column adequate tensors -/

section WeakColumnAdequate

/-- A real cubic tensor `A` is **weak column adequate** if whenever
`x i ^ (m - 1) * A.vecContract x i ≤ 0` for every coordinate `i : Fin n`, we have
`A.vecContract x = 0`. -/
def IsWeakColAdequate {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ^ (m - 1) * A.vecContract x i ≤ 0) → A.vecContract x = 0

theorem isWeakColAdequate_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakColAdequate A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ^ (m - 1) * A.vecContract x i ≤ 0) → A.vecContract x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isWeakColAdequate_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakColAdequate A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ^ (m - 1) * A.vecContract x i ≤ 0) → A.vecContract x = 0 :=
  Iff.rfl

/-- Order-`3`, dimension-`2` real cubic tensor with single nonzero entry `a_{000} = 1`, which is
weak column adequate yet fails to be column adequate. -/
def weakColAdequateNonAdequateTensor : CubicTensor 3 2 ℝ :=
  fun idx ↦ if idx = ![0, 0, 0] then 1 else 0

theorem weakColAdequateNonAdequateTensor_def :
    weakColAdequateNonAdequateTensor = fun idx ↦ if idx = ![0, 0, 0] then 1 else 0 := rfl

@[simp, grind =]
theorem weakColAdequateNonAdequateTensor_apply (idx : Fin 3 → Fin 2) :
    weakColAdequateNonAdequateTensor idx = if idx = ![0, 0, 0] then 1 else 0 := rfl

private lemma vecContract_weakColAdequateNonAdequateTensor (x : Fin 2 → ℝ) :
    weakColAdequateNonAdequateTensor.vecContract x = ![x 0 ^ 2, 0] := by
  ext i
  rw [vecContract_three_two_apply]
  fin_cases i
  · simp only [Fin.sum_univ_two, weakColAdequateNonAdequateTensor_apply, vec3_eq_iff, Fin.isValue]
    norm_num
    ring
  · simp only [Fin.sum_univ_two, weakColAdequateNonAdequateTensor_apply, vec3_eq_iff, Fin.isValue]
    norm_num

/-- `CubicTensor.weakColAdequateNonAdequateTensor` is weak column adequate. -/
theorem isWeakColAdequate_weakColAdequateNonAdequateTensor :
    IsWeakColAdequate weakColAdequateNonAdequateTensor := by
  intro x hx
  have h0 := hx 0
  rw [vecContract_weakColAdequateNonAdequateTensor] at h0 ⊢
  simp only [Nat.reduceSub, Matrix.cons_val_zero] at h0
  have hpow4 : x 0 ^ 4 ≤ 0 := by linarith [show x 0 ^ 2 * x 0 ^ 2 = x 0 ^ 4 by ring]
  have hx0 : x 0 = 0 :=
    (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (le_antisymm hpow4 (by positivity))
  ext i
  fin_cases i <;> simp [hx0]

/-- `CubicTensor.weakColAdequateNonAdequateTensor` is not column adequate (witnessed at
`![-1, 0]`). -/
theorem not_isColAdequate_weakColAdequateNonAdequateTensor :
    ¬ IsColAdequate weakColAdequateNonAdequateTensor := by
  intro hA
  have hx : ∀ i : Fin 2,
      (![(-1 : ℝ), 0] : Fin 2 → ℝ) i *
        weakColAdequateNonAdequateTensor.vecContract ![-1, 0] i ≤ 0 := by
    intro i
    rw [vecContract_weakColAdequateNonAdequateTensor]
    fin_cases i <;> norm_num
  have h0 := congrFun (hA ![-1, 0] hx) 0
  rw [vecContract_weakColAdequateNonAdequateTensor] at h0
  norm_num at h0

/-- There exists an order-`3`, dimension-`2` real cubic tensor that is weak column adequate yet
not column adequate. -/
theorem exists_isWeakColAdequate_not_isColAdequate :
    ∃ A : CubicTensor 3 2 ℝ, IsWeakColAdequate A ∧ ¬ IsColAdequate A :=
  ⟨weakColAdequateNonAdequateTensor, isWeakColAdequate_weakColAdequateNonAdequateTensor,
    not_isColAdequate_weakColAdequateNonAdequateTensor⟩

/-- For even order `m ≥ 2`, weak column adequate tensors and column adequate tensors coincide. -/
theorem isWeakColAdequate_iff_isColAdequate_of_even {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (A : CubicTensor m n ℝ) : IsWeakColAdequate A ↔ IsColAdequate A := by
  have he2 : Even (m - 2) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have hpow : ∀ a : ℝ, a ^ (m - 1) = a ^ (m - 2) * a := fun a ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + 2 - 1 = (k + 2 - 2) + 1 by omega, pow_succ]
  have hsign : ∀ (x : Fin n → ℝ) (i : Fin n),
      x i ^ (m - 1) * A.vecContract x i ≤ 0 ↔ x i * A.vecContract x i ≤ 0 := fun x i ↦ by
    by_cases hxi : x i = 0
    · simp [hxi, zero_pow (by omega : m - 1 ≠ 0)]
    · obtain ⟨k, hk⟩ := he2
      have hpos : 0 < x i ^ (m - 2) := by
        rw [hk, ← two_mul, pow_mul']
        exact (pow_pos (mul_self_pos.mpr hxi) k).trans_eq (by ring)
      rw [hpow (x i), mul_assoc]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩
  simp_rw [isWeakColAdequate_iff, isColAdequate_iff, hsign]

/-- Every weak column adequate tensor of order `m ≥ 2` is a weak `P₀`-tensor. -/
theorem IsWeakColAdequate.isWeakP0Tensor {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsWeakColAdequate A) : IsWeakP0Tensor A := by
  rw [isWeakP0Tensor_iff]
  intro x hx
  by_cases hall : ∀ i : Fin n, x i ^ (m - 1) * A.vecContract x i ≤ 0
  · have h0 : A.vecContract x = 0 := hA x hall
    have ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hx (funext hnone)
    exact ⟨i, hi, by rw [h0, Pi.zero_apply, mul_zero]⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine ⟨i, fun hxi ↦ ?_, hi.le⟩
    rw [hxi, zero_pow (by omega : m - 1 ≠ 0), zero_mul] at hi
    exact lt_irrefl 0 hi

end WeakColumnAdequate

end CubicTensor

end arxiv_2203_08582

end Papers
