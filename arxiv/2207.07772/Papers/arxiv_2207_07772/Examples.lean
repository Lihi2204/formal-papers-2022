module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, Wen-Wei Lin, Ching-Sung Liu,
"A new modified Newton iteration for computing nonnegative Z-eigenpairs of nonnegative tensors",
arXiv:2207.07772 (v1), https://arxiv.org/abs/2207.07772v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_07772.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Motivating Examples for Modified Projected Newton Iteration on Nonnegative Tensors

Concrete order-`4`, dimension-`2` and order-`3`, dimension-`3` nonnegative real cubic tensor
examples from Section 2 of Guo–Lin–Liu (`arXiv:2207.07772v1`), illustrating two structural
phenomena that motivate the modified projected Newton iteration (MPNI):

1. Componentwise Collatz–Wielandt ratio intervals
   `[minVecRatio (A x^{m-1}) x, maxVecRatio (A x^{m-1}) x]` at positive vectors `x` arbitrarily
   close to a positive `Z₁`-eigenvector need not contain the true `Z₁`-eigenvalue
   (`Papers.arxiv_2207_07772.CubicTensor.example1Tensor`).
2. The bordered Jacobian `zJacobian A x_* λ_*` at a boundary nonnegative `Z₁`-eigenpair
   `(x_*, λ_*)` can be nonsingular even when the leading block `λ_* I - contractJacobian A x_*` is
   singular (`Papers.arxiv_2207_07772.CubicTensor.example2Tensor`).

## Main declarations

* `Papers.arxiv_2207_07772.CubicTensor.finSuccEquivSumUnit`: canonical index equivalence
  `Fin (n + 1) ≃ Fin n ⊕ Unit` aligning bordered `(n + 1) × (n + 1)` matrices with `Fin n ⊕ Unit`
  block matrices.
* `Papers.arxiv_2207_07772.CubicTensor.example1Tensor`,
  `Papers.arxiv_2207_07772.CubicTensor.vecContract_example1Tensor`,
  `Papers.arxiv_2207_07772.CubicTensor.contractJacobian_example1Tensor`: the nonnegative
  nonsymmetric tensor in `ℝ₊^{[4, 2]}` with `A_{0000} = 11/10`, `A_{1111} = 12/10`,
  `A_{0001} = A_{0111} = 1/4`, and its contraction and Jacobian formulas.
* `Papers.arxiv_2207_07772.CubicTensor.example1Poly`,
  `Papers.arxiv_2207_07772.CubicTensor.isNonnegZEigenpair_example1Tensor_iff_of_pos`,
  `Papers.arxiv_2207_07772.CubicTensor.example1Root1`,
  `Papers.arxiv_2207_07772.CubicTensor.example1Root2`,
  `Papers.arxiv_2207_07772.CubicTensor.ncard_nonnegZEigenpairs_example1Tensor`: cubic root
  reduction and proof that `example1Tensor` has `3` nonnegative `Z`-eigenpairs.
* `Papers.arxiv_2207_07772.CubicTensor.example1Eigenvec`,
  `Papers.arxiv_2207_07772.CubicTensor.example1Eigenval`,
  `Papers.arxiv_2207_07772.CubicTensor.isNonnegZEigenpair_example1`,
  `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_example1`: the positive
  `Z₁`-eigenpair near `([0.1874, 0.8126], 0.7923)` with four-digit rounding bounds and nonsingular
  bordered Jacobian.
* `Papers.arxiv_2207_07772.CubicTensor.example1VecA`,
  `Papers.arxiv_2207_07772.CubicTensor.example1VecB`,
  `Papers.arxiv_2207_07772.CubicTensor.example1VecC`,
  `Papers.arxiv_2207_07772.CubicTensor.approx_notMem_ratio_Icc_example1`,
  `Papers.arxiv_2207_07772.CubicTensor.example1Eigenval_notMem_ratio_Icc_example1`: exact
  componentwise ratio bounds, four-digit rounding bounds, and exclusion of both `0.7923` and
  `example1Eigenval` from all three Collatz–Wielandt ratio intervals.
* `Papers.arxiv_2207_07772.CubicTensor.example2Tensor`,
  `Papers.arxiv_2207_07772.CubicTensor.example2Eigenvec`,
  `Papers.arxiv_2207_07772.CubicTensor.isNonnegZEigenpair_example2`,
  `Papers.arxiv_2207_07772.CubicTensor.reindex_zJacobian_example2`,
  `Papers.arxiv_2207_07772.CubicTensor.det_zJacobian_example2`,
  `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_example2`,
  `Papers.arxiv_2207_07772.CubicTensor.det_sub_contractJacobian_example2`,
  `Papers.arxiv_2207_07772.CubicTensor.not_isUnit_det_sub_contractJacobian_example2`: the
  nonnegative nonsymmetric tensor in `ℝ₊^{[3, 3]}` whose eigenpair `([1, 0, 0], 0)` has nonsingular
  bordered Jacobian (`det = 1`) despite singular `λ_* I - T(x_*)` (`det = 0`).

## Source correspondence

* `main.tex` (`arXiv:2207.07772v1`):
  - Section 2 (`main.tex:299-316`) -> `example1Tensor`, `isNonneg_example1Tensor`,
    `not_isSymmetric_example1Tensor`, `vecContract_example1Tensor`,
    `contractJacobian_example1Tensor`, `isNonnegZEigenpair_example1_boundary`, `example1Poly`,
    `isNonnegZEigenpair_example1Tensor_iff_of_pos`, `example1Root1`, `example1Root2`,
    `ncard_nonnegZEigenpairs_example1Tensor`, `example1Eigenvec`, `example1Eigenval`,
    `isNonnegZEigenpair_example1`, `example1Eigenvec_pos`, `abs_example1Eigenvec_zero_sub_lt`,
    `abs_example1Eigenvec_one_sub_lt`, `abs_example1Eigenval_sub_lt`,
    `isUnit_det_zJacobian_example1`, `example1VecA`, `example1VecB`, `example1VecC`,
    `minVecRatio_example1VecA`, `maxVecRatio_example1VecA`, `minVecRatio_example1VecB`,
    `maxVecRatio_example1VecB`, `minVecRatio_example1VecC`, `maxVecRatio_example1VecC`,
    `abs_minVecRatio_example1VecA_sub_lt`, `abs_maxVecRatio_example1VecA_sub_lt`,
    `abs_minVecRatio_example1VecB_sub_lt`, `abs_maxVecRatio_example1VecB_sub_lt`,
    `abs_minVecRatio_example1VecC_sub_lt`, `abs_maxVecRatio_example1VecC_sub_lt`,
    `approx_notMem_ratio_Icc_example1`, `example1Eigenval_notMem_ratio_Icc_example1`
  - Section 2 (`main.tex:320-336`) -> `example2Tensor`, `isNonneg_example2Tensor`,
    `not_isSymmetric_example2Tensor`, `vecContract_example2Tensor`,
    `contractJacobian_example2Tensor`, `example2Eigenvec`, `isNonnegZEigenpair_example2`,
    `sub_contractJacobian_example2`, `zJacobian_example2_eq_fromBlocks`,
    `reindex_zJacobian_example2`, `det_zJacobian_example2`, `isUnit_det_zJacobian_example2`,
    `det_sub_contractJacobian_example2`, `not_isUnit_det_sub_contractJacobian_example2`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07772

open _root_.CubicTensor
open scoped Matrix

namespace CubicTensor

/-! ### Bordered matrix index equivalence and private finite-dimensional helpers -/

/-- Canonical index equivalence `Fin (n + 1) ≃ Fin n ⊕ Unit` sending `Fin.castSucc i` to
`Sum.inl i` and `Fin.last n` to `Sum.inr ()`, identifying `(n + 1) × (n + 1)` matrices with
`Fin n ⊕ Unit` bordered matrices. -/
def finSuccEquivSumUnit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  left_inv k := by refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv s := by rcases s with i | ⟨⟩ <;> simp

theorem finSuccEquivSumUnit_def (n : ℕ) :
    (finSuccEquivSumUnit n : Fin (n + 1) → Fin n ⊕ Unit) =
      Fin.lastCases (Sum.inr ()) Sum.inl := rfl

@[simp, grind =] theorem finSuccEquivSumUnit_castSucc {n : ℕ} (i : Fin n) :
    finSuccEquivSumUnit n (Fin.castSucc i) = Sum.inl i := by simp [finSuccEquivSumUnit]

@[simp, grind =] theorem finSuccEquivSumUnit_last (n : ℕ) :
    finSuccEquivSumUnit n (Fin.last n) = Sum.inr () := by simp [finSuccEquivSumUnit]

@[simp, grind =] theorem finSuccEquivSumUnit_symm_inl {n : ℕ} (i : Fin n) :
    (finSuccEquivSumUnit n).symm (Sum.inl i) = Fin.castSucc i := rfl

@[simp, grind =] theorem finSuccEquivSumUnit_symm_inr (n : ℕ) (u : Unit) :
    (finSuccEquivSumUnit n).symm (Sum.inr u) = Fin.last n := rfl

private lemma sum_fin3 {n : ℕ} (f : (Fin 3 → Fin n) → ℝ) :
    ∑ idx : Fin 3 → Fin n, f idx =
      ∑ i₀ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, f ![i₀, i₁, i₂] := by
  let e : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun idx ↦ (idx 0, idx 1, idx 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma sum_fin4 {n : ℕ} (f : (Fin 4 → Fin n) → ℝ) :
    ∑ idx : Fin 4 → Fin n, f idx =
      ∑ i₀ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, f ![i₀, i₁, i₂, i₃] := by
  let e : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma prod_erase_zero_fin4 (x : Fin 2 → ℝ) (i₀ i₁ i₂ i₃ : Fin 2) :
    (∏ k ∈ Finset.univ.erase (0 : Fin 4), x (![i₀, i₁, i₂, i₃] k)) = x i₁ * x i₂ * x i₃ := by
  rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
  simp [mul_assoc]

private lemma prod_erase_zero_fin3 (x : Fin 3 → ℝ) (i₀ i₁ i₂ : Fin 3) :
    (∏ k ∈ Finset.univ.erase (0 : Fin 3), x (![i₀, i₁, i₂] k)) = x i₁ * x i₂ := by
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
  simp

private lemma vec4_eq_iff {α : Type*} (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : α) :
    (![a₀, a₁, a₂, a₃] : Fin 4 → α) = ![b₀, b₁, b₂, b₃] ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma update_fin2_0 (x : Fin 2 → ℝ) (t : ℝ) :
    Function.update x 0 t = ![t, x 1] := by funext k; fin_cases k <;> simp

private lemma update_fin2_1 (x : Fin 2 → ℝ) (t : ℝ) :
    Function.update x 1 t = ![x 0, t] := by funext k; fin_cases k <;> simp

private lemma update_fin3_0 (x : Fin 3 → ℝ) (t : ℝ) :
    Function.update x 0 t = ![t, x 1, x 2] := by funext k; fin_cases k <;> simp

private lemma update_fin3_1 (x : Fin 3 → ℝ) (t : ℝ) :
    Function.update x 1 t = ![x 0, t, x 2] := by funext k; fin_cases k <;> simp

private lemma update_fin3_2 (x : Fin 3 → ℝ) (t : ℝ) :
    Function.update x 2 t = ![x 0, x 1, t] := by funext k; fin_cases k <;> simp

private lemma minVecRatio_fin2 (w v : Fin 2 → ℝ) :
    minVecRatio w v = min (w 0 / v 0) (w 1 / v 1) := by
  refine le_antisymm (le_min (minVecRatio_le_ratio w v 0) (minVecRatio_le_ratio w v 1)) ?_
  rw [minVecRatio_def]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma maxVecRatio_fin2 (w v : Fin 2 → ℝ) :
    maxVecRatio w v = max (w 0 / v 0) (w 1 / v 1) := by
  refine le_antisymm ?_ (max_le (ratio_le_maxVecRatio w v 0) (ratio_le_maxVecRatio w v 1))
  rw [maxVecRatio_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### Order-4, dimension-2 tensor with excluded Collatz–Wielandt ratio intervals -/

/-- Nonnegative real cubic tensor in `ℝ₊^{[4, 2]}` with nonzero entries `A_{0000} = 11/10`,
`A_{1111} = 12/10`, and `A_{0001} = A_{0111} = 1/4` (`0`-indexed). -/
noncomputable def example1Tensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then (11 : ℝ) / 10
    else if idx = ![1, 1, 1, 1] then (12 : ℝ) / 10
    else if idx = ![0, 0, 0, 1] ∨ idx = ![0, 1, 1, 1] then (1 : ℝ) / 4
    else 0

theorem example1Tensor_def :
    example1Tensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then (11 : ℝ) / 10
      else if idx = ![1, 1, 1, 1] then (12 : ℝ) / 10
      else if idx = ![0, 0, 0, 1] ∨ idx = ![0, 1, 1, 1] then (1 : ℝ) / 4
      else 0 := rfl

@[simp, grind =] theorem example1Tensor_apply (idx : Fin 4 → Fin 2) :
    example1Tensor idx =
      if idx = ![0, 0, 0, 0] then (11 : ℝ) / 10
      else if idx = ![1, 1, 1, 1] then (12 : ℝ) / 10
      else if idx = ![0, 0, 0, 1] ∨ idx = ![0, 1, 1, 1] then (1 : ℝ) / 4
      else 0 := rfl

/-- `example1Tensor` is entrywise nonnegative. -/
theorem isNonneg_example1Tensor : IsNonneg example1Tensor := by
  rw [isNonneg_iff]
  intro idx
  rw [example1Tensor_apply]
  split_ifs <;> norm_num

/-- `example1Tensor` is not symmetric under mode permutations. -/
theorem not_isSymmetric_example1Tensor : ¬ example1Tensor.IsSymmetric := by
  rw [isSymmetric_iff]
  intro hsymm
  have h := hsymm (Equiv.swap (0 : Fin 4) 3) ![0, 0, 0, 1]
  have hcomp : (![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Equiv.swap (0 : Fin 4) 3 = ![1, 0, 0, 0] := by
    funext k; fin_cases k <;> rfl
  rw [hcomp] at h
  simp only [example1Tensor_apply, vec4_eq_iff] at h
  norm_num at h

/-- Explicit polynomial formula for `example1Tensor.vecContract x`. -/
theorem vecContract_example1Tensor (x : Fin 2 → ℝ) :
    example1Tensor.vecContract x =
      ![(11 / 10) * x 0 ^ 3 + (1 / 4) * x 0 ^ 2 * x 1 + (1 / 4) * x 1 ^ 3,
        (12 / 10) * x 1 ^ 3] := by
  funext i
  rw [vecContract_apply_of_pos (by decide : 0 < 4), sum_fin4]
  simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    prod_erase_zero_fin4, example1Tensor_apply, vec4_eq_iff]
  fin_cases i <;> norm_num <;> ring

/-- Explicit `2 × 2` matrix formula for `contractJacobian example1Tensor x`. -/
theorem contractJacobian_example1Tensor (x : Fin 2 → ℝ) :
    contractJacobian example1Tensor x =
      Matrix.of ![![(33 / 10) * x 0 ^ 2 + (1 / 2) * x 0 * x 1,
          (1 / 4) * x 0 ^ 2 + (3 / 4) * x 1 ^ 2],
        ![0, (18 / 5) * x 1 ^ 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · refine (hasDerivAt_vecContract_update example1Tensor x 0 0).unique ?_
    rw [show (fun t : ℝ ↦ example1Tensor.vecContract (Function.update x 0 t) 0) =
        fun t ↦ (11 / 10) * t ^ 3 + ((1 / 4) * x 1) * t ^ 2 + (1 / 4) * x 1 ^ 3 by
      ext t; rw [update_fin2_0, vecContract_example1Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 0)).pow 3).const_mul (11 / 10) |>.add
      (((hasDerivAt_id' (x 0)).pow 2).const_mul ((1 / 4) * x 1)) |>.add
      (hasDerivAt_const (x 0) ((1 / 4) * x 1 ^ 3))).congr_deriv (by ring)
  · refine (hasDerivAt_vecContract_update example1Tensor x 0 1).unique ?_
    rw [show (fun t : ℝ ↦ example1Tensor.vecContract (Function.update x 1 t) 0) =
        fun t ↦ (11 / 10) * x 0 ^ 3 + ((1 / 4) * x 0 ^ 2) * t + (1 / 4) * t ^ 3 by
      ext t; rw [update_fin2_1, vecContract_example1Tensor]; dsimp]
    exact ((hasDerivAt_const (x 1) ((11 / 10) * x 0 ^ 3)).add
      ((hasDerivAt_id' (x 1)).const_mul ((1 / 4) * x 0 ^ 2)) |>.add
      (((hasDerivAt_id' (x 1)).pow 3).const_mul (1 / 4))).congr_deriv (by ring)
  · refine (hasDerivAt_vecContract_update example1Tensor x 1 0).unique ?_
    rw [show (fun t : ℝ ↦ example1Tensor.vecContract (Function.update x 0 t) 1) =
        fun _ ↦ (12 / 10) * x 1 ^ 3 by
      ext t; rw [update_fin2_0, vecContract_example1Tensor]; dsimp]
    exact hasDerivAt_const (x 0) ((12 / 10) * x 1 ^ 3)
  · refine (hasDerivAt_vecContract_update example1Tensor x 1 1).unique ?_
    rw [show (fun t : ℝ ↦ example1Tensor.vecContract (Function.update x 1 t) 1) =
        fun t ↦ (12 / 10) * t ^ 3 by
      ext t; rw [update_fin2_1, vecContract_example1Tensor]; dsimp]
    exact (((hasDerivAt_id' (x 1)).pow 3).const_mul (12 / 10)).congr_deriv (by ring)

/-- The boundary pair `(![1, 0], 11 / 10)` is a nonnegative `Z`-eigenpair of `example1Tensor`. -/
theorem isNonnegZEigenpair_example1_boundary :
    IsNonnegZEigenpair example1Tensor ![1, 0] ((11 : ℝ) / 10) := by
  rw [isNonnegZEigenpair_iff, isZ1Eigenpair_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · funext i
    rw [vecContract_example1Tensor]
    fin_cases i <;> norm_num
  · rw [l1Norm_def, Fin.sum_univ_two]
    norm_num

private lemma eq_boundary_of_isNonnegZEigenpair_example1_snd_zero {x : Fin 2 → ℝ} {lam : ℝ}
    (h : IsNonnegZEigenpair example1Tensor x lam) (hx1 : x 1 = 0) :
    x = ![1, 0] ∧ lam = (11 : ℝ) / 10 := by
  have hx0_nonneg : 0 ≤ x 0 := h.1 0
  have hsum : x 0 + x 1 = 1 := by
    simpa [onesVec_dotProduct, Fin.sum_univ_two] using
      IsNonnegZEigenpair.dotProduct_onesVec_eq_one h
  have hx0 : x 0 = 1 := by linarith
  have hx : x = ![1, 0] := funext fun i ↦ by fin_cases i <;> simp [hx0, hx1]
  have hlam : lam = (11 : ℝ) / 10 := by
    have heq := congrFun h.2.1 0
    rw [vecContract_example1Tensor, hx] at heq
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul] at heq
    linarith
  exact ⟨hx, hlam⟩

/-- Auxiliary cubic polynomial `p(t) = (11/10) t³ + (1/4) t² - (12/10) t + 1/4` whose nonnegative
roots `t = x 0 / x 1` parameterize all nonnegative `Z`-eigenpairs of `example1Tensor` with
`x 1 > 0`. -/
noncomputable def example1Poly (t : ℝ) : ℝ :=
  (11 / 10) * t ^ 3 + (1 / 4) * t ^ 2 - (12 / 10) * t + 1 / 4

theorem example1Poly_def (t : ℝ) :
    example1Poly t = (11 / 10) * t ^ 3 + (1 / 4) * t ^ 2 - (12 / 10) * t + 1 / 4 := rfl

/-- Parameterization of nonnegative `Z`-eigenpairs `(x, λ)` of `example1Tensor` having `x 1 > 0`
by the nonnegative roots of `example1Poly`. -/
theorem isNonnegZEigenpair_example1Tensor_iff_of_pos {x : Fin 2 → ℝ} {lam : ℝ} (hx1 : 0 < x 1) :
    IsNonnegZEigenpair example1Tensor x lam ↔
      ∃ t ≥ 0, example1Poly t = 0 ∧
        x = ![t / (1 + t), 1 / (1 + t)] ∧ lam = (12 / 10) / (1 + t) ^ 2 := by
  constructor
  · intro h
    set t := x 0 / x 1
    have ht_nonneg : 0 ≤ t := div_nonneg (h.1 0) hx1.le
    have h1t_pos : 0 < 1 + t := by linarith
    have hx0_eq : x 0 = t * x 1 := (div_mul_cancel₀ (x 0) hx1.ne').symm
    have hsum : x 0 + x 1 = 1 := by
      simpa [onesVec_dotProduct, Fin.sum_univ_two] using
        IsNonnegZEigenpair.dotProduct_onesVec_eq_one h
    have hx1_eq : x 1 = 1 / (1 + t) := by
      refine (eq_div_iff h1t_pos.ne').mpr ?_
      linarith
    have hx_eq : x = ![t / (1 + t), 1 / (1 + t)] := by
      funext i
      fin_cases i
      · simp [hx0_eq, hx1_eq, div_eq_mul_inv]
      · simp [hx1_eq]
    have heq1 := congrFun h.2.1 1
    rw [vecContract_example1Tensor] at heq1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul] at heq1
    have hlam_x1 : lam = (12 / 10) * x 1 ^ 2 :=
      mul_right_cancel₀ hx1.ne' (by linear_combination heq1.symm)
    have hlam_eq : lam = (12 / 10) / (1 + t) ^ 2 := by
      rw [hlam_x1, hx1_eq, div_pow, one_pow, mul_one_div]
    have heq0 := congrFun h.2.1 0
    rw [vecContract_example1Tensor] at heq0
    simp only [Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at heq0
    have hpoly_mul : x 1 ^ 3 * example1Poly t = 0 := by
      rw [example1Poly_def]
      rw [hx0_eq, hlam_x1] at heq0
      linear_combination heq0
    have hpoly : example1Poly t = 0 :=
      (mul_eq_zero.mp hpoly_mul).resolve_left (pow_ne_zero 3 hx1.ne')
    exact ⟨t, ht_nonneg, hpoly, hx_eq, hlam_eq⟩
  · rintro ⟨t, ht, hpoly, rfl, rfl⟩
    have h1t_pos : 0 < 1 + t := by linarith
    have h1t_ne : 1 + t ≠ 0 := h1t_pos.ne'
    have hx_nonneg : (0 : Fin 2 → ℝ) ≤ ![t / (1 + t), 1 / (1 + t)] := by
      intro i
      fin_cases i
      · exact div_nonneg ht h1t_pos.le
      · exact div_nonneg zero_le_one h1t_pos.le
    rw [isNonnegZEigenpair_iff, isZ1Eigenpair_iff]
    refine ⟨hx_nonneg, ?_, ?_⟩
    · funext i
      rw [vecContract_example1Tensor]
      fin_cases i <;> dsimp
      · rw [example1Poly_def] at hpoly
        field_simp
        linear_combination 40 * hpoly
      · field_simp
    · rw [l1Norm_eq_dotProduct_onesVec_of_nonneg hx_nonneg, onesVec_dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring

private lemma continuous_example1Poly : Continuous example1Poly := by
  unfold example1Poly; fun_prop

private lemma exists_example1Poly_root_of_neg_pos {a b : ℝ} (hab : a < b)
    (ha : example1Poly a < 0) (hb : 0 < example1Poly b) :
    ∃ r ∈ Set.Ioo a b, example1Poly r = 0 := by
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hab.le continuous_example1Poly.continuousOn
    ⟨ha.le, hb.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hr0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_example1Poly_root_of_pos_neg {a b : ℝ} (hab : a < b)
    (ha : 0 < example1Poly a) (hb : example1Poly b < 0) :
    ∃ r ∈ Set.Ioo a b, example1Poly r = 0 := by
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' hab.le continuous_example1Poly.continuousOn
    ⟨hb.le, ha.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hr0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma example1Poly_eq_of_three_roots {r₀ r₁ r₂ t : ℝ} (h0 : example1Poly r₀ = 0)
    (h1 : example1Poly r₁ = 0) (h2 : example1Poly r₂ = 0)
    (h01 : r₀ < r₁) (h12 : r₁ < r₂) (ht : example1Poly t = 0) :
    t = r₀ ∨ t = r₁ ∨ t = r₂ := by
  by_cases ht0 : t = r₀
  · exact Or.inl ht0
  by_cases ht1 : t = r₁
  · exact Or.inr (Or.inl ht1)
  refine Or.inr (Or.inr ?_)
  have hdiv : ∀ {u : ℝ}, example1Poly u = 0 → u ≠ r₀ →
      (11 / 10) * (u ^ 2 + u * r₀ + r₀ ^ 2) + (1 / 4) * (u + r₀) - 12 / 10 = 0 := by
    intro u hu hne
    have hsub : (u - r₀) *
        ((11 / 10) * (u ^ 2 + u * r₀ + r₀ ^ 2) + (1 / 4) * (u + r₀) - 12 / 10) = 0 := by
      rw [example1Poly_def] at hu h0
      linear_combination hu - h0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hdiv2 : ∀ {w : ℝ}, example1Poly w = 0 → w ≠ r₀ → w ≠ r₁ →
      (11 / 10) * (w + r₁ + r₀) + 1 / 4 = 0 := by
    intro w hw hw0 hw1
    have hqw := hdiv hw hw0
    have hqr1 := hdiv h1 h01.ne'
    have hsub : (w - r₁) * ((11 / 10) * (w + r₁ + r₀) + 1 / 4) = 0 := by
      linear_combination hqw - hqr1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hw1)
  have hr2_sum := hdiv2 h2 (h01.trans h12).ne' h12.ne'
  have ht_sum := hdiv2 ht ht0 ht1
  linarith

private lemma exists_neg_root_example1Poly :
    ∃ r₀ ∈ Set.Ioo (-2 : ℝ) (-1), example1Poly r₀ = 0 :=
  exists_example1Poly_root_of_neg_pos (by norm_num) (by norm_num [example1Poly_def])
    (by norm_num [example1Poly_def])

/-- Existence of a positive root of `example1Poly` in `(23066 / 100000, 23067 / 100000)`. -/
theorem exists_root1_tight_example1Poly :
    ∃ t₁ ∈ Set.Ioo (23066 / 100000 : ℝ) (23067 / 100000), example1Poly t₁ = 0 :=
  exists_example1Poly_root_of_pos_neg (by norm_num) (by norm_num [example1Poly_def])
    (by norm_num [example1Poly_def])

/-- Existence of a second positive root of `example1Poly` in `(789 / 1000, 790 / 1000)`. -/
theorem exists_root2_example1Poly :
    ∃ t₂ ∈ Set.Ioo (789 / 1000 : ℝ) (790 / 1000), example1Poly t₂ = 0 :=
  exists_example1Poly_root_of_neg_pos (by norm_num) (by norm_num [example1Poly_def])
    (by norm_num [example1Poly_def])

/-- First positive root `t₁ ∈ (0.23066, 0.23067) ⊂ (0.2306, 0.2307)` of `example1Poly`. -/
noncomputable def example1Root1 : ℝ := exists_root1_tight_example1Poly.choose

theorem example1Root1_def : example1Root1 = exists_root1_tight_example1Poly.choose := rfl

/-- Tight five-digit enclosure `example1Root1 ∈ (23066 / 100000, 23067 / 100000)`. -/
theorem example1Root1_mem_Ioo_tight :
    example1Root1 ∈ Set.Ioo (23066 / 100000 : ℝ) (23067 / 100000) :=
  exists_root1_tight_example1Poly.choose_spec.1

/-- Four-digit enclosure `example1Root1 ∈ (2306 / 10000, 2307 / 10000)`. -/
theorem example1Root1_mem_Ioo :
    example1Root1 ∈ Set.Ioo (2306 / 10000 : ℝ) (2307 / 10000) := by
  have h := example1Root1_mem_Ioo_tight
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `example1Root1` is a root of `example1Poly`. -/
theorem example1Poly_example1Root1 : example1Poly example1Root1 = 0 :=
  exists_root1_tight_example1Poly.choose_spec.2

/-- Second positive root `t₂ ∈ (0.789, 0.790)` of `example1Poly`. -/
noncomputable def example1Root2 : ℝ := exists_root2_example1Poly.choose

theorem example1Root2_def : example1Root2 = exists_root2_example1Poly.choose := rfl

/-- Three-digit enclosure `example1Root2 ∈ (789 / 1000, 790 / 1000)`. -/
theorem example1Root2_mem_Ioo :
    example1Root2 ∈ Set.Ioo (789 / 1000 : ℝ) (790 / 1000) :=
  exists_root2_example1Poly.choose_spec.1

/-- `example1Root2` is a root of `example1Poly`. -/
theorem example1Poly_example1Root2 : example1Poly example1Root2 = 0 :=
  exists_root2_example1Poly.choose_spec.2

/-- Exact characterization of all nonnegative real roots of `example1Poly`: they are
`example1Root1` and `example1Root2`. -/
theorem example1Poly_eq_zero_and_nonneg_iff (t : ℝ) :
    example1Poly t = 0 ∧ 0 ≤ t ↔ t = example1Root1 ∨ t = example1Root2 := by
  have h1 := example1Root1_mem_Ioo
  have h2 := example1Root2_mem_Ioo
  constructor
  · rintro ⟨ht, hnonneg⟩
    obtain ⟨r₀, hr₀_mem, hr₀_zero⟩ := exists_neg_root_example1Poly
    rcases example1Poly_eq_of_three_roots hr₀_zero example1Poly_example1Root1
      example1Poly_example1Root2 (by linarith [hr₀_mem.2, h1.1]) (by linarith [h1.2, h2.1]) ht with
      rfl | rfl | rfl
    · linarith [hr₀_mem.2]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨example1Poly_example1Root1, by linarith [h1.1]⟩
    · exact ⟨example1Poly_example1Root2, by linarith [h2.1]⟩

/-- Positive `Z₁`-eigenvector of `example1Tensor` near `[0.1874, 0.8126]` corresponding to
`example1Root1`. -/
noncomputable def example1Eigenvec : Fin 2 → ℝ :=
  ![example1Root1 / (1 + example1Root1), 1 / (1 + example1Root1)]

theorem example1Eigenvec_def :
    example1Eigenvec = ![example1Root1 / (1 + example1Root1), 1 / (1 + example1Root1)] := rfl

/-- `Z₁`-eigenvalue of `example1Tensor` near `0.7923` corresponding to `example1Eigenvec`. -/
noncomputable def example1Eigenval : ℝ :=
  (12 / 10) / (1 + example1Root1) ^ 2

theorem example1Eigenval_def :
    example1Eigenval = (12 / 10) / (1 + example1Root1) ^ 2 := rfl

/-- Both coordinates of `example1Eigenvec` are strictly positive. -/
theorem example1Eigenvec_pos : ∀ i : Fin 2, 0 < example1Eigenvec i := by
  have ht := example1Root1_mem_Ioo
  intro i
  rw [example1Eigenvec_def]
  fin_cases i
  · exact div_pos (by linarith [ht.1]) (by linarith [ht.1])
  · exact div_pos zero_lt_one (by linarith [ht.1])

/-- `(example1Eigenvec, example1Eigenval)` is a nonnegative `Z`-eigenpair of `example1Tensor`. -/
theorem isNonnegZEigenpair_example1 :
    IsNonnegZEigenpair example1Tensor example1Eigenvec example1Eigenval := by
  rw [isNonnegZEigenpair_example1Tensor_iff_of_pos (example1Eigenvec_pos 1)]
  exact ⟨example1Root1, by linarith [example1Root1_mem_Ioo.1], example1Poly_example1Root1,
    example1Eigenvec_def, example1Eigenval_def⟩

/-- `example1Tensor` has `3` nonnegative `Z`-eigenpairs. -/
theorem ncard_nonnegZEigenpairs_example1Tensor :
    {z : (Fin 2 → ℝ) × ℝ | IsNonnegZEigenpair example1Tensor z.1 z.2}.ncard = 3 := by
  let z₀ : (Fin 2 → ℝ) × ℝ := (![1, 0], (11 : ℝ) / 10)
  let z₁ : (Fin 2 → ℝ) × ℝ := (example1Eigenvec, example1Eigenval)
  let z₂ : (Fin 2 → ℝ) × ℝ :=
    (![example1Root2 / (1 + example1Root2), 1 / (1 + example1Root2)],
      (12 / 10) / (1 + example1Root2) ^ 2)
  have ht1 := example1Root1_mem_Ioo
  have ht2 := example1Root2_mem_Ioo
  have hz₂_eig : IsNonnegZEigenpair example1Tensor z₂.1 z₂.2 := by
    have hz₂_pos : 0 < z₂.1 1 := div_pos zero_lt_one (by linarith [ht2.1])
    rw [isNonnegZEigenpair_example1Tensor_iff_of_pos hz₂_pos]
    exact ⟨example1Root2, by linarith [ht2.1], example1Poly_example1Root2, rfl, rfl⟩
  have hset : {z : (Fin 2 → ℝ) × ℝ | IsNonnegZEigenpair example1Tensor z.1 z.2} =
      {z₀, z₁, z₂} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases eq_or_lt_of_le (h.1 1) with hx1_zero | hx1_pos
      · obtain ⟨hx, hlam⟩ :=
          eq_boundary_of_isNonnegZEigenpair_example1_snd_zero h hx1_zero.symm
        exact Or.inl (Prod.ext hx hlam)
      · obtain ⟨t, ht_nonneg, ht_zero, hx, hlam⟩ :=
          (isNonnegZEigenpair_example1Tensor_iff_of_pos hx1_pos).mp h
        rcases (example1Poly_eq_zero_and_nonneg_iff t).mp ⟨ht_zero, ht_nonneg⟩ with rfl | rfl
        · exact Or.inr (Or.inl (Prod.ext hx hlam))
        · exact Or.inr (Or.inr (Prod.ext hx hlam))
    · rintro (rfl | rfl | rfl)
      · exact isNonnegZEigenpair_example1_boundary
      · exact isNonnegZEigenpair_example1
      · exact hz₂_eig
  have h01 : z₀ ≠ z₁ := fun heq ↦ by
    have h := congrFun (congrArg Prod.fst heq) 1
    linarith [example1Eigenvec_pos 1, show z₀.1 1 = 0 from rfl]
  have h02 : z₀ ≠ z₂ := fun heq ↦ by
    have h := congrFun (congrArg Prod.fst heq) 1
    have hpos : 0 < z₂.1 1 := div_pos zero_lt_one (by linarith [ht2.1])
    linarith [show z₀.1 1 = 0 from rfl]
  have h12 : z₁ ≠ z₂ := fun heq ↦ by
    have h : 1 / (1 + example1Root1) = 1 / (1 + example1Root2) :=
      congrFun (congrArg Prod.fst heq) 1
    have h1_pos : 0 < 1 + example1Root1 := by linarith [ht1.1]
    have h2_pos : 0 < 1 + example1Root2 := by linarith [ht2.1]
    rw [div_eq_div_iff h1_pos.ne' h2_pos.ne'] at h
    linarith [ht1.2, ht2.1]
  rw [hset, Set.ncard_insert_of_notMem (by simp [h01, h02]),
    Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]

/-- Four-digit rounding accuracy `|example1Eigenvec 0 - 0.1874| < 5 × 10⁻⁵`. -/
theorem abs_example1Eigenvec_zero_sub_lt :
    |example1Eigenvec 0 - 1874 / 10000| < 5 / 100000 := by
  have ht := example1Root1_mem_Ioo_tight
  have h1t : 0 < 1 + example1Root1 := by linarith [ht.1]
  rw [example1Eigenvec_def, Matrix.cons_val_zero, abs_sub_lt_iff]
  constructor
  · have hlt : example1Root1 < (18745 / 100000) * (1 + example1Root1) := by linarith [ht.2]
    linarith [(div_lt_iff₀ h1t).mpr hlt]
  · have hgt : (18735 / 100000) * (1 + example1Root1) < example1Root1 := by linarith [ht.1]
    linarith [(lt_div_iff₀ h1t).mpr hgt]

/-- Four-digit rounding accuracy `|example1Eigenvec 1 - 0.8126| < 5 × 10⁻⁵`. -/
theorem abs_example1Eigenvec_one_sub_lt :
    |example1Eigenvec 1 - 8126 / 10000| < 5 / 100000 := by
  have ht := example1Root1_mem_Ioo_tight
  have h1t : 0 < 1 + example1Root1 := by linarith [ht.1]
  rw [example1Eigenvec_def, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_sub_lt_iff]
  constructor
  · have hlt : (1 : ℝ) < (81265 / 100000) * (1 + example1Root1) := by linarith [ht.1]
    linarith [(div_lt_iff₀ h1t).mpr hlt]
  · have hgt : (81255 / 100000) * (1 + example1Root1) < 1 := by linarith [ht.2]
    linarith [(lt_div_iff₀ h1t).mpr hgt]

/-- Four-digit rounding accuracy `|example1Eigenval - 0.7923| < 5 × 10⁻⁵`. -/
theorem abs_example1Eigenval_sub_lt :
    |example1Eigenval - 7923 / 10000| < 5 / 100000 := by
  have ht := example1Root1_mem_Ioo_tight
  have hsq : 0 < (1 + example1Root1) ^ 2 := sq_pos_of_pos (by linarith [ht.1])
  rw [example1Eigenval_def, abs_sub_lt_iff]
  constructor
  · have hlt : (12 / 10 : ℝ) < (79235 / 100000) * (1 + example1Root1) ^ 2 := by
      nlinarith [ht.1]
    linarith [(div_lt_iff₀ hsq).mpr hlt]
  · have hgt : (79225 / 100000 : ℝ) * (1 + example1Root1) ^ 2 < 12 / 10 := by
      nlinarith [ht.1, ht.2]
    linarith [(lt_div_iff₀ hsq).mpr hgt]

/-- The bordered Jacobian `zJacobian example1Tensor example1Eigenvec example1Eigenval` is
nonsingular. -/
theorem isUnit_det_zJacobian_example1 :
    IsUnit (zJacobian example1Tensor example1Eigenvec example1Eigenval).det := by
  rw [isUnit_iff_ne_zero, ← Matrix.det_reindex_self (finSuccEquivSumUnit 2).symm]
  set M := Matrix.reindex (finSuccEquivSumUnit 2).symm (finSuccEquivSumUnit 2).symm
    (zJacobian example1Tensor example1Eigenvec example1Eigenval)
  have h0 : finSuccEquivSumUnit 2 0 = Sum.inl 0 := finSuccEquivSumUnit_castSucc 0
  have h1 : finSuccEquivSumUnit 2 1 = Sum.inl 1 := finSuccEquivSumUnit_castSucc 1
  have h2 : finSuccEquivSumUnit 2 2 = Sum.inr () := finSuccEquivSumUnit_last 2
  have ht := example1Root1_mem_Ioo
  have h1t : 0 < 1 + example1Root1 := by linarith [ht.1]
  have hpoly : (11 / 10) * example1Root1 ^ 3 + (1 / 4) * example1Root1 ^ 2 -
      (12 / 10) * example1Root1 + 1 / 4 = 0 := by
    simpa [example1Poly_def] using example1Poly_example1Root1
  have hident : M.det * (1 + example1Root1) ^ 3 =
      (1 + example1Root1) * ((33 / 10) * example1Root1 ^ 2 + (1 / 2) * example1Root1 - 6 / 5) -
        3 * ((11 / 10) * example1Root1 ^ 3 + (1 / 4) * example1Root1 ^ 2 -
          (12 / 10) * example1Root1 + 1 / 4) := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, h0, h1, h2,
      zJacobian_inl_inl, zJacobian_inl_inr, zJacobian_inr_inl, zJacobian_inr_inr,
      contractJacobian_example1Tensor, example1Eigenvec_def, example1Eigenval_def,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h1t.ne']
    ring
  intro hdet
  rw [hdet, zero_mul, hpoly, mul_zero, sub_zero] at hident
  have hderiv_neg : (33 / 10) * example1Root1 ^ 2 + (1 / 2) * example1Root1 - 6 / 5 < 0 := by
    nlinarith [ht.1, ht.2]
  nlinarith

/-! ### Collatz–Wielandt ratio intervals at three nearby positive vectors -/

/-- First nearby positive vector `[0.19, 0.81]` on the unit `ℓ₁`-simplex. -/
noncomputable def example1VecA : Fin 2 → ℝ := ![(19 : ℝ) / 100, 81 / 100]

theorem example1VecA_def : example1VecA = ![(19 : ℝ) / 100, 81 / 100] := rfl

/-- Second nearby positive vector `[0.187, 0.813]` on the unit `ℓ₁`-simplex. -/
noncomputable def example1VecB : Fin 2 → ℝ := ![(187 : ℝ) / 1000, 813 / 1000]

theorem example1VecB_def : example1VecB = ![(187 : ℝ) / 1000, 813 / 1000] := rfl

/-- Third nearby positive vector `[0.1875, 0.8125]` on the unit `ℓ₁`-simplex. -/
noncomputable def example1VecC : Fin 2 → ℝ := ![(1875 : ℝ) / 10000, 8125 / 10000]

theorem example1VecC_def : example1VecC = ![(1875 : ℝ) / 10000, 8125 / 10000] := rfl

/-- Exact lower ratio `minVecRatio (example1Tensor.vecContract example1VecA) example1VecA`. -/
theorem minVecRatio_example1VecA :
    minVecRatio (example1Tensor.vecContract example1VecA) example1VecA = 738577 / 950000 := by
  rw [minVecRatio_fin2, vecContract_example1Tensor, example1VecA_def]
  norm_num

/-- Exact upper ratio `maxVecRatio (example1Tensor.vecContract example1VecA) example1VecA`. -/
theorem maxVecRatio_example1VecA :
    maxVecRatio (example1Tensor.vecContract example1VecA) example1VecA = 19683 / 25000 := by
  rw [maxVecRatio_fin2, vecContract_example1Tensor, example1VecA_def]
  norm_num

/-- Exact lower ratio `minVecRatio (example1Tensor.vecContract example1VecB) example1VecB`. -/
theorem minVecRatio_example1VecB :
    minVecRatio (example1Tensor.vecContract example1VecB) example1VecB = 1982907 / 2500000 := by
  rw [minVecRatio_fin2, vecContract_example1Tensor, example1VecB_def]
  norm_num

/-- Exact upper ratio `maxVecRatio (example1Tensor.vecContract example1VecB) example1VecB`. -/
theorem maxVecRatio_example1VecB :
    maxVecRatio (example1Tensor.vecContract example1VecB) example1VecB = 743212609 / 935000000 := by
  rw [maxVecRatio_fin2, vecContract_example1Tensor, example1VecB_def]
  norm_num

/-- Exact lower ratio `minVecRatio (example1Tensor.vecContract example1VecC) example1VecC`. -/
theorem minVecRatio_example1VecC :
    minVecRatio (example1Tensor.vecContract example1VecC) example1VecC = 3041 / 3840 := by
  rw [minVecRatio_fin2, vecContract_example1Tensor, example1VecC_def]
  norm_num

/-- Exact upper ratio `maxVecRatio (example1Tensor.vecContract example1VecC) example1VecC`. -/
theorem maxVecRatio_example1VecC :
    maxVecRatio (example1Tensor.vecContract example1VecC) example1VecC = 507 / 640 := by
  rw [maxVecRatio_fin2, vecContract_example1Tensor, example1VecC_def]
  norm_num

/-- Four-digit rounding bound `|minVecRatio ... example1VecA - 0.7774| < 5 × 10⁻⁵`. -/
theorem abs_minVecRatio_example1VecA_sub_lt :
    |minVecRatio (example1Tensor.vecContract example1VecA) example1VecA - 7774 / 10000| <
      5 / 100000 := by
  rw [minVecRatio_example1VecA]; norm_num

/-- Four-digit rounding bound `|maxVecRatio ... example1VecA - 0.7873| < 5 × 10⁻⁵`. -/
theorem abs_maxVecRatio_example1VecA_sub_lt :
    |maxVecRatio (example1Tensor.vecContract example1VecA) example1VecA - 7873 / 10000| <
      5 / 100000 := by
  rw [maxVecRatio_example1VecA]; norm_num

/-- Four-digit rounding bound `|minVecRatio ... example1VecB - 0.7932| < 5 × 10⁻⁵`. -/
theorem abs_minVecRatio_example1VecB_sub_lt :
    |minVecRatio (example1Tensor.vecContract example1VecB) example1VecB - 7932 / 10000| <
      5 / 100000 := by
  rw [minVecRatio_example1VecB]; norm_num

/-- Four-digit rounding bound `|maxVecRatio ... example1VecB - 0.7949| < 5 × 10⁻⁵`. -/
theorem abs_maxVecRatio_example1VecB_sub_lt :
    |maxVecRatio (example1Tensor.vecContract example1VecB) example1VecB - 7949 / 10000| <
      5 / 100000 := by
  rw [maxVecRatio_example1VecB]; norm_num

/-- Four-digit rounding bound `|minVecRatio ... example1VecC - 0.7919| < 5 × 10⁻⁵`. -/
theorem abs_minVecRatio_example1VecC_sub_lt :
    |minVecRatio (example1Tensor.vecContract example1VecC) example1VecC - 7919 / 10000| <
      5 / 100000 := by
  rw [minVecRatio_example1VecC]; norm_num

/-- Four-digit rounding bound `|maxVecRatio ... example1VecC - 0.7922| < 5 × 10⁻⁵`. -/
theorem abs_maxVecRatio_example1VecC_sub_lt :
    |maxVecRatio (example1Tensor.vecContract example1VecC) example1VecC - 7922 / 10000| <
      5 / 100000 := by
  rw [maxVecRatio_example1VecC]; norm_num

/-- The rounded eigenvalue `0.7923` lies outside the Collatz–Wielandt ratio interval
`[minVecRatio (example1Tensor.vecContract x) x, maxVecRatio (example1Tensor.vecContract x) x]`
for every `x ∈ {example1VecA, example1VecB, example1VecC}`. -/
theorem approx_notMem_ratio_Icc_example1 {x : Fin 2 → ℝ}
    (hx : x ∈ ({example1VecA, example1VecB, example1VecC} : Set (Fin 2 → ℝ))) :
    ((7923 : ℝ) / 10000) ∉
      Set.Icc (minVecRatio (example1Tensor.vecContract x) x)
        (maxVecRatio (example1Tensor.vecContract x) x) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [minVecRatio_example1VecA, maxVecRatio_example1VecA, Set.mem_Icc]; norm_num
  · rw [minVecRatio_example1VecB, maxVecRatio_example1VecB, Set.mem_Icc]; norm_num
  · rw [minVecRatio_example1VecC, maxVecRatio_example1VecC, Set.mem_Icc]; norm_num

/-- The exact eigenvalue `example1Eigenval` lies outside the Collatz–Wielandt ratio interval
`[minVecRatio (example1Tensor.vecContract x) x, maxVecRatio (example1Tensor.vecContract x) x]`
for every `x ∈ {example1VecA, example1VecB, example1VecC}`. -/
theorem example1Eigenval_notMem_ratio_Icc_example1 {x : Fin 2 → ℝ}
    (hx : x ∈ ({example1VecA, example1VecB, example1VecC} : Set (Fin 2 → ℝ))) :
    example1Eigenval ∉
      Set.Icc (minVecRatio (example1Tensor.vecContract x) x)
        (maxVecRatio (example1Tensor.vecContract x) x) := by
  have habs := abs_sub_lt_iff.mp abs_example1Eigenval_sub_lt
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [minVecRatio_example1VecA, maxVecRatio_example1VecA, Set.mem_Icc]
    intro hmem; linarith [hmem.2, habs.2]
  · rw [minVecRatio_example1VecB, maxVecRatio_example1VecB, Set.mem_Icc]
    intro hmem; linarith [hmem.1, habs.1]
  · rw [minVecRatio_example1VecC, maxVecRatio_example1VecC, Set.mem_Icc]
    intro hmem; linarith [hmem.2, habs.2]

/-! ### Order-3, dimension-3 tensor with nonsingular bordered Jacobian and singular leading block -/

/-- Nonnegative real cubic tensor in `ℝ₊^{[3, 3]}` with `A_{1 j 2} = A_{2 j 1} = A_{2 j 2} = 1`
for all `j : Fin 3` and `0` elsewhere (`0`-indexed). -/
def example2Tensor : CubicTensor 3 3 ℝ :=
  fun idx ↦ if (idx 0 = 1 ∧ idx 2 = 2) ∨ (idx 0 = 2 ∧ (idx 2 = 1 ∨ idx 2 = 2)) then 1 else 0

theorem example2Tensor_def :
    example2Tensor = fun idx ↦
      if (idx 0 = 1 ∧ idx 2 = 2) ∨ (idx 0 = 2 ∧ (idx 2 = 1 ∨ idx 2 = 2)) then 1 else 0 := rfl

@[simp, grind =] theorem example2Tensor_apply (idx : Fin 3 → Fin 3) :
    example2Tensor idx =
      if (idx 0 = 1 ∧ idx 2 = 2) ∨ (idx 0 = 2 ∧ (idx 2 = 1 ∨ idx 2 = 2)) then 1 else 0 := rfl

/-- `example2Tensor` is entrywise nonnegative. -/
theorem isNonneg_example2Tensor : IsNonneg example2Tensor := by
  rw [isNonneg_iff]
  intro idx
  rw [example2Tensor_apply]
  split_ifs <;> norm_num

/-- `example2Tensor` is not symmetric under mode permutations. -/
theorem not_isSymmetric_example2Tensor : ¬ example2Tensor.IsSymmetric := by
  rw [isSymmetric_iff]
  intro hsymm
  have h := hsymm (Equiv.swap (0 : Fin 3) 1) ![1, 0, 2]
  have hcomp : (![1, 0, 2] : Fin 3 → Fin 3) ∘ Equiv.swap (0 : Fin 3) 1 = ![0, 1, 2] := by
    funext k; fin_cases k <;> rfl
  rw [hcomp] at h
  simp only [example2Tensor_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two] at h
  norm_num at h

/-- Explicit polynomial formula for `example2Tensor.vecContract x`. -/
theorem vecContract_example2Tensor (x : Fin 3 → ℝ) :
    example2Tensor.vecContract x =
      ![0, (x 0 + x 1 + x 2) * x 2, (x 0 + x 1 + x 2) * (x 1 + x 2)] := by
  funext i
  rw [vecContract_apply_of_pos (by decide : 0 < 3), sum_fin3]
  simp only [Fin.zero_eta, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_two, prod_erase_zero_fin3, example2Tensor_apply]
  fin_cases i <;> norm_num <;> ring

/-- Explicit `3 × 3` matrix formula for `contractJacobian example2Tensor x`. -/
theorem contractJacobian_example2Tensor (x : Fin 3 → ℝ) :
    contractJacobian example2Tensor x =
      Matrix.of ![![0, 0, 0],
        ![x 2, x 2, x 0 + x 1 + 2 * x 2],
        ![x 1 + x 2, x 0 + 2 * x 1 + 2 * x 2, x 0 + 2 * x 1 + 2 * x 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · refine (hasDerivAt_vecContract_update example2Tensor x 0 0).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 0 t) 0) = fun _ ↦ 0 by
      ext t; rw [update_fin3_0, vecContract_example2Tensor]; dsimp]
    exact hasDerivAt_const (x 0) (0 : ℝ)
  · refine (hasDerivAt_vecContract_update example2Tensor x 0 1).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 1 t) 0) = fun _ ↦ 0 by
      ext t; rw [update_fin3_1, vecContract_example2Tensor]; dsimp]
    exact hasDerivAt_const (x 1) (0 : ℝ)
  · refine (hasDerivAt_vecContract_update example2Tensor x 0 2).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 2 t) 0) = fun _ ↦ 0 by
      ext t; rw [update_fin3_2, vecContract_example2Tensor]; dsimp]
    exact hasDerivAt_const (x 2) (0 : ℝ)
  · refine (hasDerivAt_vecContract_update example2Tensor x 1 0).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 0 t) 1) =
        fun t ↦ x 2 * t + (x 1 + x 2) * x 2 by
      ext t; rw [update_fin3_0, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 0)).const_mul (x 2)).add
      (hasDerivAt_const (x 0) ((x 1 + x 2) * x 2))).congr_deriv (by ring)
  · refine (hasDerivAt_vecContract_update example2Tensor x 1 1).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 1 t) 1) =
        fun t ↦ x 2 * t + (x 0 + x 2) * x 2 by
      ext t; rw [update_fin3_1, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 1)).const_mul (x 2)).add
      (hasDerivAt_const (x 1) ((x 0 + x 2) * x 2))).congr_deriv (by ring)
  · refine (hasDerivAt_vecContract_update example2Tensor x 1 2).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 2 t) 1) =
        fun t ↦ (x 0 + x 1) * t + t ^ 2 by
      ext t; rw [update_fin3_2, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 2)).const_mul (x 0 + x 1)).add
      ((hasDerivAt_id' (x 2)).pow 2)).congr_deriv (by ring)
  · refine (hasDerivAt_vecContract_update example2Tensor x 2 0).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 0 t) 2) =
        fun t ↦ (x 1 + x 2) * t + (x 1 + x 2) ^ 2 by
      ext t; rw [update_fin3_0, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 0)).const_mul (x 1 + x 2)).add
      (hasDerivAt_const (x 0) ((x 1 + x 2) ^ 2))).congr_deriv (by dsimp; ring)
  · refine (hasDerivAt_vecContract_update example2Tensor x 2 1).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 1 t) 2) =
        fun t ↦ t ^ 2 + (x 0 + 2 * x 2) * t + (x 0 + x 2) * x 2 by
      ext t; rw [update_fin3_1, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 1)).pow 2).add
      ((hasDerivAt_id' (x 1)).const_mul (x 0 + 2 * x 2)) |>.add
      (hasDerivAt_const (x 1) ((x 0 + x 2) * x 2))).congr_deriv (by dsimp; ring)
  · refine (hasDerivAt_vecContract_update example2Tensor x 2 2).unique ?_
    rw [show (fun t : ℝ ↦ example2Tensor.vecContract (Function.update x 2 t) 2) =
        fun t ↦ t ^ 2 + (x 0 + 2 * x 1) * t + (x 0 + x 1) * x 1 by
      ext t; rw [update_fin3_2, vecContract_example2Tensor]; dsimp; ring]
    exact (((hasDerivAt_id' (x 2)).pow 2).add
      ((hasDerivAt_id' (x 2)).const_mul (x 0 + 2 * x 1)) |>.add
      (hasDerivAt_const (x 2) ((x 0 + x 1) * x 1))).congr_deriv (by dsimp; ring)

/-- Boundary nonnegative `Z₁`-eigenvector `![1, 0, 0]` of `example2Tensor` with eigenvalue `0`. -/
def example2Eigenvec : Fin 3 → ℝ := ![1, 0, 0]

theorem example2Eigenvec_def : example2Eigenvec = ![1, 0, 0] := rfl

/-- `(example2Eigenvec, 0)` is a nonnegative `Z`-eigenpair of `example2Tensor`. -/
theorem isNonnegZEigenpair_example2 :
    IsNonnegZEigenpair example2Tensor example2Eigenvec 0 := by
  rw [isNonnegZEigenpair_iff, isZ1Eigenpair_iff, example2Eigenvec_def]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · funext i
    rw [vecContract_example2Tensor]
    fin_cases i <;> norm_num
  · rw [l1Norm_def, Fin.sum_univ_three]
    norm_num

/-- Leading `3 × 3` block `0 • I - contractJacobian example2Tensor example2Eigenvec` at
`(example2Eigenvec, 0)`. -/
theorem sub_contractJacobian_example2 :
    (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        contractJacobian example2Tensor example2Eigenvec =
      Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, -1, -1]] := by
  rw [contractJacobian_example2Tensor, example2Eigenvec_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit block decomposition of `zJacobian example2Tensor example2Eigenvec 0`. -/
theorem zJacobian_example2_eq_fromBlocks :
    zJacobian example2Tensor example2Eigenvec 0 =
      Matrix.fromBlocks (Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, -1, -1]])
        (Matrix.replicateCol Unit ![1, 0, 0])
        (Matrix.replicateRow Unit ![1, 1, 1]) 0 := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · rw [zJacobian_inl_inl, sub_contractJacobian_example2]; rfl
  · rw [zJacobian_inl_inr, example2Eigenvec_def]; rfl
  · fin_cases j <;> simp
  · simp

/-- Explicit `4 × 4` matrix form of `zJacobian example2Tensor example2Eigenvec 0` under
`finSuccEquivSumUnit 3`. -/
theorem reindex_zJacobian_example2 :
    Matrix.reindex (finSuccEquivSumUnit 3).symm (finSuccEquivSumUnit 3).symm
        (zJacobian example2Tensor example2Eigenvec 0) =
      Matrix.of ![![0, 0, 0, 1],
        ![0, 0, -1, 0],
        ![0, -1, -1, 0],
        ![1, 1, 1, 0]] := by
  have h0 : finSuccEquivSumUnit 3 0 = Sum.inl 0 := finSuccEquivSumUnit_castSucc 0
  have h1 : finSuccEquivSumUnit 3 1 = Sum.inl 1 := finSuccEquivSumUnit_castSucc 1
  have h2 : finSuccEquivSumUnit 3 2 = Sum.inl 2 := finSuccEquivSumUnit_castSucc 2
  have h3 : finSuccEquivSumUnit 3 3 = Sum.inr () := finSuccEquivSumUnit_last 3
  rw [zJacobian_example2_eq_fromBlocks]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]

/-- The bordered Jacobian `zJacobian example2Tensor example2Eigenvec 0` has determinant `1`. -/
theorem det_zJacobian_example2 :
    (zJacobian example2Tensor example2Eigenvec 0).det = 1 := by
  rw [← Matrix.det_reindex_self (finSuccEquivSumUnit 3).symm, reindex_zJacobian_example2,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Fin.succAbove]

/-- The bordered Jacobian `zJacobian example2Tensor example2Eigenvec 0` is nonsingular. -/
theorem isUnit_det_zJacobian_example2 :
    IsUnit (zJacobian example2Tensor example2Eigenvec 0).det := by
  rw [det_zJacobian_example2]
  exact isUnit_one

/-- The leading block `0 • I - contractJacobian example2Tensor example2Eigenvec` has determinant
`0`. -/
theorem det_sub_contractJacobian_example2 :
    ((0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      contractJacobian example2Tensor example2Eigenvec).det = 0 := by
  rw [sub_contractJacobian_example2, Matrix.det_fin_three]
  norm_num

/-- The leading block `0 • I - contractJacobian example2Tensor example2Eigenvec` is singular. -/
theorem not_isUnit_det_sub_contractJacobian_example2 :
    ¬ IsUnit ((0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      contractJacobian example2Tensor example2Eigenvec).det := by
  rw [det_sub_contractJacobian_example2]
  exact not_isUnit_zero

end CubicTensor

end Papers.arxiv_2207_07772
