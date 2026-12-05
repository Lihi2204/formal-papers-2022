module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, "Separable symmetric tensors
   and separable anti-symmetric tensors", arXiv:2202.12792 (v1),
   https://arxiv.org/abs/2202.12792. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2202_12792.EvenOrderInvertibility
public import Papers.arxiv_2202_12792.SymmAntisymm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Commutation Tensors, Permutation Tensors, CP Rank, and Indefiniteness

Formalizes Section 5 of Changqing Xu, *Separable symmetric tensors and separable anti-symmetric
tensors* (`arXiv:2202.12792v1`), together with joint intended-domain non-vacuity benchmarks in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_12792.commutationTensor`, `Papers.arxiv_2202_12792.commutationAct`,
  `Papers.arxiv_2202_12792.commutationAct_commutationTensor`,
  `Papers.arxiv_2202_12792.commutationAct_vecMulVec`: order-4 `(0, 1)` commutation tensors
  `K_{p, q}`, contractive matrix action, transposition identity, and outer-product swap law.
* `Papers.arxiv_2202_12792.permContractionTensor`,
  `Papers.arxiv_2202_12792.permContractionTensor_one`,
  `Papers.arxiv_2202_12792.permContractionTensor_swap_two`,
  `Papers.arxiv_2202_12792.evenProd_permContractionTensor`,
  `Papers.arxiv_2202_12792.isEvenInvertible_permContractionTensor`,
  `Papers.arxiv_2202_12792.linearIndependent_permContractionTensor`,
  `Papers.arxiv_2202_12792.evenVecAct_permContractionTensor_outerProd`: order-`2m` permutation
  contraction tensors `K^{(σ)}`, monoid anti-homomorphism and invertibility under `evenProd`,
  linear independence for `m ≤ n`, and contractive action permuting rank-1 outer products.
* `Papers.arxiv_2202_12792.linearIndependent_outerProd_perm_iff`,
  `Papers.arxiv_2202_12792.linearIndependent_kroneckerVec_perm_iff`,
  `Papers.arxiv_2202_12792.card_image_outerProd_perm_eq_factorial`: linear independence of the
  `m!` permuted rank-1 outer products (and their Kronecker vectorizations) is equivalent to linear
  independence of the factor vectors.
* `Papers.arxiv_2202_12792.cpRank_extWedge_le_factorial`,
  `Papers.arxiv_2202_12792.cpRank_symmWedge_le_factorial`,
  `Papers.arxiv_2202_12792.cpRank_extWedge_eq_factorial_of_le_two`,
  `Papers.arxiv_2202_12792.sqrt_six_smul_extWedge_three_eq_sum_five`,
  `Papers.arxiv_2202_12792.cpRank_extWedge_three_le_five`,
  `Papers.arxiv_2202_12792.five_le_cpRank_extWedge_std_three`,
  `Papers.arxiv_2202_12792.cpRank_extWedge_three_eq_five`,
  `Papers.arxiv_2202_12792.cpRank_extWedge_three_ne_factorial`: universal `m!` CP-rank upper
  bounds, exact equality `cpRank (extWedge α) = m!` for `m ≤ 2`, and exact rank `5 < 3! = 6` for
  every linearly independent triple of vectors (`m = 3`).
* `Papers.arxiv_2202_12792.symmRankTwoMatrix`,
  `Papers.arxiv_2202_12792.not_posSemidef_and_not_neg_posSemidef_symmRankTwoMatrix`,
  `Papers.arxiv_2202_12792.homogForm_symmWedge`,
  `Papers.arxiv_2202_12792.exists_homogForm_neg_and_pos_symmWedge`,
  `Papers.arxiv_2202_12792.not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge`: indefiniteness
  of rank-2 symmetrized outer-product matrices and unconditional proof of the closing
  indefiniteness statement for separable symmetric tensors `symmWedge v` of every positive order
  `1 ≤ m` (in particular all `2 ≤ m`).
* `Papers.arxiv_2202_12792.section5BenchmarkVecs`,
  `Papers.arxiv_2202_12792.section5_joint_benchmark`: explicit non-coordinate `m = 3, n = 4`
  benchmark jointly instantiating Gram determinant/permanent formulas, anti-symmetry, symmetry,
  `3! = 6` linearly independent permuted outer products, `cpRank (extWedge v) = 5`, and
  indefiniteness of `symmWedge v`.

## Source correspondence

* `main.tex` (`arXiv:2202.12792v1`), Section 5 (lines 627–746):
  - `\label{eq:commutationt}`, `\label{prop5-1}` (lines 630–642): `commutationTensor`,
    `commutationAct`, `commutationAct_commutationTensor`, `commutationAct_vecMulVec`.
  - `\label{eq: permutationt}`, `\label{prop5-2}` (lines 645–676): `permContractionTensor`,
    `permContractionTensor_one`, `permContractionTensor_swap_two`,
    `permContractionTensor_three_cycle_apply`, `evenProd_permContractionTensor`,
    `linearIndependent_permContractionTensor`, `evenVecAct_permContractionTensor_outerProd`.
  - `\label{th5-3}` and Kronecker-product remark (lines 680–715):
    `linearIndependent_outerProd_perm_iff`, `linearIndependent_kroneckerVec_perm_iff`,
    `card_image_outerProd_perm_eq_factorial`.
  - `\label{cor5-4}` (lines 718–725): `cpRank_extWedge_le_factorial`,
    `cpRank_symmWedge_le_factorial`, `cpRank_extWedge_eq_factorial_of_le_two`,
    `sqrt_six_smul_extWedge_three_eq_sum_five`, `cpRank_extWedge_three_le_five`,
    `five_le_cpRank_extWedge_std_three`, `cpRank_extWedge_three_eq_five`,
    `cpRank_extWedge_three_ne_factorial`, `three_lt_cpRank_extWedge_std_three`.
  - `\label{le5-5}` (lines 727–739): `symmRankTwoMatrix`, `rank_symmRankTwoMatrix`,
    `exists_quadForm_neg_and_pos_symmRankTwoMatrix`,
    `not_posSemidef_and_not_neg_posSemidef_symmRankTwoMatrix`.
  - Closing `\begin{conj}` (lines 741–745): `homogForm_symmWedge`,
    `exists_homogForm_neg_and_pos_symmWedge`,
    `not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge`,
    `not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge_of_two_le`.

## Formalization notes

* Section 5, Corollary 5.4 (`\label{cor5-4}`, lines 718–721 of `arXiv:2202.12792v1`): while linear
  independence of the `m!` permuted rank-1 tensors `{α_{σ(1)} × ⋯ × α_{σ(m)} : σ ∈ S_m}` yields the
  universal upper bound `cpRank (extWedge α) ≤ m!` (`cpRank_extWedge_le_factorial`) and exact
  equality `cpRank (extWedge α) = m!` holds for `m ≤ 2`
  (`cpRank_extWedge_eq_factorial_of_le_two`), linear independence of a spanning set of rank-1
  terms does not preclude a shorter rank-1 decomposition over all rank-1 tensors. For `m = 3`,
  every linearly independent triple `α : Fin 3 → Fin n → ℝ` satisfies the exact five-term rank-1
  identity `sqrt_six_smul_extWedge_three_eq_sum_five` and mode-slice lower bound
  `five_le_cpRank_extWedge_std_three`, giving `cpRank (extWedge α) = 5 < 6 = 3!`
  (`cpRank_extWedge_three_eq_five`, `cpRank_extWedge_three_ne_factorial`). Moreover, in lines
  724–725 an order-4 dimension-3 exterior wedge of four vectors in `ℝ³` vanishes by linear
  dependence, whereas the order-3 dimension-3 standard exterior wedge already exhibits
  `cpRank (extWedge e) = 5 > 3` (`three_lt_cpRank_extWedge_std_three`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2202_12792

/-! ### Section 5.1: Commutation tensors and contractive matrix transposition -/

section CommutationTensors

/-- Order-4 `(0, 1)` commutation tensor `K_{p, q}` of size `p × q × q × p`, taking value `1` when
`i₁ = i₄` and `i₂ = i₃` and `0` otherwise. -/
def commutationTensor (p q : ℕ) {R : Type*} [Semiring R] :
    Fin p → Fin q → Fin q → Fin p → R :=
  fun i₁ i₂ i₃ i₄ ↦ if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0

/-- Definitional formula for `commutationTensor`. -/
theorem commutationTensor_def (p q : ℕ) {R : Type*} [Semiring R] :
    (commutationTensor p q : Fin p → Fin q → Fin q → Fin p → R) =
      fun i₁ i₂ i₃ i₄ ↦ if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0 := by rfl

/-- Entrywise evaluation of `commutationTensor`. -/
@[simp, grind =] theorem commutationTensor_apply (p q : ℕ) {R : Type*} [Semiring R]
    (i₁ : Fin p) (i₂ i₃ : Fin q) (i₄ : Fin p) :
    (commutationTensor p q : Fin p → Fin q → Fin q → Fin p → R) i₁ i₂ i₃ i₄ =
      if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0 := by rfl

/-- Contractive multiplication `K M` of a `p × q × q × p` fourth-order tensor `K` with a `q × p`
matrix `M`, producing a `p × q` matrix. -/
def commutationAct {p q : ℕ} {R : Type*} [Semiring R]
    (K : Fin p → Fin q → Fin q → Fin p → R) (M : Matrix (Fin q) (Fin p) R) :
    Matrix (Fin p) (Fin q) R :=
  Matrix.of fun i₁ i₂ ↦ ∑ i₃ : Fin q, ∑ i₄ : Fin p, K i₁ i₂ i₃ i₄ * M i₃ i₄

/-- Definitional formula for `commutationAct`. -/
theorem commutationAct_def {p q : ℕ} {R : Type*} [Semiring R]
    (K : Fin p → Fin q → Fin q → Fin p → R) (M : Matrix (Fin q) (Fin p) R) :
    commutationAct K M =
      Matrix.of fun i₁ i₂ ↦ ∑ i₃ : Fin q, ∑ i₄ : Fin p, K i₁ i₂ i₃ i₄ * M i₃ i₄ := by rfl

/-- Entrywise evaluation of `commutationAct`. -/
@[simp, grind =] theorem commutationAct_apply {p q : ℕ} {R : Type*} [Semiring R]
    (K : Fin p → Fin q → Fin q → Fin p → R) (M : Matrix (Fin q) (Fin p) R)
    (i₁ : Fin p) (i₂ : Fin q) :
    commutationAct K M i₁ i₂ = ∑ i₃ : Fin q, ∑ i₄ : Fin p, K i₁ i₂ i₃ i₄ * M i₃ i₄ := by rfl

/-- Contractive multiplication by `commutationTensor p q` transposes every `q × p` matrix `M`. -/
theorem commutationAct_commutationTensor {p q : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin q) (Fin p) R) :
    commutationAct (commutationTensor p q) M = Mᵀ := by
  ext i₁ i₂
  rw [commutationAct_apply, Matrix.transpose_apply, Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₄ _ hne; simp [hne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i₁) h
  · intro i₃ _ hne
    exact Finset.sum_eq_zero fun i₄ _ ↦ by simp [hne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i₂) h

/-- Over any commutative semiring, `commutationTensor p q` swaps the factors of a rank-1 outer
product `x yᵀ` to `y xᵀ`. -/
theorem commutationAct_vecMulVec_semiring {p q : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin q → R) (y : Fin p → R) :
    commutationAct (commutationTensor p q) (Matrix.vecMulVec x y) = Matrix.vecMulVec y x := by
  rw [commutationAct_commutationTensor]
  ext i₁ i₂
  simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Contractive multiplication by `commutationTensor p q` carries `x yᵀ` to `y xᵀ` for all
`x : Fin q → ℝ` and `y : Fin p → ℝ`. -/
theorem commutationAct_vecMulVec {p q : ℕ} (x : Fin q → ℝ) (y : Fin p → ℝ) :
    commutationAct (commutationTensor p q) (Matrix.vecMulVec x y) = Matrix.vecMulVec y x :=
  commutationAct_vecMulVec_semiring x y

end CommutationTensors

/-! ### Section 5.2: Even-order permutation contraction tensors and outer-product action -/

section PermContractionTensors

/-- Order-`2m` `(0, 1)` permutation contraction tensor `K^{(σ)} ∈ T_{2m; n}` associated with
`σ : Equiv.Perm (Fin m)`, taking value `1` iff `i_k = j_{σ(k)}` for all `k : Fin m`. -/
def permContractionTensor {m : ℕ} (n : ℕ) {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) : CubicTensor (2 * m) n R :=
  fun idx ↦ if ∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx (σ k) then 1 else 0

/-- Definitional formula for `permContractionTensor`. -/
theorem permContractionTensor_def {m : ℕ} (n : ℕ) {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) :
    (permContractionTensor n σ : CubicTensor (2 * m) n R) =
      fun idx ↦ if ∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx (σ k) then 1 else 0 := by rfl

/-- Entrywise evaluation of `permContractionTensor`. -/
@[simp, grind =] theorem permContractionTensor_apply {m : ℕ} (n : ℕ) {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) (idx : Fin (2 * m) → Fin n) :
    (permContractionTensor n σ : CubicTensor (2 * m) n R) idx =
      if ∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx (σ k) then 1 else 0 := by rfl

/-- For the identity permutation `1 : Equiv.Perm (Fin m)`, `permContractionTensor` coincides with
the even-order identity tensor `evenIdentity m n`. -/
@[simp, grind =] theorem permContractionTensor_one (m n : ℕ) {R : Type*} [Semiring R] :
    (permContractionTensor n (1 : Equiv.Perm (Fin m)) : CubicTensor (2 * m) n R) =
      evenIdentity m n := by
  funext idx; rw [permContractionTensor_apply, evenIdentity_apply]
  by_cases h : fstEvenIdx idx = sndEvenIdx idx
  · have h1 : ∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx ((1 : Equiv.Perm (Fin m)) k) :=
      fun k ↦ congrFun h k
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · have h1 : ¬ ∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx ((1 : Equiv.Perm (Fin m)) k) :=
      fun hall ↦ h (funext hall)
    rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1, ite_eq_right_iff.mpr fun hy ↦ absurd hy h]

/-- For `m = 2` and the transposition `Equiv.swap 0 1`, `permContractionTensor` specializes
entrywise to the square commutation tensor `commutationTensor n n`. -/
theorem permContractionTensor_swap_two (n : ℕ) {R : Type*} [Semiring R] (i₁ i₂ i₃ i₄ : Fin n) :
    (permContractionTensor n (Equiv.swap (0 : Fin 2) 1) : CubicTensor (2 * 2) n R)
      ![i₁, i₂, i₃, i₄] = commutationTensor n n i₁ i₂ i₃ i₄ := by
  rw [permContractionTensor_apply, commutationTensor_apply, fstEvenIdx_def, sndEvenIdx_def]
  have hiff : (∀ k : Fin 2, (![i₁, i₂, i₃, i₄] : Fin 4 → Fin n) ⟨k.val, by omega⟩ =
      (![i₁, i₂, i₃, i₄] : Fin 4 → Fin n) ⟨2 + (Equiv.swap (0 : Fin 2) 1 k).val, by omega⟩) ↔
      i₁ = i₄ ∧ i₂ = i₃ := by rw [Fin.forall_fin_two]; rfl
  split_ifs <;> tauto

/-- For `m = 3` and the 3-cycle `(finRotate 3).symm` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`), the order-6
permutation contraction tensor takes value `1` iff `i₁ = j₃`, `i₂ = j₁`, and `i₃ = j₂`. -/
theorem permContractionTensor_three_cycle_apply (n : ℕ) {R : Type*} [Semiring R]
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    (permContractionTensor n (finRotate 3).symm : CubicTensor (2 * 3) n R)
      ![i₁, i₂, i₃, j₁, j₂, j₃] = if i₁ = j₃ ∧ i₂ = j₁ ∧ i₃ = j₂ then 1 else 0 := by
  rw [permContractionTensor_apply, fstEvenIdx_def, sndEvenIdx_def]
  have hiff : (∀ k : Fin 3, (![i₁, i₂, i₃, j₁, j₂, j₃] : Fin 6 → Fin n) ⟨k.val, by omega⟩ =
      (![i₁, i₂, i₃, j₁, j₂, j₃] : Fin 6 → Fin n)
        ⟨3 + ((finRotate 3).symm k).val, by omega⟩) ↔ (i₁ = j₃ ∧ i₂ = j₁ ∧ i₃ = j₂) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩
  split_ifs <;> tauto

private lemma forall_eq_comp_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (u v : Fin m → Fin n) :
    (∀ k : Fin m, u k = v (σ k)) ↔ v = u ∘ σ.symm :=
  ⟨fun h ↦ funext fun l ↦ by simpa using (h (σ.symm l)).symm, fun h k ↦ by simp [h]⟩

/-- Composition law under even-order tensor multiplication:
`evenProd (permContractionTensor n σ) (permContractionTensor n τ) =
permContractionTensor n (τ * σ)`. -/
theorem evenProd_permContractionTensor {m n : ℕ} {R : Type*} [Semiring R]
    (σ τ : Equiv.Perm (Fin m)) :
    evenProd (permContractionTensor n σ : CubicTensor (2 * m) n R) (permContractionTensor n τ) =
      permContractionTensor n (τ * σ) := by
  funext idx
  rw [evenProd_apply, permContractionTensor_apply, Finset.sum_eq_single (fstEvenIdx idx ∘ σ.symm)]
  · rw [permContractionTensor_apply, permContractionTensor_apply, fstEvenIdx_joinEvenIdx,
      sndEvenIdx_joinEvenIdx, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx]
    have h1 : ∀ k : Fin m, fstEvenIdx idx k = (fstEvenIdx idx ∘ σ.symm) (σ k) := fun k ↦ by simp
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h1 hnot, one_mul]
    have h2 : (∀ l : Fin m, (fstEvenIdx idx ∘ σ.symm) l = sndEvenIdx idx (τ l)) ↔
        (∀ k : Fin m, fstEvenIdx idx k = sndEvenIdx idx ((τ * σ) k)) :=
      ⟨fun h k ↦ by simpa [Equiv.Perm.mul_apply] using h (σ k),
       fun h l ↦ by simpa [Equiv.Perm.mul_apply] using h (σ.symm l)⟩
    split_ifs <;> tauto
  · intro mid _ hne
    rw [permContractionTensor_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx]
    have hnot : ¬ ∀ k : Fin m, fstEvenIdx idx k = mid (σ k) :=
      fun hall ↦ hne ((forall_eq_comp_iff σ (fstEvenIdx idx) mid).mp hall)
    rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `permContractionTensor n σ⁻¹` is the two-sided even-order inverse of
`permContractionTensor n σ`. -/
theorem isEvenInverse_permContractionTensor {m n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) :
    IsEvenInverse (permContractionTensor n σ : CubicTensor (2 * m) n R)
      (permContractionTensor n σ⁻¹) := by
  rw [isEvenInverse_iff, evenProd_permContractionTensor, evenProd_permContractionTensor,
    mul_inv_cancel, inv_mul_cancel, permContractionTensor_one]
  exact ⟨rfl, rfl⟩

/-- Every permutation contraction tensor `permContractionTensor n σ` is invertible in the
even-order tensor algebra. -/
theorem isEvenInvertible_permContractionTensor {m n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) :
    IsEvenInvertible (permContractionTensor n σ : CubicTensor (2 * m) n R) :=
  ⟨permContractionTensor n σ⁻¹, isEvenInverse_permContractionTensor σ⟩

/-- Over any commutative ring, the even-order inverse operator `evenInv` maps
`permContractionTensor n σ` to `permContractionTensor n σ⁻¹`. -/
theorem evenInv_permContractionTensor {m n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) :
    evenInv (permContractionTensor n σ : CubicTensor (2 * m) n R) =
      permContractionTensor n σ⁻¹ :=
  ((isEvenInverse_iff_eq_evenInv (isEvenInvertible_permContractionTensor σ)).mp
    (isEvenInverse_permContractionTensor σ)).symm

/-- Whenever `m ≤ n`, the `m!` permutation contraction tensors `permContractionTensor n σ`
(`σ : Equiv.Perm (Fin m)`) are linearly independent over `ℝ`. -/
theorem linearIndependent_permContractionTensor {m n : ℕ} (hmn : m ≤ n) :
    LinearIndependent ℝ
      (fun σ : Equiv.Perm (Fin m) ↦ (permContractionTensor n σ : CubicTensor (2 * m) n ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc τ
  let j₀ : Fin m → Fin n := fun k ↦ ⟨k.val, k.isLt.trans_le hmn⟩
  have hj₀_inj : Function.Injective j₀ := fun a b hab ↦
    Fin.ext (by simpa [j₀] using congrArg Fin.val hab)
  have heval := congrFun hc (joinEvenIdx (j₀ ∘ τ) j₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    permContractionTensor_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx,
    Function.comp_apply] at heval
  rw [Finset.sum_eq_single τ] at heval
  · simpa using heval
  · intro σ _ hne
    have hnot : ¬ ∀ k : Fin m, j₀ (τ k) = j₀ (σ k) := fun hall ↦
      hne (Equiv.ext fun k ↦ (hj₀_inj (hall k)).symm)
    rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ τ) h

/-- Contractive action of `permContractionTensor n σ` on a rank-1 outer product permutes its
factor vectors by `σ`:
`evenVecAct (permContractionTensor n σ) (outerProd u) = outerProd (fun k ↦ u (σ k))`. -/
theorem evenVecAct_permContractionTensor_outerProd {m n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin m)) (u : Fin m → Fin n → R) :
    evenVecAct (permContractionTensor n σ) (outerProd u) = outerProd (fun k ↦ u (σ k)) := by
  funext idx
  rw [evenVecAct_apply, outerProd_apply, Finset.sum_eq_single (idx ∘ σ.symm)]
  · rw [permContractionTensor_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx,
      outerProd_apply]
    have hall : ∀ k : Fin m, idx k = (idx ∘ σ.symm) (σ k) := fun k ↦ by simp
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot, one_mul]
    exact (Equiv.prod_comp σ (fun l ↦ u l (idx (σ.symm l)))).symm.trans
      (Finset.prod_congr rfl fun k _ ↦ by simp)
  · intro v _ hne
    rw [permContractionTensor_apply, fstEvenIdx_joinEvenIdx, sndEvenIdx_joinEvenIdx]
    have hnot : ¬ ∀ k : Fin m, idx k = v (σ k) :=
      fun hall ↦ hne ((forall_eq_comp_iff σ idx v).mp hall)
    rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Real specialization of `evenVecAct_permContractionTensor_outerProd`. -/
theorem evenVecAct_permContractionTensor_outerProd_real {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (u : Fin m → Fin n → ℝ) :
    evenVecAct (permContractionTensor n σ) (outerProd u) = outerProd (fun k ↦ u (σ k)) :=
  evenVecAct_permContractionTensor_outerProd σ u

end PermContractionTensors

/-! ### Section 5.3: Linear independence of the `m!` permuted outer products -/

section LinearIndependencePermutedOuterProd

private lemma tensorInner_outerProd_real {m n : ℕ} (u v : Fin m → Fin n → ℝ) :
    tensorInner (outerProd u) (outerProd v) = ∏ k : Fin m, (u k ⬝ᵥ v k) := by
  rw [tensorInner_real_eq]; simp only [outerProd_apply, ← Finset.prod_mul_distrib, dotProduct]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (k : Fin m) (i : Fin n) ↦ u k i * v k i).symm

private lemma tensorInner_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι)
    (A : CubicTensor m n ℝ) (f : ι → CubicTensor m n ℝ) :
    tensorInner A (∑ r ∈ s, f r) = ∑ r ∈ s, tensorInner A (f r) := by
  simp only [tensorInner_real_eq, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma tensorInner_smul_right {m n : ℕ} (c : ℝ) (A B : CubicTensor m n ℝ) :
    tensorInner A (c • B) = c * tensorInner A B := by
  simp only [tensorInner_real_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_biorthogonal_vecs {m n : ℕ} {α : Fin m → Fin n → ℝ}
    (hα : LinearIndependent ℝ α) :
    ∃ β : Fin m → Fin n → ℝ, ∀ i j : Fin m, β i ⬝ᵥ α j = if i = j then 1 else 0 := by
  let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of α
  have hsurj : Function.Surjective M.mulVec := LinearIndependent.mulVec_surjective hα
  choose β hβ using fun i : Fin m ↦ hsurj (Pi.single i (1 : ℝ))
  refine ⟨β, fun i j ↦ ?_⟩
  have hij : α j ⬝ᵥ β i = (Pi.single i (1 : ℝ) : Fin m → ℝ) j := by
    simpa [M, Matrix.mulVec] using congrFun (hβ i) j
  rw [dotProduct_comm, hij, Pi.single_apply]
  split_ifs <;> tauto

/-- The `m!` permuted rank-1 outer products `σ ↦ outerProd (fun k ↦ α (σ k))` are linearly
independent over `ℝ` if and only if the `m` vectors `α : Fin m → Fin n → ℝ` are linearly
independent over `ℝ`. -/
theorem linearIndependent_outerProd_perm_iff {m n : ℕ} (α : Fin m → Fin n → ℝ) :
    LinearIndependent ℝ (fun σ : Equiv.Perm (Fin m) ↦ outerProd (fun k ↦ α (σ k))) ↔
      LinearIndependent ℝ α := by
  constructor
  · intro hperm; by_contra hnot
    have hzero : extWedge α = 0 := (extWedge_eq_zero_iff_not_linearIndependent α).mpr hnot
    rw [extWedge_eq_sum_perm, Finset.smul_sum] at hzero
    have hsum : ∑ σ : Equiv.Perm (Fin m),
        ((Real.sqrt m.factorial)⁻¹ * (Equiv.Perm.sign σ : ℝ)) •
          outerProd (fun k ↦ α (σ k)) = 0 := by
      rw [← hzero]; refine Finset.sum_congr rfl fun σ _ ↦ funext fun idx ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def,
        Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]
    have h1 := Fintype.linearIndependent_iff.mp hperm
      (fun σ ↦ (Real.sqrt m.factorial)⁻¹ * (Equiv.Perm.sign σ : ℝ)) hsum 1
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one, inv_eq_zero] at h1
    have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact (Real.sqrt_ne_zero'.mpr hpos) h1
  · intro hα
    obtain ⟨β, hβ⟩ := exists_biorthogonal_vecs hα
    rw [Fintype.linearIndependent_iff]
    intro c hc τ
    have hinner := congrArg (tensorInner (outerProd (fun k ↦ β (τ k)))) hc
    rw [tensorInner_sum_right, show tensorInner (outerProd (fun k ↦ β (τ k))) 0 = 0 by
      simp [tensorInner_real_eq]] at hinner
    simp_rw [tensorInner_smul_right, tensorInner_outerProd_real, hβ] at hinner
    rw [Finset.sum_eq_single τ] at hinner
    · simpa using hinner
    · intro σ _ hne
      have ⟨k, hk⟩ : ∃ k : Fin m, τ k ≠ σ k := by
        by_contra hall; push Not at hall
        exact hne (Equiv.ext fun k ↦ (hall k).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ τ) h

/-- The `m!` Kronecker-flattened vectors `σ ↦ outerProd (fun k ↦ α (σ k)) ∘ (lexEquiv m n).symm`
in `Fin (n ^ m) → ℝ` are linearly independent if and only if `α` is linearly independent. -/
theorem linearIndependent_kroneckerVec_perm_iff {m n : ℕ} (α : Fin m → Fin n → ℝ) :
    LinearIndependent ℝ
      (fun σ : Equiv.Perm (Fin m) ↦ outerProd (fun k ↦ α (σ k)) ∘ (lexEquiv m n).symm) ↔
      LinearIndependent ℝ α := by
  rw [← linearIndependent_outerProd_perm_iff, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  refine ⟨fun h c hc ↦ h c (funext fun j ↦ ?_), fun h c hc ↦ h c (funext fun idx ↦ ?_)⟩
  · simpa [Finset.sum_apply] using congrFun hc ((lexEquiv m n).symm j)
  · simpa [Finset.sum_apply] using congrFun hc (lexEquiv m n idx)

/-- When `α : Fin m → Fin n → ℝ` is linearly independent, the set of permuted rank-1 outer
products `{outerProd (fun k ↦ α (σ k)) | σ : Equiv.Perm (Fin m)}` has cardinality `m!`. -/
theorem card_image_outerProd_perm_eq_factorial {m n : ℕ} {α : Fin m → Fin n → ℝ}
    (hα : LinearIndependent ℝ α) :
    (Finset.univ.image fun σ : Equiv.Perm (Fin m) ↦ outerProd (fun k ↦ α (σ k))).card =
      m.factorial := by
  have hli := (linearIndependent_outerProd_perm_iff α).mpr hα
  rw [Finset.card_image_of_injective _ hli.injective, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

end LinearIndependencePermutedOuterProd

/-! ### Section 5.4: CP-rank bounds for exterior/symmetric wedges and exact rank 5 at order 3 -/

section WedgeCPRank

/-- Universal CP-rank upper bound `cpRank (extWedge α) ≤ m!` for every `α : Fin m → Fin n → ℝ`. -/
theorem cpRank_extWedge_le_factorial {m n : ℕ} (α : Fin m → Fin n → ℝ) :
    cpRank (extWedge α) ≤ m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · change cpRank (extWedge α) ≤ 1
    let v0 : Fin 1 → Fin 0 → Fin n → ℝ := fun _ ↦ Fin.elim0
    refine cpRank_le_of_eq_sum v0 (funext fun idx ↦ ?_)
    rw [extWedge_eq_sum_perm, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply,
      Fin.sum_univ_one, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
    · simp [v0]
    · exact fun σ _ hne ↦ absurd (Subsingleton.elim σ 1) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · let e : Fin m.factorial ≃ Equiv.Perm (Fin m) :=
      ((Fintype.equivFin (Equiv.Perm (Fin m))).trans
        (finCongr (by simp [Fintype.card_perm]))).symm
    let c : Equiv.Perm (Fin m) → ℝ :=
      fun σ ↦ (Real.sqrt m.factorial)⁻¹ * (Equiv.Perm.sign σ : ℝ)
    refine cpRank_le_of_eq_sum (fun j ↦ Function.update (fun k ↦ α (e j k)) ⟨0, hm⟩
      (c (e j) • α (e j ⟨0, hm⟩))) ?_
    rw [extWedge_eq_sum_perm, Finset.smul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerProd_update_smul, Function.update_eq_self]
    funext idx
    simp only [c, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def,
      Algebra.algebraMap_self_apply, mul_assoc]

/-- Universal CP-rank upper bound `cpRank (symmWedge α) ≤ m!` for every
`α : Fin m → Fin n → ℝ`. -/
theorem cpRank_symmWedge_le_factorial {m n : ℕ} (α : Fin m → Fin n → ℝ) :
    cpRank (symmWedge α) ≤ m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · change cpRank (symmWedge α) ≤ 1
    let v0 : Fin 1 → Fin 0 → Fin n → ℝ := fun _ ↦ Fin.elim0
    refine cpRank_le_of_eq_sum v0 (funext fun idx ↦ ?_)
    rw [symmWedge_eq_sum_perm, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply,
      Fin.sum_univ_one, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
    · simp [v0]
    · exact fun σ _ hne ↦ absurd (Subsingleton.elim σ 1) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · let e : Fin m.factorial ≃ Equiv.Perm (Fin m) :=
      ((Fintype.equivFin (Equiv.Perm (Fin m))).trans
        (finCongr (by simp [Fintype.card_perm]))).symm
    let c : ℝ := (Real.sqrt m.factorial)⁻¹
    refine cpRank_le_of_eq_sum (fun j ↦ Function.update (fun k ↦ α (e j k)) ⟨0, hm⟩
      (c • α (e j ⟨0, hm⟩))) ?_
    rw [symmWedge_eq_sum_perm, Finset.smul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerProd_update_smul, Function.update_eq_self]
    funext idx; simp [c]

/-- For `m ≤ 2` and linearly independent `α : Fin m → Fin n → ℝ`, the CP rank of `extWedge α`
equals `m!`. -/
theorem cpRank_extWedge_eq_factorial_of_le_two {m n : ℕ} (hm : m ≤ 2)
    {α : Fin m → Fin n → ℝ} (hα : LinearIndependent ℝ α) :
    cpRank (extWedge α) = m.factorial := by
  have hne : extWedge α ≠ 0 :=
    fun h0 ↦ hα |> ((extWedge_eq_zero_iff_not_linearIndependent α).mp h0)
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · have hle : cpRank (extWedge α) ≤ 1 := cpRank_extWedge_le_factorial α
    have h1 : (1 : ℕ) ∈ {r : ℕ | ∃ v : Fin r → Fin 0 → Fin n → ℝ,
        extWedge α = ∑ j : Fin r, outerProd (v j)} := by
      refine ⟨fun _ ↦ Fin.elim0, funext fun idx ↦ ?_⟩
      rw [extWedge_eq_sum_perm, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply,
        Fin.sum_univ_one, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
      · simp
      · exact fun σ _ hne ↦ absurd (Subsingleton.elim σ 1) hne
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have h0 : (0 : ℕ) ∉ {r : ℕ | ∃ v : Fin r → Fin 0 → Fin n → ℝ,
        extWedge α = ∑ j : Fin r, outerProd (v j)} := fun ⟨_, hv⟩ ↦ hne (by simpa using hv)
    have hpos : cpRank (extWedge α) ≠ 0 := fun hz ↦ by
      rw [cpRank_def] at hz
      exact (Nat.sInf_eq_zero.mp hz).elim h0 fun hemp ↦ Set.notMem_empty 1 (hemp ▸ h1)
    change cpRank (extWedge α) = 1; omega
  · have hle : cpRank (extWedge α) ≤ 1 := cpRank_extWedge_le_factorial α
    have hpos : cpRank (extWedge α) ≠ 0 :=
      fun hz ↦ hne ((cpRank_eq_zero_iff (by decide : 0 < 1) (extWedge α)).mp hz)
    change cpRank (extWedge α) = 1; omega
  · let M : Matrix (Fin n) (Fin n) ℝ := (extWedge α).toMatrix
    have hof : CubicTensor.ofMatrix M = extWedge α := CubicTensor.ofMatrix_toMatrix (extWedge α)
    have hskew : Mᵀ = -M :=
      (isAntiSymmetric_ofMatrix_iff M).mp (hof.symm ▸ isAntiSymmetric_extWedge α)
    have hM_ne : M ≠ 0 := fun h0 ↦ hne (by rw [← hof, h0]; funext idx; simp)
    have hrk : M.rank = 2 :=
      (isSeparableAntiSymm_ofMatrix_iff_rank_eq_two hskew hM_ne).mp
        ((isSeparableAntiSymm_iff _).mpr ⟨α, hof⟩)
    rw [← hof, cpRank_ofMatrix_eq_rank, hrk]; rfl

/-- Exact five-term rank-1 outer-product decomposition of `Real.sqrt 6 • extWedge α` for every
triple of vectors `α : Fin 3 → Fin n → ℝ`. -/
theorem sqrt_six_smul_extWedge_three_eq_sum_five {n : ℕ} (α : Fin 3 → Fin n → ℝ) :
    (Real.sqrt 6) • extWedge α =
      outerProd ![α 0, α 2, α 0 - α 1] +
      outerProd ![α 2, α 0, α 1 - α 2] +
      outerProd ![α 0 - α 1 + α 2, α 1, α 2 - α 0] +
      outerProd ![α 0 - α 1, α 1 - α 2, α 0] +
      outerProd ![α 2 - α 1, α 0 - α 1, α 2] := by
  have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)
  funext idx
  rw [Pi.smul_apply, extWedge_apply_eq_det, smul_eq_mul, Algebra.algebraMap_self_apply,
    show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ h6,
    one_mul, Matrix.det_fin_three]
  simp only [Pi.add_apply, outerProd_apply, Fin.prod_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.sub_apply]
  ring

/-- Universal order-3 upper bound `cpRank (extWedge α) ≤ 5` (`< 3! = 6`) for every
`α : Fin 3 → Fin n → ℝ`. -/
theorem cpRank_extWedge_three_le_five {n : ℕ} (α : Fin 3 → Fin n → ℝ) :
    cpRank (extWedge α) ≤ 5 := by
  have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)
  rw [← cpRank_smul_eq (by decide : 0 < 3) h6 (extWedge α)]
  refine cpRank_le_of_eq_sum ![![α 0, α 2, α 0 - α 1], ![α 2, α 0, α 1 - α 2],
    ![α 0 - α 1 + α 2, α 1, α 2 - α 0], ![α 0 - α 1, α 1 - α 2, α 0],
    ![α 2 - α 1, α 0 - α 1, α 2]] ?_
  rw [sqrt_six_smul_extWedge_three_eq_sum_five]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

private lemma vecMulVec_mulVec_real {n : ℕ} (a b x : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transpose_vecMulVec_real {n : ℕ} (a b : Fin n → ℝ) :
    (Matrix.vecMulVec a b)ᵀ = Matrix.vecMulVec b a := by
  ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma mapModes_const_extWedge {m n n' : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n' → ℝ)) (v : Fin m → Fin n → ℝ) :
    mapModes (fun _ : Fin m ↦ L) (extWedge v) = extWedge (fun k ↦ L (v k)) := by
  rw [extWedge_eq_sum_perm, extWedge_eq_sum_perm, mapModes_smul, mapModes_sum]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) • outerProd (fun k ↦ v (σ k))) =
      ((Equiv.Perm.sign σ : ℝ) • outerProd (fun k ↦ v (σ k))) by
        funext idx; simp [zsmul_eq_mul],
    mapModes_smul, mapModes_outerProd]
  funext idx; simp [zsmul_eq_mul]

/-- Mode-slice lower bound: on the standard basis `e i = Pi.single i 1` of `ℝ³`, the order-3
exterior wedge tensor satisfies `5 ≤ cpRank (extWedge e)`. -/
theorem five_le_cpRank_extWedge_std_three :
    5 ≤ cpRank (extWedge (fun i : Fin 3 ↦ Pi.single i (1 : ℝ))) := by
  let e : Fin 3 → Fin 3 → ℝ := fun i ↦ Pi.single i (1 : ℝ)
  have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)
  change 5 ≤ cpRank (extWedge e); by_contra hnot
  have hr_le : cpRank (extWedge e) ≤ 4 := by omega
  set r := cpRank (extWedge e)
  obtain ⟨v, hv⟩ : ∃ v : Fin r → Fin 3 → Fin 3 → ℝ,
      extWedge e = ∑ s : Fin r, outerProd (v s) :=
    exists_eq_sum_outerProd_cpRank (by decide : 0 < 3) (extWedge e)
  let M : Fin r → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Matrix.vecMulVec (v s 1) (v s 2)
  let W : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Submodule.span ℝ (Set.range M)
  have hfinW : Module.finrank ℝ W ≤ 4 := by
    have hrange : Set.range M = ↑(Finset.univ.image M) := by ext X; simp
    have hW_eq : W = Submodule.span ℝ ↑(Finset.univ.image M) := by dsimp only [W]; rw [hrange]
    rw [hW_eq]
    exact (finrank_span_finset_le_card _).trans
      (Finset.card_image_le.trans ((by simp : (Finset.univ : Finset (Fin r)).card = r).trans_le
        hr_le))
  let T : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun a ↦ Matrix.of fun j k ↦ Real.sqrt 6 * extWedge e ![a, j, k]
  have hT_eq (a j k : Fin 3) :
      T a j k = (Matrix.of fun p q : Fin 3 ↦ e p (![a, j, k] q)).det := by
    dsimp only [T]
    rw [Matrix.of_apply, extWedge_apply_eq_det, Algebra.algebraMap_self_apply,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ h6,
      one_mul]
  have hT_decomp (a : Fin 3) : T a = ∑ s : Fin r, (Real.sqrt 6 * v s 0 a) • M s := by
    ext j k
    simp only [T, Matrix.of_apply, hv, Finset.sum_apply, outerProd_apply, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, M,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hT_mem (a : Fin 3) : T a ∈ W := by
    rw [hT_decomp a]
    exact Submodule.sum_mem W fun s _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨s, rfl⟩)
  have hT_skew (a : Fin 3) : T a + (T a)ᵀ = 0 := by
    ext j k
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply, hT_eq,
      Matrix.det_fin_three, Matrix.of_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fin_cases a <;> fin_cases j <;> fin_cases k <;> simp [Pi.single_apply]
  have hT_li : LinearIndependent ℝ T := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h12 := congrFun (congrFun hc 1) 2
    have h20 := congrFun (congrFun hc 2) 0
    have h01 := congrFun (congrFun hc 0) 1
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, hT_eq, Matrix.det_fin_three, Matrix.of_apply, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.single_apply] at h12 h20 h01
    norm_num at h12 h20 h01; fin_cases i <;> simp_all
  let U : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Submodule.span ℝ (Set.range T)
  have hUW : U ≤ W := Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ hT_mem a
  have hfinU : Module.finrank ℝ U = 3 := by rw [finrank_span_eq_card hT_li, Fintype.card_fin]
  have hU_skew {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X ∈ U) : X + Xᵀ = 0 :=
    Submodule.span_induction (fun Y ⟨a, ha⟩ ↦ ha ▸ hT_skew a) (by simp)
      (fun Y Z _ _ hY hZ ↦ by rw [Matrix.transpose_add, add_add_add_comm, hY, hZ, add_zero])
      (fun c Y _ hY ↦ by rw [Matrix.transpose_smul, ← smul_add, hY, smul_zero]) hX
  let Φ : W →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun X ↦ X.1 + (X.1)ᵀ
      map_add' := fun X Y ↦ by simp [Matrix.transpose_add]; abel
      map_smul' := fun c X ↦ by simp [Matrix.transpose_smul, smul_add] }
  let ι : U →ₗ[ℝ] W := Submodule.inclusion hUW
  have hι_inj : Function.Injective ι := Submodule.inclusion_injective hUW
  have hι_le_ker : LinearMap.range ι ≤ LinearMap.ker Φ := by rintro _ ⟨x, rfl⟩; exact hU_skew x.2
  have hker_ge : 3 ≤ Module.finrank ℝ (LinearMap.ker Φ) := by
    calc 3 = Module.finrank ℝ U := hfinU.symm
      _ = Module.finrank ℝ (LinearMap.range ι) := (LinearMap.finrank_range_of_inj hι_inj).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker Φ) := Submodule.finrank_mono hι_le_ker
  have hran_ker := LinearMap.finrank_range_add_finrank_ker Φ
  have hran_le : Module.finrank ℝ (LinearMap.range Φ) ≤ 1 := by omega
  obtain ⟨z, hz_ne, hz_ann⟩ :
      ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ ∀ s : Fin r, (M s + (M s)ᵀ) *ᵥ z = 0 := by
    by_cases hall : ∀ s : Fin r, M s + (M s)ᵀ = 0
    · refine ⟨![1, 0, 0], fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 0),
        fun s ↦ ?_⟩
      rw [hall s, Matrix.zero_mulVec]
    · push Not at hall; rcases hall with ⟨s₀, hs₀⟩
      let Q : Matrix (Fin 3) (Fin 3) ℝ := M s₀ + (M s₀)ᵀ
      have hQ_mem : Q ∈ LinearMap.range Φ := ⟨⟨M s₀, Submodule.subset_span ⟨s₀, rfl⟩⟩, rfl⟩
      have hspan_le : Submodule.span ℝ ({Q} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ≤
          LinearMap.range Φ := Submodule.span_le.mpr (by rintro _ rfl; exact hQ_mem)
      have hfinQ : Module.finrank ℝ (Submodule.span ℝ ({Q} : Set (Matrix (Fin 3) (Fin 3) ℝ))) =
          1 := finrank_span_singleton hs₀
      have hspan_eq : Submodule.span ℝ ({Q} : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
          LinearMap.range Φ :=
        Submodule.eq_of_le_of_finrank_le hspan_le (hran_le.trans_eq hfinQ.symm)
      let P : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![v s₀ 1, v s₀ 2]
      have hkerP_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker P.mulVecLin) := by
        have hrkP := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
        have hranP : Module.finrank ℝ (LinearMap.range P.mulVecLin) ≤ 2 :=
          (Submodule.finrank_le _).trans_eq (by simp)
        have hdomP : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
        omega
      obtain ⟨z, hz_ker, hz_ne⟩ := (LinearMap.ker P.mulVecLin).exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ by rw [hbot, finrank_bot] at hkerP_pos; omega)
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz_ker
      have hv1z : v s₀ 1 ⬝ᵥ z = 0 := by simpa [P, Matrix.mulVec, dotProduct] using congrFun hz_ker 0
      have hv2z : v s₀ 2 ⬝ᵥ z = 0 := by simpa [P, Matrix.mulVec, dotProduct] using congrFun hz_ker 1
      have hQz : Q *ᵥ z = 0 := by
        rw [show Q = Matrix.vecMulVec (v s₀ 1) (v s₀ 2) + Matrix.vecMulVec (v s₀ 2) (v s₀ 1) by
          simp [Q, M]]
        simp [Matrix.add_mulVec, vecMulVec_mulVec_real, hv1z, hv2z]
      refine ⟨z, hz_ne, fun s ↦ ?_⟩
      have hs_mem : M s + (M s)ᵀ ∈ Submodule.span ℝ ({Q} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [hspan_eq]; exact ⟨⟨M s, Submodule.subset_span ⟨s, rfl⟩⟩, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs_mem with ⟨c, hc⟩
      rw [← hc, Matrix.smul_mulVec, hQz, smul_zero]
  have hM_mul_z (s : Fin r) : M s *ᵥ z = 0 := by
    have hsym := hz_ann s; rw [Matrix.add_mulVec] at hsym
    simp only [M, transpose_vecMulVec_real, vecMulVec_mulVec_real] at hsym
    have hdot := congrArg (z ⬝ᵥ ·) hsym
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      smul_eq_mul, dotProduct_comm z (v s 1), dotProduct_comm z (v s 2)] at hdot
    have hprod : (v s 1 ⬝ᵥ z) * (v s 2 ⬝ᵥ z) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rw [h1, zero_smul, add_zero] at hsym; simpa [M, vecMulVec_mulVec_real] using hsym
    · simp [M, vecMulVec_mulVec_real, h2]
  have hT_mul_z (a : Fin 3) : T a *ᵥ z = 0 := by
    rw [hT_decomp a, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [Matrix.smul_mulVec, hM_mul_z s, smul_zero]
  have hz0 : z 0 = 0 := by
    have h := congrFun (hT_mul_z 2) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hT_eq, Matrix.det_fin_three,
      Matrix.of_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Pi.zero_apply] at h
    norm_num at h; linarith
  have hz1 : z 1 = 0 := by
    have h := congrFun (hT_mul_z 0) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hT_eq, Matrix.det_fin_three,
      Matrix.of_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Pi.zero_apply] at h
    norm_num at h; linarith
  have hz2 : z 2 = 0 := by
    have h := congrFun (hT_mul_z 0) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hT_eq, Matrix.det_fin_three,
      Matrix.of_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Pi.zero_apply] at h
    norm_num at h; linarith
  exact hz_ne (funext fun i ↦ by fin_cases i <;> simp_all)

/-- For every linearly independent triple `α : Fin 3 → Fin n → ℝ`, the order-3 exterior wedge
tensor has exact CP rank `cpRank (extWedge α) = 5`. -/
theorem cpRank_extWedge_three_eq_five {n : ℕ} {α : Fin 3 → Fin n → ℝ}
    (hα : LinearIndependent ℝ α) : cpRank (extWedge α) = 5 := by
  refine le_antisymm (cpRank_extWedge_three_le_five α) ?_
  obtain ⟨β, hβ⟩ := exists_biorthogonal_vecs hα
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (Matrix.of β).mulVecLin
  have hLα (j : Fin 3) : L (α j) = Pi.single j (1 : ℝ) := by
    ext i
    change β i ⬝ᵥ α j = (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
    rw [hβ i j, Pi.single_apply, eq_comm]
  have hmap : mapModes (fun _ : Fin 3 ↦ L) (extWedge α) =
      extWedge (fun j : Fin 3 ↦ Pi.single j (1 : ℝ)) := by
    rw [mapModes_const_extWedge]; simp_rw [hLα]
  calc 5 ≤ cpRank (extWedge (fun j : Fin 3 ↦ Pi.single j (1 : ℝ))) :=
        five_le_cpRank_extWedge_std_three
    _ = cpRank (mapModes (fun _ : Fin 3 ↦ L) (extWedge α)) := by rw [hmap]
    _ ≤ cpRank (extWedge α) := cpRank_mapModes_le (by decide : 0 < 3) (fun _ ↦ L) (extWedge α)

/-- Counterexample to `cpRank (extWedge α) = m!` at `m = 3`: for every linearly independent triple
`α : Fin 3 → Fin n → ℝ`, `cpRank (extWedge α) = 5 ≠ 3!`. -/
theorem cpRank_extWedge_three_ne_factorial {n : ℕ} {α : Fin 3 → Fin n → ℝ}
    (hα : LinearIndependent ℝ α) : cpRank (extWedge α) ≠ (3 : ℕ).factorial := by
  rw [cpRank_extWedge_three_eq_five hα]; decide

/-- In dimension `n = 3`, the standard order-3 separable anti-symmetric tensor has CP rank `5 > 3`,
exceeding the ambient vector-space dimension `n`. -/
theorem three_lt_cpRank_extWedge_std_three :
    3 < cpRank (extWedge (fun i : Fin 3 ↦ Pi.single i (1 : ℝ))) := by
  have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) :=
    Pi.linearIndependent_single_one (Fin 3) ℝ
  rw [cpRank_extWedge_three_eq_five hli]; decide

end WedgeCPRank

/-! ### Section 5.5: Indefiniteness of rank-2 symmetric matrices and separable symmetric tensors -/

section SeparableSymmIndefinite

/-- Symmetrized rank-2 matrix `(1 / 2) • (α βᵀ + β αᵀ)` of two vectors `α, β : Fin n → ℝ`. -/
noncomputable def symmRankTwoMatrix {n : ℕ} (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ)⁻¹ • (Matrix.vecMulVec α β + Matrix.vecMulVec β α)

/-- Definitional formula for `symmRankTwoMatrix`. -/
theorem symmRankTwoMatrix_def {n : ℕ} (α β : Fin n → ℝ) :
    symmRankTwoMatrix α β = (2 : ℝ)⁻¹ • (Matrix.vecMulVec α β + Matrix.vecMulVec β α) := by rfl

/-- Entrywise evaluation of `symmRankTwoMatrix`. -/
@[simp, grind =] theorem symmRankTwoMatrix_apply {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    symmRankTwoMatrix α β i j = (2 : ℝ)⁻¹ * (α i * β j + β i * α j) := by
  simp [symmRankTwoMatrix_def, Matrix.vecMulVec_apply]

/-- Every matrix `symmRankTwoMatrix α β` is symmetric. -/
theorem isSymm_symmRankTwoMatrix {n : ℕ} (α β : Fin n → ℝ) :
    (symmRankTwoMatrix α β).IsSymm := by
  ext i j
  simp [symmRankTwoMatrix_apply, add_comm, mul_comm]

/-- Order-2 bridge between `symmWedge ![α, β]` and `symmRankTwoMatrix α β`. -/
theorem toMatrix_symmWedge_two {n : ℕ} (α β : Fin n → ℝ) :
    (symmWedge ![α, β]).toMatrix = Real.sqrt 2 • symmRankTwoMatrix α β := by
  ext i j
  rw [CubicTensor.toMatrix_apply, Matrix.smul_apply, symmRankTwoMatrix_apply, smul_eq_mul,
    symmWedge_apply_eq_permanent, Algebra.algebraMap_self_apply, Nat.factorial_two,
    Nat.cast_ofNat, Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hsq : Real.sqrt 2 * (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    refine mul_right_cancel₀ hne ?_
    rw [inv_mul_cancel₀ hne, mul_right_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← mul_assoc, hsq]

/-- When `α, β : Fin n → ℝ` are linearly independent, `symmRankTwoMatrix α β` has rank `2`. -/
theorem rank_symmRankTwoMatrix {n : ℕ} {α β : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![α, β]) : (symmRankTwoMatrix α β).rank = 2 := by
  let A := symmRankTwoMatrix α β
  have hspan : LinearMap.range A.mulVecLin = Submodule.span ℝ (Set.range ![α, β]) := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_le_iff_comap, Submodule.eq_top_iff']
      intro x
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, A, symmRankTwoMatrix_def,
        Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_real]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      let M : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![α, β]
      have hli_row : LinearIndependent ℝ M.row := by
        rwa [show M.row = ![α, β] by ext r i; fin_cases r <;> rfl]
      fin_cases k
      · obtain ⟨x, hx⟩ := hli_row.mulVec_surjective ![0, 2]
        have hαx : α ⬝ᵥ x = 0 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hx 0
        have hβx : β ⬝ᵥ x = 2 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hx 1
        exact ⟨x, by simp [A, symmRankTwoMatrix_def, vecMulVec_mulVec_real, hαx, hβx]⟩
      · obtain ⟨y, hy⟩ := hli_row.mulVec_surjective ![2, 0]
        have hαy : α ⬝ᵥ y = 2 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hy 0
        have hβy : β ⬝ᵥ y = 0 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hy 1
        exact ⟨y, by simp [A, symmRankTwoMatrix_def, vecMulVec_mulVec_real, hαy, hβy]⟩
  rw [Matrix.rank, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Quadratic form identity `xᵀ ((1 / 2) (α βᵀ + β αᵀ)) x = (α ⬝ᵥ x) * (β ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_symmRankTwoMatrix {n : ℕ} (α β x : Fin n → ℝ) :
    star x ⬝ᵥ (symmRankTwoMatrix α β *ᵥ x) = (α ⬝ᵥ x) * (β ⬝ᵥ x) := by
  simp only [star_trivial, symmRankTwoMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    vecMulVec_mulVec_real, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x α, dotProduct_comm x β]
  ring

/-- For linearly independent `α, β : Fin n → ℝ`, the quadratic form of `symmRankTwoMatrix α β`
attains both strictly negative and strictly positive values. -/
theorem exists_quadForm_neg_and_pos_symmRankTwoMatrix {n : ℕ} {α β : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![α, β]) :
    (∃ u : Fin n → ℝ, star u ⬝ᵥ (symmRankTwoMatrix α β *ᵥ u) < 0) ∧
      (∃ w : Fin n → ℝ, 0 < star w ⬝ᵥ (symmRankTwoMatrix α β *ᵥ w)) := by
  let M : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![α, β]
  have hli_row : LinearIndependent ℝ M.row := by
    rwa [show M.row = ![α, β] by ext r i; fin_cases r <;> rfl]
  obtain ⟨u, hu⟩ := hli_row.mulVec_surjective ![1, -1]
  obtain ⟨w, hw⟩ := hli_row.mulVec_surjective ![1, 1]
  have hαu : α ⬝ᵥ u = 1 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hu 0
  have hβu : β ⬝ᵥ u = -1 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hu 1
  have hαw : α ⬝ᵥ w = 1 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hw 0
  have hβw : β ⬝ᵥ w = 1 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hw 1
  exact ⟨⟨u, by rw [dotProduct_mulVec_symmRankTwoMatrix, hαu, hβu]; norm_num⟩,
    ⟨w, by rw [dotProduct_mulVec_symmRankTwoMatrix, hαw, hβw]; norm_num⟩⟩

/-- For linearly independent `α, β : Fin n → ℝ`, `symmRankTwoMatrix α β` is neither positive
semidefinite nor negative semidefinite. -/
theorem not_posSemidef_and_not_neg_posSemidef_symmRankTwoMatrix {n : ℕ} {α β : Fin n → ℝ}
    (hli : LinearIndependent ℝ ![α, β]) :
    ¬ (symmRankTwoMatrix α β).PosSemidef ∧ ¬ (-symmRankTwoMatrix α β).PosSemidef := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := exists_quadForm_neg_and_pos_symmRankTwoMatrix hli
  refine ⟨fun hpsd ↦ (not_le_of_gt hu) (hpsd.dotProduct_mulVec_nonneg u), fun hnpsd ↦ ?_⟩
  have hnonneg := hnpsd.dotProduct_mulVec_nonneg w
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg
  linarith

/-- Homogeneous polynomial of `symmWedge v`:
`(symmWedge v).homogForm x = Real.sqrt m.factorial * ∏ k : Fin m, (v k ⬝ᵥ x)`. -/
theorem homogForm_symmWedge {m n : ℕ} (v : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    (symmWedge v).homogForm x = Real.sqrt m.factorial * ∏ k : Fin m, (v k ⬝ᵥ x) := by
  rw [symmWedge_def, homogForm_symmOp, homogForm_outerProd]

/-- For every `1 ≤ m` and linearly independent `v : Fin m → Fin n → ℝ`, the homogeneous polynomial
of `symmWedge v` attains both strictly negative and strictly positive values on `ℝⁿ`. -/
theorem exists_homogForm_neg_and_pos_symmWedge {m n : ℕ} (hm : 1 ≤ m)
    {v : Fin m → Fin n → ℝ} (hv : LinearIndependent ℝ v) :
    (∃ u : Fin n → ℝ, (symmWedge v).homogForm u < 0) ∧
      (∃ w : Fin n → ℝ, 0 < (symmWedge v).homogForm w) := by
  let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of v
  have hsurj : Function.Surjective M.mulVec := LinearIndependent.mulVec_surjective hv
  let k₀ : Fin m := ⟨0, hm⟩
  obtain ⟨u, hu⟩ := hsurj (fun k : Fin m ↦ if k = k₀ then (-1 : ℝ) else 1)
  obtain ⟨w, hw⟩ := hsurj (fun _ : Fin m ↦ (1 : ℝ))
  have hvu (k : Fin m) : v k ⬝ᵥ u = if k = k₀ then -1 else 1 := by
    simpa [M, Matrix.mulVec, dotProduct] using congrFun hu k
  have hvw (k : Fin m) : v k ⬝ᵥ w = 1 := by
    simpa [M, Matrix.mulVec, dotProduct] using congrFun hw k
  have hpos_sqrt : 0 < Real.sqrt m.factorial :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  refine ⟨⟨u, ?_⟩, ⟨w, ?_⟩⟩
  · rw [homogForm_symmWedge]
    simp_rw [hvu]
    rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin m ↦ if k = k₀ then (-1 : ℝ) else 1)
      (Finset.mem_univ k₀)]
    simp only [↓reduceIte]
    rw [Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk], mul_one, mul_neg_one]
    linarith
  · rw [homogForm_symmWedge]
    simp_rw [hvw, Finset.prod_const_one, mul_one]
    exact hpos_sqrt

/-- For every `1 ≤ m` and linearly independent `v : Fin m → Fin n → ℝ`, the separable symmetric
tensor `symmWedge v` is neither positive semidefinite nor negative semidefinite. -/
theorem not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge {m n : ℕ} (hm : 1 ≤ m)
    {v : Fin m → Fin n → ℝ} (hv : LinearIndependent ℝ v) :
    ¬ (symmWedge v).IsPosSemidef ∧ ¬ (-symmWedge v).IsPosSemidef := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := exists_homogForm_neg_and_pos_symmWedge hm hv
  refine ⟨fun hpsd ↦ (not_le_of_gt hu) ((CubicTensor.isPosSemidef_iff _).mp hpsd u),
    fun hnpsd ↦ ?_⟩
  have hnonneg := (CubicTensor.isPosSemidef_iff _).mp hnpsd w
  rw [CubicTensor.homogForm_neg] at hnonneg
  linarith

/-- Specialization to orders `2 ≤ m`: for linearly independent `v : Fin m → Fin n → ℝ`,
`symmWedge v` is neither positive semidefinite nor negative semidefinite. -/
theorem not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {v : Fin m → Fin n → ℝ} (hv : LinearIndependent ℝ v) :
    ¬ (symmWedge v).IsPosSemidef ∧ ¬ (-symmWedge v).IsPosSemidef :=
  not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge (by omega) hv

end SeparableSymmIndefinite

/-! ### Section 5.6: Joint intended-domain non-vacuity benchmarks (`m = 3, n = 4`) -/

section JointBenchmarks

/-- Explicit triple of non-coordinate vectors `v₀ = ![1, 1, 0, 0]`, `v₁ = ![0, 1, 1, 0]`,
`v₂ = ![0, 0, 1, 1]` in `ℝ⁴` for joint intended-domain benchmarking at `m = 3, n = 4`. -/
def section5BenchmarkVecs : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]]

/-- Definitional formula for `section5BenchmarkVecs`. -/
theorem section5BenchmarkVecs_def :
    section5BenchmarkVecs = ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]] := by rfl

/-- Linear independence of the non-coordinate triple `section5BenchmarkVecs` in `ℝ⁴`. -/
theorem linearIndependent_section5BenchmarkVecs :
    LinearIndependent ℝ section5BenchmarkVecs := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h3 := congrFun hc 3
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    section5BenchmarkVecs_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h3
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  fin_cases i <;> simp_all

private lemma gramMatrix_section5BenchmarkVecs_eq :
    gramMatrix section5BenchmarkVecs section5BenchmarkVecs =
      Matrix.of ![![(2 : ℝ), 1, 0], ![1, 2, 1], ![0, 1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, section5BenchmarkVecs_def] <;> norm_num

/-- Gram determinant of `section5BenchmarkVecs` equals `4`. -/
theorem det_gramMatrix_section5BenchmarkVecs :
    (gramMatrix section5BenchmarkVecs section5BenchmarkVecs).det = 4 := by
  rw [gramMatrix_section5BenchmarkVecs_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Gram permanent of `section5BenchmarkVecs` equals `12`. -/
theorem permanent_gramMatrix_section5BenchmarkVecs :
    (gramMatrix section5BenchmarkVecs section5BenchmarkVecs).permanent = 12 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, finRotate 3, (finRotate 3).symm} := by
    decide
  rw [gramMatrix_section5BenchmarkVecs_eq, Matrix.permanent, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hr0 : finRotate 3 0 = 1 := rfl
  have hr1 : finRotate 3 1 = 2 := rfl
  have hr2 : finRotate 3 2 = 0 := rfl
  have hs0 : (finRotate 3).symm 0 = 2 := rfl
  have hs1 : (finRotate 3).symm 1 = 0 := rfl
  have hs2 : (finRotate 3).symm 2 = 1 := rfl
  have hsw01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hsw12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hsw02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  simp only [Fin.prod_univ_three, Matrix.of_apply, Equiv.Perm.coe_one, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hr0, hr1, hr2, hs0, hs1, hs2,
    hsw01_2, hsw12_0, hsw02_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Joint non-degenerate intended-domain benchmark on `m = 3, n = 4` simultaneously witnessing:
1. Gram determinant and permanent inner-product formulas (`4` and `12`),
2. nonvanishing and anti-symmetry of `extWedge section5BenchmarkVecs`, and symmetry of
   `symmWedge section5BenchmarkVecs`,
3. linear independence of the `3! = 6` permutation contraction tensors `permContractionTensor 4 σ`
   and their outer-product permutation action,
4. linear independence and exact cardinality `6` of the permuted outer products,
5. exact CP rank `cpRank (extWedge section5BenchmarkVecs) = 5` (`< 3! = 6`), and
6. failure of both positive and negative semidefiniteness for `symmWedge section5BenchmarkVecs`. -/
theorem section5_joint_benchmark :
    let v := section5BenchmarkVecs
    LinearIndependent ℝ v ∧
      tensorInner (extWedge v) (extWedge v) = 4 ∧
      tensorInner (symmWedge v) (symmWedge v) = 12 ∧
      extWedge v ≠ 0 ∧
      IsAntiSymmetric (extWedge v) ∧
      (symmWedge v).IsSymmetric ∧
      LinearIndependent ℝ
        (fun σ : Equiv.Perm (Fin 3) ↦ (permContractionTensor 4 σ : CubicTensor (2 * 3) 4 ℝ)) ∧
      (∀ σ : Equiv.Perm (Fin 3),
        evenVecAct (permContractionTensor 4 σ) (outerProd v) = outerProd (fun k ↦ v (σ k))) ∧
      LinearIndependent ℝ (fun σ : Equiv.Perm (Fin 3) ↦ outerProd (fun k ↦ v (σ k))) ∧
      (Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ outerProd (fun k ↦ v (σ k))).card = 6 ∧
      cpRank (extWedge v) = 5 ∧
      ¬ (symmWedge v).IsPosSemidef ∧
      ¬ (-symmWedge v).IsPosSemidef := by
  dsimp only
  have hv := linearIndependent_section5BenchmarkVecs
  refine ⟨hv, ?_, ?_, ?_, isAntiSymmetric_extWedge _, isSymmetric_symmWedge _,
    linearIndependent_permContractionTensor (by decide : 3 ≤ 4),
    fun σ ↦ evenVecAct_permContractionTensor_outerProd σ section5BenchmarkVecs,
    (linearIndependent_outerProd_perm_iff section5BenchmarkVecs).mpr hv, ?_,
    cpRank_extWedge_three_eq_five hv,
    (not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge (by decide : 1 ≤ 3) hv).1,
    (not_isPosSemidef_and_not_neg_isPosSemidef_symmWedge (by decide : 1 ≤ 3) hv).2⟩
  · rw [tensorInner_extWedge, det_gramMatrix_section5BenchmarkVecs]
  · rw [tensorInner_symmWedge, permanent_gramMatrix_section5BenchmarkVecs]
  · exact fun h0 ↦ hv |> ((extWedge_eq_zero_iff_not_linearIndependent _).mp h0)
  · exact (card_image_outerProd_perm_eq_factorial hv).trans (by decide)

end JointBenchmarks

end Papers.arxiv_2202_12792
