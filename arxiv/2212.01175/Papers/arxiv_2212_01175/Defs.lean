module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Jakob Moosbauer, "Flip
   Graphs for Matrix Multiplication", arXiv:2212.01175, https://arxiv.org/abs/2212.01175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2212_01175.TensorAlgebra

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FinCases

/-!
# Matrix Multiplication Tensors, Schemes, Reductions, and Flips

This module formalizes the core definitions from Sections 2, 3, and 5 of Manuel Kauers and
Jakob Moosbauer, *"Flip Graphs for Matrix Multiplication"* (`arXiv:2212.01175`), over an
arbitrary field `K`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_01175.MatrixMulTensorSpace`: the tensor product
  `Matrix (Fin n) (Fin m) K ⊗[K] Matrix (Fin m) (Fin p) K ⊗[K] Matrix (Fin p) (Fin n) K`.
* `Papers.arxiv_2212_01175.matrixMulTensor`: the `(n, m, p)` matrix multiplication tensor
  `M_{n,m,p} = ∑ i, j, k, E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` (Definition 1).
* `Papers.arxiv_2212_01175.MatrixMulScheme`: a finite set of rank-one tensors whose sum is
  `matrixMulTensor K n m p`, with rank `S.tensors.card` (Definition 1).
* `Papers.arxiv_2212_01175.standardScheme`: the standard `(n, m, p)` matrix multiplication
  scheme of rank `n * m * p`.
* `Papers.arxiv_2212_01175.IsReducible`: reducibility of a matrix multiplication scheme
  (Definition 2, ).
* `Papers.arxiv_2212_01175.MultisetCollapse`, `Papers.arxiv_2212_01175.IsReduction`,
  `Papers.arxiv_2212_01175.IsStrictReductionAB`: reduction transformations between schemes
  (Proposition 3, ).
* `Papers.arxiv_2212_01175.IsFlip`: flip transformations between schemes of equal rank
  (Definition 4, ).

## Main results

* `Papers.arxiv_2212_01175.sum_eq_matrixMulTensor_iff_brent`: equivalence between summing to
  `matrixMulTensor K n m p` and satisfying the Brent cubic equations (Section 5).
* `Papers.arxiv_2212_01175.tensorRank_matrixMulTensor_le_iff_cslibRank`: equivalence between
  `tensorRank K (matrixMulTensor K n m p) ≤ r` and `Cslib.Tensor.Rank r (Cslib.Tensor.mm n m p)`.
* `Papers.arxiv_2212_01175.isFlip_symm`: flips are symmetric (Section 3).
* `Papers.arxiv_2212_01175.rank_lt_of_isReduction`: every reduction strictly lowers rank.
* `Papers.arxiv_2212_01175.isFlipA_triangle`: in characteristic 2, two flips on the same pair
  of tensors are flips of one another (Section 4).
-/

public section

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

/-! ### Three-factor tensor slot permutations -/

section SlotPermutations

variable {K : Type*} [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Swap the first two tensor factors: `a ⊗ b ⊗ c ↦ b ⊗ a ⊗ c`. -/
noncomputable def swapAB : U ⊗[K] V ⊗[K] W ≃ₗ[K] V ⊗[K] U ⊗[K] W :=
  TensorProduct.congr (TensorProduct.comm K U V) (LinearEquiv.refl K W)

/-- Swap the last two tensor factors: `a ⊗ b ⊗ c ↦ a ⊗ c ⊗ b`. -/
noncomputable def swapBC : U ⊗[K] V ⊗[K] W ≃ₗ[K] U ⊗[K] W ⊗[K] V :=
  (TensorProduct.assoc K U V W).trans
    ((TensorProduct.congr (LinearEquiv.refl K U) (TensorProduct.comm K V W)).trans
      (TensorProduct.assoc K U W V).symm)

/-- Cyclic left shift of the three tensor factors: `a ⊗ b ⊗ c ↦ b ⊗ c ⊗ a`. -/
noncomputable def rotLeft : U ⊗[K] V ⊗[K] W ≃ₗ[K] V ⊗[K] W ⊗[K] U :=
  (swapAB (K := K)).trans (swapBC (K := K))

/-- Cyclic right shift of the three tensor factors: `a ⊗ b ⊗ c ↦ c ⊗ a ⊗ b`. -/
noncomputable def rotRight : U ⊗[K] V ⊗[K] W ≃ₗ[K] W ⊗[K] U ⊗[K] V :=
  (swapBC (K := K)).trans (swapAB (K := K))

/-- Swap the first and third tensor factors: `a ⊗ b ⊗ c ↦ c ⊗ b ⊗ a`. -/
noncomputable def swapAC : U ⊗[K] V ⊗[K] W ≃ₗ[K] W ⊗[K] V ⊗[K] U :=
  (rotLeft (K := K)).trans (swapAB (K := K))

@[simp]
theorem swapAB_tmul (a : U) (b : V) (c : W) :
    swapAB (K := K) (a ⊗ₜ[K] b ⊗ₜ[K] c) = b ⊗ₜ[K] a ⊗ₜ[K] c := by
  simp [swapAB]

@[simp]
theorem swapBC_tmul (a : U) (b : V) (c : W) :
    swapBC (K := K) (a ⊗ₜ[K] b ⊗ₜ[K] c) = a ⊗ₜ[K] c ⊗ₜ[K] b := by
  simp [swapBC]

@[simp]
theorem rotLeft_tmul (a : U) (b : V) (c : W) :
    rotLeft (K := K) (a ⊗ₜ[K] b ⊗ₜ[K] c) = b ⊗ₜ[K] c ⊗ₜ[K] a := by
  simp [rotLeft]

@[simp]
theorem rotRight_tmul (a : U) (b : V) (c : W) :
    rotRight (K := K) (a ⊗ₜ[K] b ⊗ₜ[K] c) = c ⊗ₜ[K] a ⊗ₜ[K] b := by
  simp [rotRight]

@[simp]
theorem swapAC_tmul (a : U) (b : V) (c : W) :
    swapAC (K := K) (a ⊗ₜ[K] b ⊗ₜ[K] c) = c ⊗ₜ[K] b ⊗ₜ[K] a := by
  simp [swapAC]

/-- Applying a triple of linear equivalences preserves rank-one tensors. -/
theorem isRankOne_congr3 {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : V ≃ₗ[K] V') (e₃ : W ≃ₗ[K] W')
    {t : U ⊗[K] V ⊗[K] W} :
    IsRankOne K (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃ t) ↔ IsRankOne K t := by
  let E := TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃
  constructor
  · intro h
    obtain ⟨hne, a', b', c', heq⟩ := (isRankOne_iff K).mp h
    have ht : t = e₁.symm a' ⊗ₜ[K] e₂.symm b' ⊗ₜ[K] e₃.symm c' := by
      have := congrArg E.symm heq
      rw [E.symm_apply_apply] at this
      exact this
    rw [isRankOne_iff]
    exact ⟨fun h0 ↦ hne (by simp [h0]), e₁.symm a', e₂.symm b', e₃.symm c', ht⟩
  · intro h
    obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [isRankOne_iff]
    exact ⟨fun h0 ↦ hne (E.injective (by rw [map_zero]; exact h0)), e₁ a, e₂ b, e₃ c, rfl⟩

end SlotPermutations

/-! ### Matrix multiplication tensor and Brent equations -/

section MatrixMulTensor

variable (K : Type*) [Field K]

/-- Ambient 3-tensor space `K^{n×m} ⊗ K^{m×p} ⊗ K^{p×n}` for `(n, m, p)` matrix multiplication
(Definition 1 of `arXiv:2212.01175`). -/
abbrev MatrixMulTensorSpace (n m p : ℕ) : Type _ :=
  Matrix (Fin n) (Fin m) K ⊗[K] Matrix (Fin m) (Fin p) K ⊗[K] Matrix (Fin p) (Fin n) K

/-- The `(n, m, p)` matrix multiplication tensor
`M_{n,m,p} = ∑ i, j, k, E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` (Definition 1 of `arXiv:2212.01175`). -/
noncomputable def matrixMulTensor (n m p : ℕ) : MatrixMulTensorSpace K n m p :=
  ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p,
    Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j k (1 : K) ⊗ₜ[K] Matrix.single k i (1 : K)

/-- Expansion of `matrixMulTensor K n m p` as a triple sum of elementary tensors. -/
theorem matrixMulTensor_eq_sum (n m p : ℕ) :
    matrixMulTensor K n m p =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p,
        Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j k (1 : K) ⊗ₜ[K]
          Matrix.single k i (1 : K) := by
  rfl

/-- Linear functional evaluating a matrix at entry `(i, j)`. -/
def matEntryEval {a b : ℕ} (i : Fin a) (j : Fin b) : Matrix (Fin a) (Fin b) K →ₗ[K] K where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matEntryEval_apply {a b : ℕ} (i : Fin a) (j : Fin b) (M : Matrix (Fin a) (Fin b) K) :
    matEntryEval K i j M = M i j := by
  unfold matEntryEval
  rfl

/-- Coordinate extraction linear functional on `MatrixMulTensorSpace K n m p`, mapping
`A ⊗ B ⊗ Γ` to `A i₁ i₂ * B j₁ j₂ * Γ k₁ k₂`. -/
noncomputable def tensorCoord {n m p : ℕ}
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin m) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin n) :
    MatrixMulTensorSpace K n m p →ₗ[K] K :=
  contractTriple (matEntryEval K i₁ i₂) (matEntryEval K j₁ j₂) (matEntryEval K k₁ k₂)

@[simp]
theorem tensorCoord_tmul {n m p : ℕ}
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin m) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin n)
    (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin m) (Fin p) K)
    (Γ : Matrix (Fin p) (Fin n) K) :
    tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ (A ⊗ₜ[K] B ⊗ₜ[K] Γ) = A i₁ i₂ * B j₁ j₂ * Γ k₁ k₂ := by
  simp [tensorCoord]

/-- Standard basis of `MatrixMulTensorSpace K n m p` given by triple tensor products of matrix
units `E_{i₁,i₂} ⊗ E_{j₁,j₂} ⊗ E_{k₁,k₂}`. -/
noncomputable def tensorStdBasis (n m p : ℕ) :
    Module.Basis (((Fin n × Fin m) × (Fin m × Fin p)) × (Fin p × Fin n)) K
      (MatrixMulTensorSpace K n m p) :=
  ((Matrix.stdBasis K (Fin n) (Fin m)).tensorProduct
    (Matrix.stdBasis K (Fin m) (Fin p))).tensorProduct
    (Matrix.stdBasis K (Fin p) (Fin n))

private lemma stdBasis_repr_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) :
    (Matrix.stdBasis K (Fin a) (Fin b)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

/-- The `(i₁,i₂,j₁,j₂,k₁,k₂)` basis coordinate equals `tensorCoord`. -/
theorem tensorStdBasis_repr_eq_tensorCoord {n m p : ℕ}
    (T : MatrixMulTensorSpace K n m p)
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin m) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin n) :
    (tensorStdBasis K n m p).repr T (((i₁, i₂), (j₁, j₂)), (k₁, k₂)) =
      tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ T := by
  have heq : ((tensorStdBasis K n m p).coord (((i₁, i₂), (j₁, j₂)), (k₁, k₂))) =
      tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ := by
    apply TensorProduct.ext'
    intro ab c
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Module.Basis.coord_apply, tensorStdBasis,
        Module.Basis.tensorProduct_repr_tmul_apply, stdBasis_repr_apply, smul_eq_mul,
        tensorCoord_tmul]
      ring
    | add x y ihx ihy =>
      rw [TensorProduct.add_tmul, map_add, map_add, ihx, ihy]
  exact LinearMap.congr_fun heq T

/-- Two elements of `MatrixMulTensorSpace K n m p` are equal iff all their coordinates agree. -/
theorem tensor_ext_coord {n m p : ℕ} {T₁ T₂ : MatrixMulTensorSpace K n m p}
    (h : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ T₁ = tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ T₂) :
    T₁ = T₂ := by
  apply (tensorStdBasis K n m p).repr.injective
  ext ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, ⟨k₁, k₂⟩⟩
  rw [tensorStdBasis_repr_eq_tensorCoord, tensorStdBasis_repr_eq_tensorCoord]
  exact h i₁ i₂ j₁ j₂ k₁ k₂

/-- Coordinates of `matrixMulTensor K n m p` are Kronecker deltas
`δ_{i₂,j₁} δ_{j₂,k₁} δ_{k₂,i₁}` (Section 5 of `arXiv:2212.01175`). -/
theorem tensorCoord_matrixMulTensor {n m p : ℕ}
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin m) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin n) :
    tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ (matrixMulTensor K n m p) =
      if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then 1 else 0 := by
  unfold matrixMulTensor
  simp only [map_sum, tensorCoord_tmul, Matrix.single_apply]
  have hite : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
      (if P then (1 : K) else 0) * (if Q then (1 : K) else 0) * (if R then (1 : K) else 0) =
        if P ∧ Q ∧ R then 1 else 0 := by
    intro P Q R _ _ _
    split_ifs <;> simp_all
  simp_rw [hite]
  by_cases hcond : i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single k₂]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro k _ hk
          simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬((i = i₁ ∧ j = i₂) ∧ (j = j₁ ∧ k = j₂) ∧ (k = k₁ ∧ i = k₂)) := by
      rintro ⟨⟨rfl, rfl⟩, ⟨h12, rfl⟩, ⟨h23, h31⟩⟩
      exact hcond ⟨h12, h23, h31.symm⟩
    simp [hnot]

/-- **Brent equations equivalence** (Section 5 of `arXiv:2212.01175`):
A finite family of pure tensors `A l ⊗ B l ⊗ Γ l` sums to `matrixMulTensor K n m p` iff its
entries satisfy the cubic Brent equations
`∑ l, A l i₁ i₂ * B l j₁ j₂ * Γ l k₁ k₂ = δ_{i₂,j₁} δ_{j₂,k₁} δ_{k₂,i₁}`. -/
theorem sum_eq_matrixMulTensor_iff_brent {n m p : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin m) K) (B : ι → Matrix (Fin m) (Fin p) K)
    (Γ : ι → Matrix (Fin p) (Fin n) K) :
    (∑ l : ι, A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l) = matrixMulTensor K n m p ↔
      ∀ i₁ i₂ j₁ j₂ k₁ k₂,
        ∑ l : ι, A l i₁ i₂ * B l j₁ j₂ * Γ l k₁ k₂ =
          if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then 1 else 0 := by
  constructor
  · intro hsum i₁ i₂ j₁ j₂ k₁ k₂
    have h := congrArg (tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂) hsum
    rw [map_sum, tensorCoord_matrixMulTensor] at h
    simpa only [tensorCoord_tmul] using h
  · intro hbrent
    apply tensor_ext_coord K
    intro i₁ i₂ j₁ j₂ k₁ k₂
    rw [map_sum, tensorCoord_matrixMulTensor]
    simpa only [tensorCoord_tmul] using hbrent i₁ i₂ j₁ j₂ k₁ k₂

/-- Coordinate bridge to `Cslib.Tensor.mm`: the coordinates of `matrixMulTensor K n m p` agree
with `Cslib.Tensor.mm n m p` up to transposing the third matrix index `(k₁, k₂) ↔ (k₂, k₁)`. -/
theorem tensorCoord_matrixMulTensor_eq_cslib_mm {n m p : ℕ}
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin m) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin n) :
    tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂ (matrixMulTensor K n m p) =
      (Cslib.Tensor.mm n m p : Cslib.Tensor K _ _ _) (i₁, i₂) (j₁, j₂) (k₂, k₁) := by
  rw [tensorCoord_matrixMulTensor, Cslib.Tensor.mm_apply]
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3.symm⟩⟩

/-- Rank bridge to `Cslib.Tensor.Rank`: `tensorRank K (matrixMulTensor K n m p) ≤ r` iff
`Cslib.Tensor.Rank r (Cslib.Tensor.mm n m p : Cslib.Tensor K _ _ _)`. -/
theorem tensorRank_matrixMulTensor_le_iff_cslibRank {n m p r : ℕ} :
    tensorRank K (matrixMulTensor K n m p) ≤ r ↔
      Cslib.Tensor.Rank r (Cslib.Tensor.mm n m p : Cslib.Tensor K _ _ _) := by
  classical
  constructor
  · intro hle
    obtain ⟨k, hk, f, hf, hsum⟩ := (tensorRank_le_iff K).mp hle
    choose A B Γ hfac using fun i : Fin k ↦ (hf i).exists_tmul K
    let α : Matrix (Fin r) (Fin n × Fin m) K :=
      Matrix.of fun l p₁ ↦ if h : l.1 < k then A ⟨l.1, h⟩ p₁.1 p₁.2 else 0
    let β : Matrix (Fin r) (Fin m × Fin p) K :=
      Matrix.of fun l p₂ ↦ if h : l.1 < k then B ⟨l.1, h⟩ p₂.1 p₂.2 else 0
    let γ : Matrix (Fin n × Fin p) (Fin r) K :=
      Matrix.of fun p₃ l ↦ if h : l.1 < k then Γ ⟨l.1, h⟩ p₃.2 p₃.1 else 0
    refine ⟨α, β, γ, ?_⟩
    funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₂, k₁⟩
    rw [Cslib.Tensor.restrict_unit, ← tensorCoord_matrixMulTensor_eq_cslib_mm K, ← hsum, map_sum]
    have hsplit :
        ∑ l : Fin r, α l (i₁, i₂) * β l (j₁, j₂) * γ (k₂, k₁) l =
          ∑ l : Fin k, A l i₁ i₂ * B l j₁ j₂ * Γ l k₁ k₂ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r ↦ l.1 < k)]
      have hzero :
          ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ ¬ l.1 < k),
            α l (i₁, i₂) * β l (j₁, j₂) * γ (k₂, k₁) l = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hnl : ¬ l.1 < k := (Finset.mem_filter.mp hl).2
        simp [α, β, γ, hnl]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, by simp [j.2], rfl⟩)
        (fun l hl ↦ by
          have hlt : l.1 < k := (Finset.mem_filter.mp hl).2
          simp [α, β, γ, hlt])
    rw [hsplit]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hfac l, tensorCoord_tmul]
  · rintro ⟨α, β, γ, hres⟩
    let A : Fin r → Matrix (Fin n) (Fin m) K := fun l ↦ Matrix.of fun i₁ i₂ ↦ α l (i₁, i₂)
    let B : Fin r → Matrix (Fin m) (Fin p) K := fun l ↦ Matrix.of fun j₁ j₂ ↦ β l (j₁, j₂)
    let Γ : Fin r → Matrix (Fin p) (Fin n) K := fun l ↦ Matrix.of fun k₁ k₂ ↦ γ (k₂, k₁) l
    have hsum : ∑ l : Fin r, A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l = matrixMulTensor K n m p := by
      rw [sum_eq_matrixMulTensor_iff_brent]
      intro i₁ i₂ j₁ j₂ k₁ k₂
      have h := congrFun (congrFun (congrFun hres (i₁, i₂)) (j₁, j₂)) (k₂, k₁)
      rw [Cslib.Tensor.restrict_unit] at h
      rw [← tensorCoord_matrixMulTensor_eq_cslib_mm K, tensorCoord_matrixMulTensor] at h
      exact h
    let S : Finset (Fin r) := Finset.univ.filter (fun l ↦ A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l ≠ 0)
    rw [tensorRank_le_iff]
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine ⟨S.card, (Finset.card_le_univ S).trans (by simp),
      fun i ↦ A (e i).1 ⊗ₜ[K] B (e i).1 ⊗ₜ[K] Γ (e i).1,
      fun i ↦ IsRankOne.of_tmul_ne_zero K (Finset.mem_filter.mp (e i).2).2, ?_⟩
    calc ∑ i : Fin S.card, A (e i).1 ⊗ₜ[K] B (e i).1 ⊗ₜ[K] Γ (e i).1
        = ∑ x : S, A x.1 ⊗ₜ[K] B x.1 ⊗ₜ[K] Γ x.1 :=
          Equiv.sum_comp e (fun x : S ↦ A x.1 ⊗ₜ[K] B x.1 ⊗ₜ[K] Γ x.1)
      _ = ∑ l ∈ S, A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l :=
          Finset.sum_attach S (fun l ↦ A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l)
      _ = ∑ l : Fin r, A l ⊗ₜ[K] B l ⊗ₜ[K] Γ l := by
          refine Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
          exact hl
      _ = matrixMulTensor K n m p := hsum

end MatrixMulTensor

/-! ### Matrix multiplication schemes and the standard scheme -/

section Schemes

variable (K : Type*) [Field K]

/-- An `(n, m, p)`-matrix multiplication scheme over `K` is a finite set `tensors` of rank-one
tensors in `MatrixMulTensorSpace K n m p` whose sum equals `matrixMulTensor K n m p`
(Definition 1 of `arXiv:2212.01175`). -/
@[ext]
structure MatrixMulScheme (n m p : ℕ) where
  /-- The finite set of rank-one tensors comprising the scheme. -/
  tensors : Finset (MatrixMulTensorSpace K n m p)
  /-- Every element of `tensors` is a nonzero rank-one tensor. -/
  rankOne_mem : ∀ t ∈ tensors, IsRankOne K t
  /-- The sum of the elements of `tensors` equals `M_{n,m,p}`. -/
  sum_eq : ∑ t ∈ tensors, t = matrixMulTensor K n m p

variable {K}

/-- The rank `|S|` of an `(n, m, p)`-matrix multiplication scheme `S`
(Definition 1 of `arXiv:2212.01175`). -/
def MatrixMulScheme.rank {n m p : ℕ} (S : MatrixMulScheme K n m p) : ℕ :=
  S.tensors.card

/-- Semantic characterization of scheme rank as the cardinality of `S.tensors`. -/
theorem MatrixMulScheme.rank_eq_card {n m p : ℕ} (S : MatrixMulScheme K n m p) :
    S.rank = S.tensors.card := by
  rfl

/-- The tensor rank of `M_{n,m,p}` is bounded above by the rank of any scheme `S`. -/
theorem tensorRank_le_scheme_rank {n m p : ℕ} (S : MatrixMulScheme K n m p) :
    tensorRank K (matrixMulTensor K n m p) ≤ S.rank :=
  tensorRank_le_card_of_finset_sum K S.rankOne_mem S.sum_eq

end Schemes

section StandardScheme

/-- Elementary basis tensor `E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}` appearing in the standard algorithm. -/
noncomputable def stdBasisTensor (K : Type*) [Field K] {n m p : ℕ}
    (i : Fin n) (j : Fin m) (k : Fin p) : MatrixMulTensorSpace K n m p :=
  Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j k (1 : K) ⊗ₜ[K] Matrix.single k i (1 : K)

/-- Formula for `stdBasisTensor`. -/
theorem stdBasisTensor_eq (K : Type*) [Field K] {n m p : ℕ}
    (i : Fin n) (j : Fin m) (k : Fin p) :
    stdBasisTensor K i j k =
      Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j k (1 : K) ⊗ₜ[K]
        Matrix.single k i (1 : K) := by
  rfl

/-- `stdBasisTensor` is injective on triples `(i, j, k)`. -/
theorem stdBasisTensor_injective (K : Type*) [Field K] {n m p : ℕ} :
    Function.Injective (fun x : Fin n × Fin m × Fin p ↦ stdBasisTensor K x.1 x.2.1 x.2.2) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hc := congrArg (tensorCoord K i₁ j₁ j₁ k₁ k₁ i₁) h
  simp only [stdBasisTensor, tensorCoord_tmul, Matrix.single_apply, and_self, ↓reduceIte,
    mul_one] at hc
  split_ifs at hc with h1 h2 h3
  · rcases h1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨_, rfl⟩
    rfl
  all_goals simp at hc

/-- Every `stdBasisTensor` is rank-one. -/
theorem isRankOne_stdBasisTensor (K : Type*) [Field K] {n m p : ℕ}
    (i : Fin n) (j : Fin m) (k : Fin p) :
    IsRankOne K (stdBasisTensor K i j k) := by
  apply IsRankOne.of_tmul_ne_zero K
  intro h0
  have hc := congrArg (tensorCoord K i j j k k i) h0
  simp at hc

/-- The standard `(n, m, p)`-matrix multiplication scheme consisting of the `n * m * p` elementary
tensors `E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}`. -/
noncomputable def standardScheme (K : Type*) [Field K] (n m p : ℕ) : MatrixMulScheme K n m p where
  tensors := by
    classical
    exact Finset.univ.image (fun x : Fin n × Fin m × Fin p ↦ stdBasisTensor K x.1 x.2.1 x.2.2)
  rankOne_mem := by
    classical
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨i, j, k⟩, _, rfl⟩
    exact isRankOne_stdBasisTensor K i j k
  sum_eq := by
    classical
    rw [Finset.sum_image (fun x _ y _ h ↦ stdBasisTensor_injective K h)]
    unfold matrixMulTensor stdBasisTensor
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]

/-- Membership in `(standardScheme K n m p).tensors`. -/
theorem mem_standardScheme_tensors (K : Type*) [Field K] {n m p : ℕ}
    {t : MatrixMulTensorSpace K n m p} :
    t ∈ (standardScheme K n m p).tensors ↔ ∃ i j k, stdBasisTensor K i j k = t := by
  classical
  change t ∈ Finset.univ.image
    (fun x : Fin n × Fin m × Fin p ↦ stdBasisTensor K x.1 x.2.1 x.2.2) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

/-- The standard `(n, m, p)`-matrix multiplication scheme has rank `n * m * p`. -/
@[simp]
theorem standardScheme_rank (K : Type*) [Field K] (n m p : ℕ) :
    (standardScheme K n m p).rank = n * m * p := by
  classical
  change (Finset.univ.image
    (fun x : Fin n × Fin m × Fin p ↦ stdBasisTensor K x.1 x.2.1 x.2.2)).card = n * m * p
  rw [Finset.card_image_of_injective _ (stdBasisTensor_injective K), Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_assoc]

end StandardScheme

/-! ### Reducibility, multiset collapse, reductions, and flips -/

section ReducibilityReductionFlip

variable {K : Type*} [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Slot-`(1, 2)` reducibility of a finite set of rank-one tensors in `U ⊗[K] V ⊗[K] W`:
there is a nonempty subset `I ⊆ S` with `dim ⟨A^{(i)}⟩_{i ∈ I} = 1` and `(B^{(i)})_{i ∈ I}`
linearly dependent over `K` (Definition 2 of `arXiv:2212.01175`). -/
def IsReducibleAB (S : Finset (U ⊗[K] V ⊗[K] W)) : Prop :=
  ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧ I.Nonempty ∧
    ∃ (A : I → U) (B : I → V) (Γ : I → W),
      (∀ x : I, (x : U ⊗[K] V ⊗[K] W) = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
      Module.finrank K (Submodule.span K (Set.range A)) = 1 ∧
      ¬ LinearIndependent K B

/-- Existential characterization of `IsReducibleAB`. -/
theorem isReducibleAB_iff (S : Finset (U ⊗[K] V ⊗[K] W)) :
    IsReducibleAB (K := K) S ↔
      ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧ I.Nonempty ∧
        ∃ (A : I → U) (B : I → V) (Γ : I → W),
          (∀ x : I, (x : U ⊗[K] V ⊗[K] W) = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
          Module.finrank K (Submodule.span K (Set.range A)) = 1 ∧
          ¬ LinearIndependent K B := by
  rfl

private lemma isReducibleAB_map_congr3_mp {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (f₁ : U ≃ₗ[K] U') (f₂ : V ≃ₗ[K] V') (f₃ : W ≃ₗ[K] W')
    {T : Finset (U ⊗[K] V ⊗[K] W)} (hT : IsReducibleAB (K := K) T) :
    IsReducibleAB (K := K)
      (T.map (TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃).toEquiv.toEmbedding) := by
  rcases hT with ⟨I, hIS, hIne, A, B, Γ, hfac, hdim, hdep⟩
  let F := TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃
  let J := I.map F.toEquiv.toEmbedding
  refine ⟨J, Finset.map_subset_map.mpr hIS, hIne.map, ?_⟩
  let eIJ : J ≃ I :=
    { toFun := fun y ↦ ⟨F.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have : F.symm y.1 = x := by
          rw [← hxy]
          exact F.symm_apply_apply x
        rwa [this]⟩
      invFun := fun x ↦ ⟨F x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (F.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (F.symm_apply_apply x.1) }
  refine ⟨fun y ↦ f₁ (A (eIJ y)), fun y ↦ f₂ (B (eIJ y)), fun y ↦ f₃ (Γ (eIJ y)), ?_, ?_, ?_⟩
  · intro y
    have hy : (eIJ y : U ⊗[K] V ⊗[K] W) = A (eIJ y) ⊗ₜ[K] B (eIJ y) ⊗ₜ[K] Γ (eIJ y) :=
      hfac (eIJ y)
    calc (y : U' ⊗[K] V' ⊗[K] W') = F (eIJ y) := (F.apply_symm_apply y.1).symm
      _ = F (A (eIJ y) ⊗ₜ[K] B (eIJ y) ⊗ₜ[K] Γ (eIJ y)) := by rw [← hy]
      _ = f₁ (A (eIJ y)) ⊗ₜ[K] f₂ (B (eIJ y)) ⊗ₜ[K] f₃ (Γ (eIJ y)) := rfl
  · have hrange : Set.range (fun y : J ↦ f₁ (A (eIJ y))) = f₁.toLinearMap '' Set.range A := by
      ext u
      simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨A (eIJ y), ⟨eIJ y, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
        exact ⟨eIJ.symm x, by simp⟩
    rw [hrange, ← Submodule.map_span]
    have heq : Module.finrank K ((Submodule.span K (Set.range A)).map f₁.toLinearMap) =
        Module.finrank K (Submodule.span K (Set.range A)) :=
      LinearEquiv.finrank_eq (f₁.submoduleMap (Submodule.span K (Set.range A))).symm
    rw [heq, hdim]
  · intro hli
    apply hdep
    have hli1 : LinearIndependent K (fun x : I ↦ f₂ (B x)) := by
      have := hli.comp eIJ.symm eIJ.symm.injective
      simpa [Function.comp_def] using this
    have hli2 : LinearIndependent K (fun x : I ↦ f₂.symm (f₂ (B x))) :=
      hli1.map' f₂.symm.toLinearMap f₂.symm.ker
    simpa using hli2

private lemma finset_map_congr3_cancel {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : V ≃ₗ[K] V') (e₃ : W ≃ₗ[K] W')
    (T : Finset (U ⊗[K] V ⊗[K] W)) :
    (T.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding).map
      (TensorProduct.congr (TensorProduct.congr e₁.symm e₂.symm) e₃.symm).toEquiv.toEmbedding =
      T := by
  let E := TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have : (TensorProduct.congr (TensorProduct.congr e₁.symm e₂.symm) e₃.symm) (E z) = z :=
      E.symm_apply_apply z
    rwa [this]
  · intro hx
    exact ⟨E x, ⟨x, hx, rfl⟩, E.symm_apply_apply x⟩

/-- `IsReducibleAB` is invariant under arbitrary triples of linear equivalences on the factors. -/
theorem isReducibleAB_map_congr3 {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : V ≃ₗ[K] V') (e₃ : W ≃ₗ[K] W')
    (S : Finset (U ⊗[K] V ⊗[K] W)) :
    IsReducibleAB (K := K)
      (S.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding) ↔
      IsReducibleAB (K := K) S := by
  constructor
  · intro h
    have hback := isReducibleAB_map_congr3_mp e₁.symm e₂.symm e₃.symm h
    rwa [finset_map_congr3_cancel e₁ e₂ e₃ S] at hback
  · exact isReducibleAB_map_congr3_mp e₁ e₂ e₃

/-- **Definition 2** ( of `arXiv:2212.01175`):
An `(n, m, p)`-matrix multiplication scheme `S` is *reducible* if `IsReducibleAB` holds for one
of the six ordered pairs of tensor factors `(A, B)`, `(B, A)`, `(A, Γ)`, `(Γ, A)`, `(B, Γ)`,
`(Γ, B)`. -/
def IsReducible {n m p : ℕ} (S : MatrixMulScheme K n m p) : Prop :=
  IsReducibleAB (K := K) S.tensors ∨
  IsReducibleAB (K := K) (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
  IsReducibleAB (K := K) (S.tensors.map (swapBC (K := K)).toEquiv.toEmbedding) ∨
  IsReducibleAB (K := K) (S.tensors.map (rotRight (K := K)).toEquiv.toEmbedding) ∨
  IsReducibleAB (K := K) (S.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding) ∨
  IsReducibleAB (K := K) (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)

/-- Six-slot characterization of `IsReducible`. -/
theorem isReducible_iff {n m p : ℕ} (S : MatrixMulScheme K n m p) :
    IsReducible S ↔
      IsReducibleAB (K := K) S.tensors ∨
      IsReducibleAB (K := K) (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
      IsReducibleAB (K := K) (S.tensors.map (swapBC (K := K)).toEquiv.toEmbedding) ∨
      IsReducibleAB (K := K) (S.tensors.map (rotRight (K := K)).toEquiv.toEmbedding) ∨
      IsReducibleAB (K := K) (S.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding) ∨
      IsReducibleAB (K := K) (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding) := by
  rfl

/-- Simplification of a multiset of vectors in a `K`-vector space to a finite set of distinct
nonzero vectors by dropping zeros and combining pairs of identical vectors `x + x = 2 • x`. -/
inductive MultisetCollapse {X : Type*} [AddCommGroup X] [Module K X] :
    Multiset X → Finset X → Prop
  | of_finset (S : Finset X) (h0 : ∀ x ∈ S, x ≠ 0) : MultisetCollapse S.val S
  | drop_zero {M : Multiset X} {S : Finset X} :
      MultisetCollapse M S → MultisetCollapse (0 ::ₘ M) S
  | merge_dup {x : X} {M : Multiset X} {S : Finset X} :
      MultisetCollapse (((2 : K) • x) ::ₘ M) S → MultisetCollapse (x ::ₘ x ::ₘ M) S

/-- `MultisetCollapse` never increases cardinality. -/
theorem MultisetCollapse.card_le {X : Type*} [AddCommGroup X] [Module K X]
    {M : Multiset X} {S : Finset X} (h : MultisetCollapse (K := K) M S) :
    S.card ≤ Multiset.card M := by
  induction h with
  | of_finset S _ => exact le_rfl
  | drop_zero _ ih =>
    rw [Multiset.card_cons]
    exact ih.trans (Nat.le_succ _)
  | merge_dup _ ih =>
    simp only [Multiset.card_cons] at ih ⊢
    omega

/-- `MultisetCollapse` preserves the sum of all elements. -/
theorem MultisetCollapse.sum_eq {X : Type*} [AddCommGroup X] [Module K X]
    {M : Multiset X} {S : Finset X} (h : MultisetCollapse (K := K) M S) :
    ∑ x ∈ S, x = M.sum := by
  induction h with
  | of_finset S _ => simp
  | drop_zero _ ih => simp [ih]
  | merge_dup _ ih =>
    simp only [Multiset.sum_cons, two_smul, add_assoc] at ih ⊢
    exact ih

/-- Every element of a collapsed finite set is nonzero. -/
theorem MultisetCollapse.ne_zero_of_mem {X : Type*} [AddCommGroup X] [Module K X]
    {M : Multiset X} {S : Finset X} (h : MultisetCollapse (K := K) M S) :
    ∀ x ∈ S, x ≠ 0 := by
  induction h with
  | of_finset _ h0 => exact h0
  | drop_zero _ ih => exact ih
  | merge_dup _ ih => exact ih

/-- If every element of `M` is either `0` or rank-one, then every element of any collapsed
`Finset` is rank-one. -/
theorem MultisetCollapse.isRankOne_of_mem {M : Multiset (U ⊗[K] V ⊗[K] W)}
    {S : Finset (U ⊗[K] V ⊗[K] W)} (h : MultisetCollapse (K := K) M S)
    (hM : ∀ x ∈ M, x = 0 ∨ IsRankOne K x) :
    ∀ x ∈ S, IsRankOne K x := by
  induction h with
  | of_finset S h0 =>
    intro x hx
    exact (hM x hx).resolve_left (h0 x hx)
  | drop_zero _ ih =>
    exact ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
  | @merge_dup x M' S' _ ih =>
    apply ih
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · by_cases h2x : (2 : K) • x = 0
      · exact Or.inl h2x
      · right
        have h2 : (2 : K) ≠ 0 := fun h0 ↦ h2x (by simp [h0])
        have hx0 : x ≠ 0 := fun h0 ↦ h2x (by simp [h0])
        exact ((hM x (Multiset.mem_cons_self x _)).resolve_left hx0).smul K h2
    · exact hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy'))

/-- `MultisetCollapse` commutes with any linear equivalence. -/
theorem MultisetCollapse.map {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : X ≃ₗ[K] Y)
    {M : Multiset X} {S : Finset X} (h : MultisetCollapse (K := K) M S) :
    MultisetCollapse (K := K) (M.map e) (S.map e.toEquiv.toEmbedding) := by
  induction h with
  | of_finset S h0 =>
    have hval : (S.map e.toEquiv.toEmbedding).val = S.val.map e := rfl
    rw [← hval]
    refine MultisetCollapse.of_finset _ fun y hy ↦ ?_
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact fun hzero ↦ h0 x hx (e.injective (by simpa using hzero))
  | drop_zero _ ih =>
    simpa only [Multiset.map_cons, map_zero] using MultisetCollapse.drop_zero ih
  | @merge_dup x M' S' _ ih =>
    have h2 : (2 : K) • e x = e ((2 : K) • x) := (map_smul e (2 : K) x).symm
    simp only [Multiset.map_cons] at ih ⊢
    rw [← h2] at ih
    exact MultisetCollapse.merge_dup ih

/-- Every multiset over a `K`-vector space admits a `MultisetCollapse` to a `Finset` of distinct
nonzero elements. -/
theorem exists_multisetCollapse {X : Type*} [AddCommGroup X] [Module K X] (M : Multiset X) :
    ∃ S : Finset X, MultisetCollapse (K := K) M S := by
  classical
  induction hn : Multiset.card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h0 : (0 : X) ∈ M
    · obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem h0
      have hlt : Multiset.card M' < n := by
        rw [← hn, Multiset.card_cons]
        exact Nat.lt_succ_self _
      obtain ⟨S, hS⟩ := ih (Multiset.card M') hlt M' rfl
      exact ⟨S, MultisetCollapse.drop_zero hS⟩
    · by_cases hnd : M.Nodup
      · exact ⟨⟨M, hnd⟩, MultisetCollapse.of_finset ⟨M, hnd⟩ fun x hx hxz ↦ h0 (hxz ▸ hx)⟩
      · rw [Multiset.nodup_iff_count_le_one] at hnd
        push Not at hnd
        obtain ⟨x, hx⟩ := hnd
        have hmem1 : x ∈ M := Multiset.count_pos.mp (by omega)
        obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hmem1
        have hx1 : 1 ≤ Multiset.count x M₁ := by
          rw [Multiset.count_cons_self] at hx
          omega
        have hmem2 : x ∈ M₁ := Multiset.count_pos.mp (by omega)
        obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem hmem2
        have hlt : Multiset.card (((2 : K) • x) ::ₘ M₂) < n := by
          rw [← hn, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]
          omega
        obtain ⟨S, hS⟩ := ih _ hlt (((2 : K) • x) ::ₘ M₂) rfl
        exact ⟨S, MultisetCollapse.merge_dup hS⟩

/-- Slot-`(1, 2)` reduction of a finite set of rank-one tensors `S` to `S'`:
eliminate `t ∈ I` using `A^{(t)} = α_i A^{(i)}` and `B^{(t)} = ∑_{i ∈ I \ {t}} β_i B^{(i)}`,
forming the multiset `(S \ I) ∪ {A^{(i)} ⊗ B^{(i)} ⊗ (Γ^{(i)} + α_i β_i Γ^{(t)}) | i ∈ I \ {t}}`
and collapsing any zero or colliding terms (Proposition 3 of `arXiv:2212.01175`). -/
def IsReductionAB (S S' : Finset (U ⊗[K] V ⊗[K] W)) : Prop := by
  classical
  exact ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧
    ∃ (t : U ⊗[K] V ⊗[K] W) (_ : t ∈ I)
      (A : U ⊗[K] V ⊗[K] W → U) (B : U ⊗[K] V ⊗[K] W → V) (Γ : U ⊗[K] V ⊗[K] W → W)
      (α β : U ⊗[K] V ⊗[K] W → K),
      (∀ x ∈ I, x = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
      (∀ x ∈ I.erase t, A t = α x • A x) ∧
      B t = ∑ x ∈ I.erase t, β x • B x ∧
      MultisetCollapse (K := K)
        ((S \ I).val + (I.erase t).val.map (fun x ↦
          A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t))) S'

/-- Existential characterization of `IsReductionAB`. -/
theorem isReductionAB_iff [instDec : DecidableEq (U ⊗[K] V ⊗[K] W)]
    (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsReductionAB (K := K) S S' ↔
      ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧
        ∃ (t : U ⊗[K] V ⊗[K] W) (_ : t ∈ I)
          (A : U ⊗[K] V ⊗[K] W → U) (B : U ⊗[K] V ⊗[K] W → V) (Γ : U ⊗[K] V ⊗[K] W → W)
          (α β : U ⊗[K] V ⊗[K] W → K),
          (∀ x ∈ I, x = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
          (∀ x ∈ I.erase t, A t = α x • A x) ∧
          B t = ∑ x ∈ I.erase t, β x • B x ∧
          MultisetCollapse (K := K)
            ((S \ I).val + (I.erase t).val.map (fun x ↦
              A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t))) S' := by
  obtain rfl : instDec = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- Strict slot-`(1, 2)` reduction with no zero cancellations or collisions, literally matching
the set formula in the proof of Proposition 3 with exact cardinality drop `|S'| = |S| - 1`. -/
def IsStrictReductionAB (S S' : Finset (U ⊗[K] V ⊗[K] W)) : Prop := by
  classical
  exact ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧
    ∃ (t : U ⊗[K] V ⊗[K] W) (_ : t ∈ I)
      (A : U ⊗[K] V ⊗[K] W → U) (B : U ⊗[K] V ⊗[K] W → V) (Γ : U ⊗[K] V ⊗[K] W → W)
      (α β : U ⊗[K] V ⊗[K] W → K),
      (∀ x ∈ I, x = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
      (∀ x ∈ I.erase t, A t = α x • A x) ∧
      B t = ∑ x ∈ I.erase t, β x • B x ∧
      ((S \ I).val + (I.erase t).val.map (fun x ↦
        A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t))) = S'.val ∧
      (∀ y ∈ S', y ≠ 0)

/-- Existential characterization of `IsStrictReductionAB`. -/
theorem isStrictReductionAB_iff [instDec : DecidableEq (U ⊗[K] V ⊗[K] W)]
    (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsStrictReductionAB (K := K) S S' ↔
      ∃ (I : Finset (U ⊗[K] V ⊗[K] W)), I ⊆ S ∧
        ∃ (t : U ⊗[K] V ⊗[K] W) (_ : t ∈ I)
          (A : U ⊗[K] V ⊗[K] W → U) (B : U ⊗[K] V ⊗[K] W → V) (Γ : U ⊗[K] V ⊗[K] W → W)
          (α β : U ⊗[K] V ⊗[K] W → K),
          (∀ x ∈ I, x = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) ∧
          (∀ x ∈ I.erase t, A t = α x • A x) ∧
          B t = ∑ x ∈ I.erase t, β x • B x ∧
          ((S \ I).val + (I.erase t).val.map (fun x ↦
            A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t))) = S'.val ∧
          (∀ y ∈ S', y ≠ 0) := by
  obtain rfl : instDec = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- Every strict slot-`(1, 2)` reduction is a slot-`(1, 2)` reduction. -/
theorem IsStrictReductionAB.toIsReductionAB {S S' : Finset (U ⊗[K] V ⊗[K] W)}
    (h : IsStrictReductionAB (K := K) S S') : IsReductionAB (K := K) S S' := by
  classical
  rcases h with ⟨I, hIS, t, ht, A, B, Γ, α, β, hfac, hA, hB, hval, h0⟩
  refine ⟨I, hIS, t, ht, A, B, Γ, α, β, hfac, hA, hB, ?_⟩
  rw [hval]
  exact MultisetCollapse.of_finset S' h0

/-- A slot-`(1, 2)` reduction strictly decreases cardinality. -/
theorem card_lt_of_isReductionAB {S S' : Finset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionAB (K := K) S S') : S'.card < S.card := by
  classical
  rcases h with ⟨I, hIS, t, ht, A, B, Γ, α, β, _, _, _, hcol⟩
  have hle := hcol.card_le
  simp only [Multiset.card_add, Multiset.card_map, Finset.card_def] at hle
  have h1 : (S \ I).card + (I.erase t).card + 1 = S.card := by
    have he : (I.erase t).card + 1 = I.card := Finset.card_erase_add_one ht
    have hs : (S \ I).card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hIS
    omega
  change S'.card ≤ (S \ I).card + (I.erase t).card at hle
  omega

private lemma isReductionAB_map_congr3_mp {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (f₁ : U ≃ₗ[K] U') (f₂ : V ≃ₗ[K] V') (f₃ : W ≃ₗ[K] W')
    {T T' : Finset (U ⊗[K] V ⊗[K] W)} (hT : IsReductionAB (K := K) T T') :
    IsReductionAB (K := K)
      (T.map (TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃).toEquiv.toEmbedding)
      (T'.map (TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃).toEquiv.toEmbedding) := by
  classical
  rcases hT with ⟨I, hIT, t, ht, A, B, Γ, α, β, hfac, hA, hB, hcol⟩
  let F := TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃
  let emb := F.toEquiv.toEmbedding
  refine ⟨I.map emb, Finset.map_subset_map.mpr hIT, F t, Finset.mem_map.mpr ⟨t, ht, rfl⟩,
    fun y ↦ f₁ (A (F.symm y)), fun y ↦ f₂ (B (F.symm y)), fun y ↦ f₃ (Γ (F.symm y)),
    fun y ↦ α (F.symm y), fun y ↦ β (F.symm y), ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hfx : F.symm (F x) = x := F.symm_apply_apply x
    change F x = f₁ (A (F.symm (F x))) ⊗ₜ[K] f₂ (B (F.symm (F x))) ⊗ₜ[K] f₃ (Γ (F.symm (F x)))
    rw [hfx]
    conv_lhs => rw [hfac x hx]
    rfl
  · intro y hy
    rw [Finset.mem_erase] at hy
    rcases Finset.mem_map.mp hy.2 with ⟨x, hx, rfl⟩
    have hxne : x ≠ t := fun hxt ↦ hy.1 (by simp [emb, hxt])
    have hfx : F.symm (F x) = x := F.symm_apply_apply x
    have hft : F.symm (F t) = t := F.symm_apply_apply t
    change f₁ (A (F.symm (F t))) = α (F.symm (F x)) • f₁ (A (F.symm (F x)))
    rw [hft, hfx, hA x (Finset.mem_erase.mpr ⟨hxne, hx⟩), map_smul]
  · have herase : (I.map emb).erase (F t) = (I.erase t).map emb := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun hxt ↦ hne (by simp [emb, hxt]), hx⟩, rfl⟩
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        exact ⟨fun hEq ↦ hne (F.injective hEq), x, hx, rfl⟩
    rw [herase, Finset.sum_map]
    dsimp only
    rw [F.symm_apply_apply, hB, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change f₂ (β x • B x) = β (F.symm (F x)) • f₂ (B (F.symm (F x)))
    rw [F.symm_apply_apply, map_smul]
  · have hcol' := hcol.map F
    have hsdiff : ((T.map emb) \ (I.map emb)).val = (T \ I).val.map F := by
      have : (T.map emb) \ (I.map emb) = (T \ I).map emb := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨x, hxT, rfl⟩, hnot⟩
          exact ⟨x, ⟨hxT, fun hxI ↦ hnot ⟨x, hxI, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨hxT, hxI⟩, rfl⟩
          exact ⟨⟨x, hxT, rfl⟩, fun ⟨z, hzI, hEq⟩ ↦ hxI (F.injective hEq ▸ hzI)⟩
      rw [this]
      rfl
    have herase : ((I.map emb).erase (F t)).val = (I.erase t).val.map F := by
      have : (I.map emb).erase (F t) = (I.erase t).map emb := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_map]
        constructor
        · rintro ⟨hne, x, hx, rfl⟩
          exact ⟨x, ⟨fun hxt ↦ hne (by simp [emb, hxt]), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
          exact ⟨fun hEq ↦ hne (F.injective hEq), x, hx, rfl⟩
      rw [this]
      rfl
    rw [hsdiff, herase, Multiset.map_map]
    have hmap :
        (I.erase t).val.map ((fun y ↦
          f₁ (A (F.symm y)) ⊗ₜ[K] f₂ (B (F.symm y)) ⊗ₜ[K]
            (f₃ (Γ (F.symm y)) + (α (F.symm y) * β (F.symm y)) • f₃ (Γ (F.symm (F t))))) ∘ F) =
        ((I.erase t).val.map (fun x ↦
          A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t))).map F := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
      rw [← map_smul f₃, ← map_add f₃]
      rfl
    rw [hmap, ← Multiset.map_add]
    exact hcol'

/-- `IsReductionAB` is invariant under triples of linear equivalences on the tensor factors. -/
theorem isReductionAB_map_congr3 {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : V ≃ₗ[K] V') (e₃ : W ≃ₗ[K] W')
    (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsReductionAB (K := K)
      (S.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding)
      (S'.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding) ↔
      IsReductionAB (K := K) S S' := by
  constructor
  · intro h
    have hback := isReductionAB_map_congr3_mp e₁.symm e₂.symm e₃.symm h
    rwa [finset_map_congr3_cancel e₁ e₂ e₃ S, finset_map_congr3_cancel e₁ e₂ e₃ S'] at hback
  · exact isReductionAB_map_congr3_mp e₁ e₂ e₃

/-- A scheme `S'` is a *reduction* of `S` (Proposition 3 / Definition 8 of `arXiv:2212.01175`)
if `IsReductionAB` holds for one of the six ordered pairs of tensor factors. -/
def IsReduction {n m p : ℕ} (S S' : MatrixMulScheme K n m p) : Prop :=
  IsReductionAB (K := K) S.tensors S'.tensors ∨
  IsReductionAB (K := K)
    (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
  IsReductionAB (K := K)
    (S.tensors.map (swapBC (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (swapBC (K := K)).toEquiv.toEmbedding) ∨
  IsReductionAB (K := K)
    (S.tensors.map (rotRight (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (rotRight (K := K)).toEquiv.toEmbedding) ∨
  IsReductionAB (K := K)
    (S.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding) ∨
  IsReductionAB (K := K)
    (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)

/-- Six-slot characterization of `IsReduction`. -/
theorem isReduction_iff {n m p : ℕ} (S S' : MatrixMulScheme K n m p) :
    IsReduction S S' ↔
      IsReductionAB (K := K) S.tensors S'.tensors ∨
      IsReductionAB (K := K)
        (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
      IsReductionAB (K := K)
        (S.tensors.map (swapBC (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (swapBC (K := K)).toEquiv.toEmbedding) ∨
      IsReductionAB (K := K)
        (S.tensors.map (rotRight (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (rotRight (K := K)).toEquiv.toEmbedding) ∨
      IsReductionAB (K := K)
        (S.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (rotLeft (K := K)).toEquiv.toEmbedding) ∨
      IsReductionAB (K := K)
        (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (swapAC (K := K)).toEquiv.toEmbedding) := by
  rfl

/-- Every reduction strictly lowers the rank of the scheme (Section 3 of `arXiv:2212.01175`). -/
theorem rank_lt_of_isReduction {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsReduction S S') : S'.rank < S.rank := by
  unfold MatrixMulScheme.rank
  rcases h with h | h | h | h | h | h
  · exact card_lt_of_isReductionAB h
  · simpa [Finset.card_map] using card_lt_of_isReductionAB h
  · simpa [Finset.card_map] using card_lt_of_isReductionAB h
  · simpa [Finset.card_map] using card_lt_of_isReductionAB h
  · simpa [Finset.card_map] using card_lt_of_isReductionAB h
  · simpa [Finset.card_map] using card_lt_of_isReductionAB h

/-- Slot-`A` flip between two equal-rank finite sets of tensors in `U ⊗[K] V ⊗[K] W`
(Definition 4,  of `arXiv:2212.01175`). -/
def IsFlipA (S S' : Finset (U ⊗[K] V ⊗[K] W)) : Prop :=
  S.card = S'.card ∧
    ∃ (A : U) (B B' : V) (Γ Γ' : W) (T : U ⊗[K] V ⊗[K] W),
      A ⊗ₜ[K] B ⊗ₜ[K] Γ ∈ S ∧
      A ⊗ₜ[K] B' ⊗ₜ[K] Γ' ∈ S ∧
      (T = A ⊗ₜ[K] B ⊗ₜ[K] Γ' ∨ T = A ⊗ₜ[K] B' ⊗ₜ[K] Γ) ∧
      by
        classical
        exact (S \ {A ⊗ₜ[K] B ⊗ₜ[K] Γ, A ⊗ₜ[K] B' ⊗ₜ[K] Γ'}) ∪
          {A ⊗ₜ[K] B ⊗ₜ[K] Γ + T, A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - T} = S'

/-- Existential characterization of `IsFlipA`. -/
theorem isFlipA_iff [instDec : DecidableEq (U ⊗[K] V ⊗[K] W)]
    (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsFlipA (K := K) S S' ↔
      S.card = S'.card ∧
        ∃ (A : U) (B B' : V) (Γ Γ' : W) (T : U ⊗[K] V ⊗[K] W),
          A ⊗ₜ[K] B ⊗ₜ[K] Γ ∈ S ∧
          A ⊗ₜ[K] B' ⊗ₜ[K] Γ' ∈ S ∧
          (T = A ⊗ₜ[K] B ⊗ₜ[K] Γ' ∨ T = A ⊗ₜ[K] B' ⊗ₜ[K] Γ) ∧
          (S \ {A ⊗ₜ[K] B ⊗ₜ[K] Γ, A ⊗ₜ[K] B' ⊗ₜ[K] Γ'}) ∪
            {A ⊗ₜ[K] B ⊗ₜ[K] Γ + T, A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - T} = S' := by
  obtain rfl : instDec = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- For equal-sum finite sets of nonzero tensors, `IsFlipA` automatically forces `T₁ ≠ T₂` and
disjointness of the union, and is symmetric. -/
theorem isFlipA_symm {S S' : Finset (U ⊗[K] V ⊗[K] W)}
    (hS0 : ∀ x ∈ S, x ≠ 0)
    (hsum : ∑ x ∈ S, x = ∑ x ∈ S', x)
    (h : IsFlipA (K := K) S S') : IsFlipA (K := K) S' S := by
  classical
  rcases h with ⟨hcard, A, B, B', Γ, Γ', T, hT1, hT2, hT, hEq⟩
  set T₁ := A ⊗ₜ[K] B ⊗ₜ[K] Γ
  set T₂ := A ⊗ₜ[K] B' ⊗ₜ[K] Γ'
  set U₁ := T₁ + T
  set U₂ := T₂ - T
  have hT_ne : T ≠ 0 := by
    have h1 := tmul3_ne_zero_iff.mp (hS0 T₁ hT1)
    have h2 := tmul3_ne_zero_iff.mp (hS0 T₂ hT2)
    rcases hT with rfl | rfl
    · exact tmul3_ne_zero_iff.mpr ⟨h1.1, h1.2.1, h2.2.2⟩
    · exact tmul3_ne_zero_iff.mpr ⟨h1.1, h2.2.1, h1.2.2⟩
  -- Prove T₁ ≠ T₂ using cardinality and equal sums.
  have hT12 : T₁ ≠ T₂ := by
    intro hsame
    have hT2_in : T₂ ∈ S := hT2
    have hsdiff : (S \ {T₁, T₂}).card = S.card - 1 := by
      rw [hsame, Finset.pair_eq_singleton, Finset.card_sdiff,
        Finset.singleton_inter_of_mem hT2_in, Finset.card_singleton]
    have hS_sum : ∑ x ∈ S, x = (∑ x ∈ S \ {T₁, T₂}, x) + T₁ := by
      rw [hsame, Finset.pair_eq_singleton,
        Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hT2_in), Finset.sum_singleton,
        sub_add_cancel]
    by_cases hU1_in : U₁ ∈ S \ {T₁, T₂}
    · by_cases hU2_in : U₂ ∈ S \ {T₁, T₂}
      · have hsub : S' = S \ {T₁, T₂} := by
          rw [← hEq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ hx.elim id (fun h' ↦ h'.elim (· ▸ hU1_in) (· ▸ hU2_in)), Or.inl⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨T₁, hT1⟩
        rw [hsub, hsdiff] at hcard
        omega
      · have hS'_eq : S' = insert U₂ (S \ {T₁, T₂}) := by
          rw [← hEq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ hx.elim Or.inr
              (fun h' ↦ h'.elim (fun hx1 ↦ Or.inr (hx1 ▸ hU1_in)) Or.inl),
            fun hx ↦ hx.elim (fun hx2 ↦ Or.inr (Or.inr hx2)) Or.inl⟩
        have hS'_sum : ∑ x ∈ S', x = (∑ x ∈ S \ {T₁, T₂}, x) + U₂ := by
          rw [hS'_eq, Finset.sum_insert hU2_in, add_comm]
        rw [hS_sum, hS'_sum] at hsum
        have : T₁ = U₂ := add_left_cancel hsum
        have : T = 0 := by
          have : T₁ = T₁ - T := by simpa [U₂, ← hsame] using this
          exact sub_eq_self.mp this.symm
        exact hT_ne this
    · by_cases hU2_in : U₂ ∈ S \ {T₁, T₂}
      · have hS'_eq : S' = insert U₁ (S \ {T₁, T₂}) := by
          rw [← hEq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ hx.elim Or.inr
              (fun h' ↦ h'.elim Or.inl (fun hx2 ↦ Or.inr (hx2 ▸ hU2_in))),
            fun hx ↦ hx.elim (fun hx1 ↦ Or.inr (Or.inl hx1)) Or.inl⟩
        have hS'_sum : ∑ x ∈ S', x = (∑ x ∈ S \ {T₁, T₂}, x) + U₁ := by
          rw [hS'_eq, Finset.sum_insert hU1_in, add_comm]
        rw [hS_sum, hS'_sum] at hsum
        have : T₁ = U₁ := add_left_cancel hsum
        have : T = 0 := by simpa [U₁] using this.symm
        exact hT_ne this
      · by_cases hU12 : U₁ = U₂
        · have hS'_eq : S' = insert U₁ (S \ {T₁, T₂}) := by
            rw [← hEq, hU12, Finset.pair_eq_singleton]
            ext x
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
            exact ⟨fun hx ↦ hx.elim Or.inr Or.inl, fun hx ↦ hx.elim Or.inr Or.inl⟩
          have hS'_sum : ∑ x ∈ S', x = (∑ x ∈ S \ {T₁, T₂}, x) + U₁ := by
            rw [hS'_eq, Finset.sum_insert hU1_in, add_comm]
          rw [hS_sum, hS'_sum] at hsum
          have : T₁ = U₁ := add_left_cancel hsum
          have : T = 0 := by simpa [U₁] using this.symm
          exact hT_ne this
        · have hcard' : S'.card = (S \ {T₁, T₂}).card + 2 := by
            rw [← hEq, Finset.card_union_of_disjoint, Finset.card_pair hU12]
            rw [Finset.disjoint_right]
            rintro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hU1_in
            · exact hU2_in
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨T₁, hT1⟩
          rw [hsdiff] at hcard'
          omega
  -- Now S \ {T₁, T₂} has cardinality S.card - 2, so the union is disjoint.
  have hsub12 : ({T₁, T₂} : Finset _) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hT1
    · exact hT2
  have hsdiff_card : (S \ {T₁, T₂}).card + 2 = S.card := by
    rw [← Finset.card_pair hT12]
    exact Finset.card_sdiff_add_card_eq_card hsub12
  have hdisj : Disjoint (S \ {T₁, T₂}) {U₁, U₂} := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hpos : 0 < ((S \ {T₁, T₂}) ∩ {U₁, U₂}).card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hne)
    have hcu := Finset.card_union_add_card_inter (S \ {T₁, T₂}) {U₁, U₂}
    have hpair : ({U₁, U₂} : Finset _).card ≤ 2 := Finset.card_le_two
    rw [hEq] at hcu
    omega
  have hS'_sdiff : S' \ {U₂, U₁} = S \ {T₁, T₂} := by
    rw [← hEq, Finset.pair_comm U₂ U₁, Finset.union_sdiff_cancel_right hdisj]
  have hU1_mem : U₁ ∈ S' := by rw [← hEq]; simp
  have hU2_mem : U₂ ∈ S' := by rw [← hEq]; simp
  have hS_restore : (S' \ {U₂, U₁}) ∪ {U₂ + T, U₁ - T} = S := by
    rw [hS'_sdiff]
    have h1 : U₂ + T = T₂ := by simp [U₂]
    have h2 : U₁ - T = T₁ := by simp [U₁]
    rw [h1, h2, Finset.pair_comm T₂ T₁]
    exact Finset.sdiff_union_of_subset hsub12
  rcases hT with rfl | rfl
  · have hU2_eq : U₂ = A ⊗ₜ[K] (B' - B) ⊗ₜ[K] Γ' := by
      simp [U₂, T₂, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    have hU1_eq : U₁ = A ⊗ₜ[K] B ⊗ₜ[K] (Γ + Γ') := by
      simp [U₁, T₁, TensorProduct.tmul_add]
    refine ⟨hcard.symm, A, B' - B, B, Γ', Γ + Γ', A ⊗ₜ[K] B ⊗ₜ[K] Γ',
      hU2_eq ▸ hU2_mem, hU1_eq ▸ hU1_mem, Or.inr rfl, ?_⟩
    simpa only [← hU2_eq, ← hU1_eq] using hS_restore
  · have hU2_eq : U₂ = A ⊗ₜ[K] B' ⊗ₜ[K] (Γ' - Γ) := by
      simp [U₂, T₂, TensorProduct.tmul_sub]
    have hU1_eq : U₁ = A ⊗ₜ[K] (B + B') ⊗ₜ[K] Γ := by
      simp [U₁, T₁, TensorProduct.add_tmul, TensorProduct.tmul_add]
    refine ⟨hcard.symm, A, B', B + B', Γ' - Γ, Γ, A ⊗ₜ[K] B' ⊗ₜ[K] Γ,
      hU2_eq ▸ hU2_mem, hU1_eq ▸ hU1_mem, Or.inl rfl, ?_⟩
    simpa only [← hU2_eq, ← hU1_eq] using hS_restore

private lemma isFlipA_map_swapBC_mp {T T' : Finset (U ⊗[K] V ⊗[K] W)}
    (hT : IsFlipA (K := K) T T') :
    IsFlipA (K := K)
      (T.map (swapBC (K := K)).toEquiv.toEmbedding)
      (T'.map (swapBC (K := K)).toEquiv.toEmbedding) := by
  classical
  rcases hT with ⟨hcard, A, B, B', Γ, Γ', t, h1, h2, ht, hEq⟩
  let E := swapBC (K := K) (U := U) (V := V) (W := W)
  refine ⟨by simpa [Finset.card_map] using hcard, A, Γ, Γ', B, B', E t,
    Finset.mem_map.mpr ⟨_, h1, swapBC_tmul A B Γ⟩,
    Finset.mem_map.mpr ⟨_, h2, swapBC_tmul A B' Γ'⟩, ?_, ?_⟩
  · rcases ht with rfl | rfl
    · exact Or.inr (swapBC_tmul A B Γ')
    · exact Or.inl (swapBC_tmul A B' Γ)
  · rw [← hEq]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    constructor
    · rintro (⟨⟨x, hxT, rfl⟩, hnot⟩ | (rfl | rfl))
      · refine ⟨x, Or.inl ⟨hxT, ?_⟩, rfl⟩
        rintro (rfl | rfl)
        · exact hnot (Or.inl (swapBC_tmul A B Γ))
        · exact hnot (Or.inr (swapBC_tmul A B' Γ'))
      · exact ⟨A ⊗ₜ[K] B ⊗ₜ[K] Γ + t, Or.inr (Or.inl rfl), by rw [map_add, swapBC_tmul]⟩
      · exact ⟨A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - t, Or.inr (Or.inr rfl), by rw [map_sub, swapBC_tmul]⟩
    · rintro ⟨x, (⟨hxT, hnot⟩ | (rfl | rfl)), rfl⟩
      · left
        refine ⟨⟨x, hxT, rfl⟩, ?_⟩
        rintro (h' | h')
        · rw [← swapBC_tmul (K := K) A B Γ] at h'
          exact hnot (Or.inl (E.injective h'))
        · rw [← swapBC_tmul (K := K) A B' Γ'] at h'
          exact hnot (Or.inr (E.injective h'))
      · exact Or.inr (Or.inl (by rw [map_add, swapBC_tmul]))
      · exact Or.inr (Or.inr (by rw [map_sub, swapBC_tmul]))

/-- `IsFlipA` is invariant under swapping the last two factors (`swapBC`). -/
theorem isFlipA_map_swapBC (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsFlipA (K := K)
      (S.map (swapBC (K := K)).toEquiv.toEmbedding)
      (S'.map (swapBC (K := K)).toEquiv.toEmbedding) ↔
      IsFlipA (K := K) S S' := by
  constructor
  · intro h
    have hback := isFlipA_map_swapBC_mp h
    have hcancel : ∀ T : Finset (U ⊗[K] V ⊗[K] W),
        (T.map (swapBC (K := K)).toEquiv.toEmbedding).map
          (swapBC (K := K)).toEquiv.toEmbedding = T := by
      intro T
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      have hinv : ∀ z : U ⊗[K] V ⊗[K] W, swapBC (K := K) (swapBC (K := K) z) = z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul xy w =>
          induction xy using TensorProduct.inductionOn with
          | tmul u v => simp
          | add x₁ x₂ ih₁ ih₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂]
        | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [hinv z]
      · intro hx
        exact ⟨swapBC (K := K) x, ⟨x, hx, rfl⟩, hinv x⟩
    rwa [hcancel S, hcancel S'] at hback
  · exact isFlipA_map_swapBC_mp

private lemma isFlipA_map_congr3_mp {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (f₁ : U ≃ₗ[K] U') (f₂ : V ≃ₗ[K] V') (f₃ : W ≃ₗ[K] W')
    {T T' : Finset (U ⊗[K] V ⊗[K] W)} (hT : IsFlipA (K := K) T T') :
    IsFlipA (K := K)
      (T.map (TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃).toEquiv.toEmbedding)
      (T'.map (TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃).toEquiv.toEmbedding) := by
  classical
  rcases hT with ⟨hcard, A, B, B', Γ, Γ', t, h1, h2, ht, hEq⟩
  let F := TensorProduct.congr (TensorProduct.congr f₁ f₂) f₃
  refine ⟨by simpa [Finset.card_map] using hcard, f₁ A, f₂ B, f₂ B', f₃ Γ, f₃ Γ', F t,
    Finset.mem_map.mpr ⟨_, h1, rfl⟩, Finset.mem_map.mpr ⟨_, h2, rfl⟩, ?_, ?_⟩
  · rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [← hEq]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    constructor
    · rintro (⟨⟨x, hxT, rfl⟩, hnot⟩ | (rfl | rfl))
      · refine ⟨x, Or.inl ⟨hxT, ?_⟩, rfl⟩
        rintro (rfl | rfl)
        · exact hnot (Or.inl rfl)
        · exact hnot (Or.inr rfl)
      · exact ⟨A ⊗ₜ[K] B ⊗ₜ[K] Γ + t, Or.inr (Or.inl rfl), map_add F _ _⟩
      · exact ⟨A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - t, Or.inr (Or.inr rfl), map_sub F _ _⟩
    · rintro ⟨x, (⟨hxT, hnot⟩ | (rfl | rfl)), rfl⟩
      · left
        refine ⟨⟨x, hxT, rfl⟩, ?_⟩
        rintro (h' | h')
        · exact hnot (Or.inl (F.injective h'))
        · exact hnot (Or.inr (F.injective h'))
      · exact Or.inr (Or.inl (map_add F _ _))
      · exact Or.inr (Or.inr (map_sub F _ _))

/-- `IsFlipA` is invariant under triples of linear equivalences on the tensor factors. -/
theorem isFlipA_map_congr3 {U' V' W' : Type*}
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : V ≃ₗ[K] V') (e₃ : W ≃ₗ[K] W')
    (S S' : Finset (U ⊗[K] V ⊗[K] W)) :
    IsFlipA (K := K)
      (S.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding)
      (S'.map (TensorProduct.congr (TensorProduct.congr e₁ e₂) e₃).toEquiv.toEmbedding) ↔
      IsFlipA (K := K) S S' := by
  constructor
  · intro h
    have hback := isFlipA_map_congr3_mp e₁.symm e₂.symm e₃.symm h
    rwa [finset_map_congr3_cancel e₁ e₂ e₃ S, finset_map_congr3_cancel e₁ e₂ e₃ S'] at hback
  · exact isFlipA_map_congr3_mp e₁ e₂ e₃

/-- **Definition 4** ( of `arXiv:2212.01175`):
A scheme `S'` is a *flip* of `S` if `IsFlipA` holds with common factor in the first, second, or
third tensor slot (covering all six permutations of `A`, `B`, `Γ` by `isFlipA_map_swapBC`). -/
def IsFlip {n m p : ℕ} (S S' : MatrixMulScheme K n m p) : Prop :=
  IsFlipA (K := K) S.tensors S'.tensors ∨
  IsFlipA (K := K)
    (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
  IsFlipA (K := K)
    (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)
    (S'.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)

/-- Three-slot characterization of `IsFlip`. -/
theorem isFlip_iff {n m p : ℕ} (S S' : MatrixMulScheme K n m p) :
    IsFlip S S' ↔
      IsFlipA (K := K) S.tensors S'.tensors ∨
      IsFlipA (K := K)
        (S.tensors.map (swapAB (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (swapAB (K := K)).toEquiv.toEmbedding) ∨
      IsFlipA (K := K)
        (S.tensors.map (swapAC (K := K)).toEquiv.toEmbedding)
        (S'.tensors.map (swapAC (K := K)).toEquiv.toEmbedding) := by
  rfl

/-- Flips preserve rank (Section 3 of `arXiv:2212.01175`). -/
theorem rank_eq_of_isFlip {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsFlip S S') : S.rank = S'.rank := by
  unfold MatrixMulScheme.rank
  rcases h with h | h | h
  · exact h.1
  · simpa [Finset.card_map] using h.1
  · simpa [Finset.card_map] using h.1

/-- Flips are symmetric / reversible (Section 3 of `arXiv:2212.01175`). -/
theorem isFlip_symm {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsFlip S S') : IsFlip S' S := by
  have hsum : ∑ x ∈ S.tensors, x = ∑ x ∈ S'.tensors, x := by
    rw [S.sum_eq, S'.sum_eq]
  rcases h with h | h | h
  · exact Or.inl (isFlipA_symm (fun x hx ↦ (S.rankOne_mem x hx).ne_zero K) hsum h)
  · refine Or.inr (Or.inl (isFlipA_symm ?_ ?_ h))
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact fun h0 ↦
        (S.rankOne_mem x hx).ne_zero K ((swapAB (K := K)).injective (by simpa using h0))
    · simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      rw [← map_sum, ← map_sum, hsum]
  · refine Or.inr (Or.inr (isFlipA_symm ?_ ?_ h))
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact fun h0 ↦
        (S.rankOne_mem x hx).ne_zero K ((swapAC (K := K)).injective (by simpa using h0))
    · simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      rw [← map_sum, ← map_sum, hsum]

/-- **Triangle property of flips in characteristic 2** (Section 4, lines 675–677 of
`arXiv:2212.01175`, where `K = ℤ₂`):
The two flips `S₁` and `S₂` obtained from the same pair `T₁ = A ⊗ B ⊗ Γ`, `T₂ = A ⊗ B' ⊗ Γ'`
via the two choices `T = A ⊗ B ⊗ Γ'` and `T' = A ⊗ B' ⊗ Γ` are flips of each other. -/
theorem isFlipA_triangle {S S₁ S₂ : Finset (U ⊗[K] V ⊗[K] W)}
    (hchar : (2 : K) = 0)
    {A : U} {B B' : V} {Γ Γ' : W}
    (hcard₁ : S.card = S₁.card) (hcard₂ : S.card = S₂.card)
    (h1 : A ⊗ₜ[K] B ⊗ₜ[K] Γ ∈ S) (h2 : A ⊗ₜ[K] B' ⊗ₜ[K] Γ' ∈ S)
    (hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ ≠ A ⊗ₜ[K] B' ⊗ₜ[K] Γ')
    (hEq₁ : by
      classical
      exact (S \ {A ⊗ₜ[K] B ⊗ₜ[K] Γ, A ⊗ₜ[K] B' ⊗ₜ[K] Γ'}) ∪
        {A ⊗ₜ[K] B ⊗ₜ[K] Γ + A ⊗ₜ[K] B ⊗ₜ[K] Γ',
          A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - A ⊗ₜ[K] B ⊗ₜ[K] Γ'} = S₁)
    (hEq₂ : by
      classical
      exact (S \ {A ⊗ₜ[K] B ⊗ₜ[K] Γ, A ⊗ₜ[K] B' ⊗ₜ[K] Γ'}) ∪
        {A ⊗ₜ[K] B ⊗ₜ[K] Γ + A ⊗ₜ[K] B' ⊗ₜ[K] Γ,
          A ⊗ₜ[K] B' ⊗ₜ[K] Γ' - A ⊗ₜ[K] B' ⊗ₜ[K] Γ} = S₂) :
    IsFlipA (K := K) S₁ S₂ := by
  classical
  set T₁ := A ⊗ₜ[K] B ⊗ₜ[K] Γ
  set T₂ := A ⊗ₜ[K] B' ⊗ₜ[K] Γ'
  set U₁ := T₁ + A ⊗ₜ[K] B ⊗ₜ[K] Γ'
  set U₂ := T₂ - A ⊗ₜ[K] B ⊗ₜ[K] Γ'
  set V₁ := T₁ + A ⊗ₜ[K] B' ⊗ₜ[K] Γ
  set V₂ := T₂ - A ⊗ₜ[K] B' ⊗ₜ[K] Γ
  have hsub : ({T₁, T₂} : Finset _) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsdiff : (S \ {T₁, T₂}).card + 2 = S.card := by
    rw [← Finset.card_pair hne]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hdisj₁ : Disjoint (S \ {T₁, T₂}) {U₁, U₂} := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have hpos : 0 < ((S \ {T₁, T₂}) ∩ {U₁, U₂}).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne')
    have hcu := Finset.card_union_add_card_inter (S \ {T₁, T₂}) {U₁, U₂}
    have hpair : ({U₁, U₂} : Finset _).card ≤ 2 := Finset.card_le_two
    rw [hEq₁] at hcu
    omega
  have haddV : ∀ x : V, x + x = 0 := fun x ↦ by rw [← two_smul K x, hchar, zero_smul]
  have haddW : ∀ x : W, x + x = 0 := fun x ↦ by rw [← two_smul K x, hchar, zero_smul]
  have haddT : ∀ x : U ⊗[K] V ⊗[K] W, x + x = 0 := fun x ↦ by
    rw [← two_smul K x, hchar, zero_smul]
  have hsubV : ∀ x y : V, x - y = x + y := fun x y ↦ by
    rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_right (haddV y)).symm]
  have hsubT : ∀ x y : U ⊗[K] V ⊗[K] W, x - y = x + y := fun x y ↦ by
    rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_right (haddT y)).symm]
  have hU1_eq : U₁ = A ⊗ₜ[K] B ⊗ₜ[K] (Γ + Γ') := by
    simp [U₁, T₁, TensorProduct.tmul_add]
  have hU2_eq : U₂ = A ⊗ₜ[K] (B + B') ⊗ₜ[K] Γ' := by
    calc U₂ = A ⊗ₜ[K] (B' - B) ⊗ₜ[K] Γ' := by
          simp [U₂, T₂, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      _ = A ⊗ₜ[K] (B + B') ⊗ₜ[K] Γ' := by rw [hsubV, add_comm]
  have hS1_sdiff : S₁ \ {U₁, U₂} = S \ {T₁, T₂} := by
    rw [← hEq₁, Finset.union_sdiff_cancel_right hdisj₁]
  have hU1_mem : U₁ ∈ S₁ := by rw [← hEq₁]; simp
  have hU2_mem : U₂ ∈ S₁ := by rw [← hEq₁]; simp
  let Tstar := A ⊗ₜ[K] (B + B') ⊗ₜ[K] (Γ + Γ')
  have h1' : U₁ + Tstar = V₂ := by
    rw [hU1_eq]
    calc A ⊗ₜ[K] B ⊗ₜ[K] (Γ + Γ') + A ⊗ₜ[K] (B + B') ⊗ₜ[K] (Γ + Γ')
        = A ⊗ₜ[K] (B + (B + B')) ⊗ₜ[K] (Γ + Γ') := by
          rw [← TensorProduct.add_tmul, ← TensorProduct.tmul_add]
      _ = A ⊗ₜ[K] B' ⊗ₜ[K] (Γ + Γ') := by
          rw [← add_assoc, haddV, zero_add]
      _ = A ⊗ₜ[K] B' ⊗ₜ[K] Γ' + A ⊗ₜ[K] B' ⊗ₜ[K] Γ := by
          rw [TensorProduct.tmul_add, add_comm]
      _ = V₂ := by rw [← hsubT]
  have h2' : U₂ - Tstar = V₁ := by
    rw [hsubT, hU2_eq]
    calc A ⊗ₜ[K] (B + B') ⊗ₜ[K] Γ' + A ⊗ₜ[K] (B + B') ⊗ₜ[K] (Γ + Γ')
        = A ⊗ₜ[K] (B + B') ⊗ₜ[K] (Γ' + (Γ + Γ')) := by
          rw [← TensorProduct.tmul_add]
      _ = A ⊗ₜ[K] (B + B') ⊗ₜ[K] Γ := by
          rw [add_comm Γ Γ', ← add_assoc, haddW, zero_add]
      _ = V₁ := by
          simp only [V₁, T₁, TensorProduct.tmul_add, TensorProduct.add_tmul]
  refine ⟨hcard₁.symm.trans hcard₂, A, B, B + B', Γ + Γ', Γ', Tstar,
    hU1_eq ▸ hU1_mem, hU2_eq ▸ hU2_mem, Or.inr rfl, ?_⟩
  rw [← hU1_eq, ← hU2_eq, hS1_sdiff, h1', h2', Finset.pair_comm V₂ V₁]
  exact hEq₂

end ReducibilityReductionFlip

end Papers.arxiv_2212_01175
