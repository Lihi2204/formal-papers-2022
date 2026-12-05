module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Liang, Teng Huang, Yi He, Song Deng,
   Di Wu, and Xin Luo, "Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data
   Prediction", arXiv:2212.13879 (v1), https://arxiv.org/abs/2212.13879.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Tactic.FinCases

/-!
# Base Variant Models of Multi-Metric AutoRec (`MMA-1` through `MMA-4`)

This module formalizes the foundational vector/matrix norms, binary observation masks,
feedforward AutoRec neural-network reconstructions, multi-layer weight regularizers, and the four
base variant objective functions (`MMA-1`, `MMA-2`, `MMA-3`, `MMA-4`) from Section 3.1 (Table I and
Equations (1)–(4)) of Cheng Liang, Teng Huang, Yi He, Song Deng, Di Wu, and Xin Luo,
*Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data Prediction*
(`arXiv:2212.13879v1`).

## Main declarations

- **Vector/matrix norms, Hadamard products, and observation masks**:
  - `Papers.arxiv_2212_13879.vecHadamard`, `Papers.arxiv_2212_13879.vecHadamard_def`,
    `Papers.arxiv_2212_13879.vecHadamard_apply`
  - `Papers.arxiv_2212_13879.vecL1Norm`, `Papers.arxiv_2212_13879.vecL1Norm_def`,
    `Papers.arxiv_2212_13879.vecL1Norm_nonneg`, `Papers.arxiv_2212_13879.vecL1Norm_eq_zero_iff`
  - `Papers.arxiv_2212_13879.vecL2NormSq`, `Papers.arxiv_2212_13879.vecL2NormSq_def`,
    `Papers.arxiv_2212_13879.vecL2NormSq_nonneg`, `Papers.arxiv_2212_13879.vecL2NormSq_eq_zero_iff`,
    `Papers.arxiv_2212_13879.vecL2NormSq_le_vecL1Norm_sq`
  - `Papers.arxiv_2212_13879.matL1Norm`, `Papers.arxiv_2212_13879.matL1Norm_def`,
    `Papers.arxiv_2212_13879.matL1Norm_nonneg`, `Papers.arxiv_2212_13879.matL1Norm_eq_zero_iff`
  - `Papers.arxiv_2212_13879.matFrobNormSq`, `Papers.arxiv_2212_13879.matFrobNormSq_def`,
    `matFrobNormSq_nonneg`, `matFrobNormSq_eq_zero_iff`,
    `Papers.arxiv_2212_13879.matFrobNormSq_le_matL1Norm_sq`
  - `Papers.arxiv_2212_13879.matrixL0Norm`, `Papers.arxiv_2212_13879.matrixL0Norm_def`,
    `matrixL0Norm_pos_iff`, `matrixL0Norm_eq_zero_iff`
  - `Papers.arxiv_2212_13879.IsBinaryMask`, `Papers.arxiv_2212_13879.isBinaryMask_def`,
    `Papers.arxiv_2212_13879.binaryMaskOfIndicator`,
    `Papers.arxiv_2212_13879.binaryMaskOfIndicator_eq_one`,
    `Papers.arxiv_2212_13879.binaryMaskOfIndicator_eq_zero`,
    `Papers.arxiv_2212_13879.matrixL0Norm_isBinaryMask_eq_sum`
- **AutoRec autoencoder reconstructions and weight regularizers**:
  - `Papers.arxiv_2212_13879.autoRecReconstruct`, `Papers.arxiv_2212_13879.autoRecReconstruct_def`,
    `Papers.arxiv_2212_13879.autoRecReconstruct_apply`,
    `Papers.arxiv_2212_13879.continuous_autoRecReconstruct`
  - `singleHiddenAutoRec`, `singleHiddenAutoRec_def`,
    `Papers.arxiv_2212_13879.realize_singleHiddenAutoRec_apply`
  - `Papers.arxiv_2212_13879.chainWeightL1`, `Papers.arxiv_2212_13879.chainWeightL2Sq`,
    `Papers.arxiv_2212_13879.AllWeightsZero`
- **Base variant objectives `MMA-1`–`MMA-4` (Table I & Equations (1)–(4))**:
  - `Papers.arxiv_2212_13879.maskedL1DataLoss`, `Papers.arxiv_2212_13879.maskedL2SqDataLoss`
  - `Papers.arxiv_2212_13879.mmaLoss1`, `Papers.arxiv_2212_13879.mmaLoss2`,
    `Papers.arxiv_2212_13879.mmaLoss3`, `Papers.arxiv_2212_13879.mmaLoss4`
  - `Papers.arxiv_2212_13879.mmaVariantLoss`, `Papers.arxiv_2212_13879.mmaVariantLoss_nonneg`,
    `Papers.arxiv_2212_13879.mmaVariantLoss_eq_double_sum_add`,
    `Papers.arxiv_2212_13879.mmaVariantLoss_eq_zero_iff`,
    `Papers.arxiv_2212_13879.exists_mmaLoss_four_variants_witness`

## Source correspondence

- `The_proposed_MMA_Model.tex`, Section 3.1:
  - Table I (`\label{tab:loss_reg}`, lines 9–28): `mmaVariantLoss`,
    `mmaVariantLoss_eq_double_sum_add`.
  - Equation (1) (`MMA-1`, lines 30–35): `mmaLoss1`.
  - Equation (2) (`MMA-2`, lines 37–42): `mmaLoss2`.
  - Equation (3) (`MMA-3`, lines 43–48): `mmaLoss3`.
  - Equation (4) (`MMA-4`, lines 50–55): `mmaLoss4`.
- `The_proposed_MMA_Model.tex`, Definition 1 (line 64):
  `matrixL0Norm` (`\|X\|_0`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2212_13879

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcross : 0 ≤ 2 * f a * ∑ i ∈ s, f i :=
      mul_nonneg (mul_nonneg (by norm_num) ha0) hs0
    have ih' : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    linarith

/-! ### Vector and Matrix Norms, Hadamard Products, and Observation Masks -/

section NormsAndMasks

/-- Entrywise (Hadamard) product `u ⊙ v` of two real vectors in `ℝ^m`. -/
def vecHadamard {m : ℕ} (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ u j * v j

/-- Definitional expansion of `MultiMetricAutoRec.vecHadamard`. -/
theorem vecHadamard_def {m : ℕ} (u v : Fin m → ℝ) :
    vecHadamard u v = fun j ↦ u j * v j := rfl

@[simp, grind =]
lemma vecHadamard_apply {m : ℕ} (u v : Fin m → ℝ) (j : Fin m) :
    vecHadamard u v j = u j * v j := rfl

/-- Commutativity of the vector Hadamard product. -/
theorem vecHadamard_comm {m : ℕ} (u v : Fin m → ℝ) :
    vecHadamard u v = vecHadamard v u := by
  ext j
  exact mul_comm (u j) (v j)

@[simp, grind =]
lemma vecHadamard_zero_left {m : ℕ} (v : Fin m → ℝ) :
    vecHadamard 0 v = 0 := by
  ext j
  simp

@[simp, grind =]
lemma vecHadamard_zero_right {m : ℕ} (u : Fin m → ℝ) :
    vecHadamard u 0 = 0 := by
  ext j
  simp

/-- Entrywise `L₁`-norm `‖v‖₁ = ∑ j, |v j|` of a vector `v : Fin m → ℝ`. -/
def vecL1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, |v j|

/-- Definitional expansion of `MultiMetricAutoRec.vecL1Norm`. -/
theorem vecL1Norm_def {m : ℕ} (v : Fin m → ℝ) :
    vecL1Norm v = ∑ j : Fin m, |v j| := rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma vecL1Norm_zero {m : ℕ} : vecL1Norm (0 : Fin m → ℝ) = 0 := by
  simp [vecL1Norm_def]

/-- Definiteness of `vecL1Norm`: `‖v‖₁ = 0` if and only if `v = 0`. -/
theorem vecL1Norm_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) :
    vecL1Norm v = 0 ↔ v = 0 := by
  rw [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, abs_eq_zero, forall_true_left]
  exact funext_iff.symm

/-- Entrywise squared `L₂`-norm `‖v‖₂² = ∑ j, (v j)^2` of a vector `v : Fin m → ℝ`. -/
def vecL2NormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (v j) ^ 2

/-- Definitional expansion of `MultiMetricAutoRec.vecL2NormSq`. -/
theorem vecL2NormSq_def {m : ℕ} (v : Fin m → ℝ) :
    vecL2NormSq v = ∑ j : Fin m, (v j) ^ 2 := rfl

/-- Nonnegativity of `vecL2NormSq`. -/
theorem vecL2NormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecL2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma vecL2NormSq_zero {m : ℕ} : vecL2NormSq (0 : Fin m → ℝ) = 0 := by
  simp [vecL2NormSq_def]

/-- Definiteness of `vecL2NormSq`: `‖v‖₂² = 0` if and only if `v = 0`. -/
theorem vecL2NormSq_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) :
    vecL2NormSq v = 0 ↔ v = 0 := by
  rw [vecL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_true_left]
  exact funext_iff.symm

/-- Comparison `‖v‖₂² ≤ ‖v‖₁²` for any vector `v : Fin m → ℝ`. -/
theorem vecL2NormSq_le_vecL1Norm_sq {m : ℕ} (v : Fin m → ℝ) :
    vecL2NormSq v ≤ (vecL1Norm v) ^ 2 := by
  rw [vecL2NormSq_def, vecL1Norm_def]
  have hsq : ∑ j : Fin m, (v j) ^ 2 = ∑ j : Fin m, |v j| ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm
  rw [hsq]
  exact sum_sq_le_sq_sum Finset.univ (fun j ↦ |v j|) fun j _ ↦ abs_nonneg (v j)

/-- Entrywise `L₁`-norm `‖W‖₁ = ∑ i, ∑ j, |W i j|` of a matrix `W : Matrix (Fin r) (Fin c) ℝ`. -/
def matL1Norm {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin c, |W i j|

/-- Definitional expansion of `MultiMetricAutoRec.matL1Norm`. -/
theorem matL1Norm_def {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    matL1Norm W = ∑ i : Fin r, ∑ j : Fin c, |W i j| := rfl

/-- Nonnegativity of `matL1Norm`. -/
theorem matL1Norm_nonneg {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : 0 ≤ matL1Norm W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma matL1Norm_zero {r c : ℕ} : matL1Norm (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  simp [matL1Norm_def]

/-- Definiteness of `matL1Norm`: `‖W‖₁ = 0` if and only if `W = 0`. -/
theorem matL1Norm_eq_zero_iff {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    matL1Norm W = 0 ↔ W = 0 := by
  rw [matL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  have hiff : (∀ i : Fin r, ∑ j : Fin c, |W i j| = 0) ↔ ∀ i j, W i j = 0 := by
    refine ⟨fun h i j ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j, abs_zero]⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp (h i) j
      (Finset.mem_univ j)
    exact abs_eq_zero.mp hi
  rw [hiff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by rw [h]; rfl⟩

/-- Entrywise squared `L₂` (Frobenius) norm `‖W‖₂² = ∑ i, ∑ j, (W i j)^2`. -/
def matFrobNormSq {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin c, (W i j) ^ 2

/-- Definitional expansion of `MultiMetricAutoRec.matFrobNormSq`. -/
theorem matFrobNormSq_def {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    matFrobNormSq W = ∑ i : Fin r, ∑ j : Fin c, (W i j) ^ 2 := rfl

/-- Nonnegativity of `matFrobNormSq`. -/
theorem matFrobNormSq_nonneg {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : 0 ≤ matFrobNormSq W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma matFrobNormSq_zero {r c : ℕ} : matFrobNormSq (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  simp [matFrobNormSq_def]

/-- Definiteness of `matFrobNormSq`: `‖W‖₂² = 0` if and only if `W = 0`. -/
theorem matFrobNormSq_eq_zero_iff {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    matFrobNormSq W = 0 ↔ W = 0 := by
  rw [matFrobNormSq_def]
  have h0 :
      (∑ i : Fin r, ∑ j : Fin c, (W i j) ^ 2 = 0) ↔
        ∀ i ∈ (Finset.univ : Finset (Fin r)), ∑ j : Fin c, (W i j) ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg fun (i : Fin r) _ ↦
      Finset.sum_nonneg fun (j : Fin c) _ ↦ sq_nonneg (W i j)
  rw [h0]
  simp only [Finset.mem_univ, forall_true_left]
  have hiff : (∀ i : Fin r, ∑ j : Fin c, (W i j) ^ 2 = 0) ↔ ∀ i j, W i j = 0 := by
    refine ⟨fun h i j ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j]; norm_num⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun (j' : Fin c) _ ↦ sq_nonneg (W i j')).mp
      (h i) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hi
  rw [hiff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by rw [h]; rfl⟩

/-- Comparison `‖W‖₂² ≤ ‖W‖₁²` for any real matrix `W`. -/
theorem matFrobNormSq_le_matL1Norm_sq {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    matFrobNormSq W ≤ (matL1Norm W) ^ 2 := by
  rw [matFrobNormSq_def, matL1Norm_def, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hsq : ∑ p : Fin r × Fin c, (W p.1 p.2) ^ 2 = ∑ p : Fin r × Fin c, |W p.1 p.2| ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ (sq_abs (W p.1 p.2)).symm
  rw [hsq]
  exact sum_sq_le_sq_sum Finset.univ (fun p : Fin r × Fin c ↦ |W p.1 p.2|)
    fun p _ ↦ abs_nonneg (W p.1 p.2)

/-- Matrix `L₀`-norm `‖X‖₀`: the number of nonzero entries `(j, k)` in
`X : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def matrixL0Norm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin m × Fin n ↦ X p.1 p.2 ≠ 0).card

/-- Definitional expansion of `MultiMetricAutoRec.matrixL0Norm`. -/
theorem matrixL0Norm_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    matrixL0Norm X =
      by classical exact (Finset.univ.filter fun p : Fin m × Fin n ↦ X p.1 p.2 ≠ 0).card :=
  rfl

@[simp, grind =]
lemma matrixL0Norm_zero {m n : ℕ} : matrixL0Norm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  classical
  simp [matrixL0Norm]

/-- Upper bound `‖X‖₀ ≤ m * n` on the number of nonzero entries. -/
theorem matrixL0Norm_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    matrixL0Norm X ≤ m * n := by
  classical
  unfold matrixL0Norm
  calc (Finset.univ.filter fun p : Fin m × Fin n ↦ X p.1 p.2 ≠ 0).card
      ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
    _ = m * n := by simp

/-- Positivity characterization `0 < ‖X‖₀ ↔ ∃ j k, X j k ≠ 0`. -/
theorem matrixL0Norm_pos_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    0 < matrixL0Norm X ↔ ∃ j k, X j k ≠ 0 := by
  classical
  unfold matrixL0Norm
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- Zero characterization `‖X‖₀ = 0 ↔ X = 0`. -/
theorem matrixL0Norm_eq_zero_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    matrixL0Norm X = 0 ↔ X = 0 := by
  classical
  unfold matrixL0Norm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, not_not, forall_true_left, Prod.forall]
  exact ⟨fun h ↦ Matrix.ext fun j k ↦ h j k, fun h j k ↦ by rw [h]; rfl⟩

/-- Predicate `IsBinaryMask M` asserting that every entry of `M : Matrix (Fin m) (Fin n) ℝ`
is a binary observation indicator `0` or `1`. -/
def IsBinaryMask {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j k, M j k = 0 ∨ M j k = 1

/-- Definitional expansion of `MultiMetricAutoRec.IsBinaryMask`. -/
theorem isBinaryMask_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMask M ↔ ∀ j k, M j k = 0 ∨ M j k = 1 := Iff.rfl

/-- Every entry of a binary mask is nonnegative. -/
theorem IsBinaryMask.nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMask M) (j : Fin m) (k : Fin n) : 0 ≤ M j k := by
  rcases hM j k with h | h <;> simp [h]

/-- Every entry of a binary mask is at most `1`. -/
theorem IsBinaryMask.le_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMask M) (j : Fin m) (k : Fin n) : M j k ≤ 1 := by
  rcases hM j k with h | h <;> simp [h]

/-- Binary mask entries are idempotent: `M j k * M j k = M j k`. -/
theorem IsBinaryMask.mul_self {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMask M) (j : Fin m) (k : Fin n) : M j k * M j k = M j k := by
  rcases hM j k with h | h <;> simp [h]

/-- Binary mask entries equal their absolute value: `|M j k| = M j k`. -/
theorem IsBinaryMask.abs_eq_self {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMask M) (j : Fin m) (k : Fin n) : |M j k| = M j k :=
  abs_of_nonneg (hM.nonneg j k)

/-- Construct a binary indicator mask `M` from a predicate `P : Fin m → Fin n → Prop`. -/
noncomputable def binaryMaskOfIndicator {m n : ℕ} (P : Fin m → Fin n → Prop) :
    { M : Matrix (Fin m) (Fin n) ℝ // IsBinaryMask M } :=
  ⟨Matrix.of fun j k ↦ by classical exact if P j k then 1 else 0, fun j k ↦ by
    classical
    by_cases h : P j k <;> simp [h]⟩

/-- Entry value of `binaryMaskOfIndicator P` when `P j k` holds. -/
theorem binaryMaskOfIndicator_eq_one {m n : ℕ} {P : Fin m → Fin n → Prop}
    {j : Fin m} {k : Fin n} (h : P j k) :
    (binaryMaskOfIndicator P).1 j k = 1 := by
  classical
  simp [binaryMaskOfIndicator, h]

/-- Entry value of `binaryMaskOfIndicator P` when `¬ P j k`. -/
theorem binaryMaskOfIndicator_eq_zero {m n : ℕ} {P : Fin m → Fin n → Prop}
    {j : Fin m} {k : Fin n} (h : ¬ P j k) :
    (binaryMaskOfIndicator P).1 j k = 0 := by
  classical
  simp [binaryMaskOfIndicator, h]

/-- For a binary mask `M`, `(matrixL0Norm M : ℝ)` equals the entry sum `∑ j, ∑ k, M j k`. -/
theorem matrixL0Norm_isBinaryMask_eq_sum {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMask M) :
    (matrixL0Norm M : ℝ) = ∑ j : Fin m, ∑ k : Fin n, M j k := by
  classical
  unfold matrixL0Norm
  have hsum : (∑ p : Fin m × Fin n, M p.1 p.2) = ∑ j : Fin m, ∑ k : Fin n, M j k :=
    Fintype.sum_prod_type' (fun j k ↦ M j k)
  rw [← hsum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases hM p.1 p.2 with h | h <;> simp [h]

end NormsAndMasks

/-! ### AutoRec Feedforward Autoencoder Reconstructions and Weight Regularizers -/

section AutoRecNetwork

/-- Columnwise AutoRec neural-network reconstruction `f(X; θ)` mapping each column
`x^{(k)} ∈ ℝ^m` of `X : Matrix (Fin m) (Fin n) ℝ` through `c.realize act`. -/
def autoRecReconstruct {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ c.realize act (fun i ↦ X i k) j

/-- Definitional expansion of `MultiMetricAutoRec.autoRecReconstruct`. -/
theorem autoRecReconstruct_def {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    autoRecReconstruct act c X =
      Matrix.of fun j k ↦ c.realize act (fun i ↦ X i k) j := rfl

@[simp, grind =]
lemma autoRecReconstruct_apply {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    autoRecReconstruct act c X j k = c.realize act (fun i ↦ X i k) j := rfl

/-- Continuity of `autoRecReconstruct act c` on `Matrix (Fin m) (Fin n) ℝ` when `act` is
continuous. -/
theorem continuous_autoRecReconstruct {m n : ℕ} {act : ℝ → ℝ} (ha : Continuous act)
    (c : NeuralNetwork.ANNChain m m) :
    Continuous (autoRecReconstruct act c (n := n)) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  change Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ c.realize act (fun i ↦ X i k) j
  refine (continuous_apply j).comp ((c.continuous_realize ha).comp ?_)
  exact continuous_pi fun i ↦ (continuous_apply k).comp (continuous_apply i)

/-- Canonical single-hidden-layer AutoRec architecture `x ↦ W *ᵥ act(V *ᵥ x + μ) + b`
with encoder `(V, μ)` (`h` hidden units) and decoder `(W, b)`. -/
def singleHiddenAutoRec {m h : ℕ} (V : Matrix (Fin h) (Fin m) ℝ) (μ : Fin h → ℝ)
    (W : Matrix (Fin m) (Fin h) ℝ) (b : Fin m → ℝ) : NeuralNetwork.ANNChain m m :=
  NeuralNetwork.ANNChain.cons ⟨V, μ⟩ (NeuralNetwork.ANNChain.single ⟨W, b⟩)

/-- Definitional expansion of `MultiMetricAutoRec.singleHiddenAutoRec`. -/
theorem singleHiddenAutoRec_def {m h : ℕ} (V : Matrix (Fin h) (Fin m) ℝ) (μ : Fin h → ℝ)
    (W : Matrix (Fin m) (Fin h) ℝ) (b : Fin m → ℝ) :
    singleHiddenAutoRec V μ W b =
      NeuralNetwork.ANNChain.cons ⟨V, μ⟩ (NeuralNetwork.ANNChain.single ⟨W, b⟩) := rfl

@[simp, grind =]
lemma realize_singleHiddenAutoRec_apply {m h : ℕ} (act : ℝ → ℝ)
    (V : Matrix (Fin h) (Fin m) ℝ) (μ : Fin h → ℝ)
    (W : Matrix (Fin m) (Fin h) ℝ) (b : Fin m → ℝ) (x : Fin m → ℝ) (j : Fin m) :
    (singleHiddenAutoRec V μ W b).realize act x j =
      (∑ r : Fin h, W j r * act ((∑ i : Fin m, V r i * x i) + μ r)) + b j := by
  rw [singleHiddenAutoRec_def]
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply,
    Matrix.mulVec, dotProduct]

/-- Sum of entrywise `L₁`-norms `‖w₁‖₁ + ⋯ + ‖w_I‖₁` across all affine weight matrices in `c`. -/
def chainWeightL1 : ∀ {m n : ℕ}, NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => matL1Norm L.weight
  | _, _, .cons head tail => matL1Norm head.weight + chainWeightL1 tail

@[simp, grind =]
lemma chainWeightL1_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    chainWeightL1 (NeuralNetwork.ANNChain.single L) = matL1Norm L.weight := rfl

@[simp, grind =]
lemma chainWeightL1_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    chainWeightL1 (NeuralNetwork.ANNChain.cons head tail) =
      matL1Norm head.weight + chainWeightL1 tail := rfl

/-- Nonnegativity of `chainWeightL1`. -/
theorem chainWeightL1_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ chainWeightL1 c := by
  induction c with
  | single L => exact matL1Norm_nonneg L.weight
  | cons head tail ih => exact add_nonneg (matL1Norm_nonneg head.weight) ih

@[simp, grind =]
lemma chainWeightL1_singleHiddenAutoRec {m h : ℕ} (V : Matrix (Fin h) (Fin m) ℝ) (μ : Fin h → ℝ)
    (W : Matrix (Fin m) (Fin h) ℝ) (b : Fin m → ℝ) :
    chainWeightL1 (singleHiddenAutoRec V μ W b) = matL1Norm V + matL1Norm W := rfl

/-- Sum of squared Frobenius norms `‖w₁‖₂² + ⋯ + ‖w_I‖₂²` across all weight matrices in `c`. -/
def chainWeightL2Sq : ∀ {m n : ℕ}, NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => matFrobNormSq L.weight
  | _, _, .cons head tail => matFrobNormSq head.weight + chainWeightL2Sq tail

@[simp, grind =]
lemma chainWeightL2Sq_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    chainWeightL2Sq (NeuralNetwork.ANNChain.single L) = matFrobNormSq L.weight := rfl

@[simp, grind =]
lemma chainWeightL2Sq_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    chainWeightL2Sq (NeuralNetwork.ANNChain.cons head tail) =
      matFrobNormSq head.weight + chainWeightL2Sq tail := rfl

/-- Nonnegativity of `chainWeightL2Sq`. -/
theorem chainWeightL2Sq_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ chainWeightL2Sq c := by
  induction c with
  | single L => exact matFrobNormSq_nonneg L.weight
  | cons head tail ih => exact add_nonneg (matFrobNormSq_nonneg head.weight) ih

@[simp, grind =]
lemma chainWeightL2Sq_singleHiddenAutoRec {m h : ℕ} (V : Matrix (Fin h) (Fin m) ℝ) (μ : Fin h → ℝ)
    (W : Matrix (Fin m) (Fin h) ℝ) (b : Fin m → ℝ) :
    chainWeightL2Sq (singleHiddenAutoRec V μ W b) = matFrobNormSq V + matFrobNormSq W := rfl

/-- Predicate `AllWeightsZero c` holding when every affine layer in `c` has zero weight matrix. -/
def AllWeightsZero : ∀ {m n : ℕ}, NeuralNetwork.ANNChain m n → Prop
  | _, _, .single L => L.weight = 0
  | _, _, .cons head tail => head.weight = 0 ∧ AllWeightsZero tail

@[simp, grind =]
lemma allWeightsZero_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    AllWeightsZero (NeuralNetwork.ANNChain.single L) ↔ L.weight = 0 := Iff.rfl

@[simp, grind =]
lemma allWeightsZero_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    AllWeightsZero (NeuralNetwork.ANNChain.cons head tail) ↔
      head.weight = 0 ∧ AllWeightsZero tail := Iff.rfl

/-- `chainWeightL1 c = 0` if and only if all affine weight matrices in `c` vanish. -/
theorem chainWeightL1_eq_zero_iff {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    chainWeightL1 c = 0 ↔ AllWeightsZero c := by
  induction c with
  | single L => exact matL1Norm_eq_zero_iff L.weight
  | cons head tail ih =>
    rw [chainWeightL1_cons, add_eq_zero_iff_of_nonneg (matL1Norm_nonneg _)
      (chainWeightL1_nonneg _), matL1Norm_eq_zero_iff, ih, allWeightsZero_cons]

/-- `chainWeightL2Sq c = 0` if and only if all affine weight matrices in `c` vanish. -/
theorem chainWeightL2Sq_eq_zero_iff {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    chainWeightL2Sq c = 0 ↔ AllWeightsZero c := by
  induction c with
  | single L => exact matFrobNormSq_eq_zero_iff L.weight
  | cons head tail ih =>
    rw [chainWeightL2Sq_cons, add_eq_zero_iff_of_nonneg (matFrobNormSq_nonneg _)
      (chainWeightL2Sq_nonneg _), matFrobNormSq_eq_zero_iff, ih, allWeightsZero_cons]

end AutoRecNetwork

/-! ### Base Variant Objective Functions (`MMA-1` through `MMA-4`) -/

section BaseVariantObjectives

/-- Masked columnwise `L₁` reconstruction loss
`∑ k, ‖(x^{(k)} - xHat^{(k)}) ⊙ m^{(k)}‖₁` for the `L₁`-loss base models. -/
def maskedL1DataLoss {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin n, vecL1Norm (vecHadamard (fun j ↦ X j k - Xhat j k) (fun j ↦ M j k))

/-- Definitional expansion of `MultiMetricAutoRec.maskedL1DataLoss`. -/
theorem maskedL1DataLoss_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL1DataLoss X Xhat M =
      ∑ k : Fin n, vecL1Norm (vecHadamard (fun j ↦ X j k - Xhat j k) (fun j ↦ M j k)) := rfl

/-- Hadamard-matrix form `∑ k, ∑ j, |((X - Xhat) ⊙ M) j k|` of `maskedL1DataLoss`. -/
theorem maskedL1DataLoss_eq_sum_hadamard {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL1DataLoss X Xhat M =
      ∑ k : Fin n, ∑ j : Fin m, |((X - Xhat) ⊙ M) j k| := by
  rw [maskedL1DataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vecHadamard]

/-- Double-sum entrywise form `∑ j, ∑ k, |(X j k - Xhat j k) * M j k|` of `maskedL1DataLoss`. -/
theorem maskedL1DataLoss_eq_double_sum {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL1DataLoss X Xhat M =
      ∑ j : Fin m, ∑ k : Fin n, |(X j k - Xhat j k) * M j k| := by
  rw [maskedL1DataLoss_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [vecHadamard]

/-- Nonnegativity of `maskedL1DataLoss`. -/
theorem maskedL1DataLoss_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ maskedL1DataLoss X Xhat M :=
  Finset.sum_nonneg fun _ _ ↦ vecL1Norm_nonneg _

/-- Zero-loss characterization for `maskedL1DataLoss` under a binary mask `M`: it vanishes if and
only if `Xhat j k = X j k` on every observed entry `M j k = 1`. -/
theorem maskedL1DataLoss_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M) :
    maskedL1DataLoss X Xhat M = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  rw [maskedL1DataLoss_eq_double_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h j k hjk ↦ ?_, fun h j ↦ Finset.sum_eq_zero fun k _ ↦ ?_⟩
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp (h j) k
      (Finset.mem_univ k)
    rw [hjk, mul_one, abs_eq_zero, sub_eq_zero] at hj
    exact hj.symm
  · rcases hM j k with h0 | h1
    · simp [h0]
    · simp [h1, h j k h1]

/-- Masked columnwise squared `L₂` reconstruction loss
`∑ k, ‖(x^{(k)} - xHat^{(k)}) ⊙ m^{(k)}‖₂²` for the squared-`L₂`-loss base models. -/
def maskedL2SqDataLoss {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin n, vecL2NormSq (vecHadamard (fun j ↦ X j k - Xhat j k) (fun j ↦ M j k))

/-- Definitional expansion of `MultiMetricAutoRec.maskedL2SqDataLoss`. -/
theorem maskedL2SqDataLoss_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL2SqDataLoss X Xhat M =
      ∑ k : Fin n, vecL2NormSq (vecHadamard (fun j ↦ X j k - Xhat j k) (fun j ↦ M j k)) := rfl

/-- Hadamard-matrix form `∑ k, ∑ j, (((X - Xhat) ⊙ M) j k)^2` of `maskedL2SqDataLoss`. -/
theorem maskedL2SqDataLoss_eq_sum_hadamard {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL2SqDataLoss X Xhat M =
      ∑ k : Fin n, ∑ j : Fin m, (((X - Xhat) ⊙ M) j k) ^ 2 := by
  rw [maskedL2SqDataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vecHadamard]

/-- Double-sum entrywise form `∑ j, ∑ k, ((X j k - Xhat j k) * M j k)^2` of
`maskedL2SqDataLoss`. -/
theorem maskedL2SqDataLoss_eq_double_sum {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedL2SqDataLoss X Xhat M =
      ∑ j : Fin m, ∑ k : Fin n, ((X j k - Xhat j k) * M j k) ^ 2 := by
  rw [maskedL2SqDataLoss_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [vecHadamard]

/-- Nonnegativity of `maskedL2SqDataLoss`. -/
theorem maskedL2SqDataLoss_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ maskedL2SqDataLoss X Xhat M :=
  Finset.sum_nonneg fun _ _ ↦ vecL2NormSq_nonneg _

/-- Zero-loss characterization for `maskedL2SqDataLoss` under a binary mask `M`: it vanishes if
and only if `Xhat j k = X j k` on every observed entry `M j k = 1`. -/
theorem maskedL2SqDataLoss_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M) :
    maskedL2SqDataLoss X Xhat M = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  rw [maskedL2SqDataLoss_eq_double_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h j k hjk ↦ ?_, fun h j ↦ Finset.sum_eq_zero fun k _ ↦ ?_⟩
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h j) k
      (Finset.mem_univ k)
    rw [hjk, mul_one, sq_eq_zero_iff, sub_eq_zero] at hj
    exact hj.symm
  · rcases hM j k with h0 | h1
    · simp [h0]
    · simp [h1, h j k h1]

/-- Objective function of `MMA-1` (`L₁` data loss plus `(lam / 2)` times `L₁` weight
regularization). -/
noncomputable def mmaLoss1 {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  maskedL1DataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL1 c

/-- Definitional expansion of `MultiMetricAutoRec.mmaLoss1`. -/
theorem mmaLoss1_def {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaLoss1 act c X M lam =
      maskedL1DataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL1 c := rfl

/-- Objective function of `MMA-2` (`L₁` data loss plus `(lam / 2)` times squared `L₂` weight
regularization). -/
noncomputable def mmaLoss2 {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  maskedL1DataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL2Sq c

/-- Definitional expansion of `MultiMetricAutoRec.mmaLoss2`. -/
theorem mmaLoss2_def {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaLoss2 act c X M lam =
      maskedL1DataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL2Sq c := rfl

/-- Objective function of `MMA-3` (squared `L₂` data loss plus `(lam / 2)` times `L₁` weight
regularization). -/
noncomputable def mmaLoss3 {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  maskedL2SqDataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL1 c

/-- Definitional expansion of `MultiMetricAutoRec.mmaLoss3`. -/
theorem mmaLoss3_def {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaLoss3 act c X M lam =
      maskedL2SqDataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL1 c := rfl

/-- Objective function of `MMA-4` (squared `L₂` data loss plus `(lam / 2)` times squared `L₂` weight
regularization). -/
noncomputable def mmaLoss4 {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  maskedL2SqDataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL2Sq c

/-- Definitional expansion of `MultiMetricAutoRec.mmaLoss4`. -/
theorem mmaLoss4_def {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaLoss4 act c X M lam =
      maskedL2SqDataLoss X (autoRecReconstruct act c X) M + (lam / 2) * chainWeightL2Sq c := rfl

/-- Unified objective function for the four Multi-Metric AutoRec base models `MMA-1` (`0`),
`MMA-2` (`1`), `MMA-3` (`2`), and `MMA-4` (`3`). -/
noncomputable def mmaVariantLoss {m n : ℕ} (t : Fin 4) (act : ℝ → ℝ)
    (c : NeuralNetwork.ANNChain m m) (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  match t with
  | ⟨0, _⟩ => mmaLoss1 act c X M lam
  | ⟨1, _⟩ => mmaLoss2 act c X M lam
  | ⟨2, _⟩ => mmaLoss3 act c X M lam
  | ⟨3, _⟩ => mmaLoss4 act c X M lam

/-- Definitional expansion of `MultiMetricAutoRec.mmaVariantLoss`. -/
theorem mmaVariantLoss_def {m n : ℕ} (t : Fin 4) (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss t act c X M lam =
      match t with
      | ⟨0, _⟩ => mmaLoss1 act c X M lam
      | ⟨1, _⟩ => mmaLoss2 act c X M lam
      | ⟨2, _⟩ => mmaLoss3 act c X M lam
      | ⟨3, _⟩ => mmaLoss4 act c X M lam := rfl

@[simp, grind =]
lemma mmaVariantLoss_zero {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss 0 act c X M lam = mmaLoss1 act c X M lam := rfl

@[simp, grind =]
lemma mmaVariantLoss_one {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss 1 act c X M lam = mmaLoss2 act c X M lam := rfl

@[simp, grind =]
lemma mmaVariantLoss_two {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss 2 act c X M lam = mmaLoss3 act c X M lam := rfl

@[simp, grind =]
lemma mmaVariantLoss_three {m n : ℕ} (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss 3 act c X M lam = mmaLoss4 act c X M lam := rfl

/-- Nonnegativity of all four base model objectives `mmaVariantLoss t` when `0 ≤ lam`. -/
theorem mmaVariantLoss_nonneg {m n : ℕ} (t : Fin 4) (act : ℝ → ℝ) (c : NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ mmaVariantLoss t act c X M lam := by
  have hlam2 : 0 ≤ lam / 2 := div_nonneg hlam (by norm_num)
  fin_cases t
  · exact add_nonneg (maskedL1DataLoss_nonneg _ _ _) (mul_nonneg hlam2 (chainWeightL1_nonneg c))
  · exact add_nonneg (maskedL1DataLoss_nonneg _ _ _) (mul_nonneg hlam2 (chainWeightL2Sq_nonneg c))
  · exact add_nonneg (maskedL2SqDataLoss_nonneg _ _ _) (mul_nonneg hlam2 (chainWeightL1_nonneg c))
  · exact add_nonneg (maskedL2SqDataLoss_nonneg _ _ _) (mul_nonneg hlam2 (chainWeightL2Sq_nonneg c))

/-- Entrywise loss plus regularization representation for `mmaVariantLoss` across all four base
model variants. -/
theorem mmaVariantLoss_eq_double_sum_add {m n : ℕ} (t : Fin 4) (act : ℝ → ℝ)
    (c : NeuralNetwork.ANNChain m m) (X M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    mmaVariantLoss t act c X M lam =
      (∑ j : Fin m, ∑ k : Fin n,
        if t.val < 2 then |(X j k - autoRecReconstruct act c X j k) * M j k|
        else ((X j k - autoRecReconstruct act c X j k) * M j k) ^ 2) +
      (lam / 2) * (if t.val % 2 = 0 then chainWeightL1 c else chainWeightL2Sq c) := by
  fin_cases t <;>
    simp [mmaLoss1_def, mmaLoss2_def, mmaLoss3_def, mmaLoss4_def,
      maskedL1DataLoss_eq_double_sum, maskedL2SqDataLoss_eq_double_sum]

/-- Zero-objective characterization for `mmaVariantLoss` when `0 < lam` and `M` is a binary mask:
the objective vanishes if and only if all affine layer weights vanish and the reconstruction
matches `X` on every observed entry `M j k = 1`. -/
theorem mmaVariantLoss_eq_zero_iff {m n : ℕ} (t : Fin 4) (act : ℝ → ℝ)
    (c : NeuralNetwork.ANNChain m m) (X : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M) {lam : ℝ} (hlam : 0 < lam) :
    mmaVariantLoss t act c X M lam = 0 ↔
      (∀ j k, M j k = 1 → autoRecReconstruct act c X j k = X j k) ∧ AllWeightsZero c := by
  have hlam2 : 0 < lam / 2 := div_pos hlam (by norm_num)
  rcases t with ⟨_ | _ | _ | _ | k, hk⟩
  · dsimp only [mmaVariantLoss]
    rw [mmaLoss1_def,
      add_eq_zero_iff_of_nonneg (maskedL1DataLoss_nonneg _ _ _)
        (mul_nonneg hlam2.le (chainWeightL1_nonneg c)),
      maskedL1DataLoss_eq_zero_iff _ _ hM, mul_eq_zero, or_iff_right hlam2.ne',
      chainWeightL1_eq_zero_iff]
  · dsimp only [mmaVariantLoss]
    rw [mmaLoss2_def,
      add_eq_zero_iff_of_nonneg (maskedL1DataLoss_nonneg _ _ _)
        (mul_nonneg hlam2.le (chainWeightL2Sq_nonneg c)),
      maskedL1DataLoss_eq_zero_iff _ _ hM, mul_eq_zero, or_iff_right hlam2.ne',
      chainWeightL2Sq_eq_zero_iff]
  · dsimp only [mmaVariantLoss]
    rw [mmaLoss3_def,
      add_eq_zero_iff_of_nonneg (maskedL2SqDataLoss_nonneg _ _ _)
        (mul_nonneg hlam2.le (chainWeightL1_nonneg c)),
      maskedL2SqDataLoss_eq_zero_iff _ _ hM, mul_eq_zero, or_iff_right hlam2.ne',
      chainWeightL1_eq_zero_iff]
  · dsimp only [mmaVariantLoss]
    rw [mmaLoss4_def,
      add_eq_zero_iff_of_nonneg (maskedL2SqDataLoss_nonneg _ _ _)
        (mul_nonneg hlam2.le (chainWeightL2Sq_nonneg c)),
      maskedL2SqDataLoss_eq_zero_iff _ _ hM, mul_eq_zero, or_iff_right hlam2.ne',
      chainWeightL2Sq_eq_zero_iff]
  · omega

private lemma chainWeightL2Sq_le_chainWeightL1_of_le_one {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (hc : chainWeightL1 c ≤ 1) :
    chainWeightL2Sq c ≤ chainWeightL1 c := by
  induction c with
  | single L =>
    rw [chainWeightL2Sq_single, chainWeightL1_single]
    have h1 : matL1Norm L.weight ≤ 1 := by simpa using hc
    calc matFrobNormSq L.weight
        ≤ (matL1Norm L.weight) ^ 2 := matFrobNormSq_le_matL1Norm_sq L.weight
      _ ≤ matL1Norm L.weight := by nlinarith [matL1Norm_nonneg L.weight]
  | cons head tail ih =>
    rw [chainWeightL1_cons] at hc
    have hhead : matL1Norm head.weight ≤ 1 := by linarith [chainWeightL1_nonneg tail]
    have htail : chainWeightL1 tail ≤ 1 := by linarith [matL1Norm_nonneg head.weight]
    have h1 : matFrobNormSq head.weight ≤ matL1Norm head.weight := by
      calc matFrobNormSq head.weight
          ≤ (matL1Norm head.weight) ^ 2 := matFrobNormSq_le_matL1Norm_sq head.weight
        _ ≤ matL1Norm head.weight := by nlinarith [matL1Norm_nonneg head.weight]
    rw [chainWeightL2Sq_cons, chainWeightL1_cons]
    exact add_le_add h1 (ih htail)

/-- Regularizer comparison: when `chainWeightL1 c ≤ 1` and `0 ≤ lam`, `MMA-2` (`L₂²` reg) is at
most `MMA-1` (`L₁` reg). -/
theorem mmaLoss2_le_mmaLoss1_of_chainWeightL1_le_one {m n : ℕ} (act : ℝ → ℝ)
    (c : NeuralNetwork.ANNChain m m) (X M : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hc : chainWeightL1 c ≤ 1) :
    mmaLoss2 act c X M lam ≤ mmaLoss1 act c X M lam := by
  rw [mmaLoss2_def, mmaLoss1_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (chainWeightL2Sq_le_chainWeightL1_of_le_one c hc)
      (div_nonneg hlam (by norm_num))) _

/-- Regularizer comparison for `L₂²` data loss: when `chainWeightL1 c ≤ 1` and `0 ≤ lam`,
`mmaLoss4 ≤ mmaLoss3`. -/
theorem mmaLoss4_le_mmaLoss3_of_chainWeightL1_le_one {m n : ℕ} (act : ℝ → ℝ)
    (c : NeuralNetwork.ANNChain m m) (X M : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hc : chainWeightL1 c ≤ 1) :
    mmaLoss4 act c X M lam ≤ mmaLoss3 act c X M lam := by
  rw [mmaLoss4_def, mmaLoss3_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (chainWeightL2Sq_le_chainWeightL1_of_le_one c hc)
      (div_nonneg hlam (by norm_num))) _

/-! ### Non-Vacuity Witness on Sigmoid AutoRec Networks -/

section Witness

private noncomputable def witnessX2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then 3 else if j = 1 ∧ k = 1 then 1 else 0

private noncomputable def witnessM2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) then 1 else 0

private noncomputable def witnessNet2 : NeuralNetwork.ANNChain 2 2 :=
  singleHiddenAutoRec
    (Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ 0) (fun _ ↦ 0)
    (Matrix.of fun j (_ : Fin 2) ↦ if j = 0 then (1 / 2 : ℝ) else 0) (fun _ ↦ 0)

/-- Non-vacuity witness: on a sparse `2 × 2` rating matrix `X` (`‖X‖₀ = 2`) with binary observation
mask `M` (`IsBinaryMask M`) and a `Real.sigmoid`-activated 1-hidden-layer AutoRec network, all
four base variant objectives `mmaVariantLoss t` (`t = 0, 1, 2, 3`) are strictly positive and
pairwise distinct. -/
theorem exists_mmaLoss_four_variants_witness :
    ∃ (X M : Matrix (Fin 2) (Fin 2) ℝ) (c : NeuralNetwork.ANNChain 2 2),
      IsBinaryMask M ∧
      matrixL0Norm X = 2 ∧
      (∀ t : Fin 4, 0 < mmaVariantLoss t Real.sigmoid c X M 2) ∧
      (∀ s t : Fin 4, s ≠ t →
        mmaVariantLoss s Real.sigmoid c X M 2 ≠ mmaVariantLoss t Real.sigmoid c X M 2) := by
  have hM : IsBinaryMask witnessM2 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [witnessM2]
  have hL0 : matrixL0Norm witnessX2 = 2 := by
    classical
    unfold matrixL0Norm
    have hcard :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ witnessX2 p.1 p.2 ≠ 0) =
          {(0, 0), (1, 1)} := by
      ext ⟨j, k⟩
      erw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, witnessX2, Matrix.of_apply]
      fin_cases j <;> fin_cases k <;> simp
    rw [hcard]
    decide
  have hrec00 : autoRecReconstruct Real.sigmoid witnessNet2 witnessX2 0 0 = 1 / 2 := by
    simp only [autoRecReconstruct_apply, witnessNet2, realize_singleHiddenAutoRec_apply]
    simp [Real.sigmoid_zero]
  have hrec11 : autoRecReconstruct Real.sigmoid witnessNet2 witnessX2 1 1 = 0 := by
    simp only [autoRecReconstruct_apply, witnessNet2, realize_singleHiddenAutoRec_apply]
    simp
  have hl1 : maskedL1DataLoss witnessX2 (autoRecReconstruct Real.sigmoid witnessNet2 witnessX2)
      witnessM2 = 7 / 2 := by
    rw [maskedL1DataLoss_eq_double_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessM2, Matrix.of_apply, Fin.isValue]
    have hx00 : witnessX2 0 0 = 3 := by simp [witnessX2]
    have hx11 : witnessX2 1 1 = 1 := by simp [witnessX2]
    rw [hx00, hx11, hrec00, hrec11]
    norm_num
  have hl2 : maskedL2SqDataLoss witnessX2 (autoRecReconstruct Real.sigmoid witnessNet2 witnessX2)
      witnessM2 = 29 / 4 := by
    rw [maskedL2SqDataLoss_eq_double_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessM2, Matrix.of_apply, Fin.isValue]
    have hx00 : witnessX2 0 0 = 3 := by simp [witnessX2]
    have hx11 : witnessX2 1 1 = 1 := by simp [witnessX2]
    rw [hx00, hx11, hrec00, hrec11]
    norm_num
  have hw1 : chainWeightL1 witnessNet2 = 1 := by
    simp only [witnessNet2, chainWeightL1_singleHiddenAutoRec, matL1Norm_def]
    simp
  have hw2 : chainWeightL2Sq witnessNet2 = 1 / 2 := by
    simp only [witnessNet2, chainWeightL2Sq_singleHiddenAutoRec, matFrobNormSq_def]
    simp
    norm_num
  have hv : ∀ t : Fin 4,
      mmaVariantLoss t Real.sigmoid witnessNet2 witnessX2 witnessM2 2 =
        if t.val = 0 then 9 / 2 else if t.val = 1 then 4
        else if t.val = 2 then 33 / 4 else 31 / 4 := by
    intro t
    rw [mmaVariantLoss_def]
    rcases t with ⟨_ | _ | _ | _ | k, hk⟩
    · dsimp only; rw [mmaLoss1_def, hl1, hw1]; norm_num
    · dsimp only; rw [mmaLoss2_def, hl1, hw2]; norm_num
    · dsimp only; rw [mmaLoss3_def, hl2, hw1]; norm_num
    · dsimp only; rw [mmaLoss4_def, hl2, hw2]; norm_num
    · omega
  refine ⟨witnessX2, witnessM2, witnessNet2, hM, hL0, ?_, ?_⟩
  · intro t
    rw [hv t]
    fin_cases t <;> dsimp only <;> norm_num
  · intro s t hst
    rw [hv s, hv t]
    have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
    fin_cases s <;> fin_cases t <;> dsimp only <;> first | exact absurd rfl hne | norm_num

end Witness

end BaseVariantObjectives

end Papers.arxiv_2212_13879
