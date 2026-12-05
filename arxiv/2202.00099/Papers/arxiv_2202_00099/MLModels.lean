module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v1), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Machine Learning Surrogate Models and Cross-Validation for Traffic DODE

This module formalizes the nonparametric multi-target machine learning surrogate models and
model-selection framework used to approximate the Dynamic Traffic Assignment (DTA) map:

1. **Feed-Forward Neural Networks (FNNs)** with ReLU hidden layers, a linear output layer, and
   squared $L_2$ weight regularization, built directly on `NeuralNetwork.AffineLayer`,
   `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, `NeuralNetwork.relu`, and
   `NeuralNetwork.multidimAct`.
2. **$k$-Nearest Neighbors ($k$-NN) regression** in Euclidean feature space
   `EuclideanSpace ℝ (Fin dIn)`, including existence of $k$-nearest neighbor sets, uniqueness
   under strict distance separation, linearity/convexity bounds, exact $1$-NN interpolation,
   and full-dataset averaging at $k = n$.
3. **$K$-Fold Cross-Validation** (`cvScore`, `IsKFoldPartition`, `foldMSE`), monotonicity and
   averaging bounds, the equal-sized fold pooling identity equating the $K$-fold CV score to the
   global dataset MSE, and an explicit equal-sized partition constructor specialized to the
   $5$-fold split of $200$ sample points.

## Main declarations

- FNN layers, ReLU realizations, weight penalty, and regularized MSE losses:
  `TrafficDODE.affineLayer_eval_eq_transpose_mulVec`, `TrafficDODE.affineLayerOfTranspose`,
  `TrafficDODE.affineLayerOfTranspose_eval`, `TrafficDODE.annChain_realize_relu_single`,
  `TrafficDODE.annChain_realize_relu_cons`, `TrafficDODE.annChainWeightPenaltySq`,
  `TrafficDODE.annWeightPenaltySq`, `TrafficDODE.annChainWeightPenaltySq_nonneg`,
  `TrafficDODE.annChainWeightPenaltySq_eq_zero_iff`, `TrafficDODE.annWeightPenaltySq_nonneg`,
  `TrafficDODE.annWeightPenaltySq_eq_zero_iff`, `TrafficDODE.fnnPointLoss`,
  `TrafficDODE.fnnDatasetLoss`, `TrafficDODE.fnnPointLoss_nonneg`,
  `TrafficDODE.fnnDatasetLoss_nonneg`, `TrafficDODE.fnnPointLoss_mono_reg`,
  `TrafficDODE.fnnDatasetLoss_mono_reg`, `TrafficDODE.continuous_fnnSurrogate`,
  `TrafficDODE.fnnPointLoss_eq_zero_iff`, `TrafficDODE.fnnDatasetLoss_eq_zero_iff`.
- $k$-NN regression:
  `TrafficDODE.IsKNearestSet`, `TrafficDODE.exists_isKNearestSet`,
  `TrafficDODE.isKNearestSet_unique_of_strict`, `TrafficDODE.knnPredict`,
  `TrafficDODE.knnPredict_const`, `TrafficDODE.le_knnPredict_of_forall_le`,
  `TrafficDODE.knnPredict_le_of_forall_le`, `TrafficDODE.knnPredict_nonneg`,
  `TrafficDODE.knnPredict_add`, `TrafficDODE.knnPredict_smul`,
  `TrafficDODE.knnPredict_singleton`, `TrafficDODE.knnPredict_one_exact`,
  `TrafficDODE.knnPredict_univ`.
- $K$-fold cross-validation:
  `TrafficDODE.cvScore`, `TrafficDODE.IsKFoldPartition`, `TrafficDODE.foldMSE`,
  `TrafficDODE.foldMSE_nonneg`, `TrafficDODE.cvScore_nonneg`, `TrafficDODE.cvScore_const`,
  `TrafficDODE.cvScore_mono`, `TrafficDODE.le_cvScore_of_forall_le`,
  `TrafficDODE.cvScore_le_of_forall_le`, `TrafficDODE.cvScore_foldMSE_eq_globalMSE`,
  `TrafficDODE.equalKFoldPartition`, `TrafficDODE.card_equalKFoldPartition`,
  `TrafficDODE.mem_equalKFoldPartition_iff`, `TrafficDODE.isKFoldPartition_equalKFoldPartition`,
  `TrafficDODE.exists_fiveFoldPartition_200`, `TrafficDODE.cvScore_foldMSE_fiveFold_200`.
- Non-vacuity witnesses:
  `TrafficDODE.exists_fnn_twoLayer_witness`, `TrafficDODE.exists_knn_threePoint_witness`.

## Source correspondence

From `main.tex` (`arXiv:2202.00099v1`):

- Section 4.2.2 (Machine Learning Algorithms) and Appendix B:
  FNN architecture, ReLU hidden layers, linear output layer, and $L_2$-regularized MSE objective.
- Section 4.2.2 and Appendix B ($k$-NN regression formula):
  `IsKNearestSet`, `exists_isKNearestSet`, `knnPredict`, and properties.
- Section 4.2.2 ($k$-fold CV score, Eq. (19)) and Section 6.2 ($5$-fold CV on
  $200$ sample points): `cvScore`, `IsKFoldPartition`, `foldMSE`, `cvScore_foldMSE_eq_globalMSE`,
  `equalKFoldPartition`, and `exists_fiveFoldPartition_200`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

open NeuralNetwork
open scoped Matrix

/-! ### Feed-Forward Neural Networks with ReLU Hidden Layers and L2 Weight Regularization -/

section FNN

/-- Expressing an affine layer evaluation using the double transpose of its weight matrix. -/
theorem affineLayer_eval_eq_transpose_mulVec {dIn dOut : ℕ}
    (L : AffineLayer dIn dOut) (a : Fin dIn → ℝ) :
    L.eval a = (L.weightᵀ)ᵀ *ᵥ a + L.bias := by
  rw [AffineLayer.eval_def, Matrix.transpose_transpose]

/-- Construct an `AffineLayer dIn dOut` from a column-oriented weight matrix
`W : Matrix (Fin dIn) (Fin dOut) ℝ` and bias `b : Fin dOut → ℝ`, realizing
`a ↦ Wᵀ *ᵥ a + b`. -/
def affineLayerOfTranspose {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    AffineLayer dIn dOut :=
  ⟨Wᵀ, b⟩

lemma affineLayerOfTranspose_def {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    affineLayerOfTranspose W b = ⟨Wᵀ, b⟩ := rfl

@[simp, grind =]
lemma affineLayerOfTranspose_weight {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    (affineLayerOfTranspose W b).weight = Wᵀ := rfl

@[simp, grind =]
lemma affineLayerOfTranspose_bias {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    (affineLayerOfTranspose W b).bias = b := rfl

/-- Evaluating `affineLayerOfTranspose W b` applies the transposed weight matrix `Wᵀ` plus
bias `b`. -/
@[simp, grind =]
theorem affineLayerOfTranspose_eval {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) (a : Fin dIn → ℝ) :
    (affineLayerOfTranspose W b).eval a = Wᵀ *ᵥ a + b := by
  rw [AffineLayer.eval_def, affineLayerOfTranspose_weight, affineLayerOfTranspose_bias]

/-- Realization of a single-layer FNN under ReLU applies a purely linear output layer. -/
theorem annChain_realize_relu_single {dIn dOut : ℕ}
    (L : AffineLayer dIn dOut) (x : Fin dIn → ℝ) :
    (ANNChain.single L).realize relu x = L.weight *ᵥ x + L.bias := by
  rw [ANNChain.realize_single, AffineLayer.eval_def]

/-- Realization of a multi-layer FNN under ReLU applies coordinatewise ReLU to the hidden affine
transformation and passes the activated vector to the remaining chain. -/
theorem annChain_realize_relu_cons {dIn dMid dOut : ℕ}
    (head : AffineLayer dIn dMid) (tail : ANNChain dMid dOut) (x : Fin dIn → ℝ) :
    (ANNChain.cons head tail).realize relu x =
      tail.realize relu (multidimAct relu (head.weight *ᵥ x + head.bias)) := by
  rw [ANNChain.realize_cons, AffineLayer.eval_def]

/-- Sum of squared Frobenius norms of all layer weight matrices in an `ANNChain`. -/
def annChainWeightPenaltySq : {dIn dOut : ℕ} → ANNChain dIn dOut → ℝ
  | _, _, .single L => ∑ i, ∑ j, (L.weight i j) ^ 2
  | _, _, .cons head tail =>
      (∑ i, ∑ j, (head.weight i j) ^ 2) + annChainWeightPenaltySq tail

@[simp, grind =]
lemma annChainWeightPenaltySq_single {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    annChainWeightPenaltySq (ANNChain.single L) = ∑ i, ∑ j, (L.weight i j) ^ 2 := rfl

@[simp, grind =]
lemma annChainWeightPenaltySq_cons {dIn dMid dOut : ℕ}
    (head : AffineLayer dIn dMid) (tail : ANNChain dMid dOut) :
    annChainWeightPenaltySq (ANNChain.cons head tail) =
      (∑ i, ∑ j, (head.weight i j) ^ 2) + annChainWeightPenaltySq tail := rfl

/-- Sum of squared Frobenius norms of all layer weight matrices in a bundled `ANN`. -/
def annWeightPenaltySq (Φ : ANN) : ℝ :=
  annChainWeightPenaltySq Φ.chain

lemma annWeightPenaltySq_def (Φ : ANN) :
    annWeightPenaltySq Φ = annChainWeightPenaltySq Φ.chain := rfl

@[simp, grind =]
lemma annWeightPenaltySq_mk (dIn dOut : ℕ) (c : ANNChain dIn dOut) :
    annWeightPenaltySq (ANN.mk dIn dOut c) = annChainWeightPenaltySq c := rfl

@[simp, grind =]
lemma annWeightPenaltySq_single {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    annWeightPenaltySq (ANN.single L) = ∑ i, ∑ j, (L.weight i j) ^ 2 := rfl

/-- The squared weight penalty of any `ANNChain` is nonnegative. -/
theorem annChainWeightPenaltySq_nonneg {dIn dOut : ℕ} (Φ : ANNChain dIn dOut) :
    0 ≤ annChainWeightPenaltySq Φ := by
  induction Φ with
  | single L =>
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (L.weight i j)
  | cons head tail ih =>
    rw [annChainWeightPenaltySq_cons]
    exact add_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (head.weight i j)) ih

/-- The squared weight penalty of a bundled `ANN` is nonnegative. -/
theorem annWeightPenaltySq_nonneg (Φ : ANN) : 0 ≤ annWeightPenaltySq Φ :=
  annChainWeightPenaltySq_nonneg Φ.chain

private lemma sum_sq_matrix_eq_zero_iff {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (W i j) ^ 2) = 0 ↔ W = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (W i j))]
  constructor
  · intro h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg (W i j'))] at hi
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · intro h i _
    rw [h]
    simp

/-- The squared weight penalty of an `ANNChain` vanishes if and only if every layer weight matrix
in the chain is zero. -/
theorem annChainWeightPenaltySq_eq_zero_iff {dIn dOut : ℕ} (Φ : ANNChain dIn dOut) :
    annChainWeightPenaltySq Φ = 0 ↔ ∀ k < Φ.length, (Φ.layerAt k).weight = 0 := by
  induction Φ with
  | single L =>
    rw [annChainWeightPenaltySq_single, sum_sq_matrix_eq_zero_iff]
    constructor
    · intro hW k hk
      simp only [ANNChain.length_single] at hk
      obtain rfl : k = 0 := by omega
      exact hW
    · intro h
      exact h 0 (by simp)
  | cons head tail ih =>
    rw [annChainWeightPenaltySq_cons,
      add_eq_zero_iff_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (head.weight i j))
        (annChainWeightPenaltySq_nonneg tail),
      sum_sq_matrix_eq_zero_iff, ih]
    constructor
    · rintro ⟨hhead, htail⟩ k hk
      cases k with
      | zero => exact hhead
      | succ k' =>
        simp only [ANNChain.length_cons] at hk
        exact htail k' (by omega)
    · intro h
      refine ⟨h 0 (by simp), fun k hk ↦ ?_⟩
      exact h (k + 1) (by simp; omega)

/-- The squared weight penalty of a bundled `ANN` vanishes if and only if every layer weight
matrix is zero. -/
theorem annWeightPenaltySq_eq_zero_iff (Φ : ANN) :
    annWeightPenaltySq Φ = 0 ↔ ∀ k < Φ.length, (Φ.layerAt k).weight = 0 :=
  annChainWeightPenaltySq_eq_zero_iff Φ.chain

/-- Regularized single-sample squared-error loss of a ReLU FNN at input `x` and target `y` with
$L_2$ regularization parameter `reg`. -/
def fnnPointLoss {dIn dOut : ℕ} (reg : ℝ) (x : Fin dIn → ℝ) (y : Fin dOut → ℝ)
    (Φ : ANNChain dIn dOut) : ℝ :=
  (∑ j, (y j - Φ.realize relu x j) ^ 2) + reg * annChainWeightPenaltySq Φ

lemma fnnPointLoss_def {dIn dOut : ℕ} (reg : ℝ) (x : Fin dIn → ℝ) (y : Fin dOut → ℝ)
    (Φ : ANNChain dIn dOut) :
    fnnPointLoss reg x y Φ =
      (∑ j, (y j - Φ.realize relu x j) ^ 2) + reg * annChainWeightPenaltySq Φ := rfl

/-- Regularized mean squared error loss of a ReLU FNN over a finite dataset `(xData, yData)` of
size `n` with $L_2$ regularization parameter `reg`. -/
noncomputable def fnnDatasetLoss {n dIn dOut : ℕ} (reg : ℝ) (xData : Fin n → Fin dIn → ℝ)
    (yData : Fin n → Fin dOut → ℝ) (Φ : ANNChain dIn dOut) : ℝ :=
  (∑ i, ∑ j, (yData i j - Φ.realize relu (xData i) j) ^ 2) / (n : ℝ) +
    reg * annChainWeightPenaltySq Φ

lemma fnnDatasetLoss_def {n dIn dOut : ℕ} (reg : ℝ) (xData : Fin n → Fin dIn → ℝ)
    (yData : Fin n → Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    fnnDatasetLoss reg xData yData Φ =
      (∑ i, ∑ j, (yData i j - Φ.realize relu (xData i) j) ^ 2) / (n : ℝ) +
        reg * annChainWeightPenaltySq Φ := rfl

/-- The regularized single-sample FNN loss is nonnegative for any nonnegative regularization
parameter `reg`. -/
theorem fnnPointLoss_nonneg {dIn dOut : ℕ} {reg : ℝ} (hreg : 0 ≤ reg)
    (x : Fin dIn → ℝ) (y : Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    0 ≤ fnnPointLoss reg x y Φ := by
  rw [fnnPointLoss_def]
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    (mul_nonneg hreg (annChainWeightPenaltySq_nonneg Φ))

/-- The regularized dataset FNN loss is nonnegative for any nonnegative regularization
parameter `reg`. -/
theorem fnnDatasetLoss_nonneg {n dIn dOut : ℕ} {reg : ℝ} (hreg : 0 ≤ reg)
    (xData : Fin n → Fin dIn → ℝ) (yData : Fin n → Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    0 ≤ fnnDatasetLoss reg xData yData Φ := by
  rw [fnnDatasetLoss_def]
  exact add_nonneg
    (div_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (Nat.cast_nonneg n))
    (mul_nonneg hreg (annChainWeightPenaltySq_nonneg Φ))

/-- The regularized single-sample FNN loss is monotone nondecreasing in the regularization
parameter `reg`. -/
theorem fnnPointLoss_mono_reg {dIn dOut : ℕ} {reg₁ reg₂ : ℝ} (hreg : reg₁ ≤ reg₂)
    (x : Fin dIn → ℝ) (y : Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    fnnPointLoss reg₁ x y Φ ≤ fnnPointLoss reg₂ x y Φ := by
  rw [fnnPointLoss_def, fnnPointLoss_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hreg (annChainWeightPenaltySq_nonneg Φ)) _

/-- The regularized dataset FNN loss is monotone nondecreasing in the regularization
parameter `reg`. -/
theorem fnnDatasetLoss_mono_reg {n dIn dOut : ℕ} {reg₁ reg₂ : ℝ} (hreg : reg₁ ≤ reg₂)
    (xData : Fin n → Fin dIn → ℝ) (yData : Fin n → Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    fnnDatasetLoss reg₁ xData yData Φ ≤ fnnDatasetLoss reg₂ xData yData Φ := by
  rw [fnnDatasetLoss_def, fnnDatasetLoss_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hreg (annChainWeightPenaltySq_nonneg Φ)) _

/-- Every ReLU feed-forward neural network defines a continuous surrogate map
`(Fin dIn → ℝ) → (Fin dOut → ℝ)`. -/
theorem continuous_fnnSurrogate {dIn dOut : ℕ} (Φ : ANNChain dIn dOut) :
    Continuous (Φ.realize relu) :=
  Φ.continuous_realize continuous_relu

/-- For strictly positive regularization `reg > 0`, the single-sample FNN loss vanishes if and
only if the network reproduces `y` at `x` and has zero squared weight penalty. -/
theorem fnnPointLoss_eq_zero_iff {dIn dOut : ℕ} {reg : ℝ} (hreg : 0 < reg)
    (x : Fin dIn → ℝ) (y : Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    fnnPointLoss reg x y Φ = 0 ↔
      Φ.realize relu x = y ∧ annChainWeightPenaltySq Φ = 0 := by
  rw [fnnPointLoss_def,
    add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (mul_nonneg hreg.le (annChainWeightPenaltySq_nonneg Φ)),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _),
    mul_eq_zero]
  constructor
  · rintro ⟨hfit, hreg0 | hpen⟩
    · exact absurd hreg0 hreg.ne'
    · refine ⟨funext fun j ↦ ?_, hpen⟩
      have hj := sq_eq_zero_iff.mp (hfit j (Finset.mem_univ j))
      linarith
  · rintro ⟨hfit, hpen⟩
    refine ⟨fun j _ ↦ ?_, Or.inr hpen⟩
    rw [hfit, sub_self, sq_eq_zero_iff]

/-- For strictly positive dataset size `n > 0` and regularization `reg > 0`, the dataset FNN
loss vanishes if and only if the network interpolates every training sample and has zero
squared weight penalty. -/
theorem fnnDatasetLoss_eq_zero_iff {n dIn dOut : ℕ} (hn : 0 < n) {reg : ℝ} (hreg : 0 < reg)
    (xData : Fin n → Fin dIn → ℝ) (yData : Fin n → Fin dOut → ℝ) (Φ : ANNChain dIn dOut) :
    fnnDatasetLoss reg xData yData Φ = 0 ↔
      (∀ i, Φ.realize relu (xData i) = yData i) ∧ annChainWeightPenaltySq Φ = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fnnDatasetLoss_def,
    add_eq_zero_iff_of_nonneg
      (div_nonneg
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Nat.cast_nonneg n))
      (mul_nonneg hreg.le (annChainWeightPenaltySq_nonneg Φ)),
    div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ⟨hsum | hn0, hreg0 | hpen⟩
    · exact absurd hreg0 hreg.ne'
    · rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at hsum
      refine ⟨fun i ↦ funext fun j ↦ ?_, hpen⟩
      have hi := hsum i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)] at hi
      have hj := sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
      linarith
    · exact absurd hn0 hnR
    · exact absurd hn0 hnR
  · rintro ⟨hfit, hpen⟩
    refine ⟨Or.inl ?_, Or.inr hpen⟩
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hfit i, sub_self, sq_eq_zero_iff]

end FNN

/-! ### k-Nearest Neighbors Regression -/

section KNN

/-- Predicate characterizing a subset `N` of `k` training indices whose feature vectors are
closest to a query point `x` in Euclidean distance. -/
def IsKNearestSet {n dIn : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin dIn)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn)) (N : Finset (Fin n)) : Prop :=
  N.card = k ∧ ∀ i ∈ N, ∀ j ∉ N, dist x (xData i) ≤ dist x (xData j)

@[simp, grind =]
lemma isKNearestSet_iff {n dIn : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin dIn)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn)) (N : Finset (Fin n)) :
    IsKNearestSet xData k x N ↔
      N.card = k ∧ ∀ i ∈ N, ∀ j ∉ N, dist x (xData i) ≤ dist x (xData j) :=
  Iff.rfl

/-- Whenever `k ≤ n`, every query point `x` admits at least one `k`-nearest neighbor index set
within a dataset of `n` points. -/
theorem exists_isKNearestSet {n dIn : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin dIn))
    {k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin dIn)) :
    ∃ N : Finset (Fin n), IsKNearestSet xData k x N := by
  induction k with
  | zero =>
    exact ⟨∅, Finset.card_empty, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | succ k ih =>
    obtain ⟨N, hcard, hnear⟩ := ih (Nat.le_of_succ_le hk)
    have hS : (Finset.univ \ N).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ N := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : n ≤ k := by
        simpa [hcard] using Finset.card_le_card hsub
      omega
    obtain ⟨m, hmS, hmMin⟩ :=
      Finset.exists_min_image (Finset.univ \ N) (fun j ↦ dist x (xData j)) hS
    have hmNotN : m ∉ N := (Finset.mem_sdiff.mp hmS).2
    refine ⟨insert m N, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hmNotN, hcard]
    · intro i hi j hj
      have hjNotN : j ∉ N := fun hjN ↦ hj (Finset.mem_insert_of_mem hjN)
      rcases Finset.mem_insert.mp hi with rfl | hiN
      · exact hmMin j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjNotN⟩)
      · exact hnear i hiN j hjNotN

/-- If a `k`-nearest neighbor set `N₁` is strictly separated in distance from all outside indices,
then `N₁` is the unique `k`-nearest neighbor set for `x`. -/
theorem isKNearestSet_unique_of_strict {n dIn : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin dIn)) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin dIn)} {N₁ N₂ : Finset (Fin n)}
    (h₁ : IsKNearestSet xData k x N₁) (h₂ : IsKNearestSet xData k x N₂)
    (hstrict : ∀ i ∈ N₁, ∀ j ∉ N₁, dist x (xData i) < dist x (xData j)) :
    N₁ = N₂ := by
  by_contra hne
  have hnotSub : ¬ N₁ ⊆ N₂ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [h₁.1, h₂.1]))
  obtain ⟨i, hiN₁, hiNotN₂⟩ := Finset.not_subset.mp hnotSub
  have hnotSub' : ¬ N₂ ⊆ N₁ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [h₁.1, h₂.1])).symm
  obtain ⟨j, hjN₂, hjNotN₁⟩ := Finset.not_subset.mp hnotSub'
  have hlt : dist x (xData i) < dist x (xData j) := hstrict i hiN₁ j hjNotN₁
  have hle : dist x (xData j) ≤ dist x (xData i) := h₂.2 j hjN₂ i hiNotN₂
  linarith

/-- Multi-target $k$-NN regression prediction obtained by averaging target vectors `yData i`
over the neighbor index set `N`. -/
noncomputable def knnPredict {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ) (N : Finset (Fin n)) :
    Fin dOut → ℝ :=
  fun j ↦ (∑ i ∈ N, yData i j) / (N.card : ℝ)

lemma knnPredict_def {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ) (N : Finset (Fin n)) :
    knnPredict yData N = fun j ↦ (∑ i ∈ N, yData i j) / (N.card : ℝ) := rfl

@[simp, grind =]
lemma knnPredict_apply {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ)
    (N : Finset (Fin n)) (j : Fin dOut) :
    knnPredict yData N j = (∑ i ∈ N, yData i j) / (N.card : ℝ) := rfl

/-- Averaging a constant target function over any nonempty neighbor set returns that constant. -/
theorem knnPredict_const {n dOut : ℕ} (c : Fin dOut → ℝ) {N : Finset (Fin n)} (hN : N.Nonempty) :
    knnPredict (fun _ ↦ c) N = c := by
  have hcard : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.card_pos.ne'
  ext j
  rw [knnPredict_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

/-- If every neighbor target coordinate is at least `c`, then the $k$-NN prediction coordinate is
at least `c` for any nonempty neighbor set `N`. -/
theorem le_knnPredict_of_forall_le {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ)
    {N : Finset (Fin n)} (hN : N.Nonempty) (j : Fin dOut) (c : ℝ)
    (h : ∀ i ∈ N, c ≤ yData i j) :
    c ≤ knnPredict yData N j := by
  have hpos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN.card_pos
  rw [knnPredict_apply, le_div_iff₀ hpos]
  calc
    c * (N.card : ℝ) = ∑ _i ∈ N, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ N, yData i j := Finset.sum_le_sum h

/-- If every neighbor target coordinate is at most `c`, then the $k$-NN prediction coordinate is
at most `c` for any nonempty neighbor set `N`. -/
theorem knnPredict_le_of_forall_le {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ)
    {N : Finset (Fin n)} (hN : N.Nonempty) (j : Fin dOut) (c : ℝ)
    (h : ∀ i ∈ N, yData i j ≤ c) :
    knnPredict yData N j ≤ c := by
  have hpos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN.card_pos
  rw [knnPredict_apply, div_le_iff₀ hpos]
  calc
    ∑ i ∈ N, yData i j ≤ ∑ _i ∈ N, c := Finset.sum_le_sum h
    _ = c * (N.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Nonnegative target coordinates yield a nonnegative $k$-NN prediction. -/
theorem knnPredict_nonneg {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ)
    (N : Finset (Fin n)) (j : Fin dOut) (h : ∀ i ∈ N, 0 ≤ yData i j) :
    0 ≤ knnPredict yData N j :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg N.card)

/-- The $k$-NN predictor is additive in the target table. -/
theorem knnPredict_add {n dOut : ℕ} (y₁ y₂ : Fin n → Fin dOut → ℝ) (N : Finset (Fin n)) :
    knnPredict (y₁ + y₂) N = knnPredict y₁ N + knnPredict y₂ N := by
  ext j
  simp [knnPredict_apply, Finset.sum_add_distrib, add_div]

/-- The $k$-NN predictor is homogeneous under scalar multiplication of the target table. -/
theorem knnPredict_smul {n dOut : ℕ} (a : ℝ) (yData : Fin n → Fin dOut → ℝ) (N : Finset (Fin n)) :
    knnPredict (a • yData) N = a • knnPredict yData N := by
  ext j
  simp [knnPredict_apply, ← Finset.mul_sum, mul_div_assoc]

/-- Predicting from a singleton neighbor set `{i₀}` returns the exact target `yData i₀`. -/
@[simp, grind =]
theorem knnPredict_singleton {n dOut : ℕ} (yData : Fin n → Fin dOut → ℝ) (i₀ : Fin n) :
    knnPredict yData {i₀} = yData i₀ := by
  ext j
  simp [knnPredict_apply]

/-- For $1$-NN queried at a training point `xData i₀` distinct from all other training points,
the unique $1$-nearest set is `{i₀}` and the prediction exactly recovers `yData i₀`. -/
theorem knnPredict_one_exact {n dIn dOut : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin dIn)) (yData : Fin n → Fin dOut → ℝ)
    (i₀ : Fin n) {N : Finset (Fin n)}
    (hN : IsKNearestSet xData 1 (xData i₀) N)
    (huniq : ∀ j ≠ i₀, xData j ≠ xData i₀) :
    N = {i₀} ∧ knnPredict yData N = yData i₀ := by
  have hi₀ : i₀ ∈ N := by
    by_contra hnot
    have hnonempty : N.Nonempty := Finset.card_pos.mp (hN.1.symm ▸ Nat.zero_lt_one)
    obtain ⟨i, hiN⟩ := hnonempty
    have hne : i ≠ i₀ := fun heq ↦ hnot (heq ▸ hiN)
    have hle : dist (xData i₀) (xData i) ≤ dist (xData i₀) (xData i₀) := hN.2 i hiN i₀ hnot
    rw [dist_self] at hle
    have hzero : dist (xData i₀) (xData i) = 0 := le_antisymm hle dist_nonneg
    exact huniq i hne (dist_eq_zero.mp hzero).symm
  have hEq : N = {i₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi₀) (by simp [hN.1])).symm
  exact ⟨hEq, by rw [hEq, knnPredict_singleton]⟩

/-- When `k = n`, the only `n`-nearest neighbor set is `Finset.univ`, and $k$-NN averages over
the entire training dataset. -/
theorem knnPredict_univ {n dIn dOut : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin dIn)) (yData : Fin n → Fin dOut → ℝ)
    (x : EuclideanSpace ℝ (Fin dIn)) {N : Finset (Fin n)}
    (hN : IsKNearestSet xData n x N) :
    N = Finset.univ ∧ knnPredict yData N = fun j ↦ (∑ i : Fin n, yData i j) / (n : ℝ) := by
  have hEq : N = Finset.univ :=
    Finset.eq_univ_of_card N (hN.1.trans (Fintype.card_fin n).symm)
  refine ⟨hEq, ?_⟩
  ext j
  rw [hEq, knnPredict_apply, Finset.card_univ, Fintype.card_fin]

end KNN

/-! ### K-Fold Cross-Validation -/

section CrossValidation

/-- Overall $K$-fold cross-validation score defined as the arithmetic mean of the $K$ fold-level
mean squared error estimates. -/
noncomputable def cvScore {K : ℕ} (foldMSE : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, foldMSE i) / (K : ℝ)

lemma cvScore_def {K : ℕ} (foldMSE : Fin K → ℝ) :
    cvScore foldMSE = (∑ i : Fin K, foldMSE i) / (K : ℝ) := rfl

/-- Predicate stating that `folds : Fin K → Finset (Fin n)` partitions `Fin n` into `K`
pairwise disjoint folds whose union is `Finset.univ`. -/
def IsKFoldPartition {n K : ℕ} (folds : Fin K → Finset (Fin n)) : Prop :=
  Pairwise (Function.onFun Disjoint folds) ∧ Finset.univ.biUnion folds = Finset.univ

@[simp, grind =]
lemma isKFoldPartition_iff {n K : ℕ} (folds : Fin K → Finset (Fin n)) :
    IsKFoldPartition folds ↔
      Pairwise (Function.onFun Disjoint folds) ∧ Finset.univ.biUnion folds = Finset.univ :=
  Iff.rfl

/-- Mean squared error of predictions `yPred` against ground-truth targets `yTrue` over a
validation fold `valFold`. -/
noncomputable def foldMSE {n dOut : ℕ} (yTrue yPred : Fin n → Fin dOut → ℝ)
    (valFold : Finset (Fin n)) : ℝ :=
  (∑ i ∈ valFold, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2) / (valFold.card : ℝ)

lemma foldMSE_def {n dOut : ℕ} (yTrue yPred : Fin n → Fin dOut → ℝ)
    (valFold : Finset (Fin n)) :
    foldMSE yTrue yPred valFold =
      (∑ i ∈ valFold, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2) / (valFold.card : ℝ) := rfl

/-- Fold-level mean squared error is always nonnegative. -/
theorem foldMSE_nonneg {n dOut : ℕ} (yTrue yPred : Fin n → Fin dOut → ℝ)
    (valFold : Finset (Fin n)) :
    0 ≤ foldMSE yTrue yPred valFold :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg valFold.card)

/-- If every fold error is nonnegative, then the $K$-fold CV score is nonnegative. -/
theorem cvScore_nonneg {K : ℕ} {f : Fin K → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ cvScore f :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg K)

/-- For `K > 0`, the $K$-fold CV score of a constant error profile equals that constant. -/
theorem cvScore_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    cvScore (fun _ : Fin K ↦ c) = c := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [cvScore_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hK']

/-- The $K$-fold CV score is monotone nondecreasing in each fold error. -/
theorem cvScore_mono {K : ℕ} {f₁ f₂ : Fin K → ℝ} (h : ∀ i, f₁ i ≤ f₂ i) :
    cvScore f₁ ≤ cvScore f₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg K)

/-- If `K > 0` and every fold error is at least `c`, then the $K$-fold CV score is at least `c`. -/
theorem le_cvScore_of_forall_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ f i) :
    c ≤ cvScore f := by
  calc
    c = cvScore (fun _ : Fin K ↦ c) := (cvScore_const hK c).symm
    _ ≤ cvScore f := cvScore_mono h

/-- If `K > 0` and every fold error is at most `c`, then the $K$-fold CV score is at most `c`. -/
theorem cvScore_le_of_forall_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) :
    cvScore f ≤ c := by
  calc
    cvScore f ≤ cvScore (fun _ : Fin K ↦ c) := cvScore_mono h
    _ = c := cvScore_const hK c

/-- Equal-sized fold pooling identity: for any $K$-fold partition into $K > 0$ folds of equal
size $m > 0$, the average of the fold MSEs equals the global MSE over `Finset.univ`. -/
theorem cvScore_foldMSE_eq_globalMSE {n K m dOut : ℕ}
    {folds : Fin K → Finset (Fin n)} (hpart : IsKFoldPartition folds)
    (hcard : ∀ r, (folds r).card = m) (hm : 0 < m) (hK : 0 < K)
    (yTrue yPred : Fin n → Fin dOut → ℝ) :
    cvScore (fun r ↦ foldMSE yTrue yPred (folds r)) =
      foldMSE yTrue yPred Finset.univ := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) folds :=
    fun r₁ _ r₂ _ hne ↦ hpart.1 hne
  have hcardUniv : (Finset.univ : Finset (Fin n)).card = K * m := by
    calc
      (Finset.univ : Finset (Fin n)).card = (Finset.univ.biUnion folds).card := by
        rw [hpart.2]
      _ = ∑ r : Fin K, (folds r).card := Finset.card_biUnion hdisj
      _ = ∑ _r : Fin K, m := Finset.sum_congr rfl fun r _ ↦ hcard r
      _ = K * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum :
      ∑ r : Fin K, ∑ i ∈ folds r, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2 =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2 := by
    rw [← hpart.2, Finset.sum_biUnion hdisj]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [cvScore_def, foldMSE_def]
  simp only [foldMSE_def, hcard]
  rw [hcardUniv, Nat.cast_mul, eq_div_iff (mul_ne_zero hKR hmR)]
  calc
    ((∑ r : Fin K, (∑ i ∈ folds r, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2) / (m : ℝ)) /
        (K : ℝ)) * ((K : ℝ) * (m : ℝ))
      = (∑ r : Fin K, (∑ i ∈ folds r, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2) / (m : ℝ)) *
          (m : ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hKR]
    _ = ∑ r : Fin K,
          ((∑ i ∈ folds r, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2) / (m : ℝ)) * (m : ℝ) :=
          Finset.sum_mul _ _ _
    _ = ∑ r : Fin K, ∑ i ∈ folds r, ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ div_mul_cancel₀ _ hmR
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)), ∑ j : Fin dOut, (yTrue i j - yPred i j) ^ 2 :=
          hsum

/-- Explicit equal-sized $K$-fold partition of `Fin n` into `K` contiguous blocks of size `m`
whenever `n = K * m`. -/
def equalKFoldPartition {n K m : ℕ} (hn : n = K * m) (r : Fin K) : Finset (Fin n) :=
  Finset.univ.map
    ⟨fun t : Fin m ↦
      ⟨r.val * m + t.val, by
        have hr : r.val + 1 ≤ K := r.isLt
        have ht : t.val < m := t.isLt
        have hmul : (r.val + 1) * m ≤ K * m := Nat.mul_le_mul_right m hr
        have hstep : r.val * m + m = (r.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]
        omega⟩,
     fun t₁ t₂ h ↦ by
       have hv : r.val * m + t₁.val = r.val * m + t₂.val := congrArg Fin.val h
       exact Fin.ext (by omega)⟩

/-- Each fold of `equalKFoldPartition` has cardinality `m`. -/
@[simp, grind =]
theorem card_equalKFoldPartition {n K m : ℕ} (hn : n = K * m) (r : Fin K) :
    (equalKFoldPartition hn r).card = m := by
  simp [equalKFoldPartition]

/-- Membership characterization for `equalKFoldPartition`. -/
@[simp, grind =]
lemma mem_equalKFoldPartition_iff {n K m : ℕ} (hn : n = K * m) (r : Fin K) (i : Fin n) :
    i ∈ equalKFoldPartition hn r ↔ ∃ t : Fin m, r.val * m + t.val = i.val := by
  simp only [equalKFoldPartition, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, congrArg Fin.val ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Fin.ext ht⟩

/-- `equalKFoldPartition` defines a valid $K$-fold partition of `Fin n`. -/
theorem isKFoldPartition_equalKFoldPartition {n K m : ℕ} (hn : n = K * m) :
    IsKFoldPartition (equalKFoldPartition hn) := by
  constructor
  · intro r₁ r₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨t₁, ht₁⟩ := (mem_equalKFoldPartition_iff hn r₁ i).mp hi₁
    obtain ⟨t₂, ht₂⟩ := (mem_equalKFoldPartition_iff hn r₂ i).mp hi₂
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro hm0; exact absurd t₁.isLt (by omega))
    have heq : m * r₁.val + t₁.val = m * r₂.val + t₂.val := by
      simpa [Nat.mul_comm] using ht₁.trans ht₂.symm
    have hdiv := congrArg (· / m) heq
    rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt, add_zero, add_zero] at hdiv
    exact hne (Fin.ext hdiv)
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hm : 0 < m := by
      by_contra hm0
      have hmEq : m = 0 := by omega
      have hi : i.val < K * m := hn ▸ i.isLt
      rw [hmEq, Nat.mul_zero] at hi
      omega
    have hrLt : i.val / m < K :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hn ▸ i.isLt)
    refine ⟨⟨i.val / m, hrLt⟩, (mem_equalKFoldPartition_iff hn ⟨i.val / m, hrLt⟩ i).mpr ?_⟩
    refine ⟨⟨i.val % m, Nat.mod_lt i.val hm⟩, ?_⟩
    change i.val / m * m + i.val % m = i.val
    rw [mul_comm, Nat.div_add_mod]

/-- Existence of an equal-sized $5$-fold partition of $200$ sample points into folds of size
$40$. -/
theorem exists_fiveFoldPartition_200 :
    ∃ folds : Fin 5 → Finset (Fin 200),
      IsKFoldPartition folds ∧ ∀ r, (folds r).card = 40 :=
  ⟨equalKFoldPartition (by norm_num : (200 : ℕ) = 5 * 40),
    isKFoldPartition_equalKFoldPartition _,
    card_equalKFoldPartition _⟩

/-- For the explicit $5$-fold partition of $200$ points into folds of size $40$, the $5$-fold CV
score equals the global MSE across all $200$ samples. -/
theorem cvScore_foldMSE_fiveFold_200 {dOut : ℕ}
    (yTrue yPred : Fin 200 → Fin dOut → ℝ) :
    cvScore (fun r ↦ foldMSE yTrue yPred
      (equalKFoldPartition (by norm_num : (200 : ℕ) = 5 * 40) r)) =
      foldMSE yTrue yPred Finset.univ :=
  cvScore_foldMSE_eq_globalMSE
    (isKFoldPartition_equalKFoldPartition _)
    (card_equalKFoldPartition _)
    (by decide) (by decide) yTrue yPred

end CrossValidation

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive witness for a $2$-layer ReLU FNN on `Fin 2 → Fin 2` exercising both active
and clipped ReLU branches, with exact output `(5, 1)`, squared weight penalty `12`, and
regularized point loss `3 / 25` at `reg = 1 / 100`. -/
theorem exists_fnn_twoLayer_witness :
    ∃ (Φ : ANNChain 2 2) (x y : Fin 2 → ℝ),
      Φ.length = 2 ∧
      Φ.HasPosDims ∧
      Φ.realize relu x = y ∧
      annChainWeightPenaltySq Φ = 12 ∧
      fnnPointLoss (1 / 100 : ℝ) x y Φ = 3 / 25 := by
  let L₁ : AffineLayer 2 2 :=
    { weight := Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else (-1 : ℝ)
      bias := 0 }
  let L₂ : AffineLayer 2 2 :=
    { weight := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else (0 : ℝ)
      bias := fun _ ↦ (1 : ℝ) }
  let Φ : ANNChain 2 2 := ANNChain.cons L₁ (ANNChain.single L₂)
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 : ℝ) else (1 : ℝ)
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then (5 : ℝ) else (1 : ℝ)
  have hreal : Φ.realize relu x = y := by
    ext i
    rw [annChain_realize_relu_cons, annChain_realize_relu_single]
    fin_cases i
    · simp only [L₁, L₂, x, y, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply, multidimAct_apply, relu_def]
      norm_num
    · simp only [L₁, L₂, x, y, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply, multidimAct_apply, relu_def]
      norm_num
  have hpen : annChainWeightPenaltySq Φ = 12 := by
    simp only [Φ, L₁, L₂, annChainWeightPenaltySq_cons, annChainWeightPenaltySq_single,
      Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  refine ⟨Φ, x, y, rfl, by simp [Φ], hreal, hpen, ?_⟩
  rw [fnnPointLoss_def, hreal, hpen]
  norm_num

/-- Concrete positive witness for $2$-NN regression on `Fin 3` in `EuclideanSpace ℝ (Fin 2)`:
`{0, 1}` is the unique $2$-nearest neighbor set to `(1/2, 0)` with strict separation from
index `2`, and `knnPredict` averages targets `2` and `6` to `4`. -/
theorem exists_knn_threePoint_witness :
    ∃ (xData : Fin 3 → EuclideanSpace ℝ (Fin 2)) (yData : Fin 3 → Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (N : Finset (Fin 3)),
      IsKNearestSet xData 2 x N ∧
      (∀ i ∈ N, ∀ j ∉ N, dist x (xData i) < dist x (xData j)) ∧
      N = {0, 1} ∧
      knnPredict yData N = fun _ ↦ (4 : ℝ) := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 fun c : Fin 2 ↦
    if c = 0 then t else 0
  let xData : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then pt 0 else if i = 1 then pt 1 else pt 4
  let yData : Fin 3 → Fin 2 → ℝ := fun i _ ↦
    if i = 0 then (2 : ℝ) else if i = 1 then (6 : ℝ) else (100 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) := pt (1 / 2)
  let N : Finset (Fin 3) := {0, 1}
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) = |a - b| := by
    intro a b
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [pt, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Real.dist_eq, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq_eq_abs, abs_abs]
  have hstrict : ∀ i ∈ N, ∀ j ∉ N, dist x (xData i) < dist x (xData j) := by
    intro i hi j hj
    fin_cases j
    · exact (hj (by simp [N])).elim
    · exact (hj (by simp [N])).elim
    · fin_cases i
      · change dist (pt (1 / 2)) (pt 0) < dist (pt (1 / 2)) (pt 4)
        rw [hdist, hdist]
        norm_num
      · change dist (pt (1 / 2)) (pt 1) < dist (pt (1 / 2)) (pt 4)
        rw [hdist, hdist]
        norm_num
      · exact (by simp [N] at hi)
  have hnear : IsKNearestSet xData 2 x N :=
    ⟨by decide, fun i hi j hj ↦ (hstrict i hi j hj).le⟩
  have hpred : knnPredict yData N = fun _ ↦ (4 : ℝ) := by
    ext j
    rw [knnPredict_apply]
    have hcard : N.card = 2 := by decide
    have hsum : ∑ i ∈ N, yData i j = (8 : ℝ) := by
      simp only [N, yData, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num
    rw [hsum, hcard]
    norm_num
  exact ⟨xData, yData, x, N, hnear, hstrict, rfl, hpred⟩

end Witnesses

end Papers.arxiv_2202_00099.TrafficDODE
