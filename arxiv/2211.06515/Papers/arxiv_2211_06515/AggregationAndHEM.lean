module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ponce, Ruipeng Li, Christina Mao,
   Panayot Vassilevski, "Multilevel-in-Layer Training for Deep Neural Network Regression",
   arXiv:2211.06515 (v1), https://arxiv.org/abs/2211.06515. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06515.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.Data.Finset.Max

/-!
# Aggregation Coarsening Operators and Greedy Heavy Edge Matching

Formalization of unweighted and row-norm-weighted neuron aggregation operators, ReLU and
leaky-ReLU activation commutation, and the greedy Heavy Edge Matching (HEM) coarsening
algorithm, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.06515».aggRestriction`,
  `Papers.«arxiv-2211.06515».aggRestriction_mul_aggProlongation`: unweighted aggregate-averaging
  restriction $\pi_k$ and projection identity $\pi_k P_k = I$.
- `Papers.«arxiv-2211.06515».aggProlongation_mulVec_multidimAct_of_partition`,
  `Papers.«arxiv-2211.06515».aggRestriction_mulVec_relu_eq_of_same_sign`,
  `Papers.«arxiv-2211.06515».exists_aggRestriction_relu_ne_of_opposite_sign`: exact commutation
  of piecewise-constant prolongation with activations, sign-consistent ReLU restriction
  commutation, and opposite-sign non-commutation witness (alongside `leakyRelu`).
- `Papers.«arxiv-2211.06515».weightedAggProlongation`,
  `Papers.«arxiv-2211.06515».weightedAggRestriction`,
  `Papers.«arxiv-2211.06515».weightedAggProjector_row_invariant`: row-norm-weighted aggregation
  $(\tilde{\pi}_k, \tilde{P}_k)$, diagonal Gram identity, projection
  $\tilde{\pi}_k \tilde{P}_k = I$, and exact invariance of positively collinear paired neuron rows
  under $\tilde{P}_k \tilde{\pi}_k$.
- `Papers.«arxiv-2211.06515».greedyHEM`, `Papers.«arxiv-2211.06515».greedyHEM_spec`,
  `Papers.«arxiv-2211.06515».aggRestriction_mul_aggProlongation_greedyHEM`: greedy Heavy Edge
  Matching algorithm producing an involutive partner map $\pi(\pi(i)) = i$, aggregate assignment
  $\zeta(\pi(i)) = \zeta(i)$, singleton/pair aggregates of cardinality $1$ or $2$, and an exact
  `Matrix.IsAggregatePartition`.

## Source correspondence

- `arXiv:2211.06515v1`, Section 5.4 (`fas.tex`, Equations `pi and P`, `relu`,
  `weighted pi and P`).
- `arXiv:2211.06515v1`, Section 5.5 (`fas.tex`, Algorithm `alg:greedyhem`).
-/

public section

namespace Papers.arxiv_2211_06515

open scoped InnerProductSpace Matrix

/-! ### 1. Unweighted and Row-Norm-Weighted Aggregation and Activation Commutation -/

section AggregationOperators

/-- Unweighted aggregate-averaging restriction matrix $\pi(G)$ whose $(j, i)$ entry equals
$|G_j|^{-1}$ when fine neuron $i$ belongs to coarse aggregate $G_j$ and $0$ otherwise. -/
noncomputable def aggRestriction {I J : Type*} (G : J → Finset I) : Matrix J I ℝ := by
  classical
  exact Matrix.of fun j i ↦ if i ∈ G j then ((G j).card : ℝ)⁻¹ else 0

theorem aggRestriction_def {I J : Type*} [DecidableEq I] (G : J → Finset I) :
    aggRestriction G =
      Matrix.of fun j i ↦ if i ∈ G j then ((G j).card : ℝ)⁻¹ else 0 := by
  ext j i
  classical
  simp [aggRestriction]

@[simp, grind =]
theorem aggRestriction_apply {I J : Type*} [DecidableEq I] (G : J → Finset I) (j : J) (i : I) :
    aggRestriction G j i = if i ∈ G j then ((G j).card : ℝ)⁻¹ else 0 := by
  classical
  simp [aggRestriction]

theorem aggRestriction_eq_diagonal_inv_mul_transpose {I J : Type*} [Fintype J] [DecidableEq J]
    (G : J → Finset I) :
    aggRestriction G =
      Matrix.diagonal (fun j ↦ ((G j).card : ℝ)⁻¹) *
        (Matrix.aggProlongation G : Matrix I J ℝ)ᵀ := by
  classical
  ext j i
  rw [aggRestriction_apply, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.aggProlongation_apply]
  split_ifs <;> simp

/-- Action of `aggRestriction G`: averages the entries of $y$ over each aggregate $G_j$. -/
theorem aggRestriction_mulVec {I J : Type*} [Fintype I] (G : J → Finset I) (y : I → ℝ) (j : J) :
    (aggRestriction G *ᵥ y) j = ((G j).card : ℝ)⁻¹ * ∑ i ∈ G j, y i := by
  classical
  simp only [Matrix.mulVec, dotProduct, aggRestriction_apply, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

/-- Pairwise-aggregate specialization of `aggRestriction_mulVec`: when $|G_j| = 2$,
$(\pi(G) y)_j = \frac{1}{2} \sum_{i \in G_j} y_i$. -/
theorem aggRestriction_mulVec_of_card_two {I J : Type*} [Fintype I] {G : J → Finset I}
    (y : I → ℝ) {j : J} (hcard : (G j).card = 2) :
    (aggRestriction G *ᵥ y) j = (1 / 2 : ℝ) * ∑ i ∈ G j, y i := by
  rw [aggRestriction_mulVec, hcard]
  norm_num

/-- Singleton-aggregate specialization of `aggRestriction_mulVec`: when $G_j = \{i_0\}$,
$(\pi(G) y)_j = y_{i_0}$. -/
theorem aggRestriction_mulVec_of_singleton {I J : Type*} [Fintype I] {G : J → Finset I}
    (y : I → ℝ) {j : J} {i₀ : I} (hG : G j = {i₀}) :
    (aggRestriction G *ᵥ y) j = y i₀ := by
  rw [aggRestriction_mulVec, hG, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton]

/-- Layer projection identity $\pi(G) P(G) = I$ for any pairwise-disjoint family of nonempty
aggregates. -/
theorem aggRestriction_mul_aggProlongation {I J : Type*} [Fintype I] [DecidableEq J]
    {G : J → Finset I} (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) :
    aggRestriction G * (Matrix.aggProlongation G : Matrix I J ℝ) = 1 := by
  classical
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [aggRestriction_apply, Matrix.aggProlongation_apply]
  by_cases h : j₁ = j₂
  · subst h
    have hpos : (0 : ℝ) < ((G j₁).card : ℝ) := Nat.cast_pos.mpr (hne j₁).card_pos
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_self, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i ∈ G j₁
    · have h2 : i ∉ G j₂ := Finset.disjoint_left.mp (hG h) h1
      simp [h1, h2]
    · simp [h1]

/-- Bundle layerwise aggregate families into `LayerTransferOps` via unweighted averaging
restriction and piecewise-constant prolongation. -/
noncomputable def aggLayerTransferOps {n_L : ℕ} {d d_c : LayerDims n_L}
    (G : ∀ k : Fin (n_L + 2), Fin (d_c.width k) → Finset (Fin (d.width k))) :
    LayerTransferOps d d_c where
  π k := aggRestriction (G k)
  P k := Matrix.aggProlongation (G k)

theorem hasLayerProjection_aggLayerTransferOps {n_L : ℕ} {d d_c : LayerDims n_L}
    {G : ∀ k : Fin (n_L + 2), Fin (d_c.width k) → Finset (Fin (d.width k))}
    (hG : ∀ k, Matrix.IsAggregateFamily (G k))
    (hne : ∀ k j, (G k j).Nonempty) :
    (aggLayerTransferOps G).HasLayerProjection := by
  rw [LayerTransferOps.hasLayerProjection_iff]
  intro k
  exact aggRestriction_mul_aggProlongation (hG k) (hne k)

/-- Piecewise-constant prolongation commutes pointwise with every scalar activation $\varphi$
whenever $G$ partitions the fine neuron indices. -/
theorem aggProlongation_mulVec_act_of_partition {I J : Type*} [Fintype J]
    {G : J → Finset I} (hG : Matrix.IsAggregatePartition G) (φ : ℝ → ℝ) (z_c : J → ℝ) :
    (Matrix.aggProlongation G : Matrix I J ℝ) *ᵥ (fun j ↦ φ (z_c j)) =
      fun i ↦ φ (((Matrix.aggProlongation G : Matrix I J ℝ) *ᵥ z_c) i) := by
  ext i
  rcases hG.2 i with ⟨j, hj⟩
  rw [hG.1.aggProlongation_mulVec_of_mem (fun k ↦ φ (z_c k)) hj,
    hG.1.aggProlongation_mulVec_of_mem z_c hj]

/-- Coordinatewise `NeuralNetwork.multidimAct` form of exact prolongation commutation on
aggregate partitions: $P(G) \varphi(z_c) = \varphi(P(G) z_c)$. -/
theorem aggProlongation_mulVec_multidimAct_of_partition {n n_c : ℕ}
    {G : Fin n_c → Finset (Fin n)} (hG : Matrix.IsAggregatePartition G) (φ : ℝ → ℝ)
    (z_c : Fin n_c → ℝ) :
    (Matrix.aggProlongation G : Matrix (Fin n) (Fin n_c) ℝ) *ᵥ
        NeuralNetwork.multidimAct φ z_c =
      NeuralNetwork.multidimAct φ
        ((Matrix.aggProlongation G : Matrix (Fin n) (Fin n_c) ℝ) *ᵥ z_c) := by
  ext i
  have h := congr_fun (aggProlongation_mulVec_act_of_partition hG φ z_c) i
  simpa only [NeuralNetwork.multidimAct_def] using h

/-- Even when unaggregated fine neurons exist, `aggProlongation G` commutes with any activation
satisfying $\varphi(0) = 0$ (such as ReLU or leaky ReLU). -/
theorem aggProlongation_mulVec_act_of_map_zero {I J : Type*} [Fintype J]
    {G : J → Finset I} (hG : Matrix.IsAggregateFamily G) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (z_c : J → ℝ) :
    (Matrix.aggProlongation G : Matrix I J ℝ) *ᵥ (fun j ↦ φ (z_c j)) =
      fun i ↦ φ (((Matrix.aggProlongation G : Matrix I J ℝ) *ᵥ z_c) i) := by
  ext i
  by_cases hi : ∃ j : J, i ∈ G j
  · rcases hi with ⟨j, hj⟩
    rw [hG.aggProlongation_mulVec_of_mem (fun k ↦ φ (z_c k)) hj,
      hG.aggProlongation_mulVec_of_mem z_c hj]
  · push Not at hi
    rw [hG.aggProlongation_mulVec_of_forall_notMem (fun k ↦ φ (z_c k)) hi,
      hG.aggProlongation_mulVec_of_forall_notMem z_c hi, hφ0]

/-- Leaky ReLU activation $\varphi_\alpha(x) = x$ for $x \ge 0$ and $\alpha x$ for $x < 0$. -/
noncomputable def leakyRelu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * x

theorem leakyRelu_def (α : ℝ) :
    leakyRelu α = fun x ↦ if 0 ≤ x then x else α * x := by
  rfl

@[simp, grind =]
theorem leakyRelu_apply (α x : ℝ) :
    leakyRelu α x = if 0 ≤ x then x else α * x := by
  rfl

theorem leakyRelu_zero_right (α : ℝ) : leakyRelu α 0 = 0 := by
  simp

theorem leakyRelu_zero_slope (x : ℝ) : leakyRelu 0 x = NeuralNetwork.relu x := by
  rw [leakyRelu_apply, NeuralNetwork.relu_def]
  split_ifs with hx
  · exact (max_eq_left hx).symm
  · push Not at hx
    rw [zero_mul, max_eq_right hx.le]

/-- Positive homogeneity of `leakyRelu α`: $\varphi_\alpha(c x) = c \varphi_\alpha(x)$ for
$c \ge 0$. -/
theorem leakyRelu_mul_of_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyRelu α (c * x) = c * leakyRelu α x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [leakyRelu_apply, leakyRelu_apply]
    have hiff : 0 ≤ c * x ↔ 0 ≤ x := mul_nonneg_iff_of_pos_left hc_pos
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hx) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      ring

/-- On any nonempty aggregate $G_j$ whose pre-activations all have the same sign (all $\ge 0$ or
all $\le 0$), leaky ReLU commutes with `aggRestriction G`. -/
theorem aggRestriction_mulVec_leakyRelu_eq_of_same_sign {I J : Type*} [Fintype I]
    {G : J → Finset I} (α : ℝ) (z : I → ℝ) {j : J}
    (hsign : (∀ i ∈ G j, 0 ≤ z i) ∨ (∀ i ∈ G j, z i ≤ 0)) :
    (aggRestriction G *ᵥ fun i ↦ leakyRelu α (z i)) j =
      leakyRelu α ((aggRestriction G *ᵥ z) j) := by
  classical
  rw [aggRestriction_mulVec, aggRestriction_mulVec]
  have hinv : 0 ≤ ((G j).card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [leakyRelu_mul_of_nonneg α hinv]
  congr 1
  rcases hsign with hpos | hneg
  · have hsum : 0 ≤ ∑ i ∈ G j, z i := Finset.sum_nonneg hpos
    rw [leakyRelu_apply, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [leakyRelu_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hpos i hi) h]
  · by_cases hall0 : ∀ i ∈ G j, z i = 0
    · have hsum0 : ∑ i ∈ G j, z i = 0 := Finset.sum_eq_zero hall0
      rw [hsum0, leakyRelu_zero_right]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, leakyRelu_zero_right]
    · push Not at hall0
      rcases hall0 with ⟨i₀, hi₀, hne0⟩
      have hlt0 : z i₀ < 0 := lt_of_le_of_ne (hneg i₀ hi₀) hne0
      have hsum_lt : ∑ i ∈ G j, z i < 0 := by
        have hle_sub : ∑ i ∈ (G j).erase i₀, z i ≤ 0 :=
          Finset.sum_nonpos fun i hi ↦ hneg i (Finset.mem_of_mem_erase hi)
        rw [← Finset.add_sum_erase _ _ hi₀]
        linarith
      rw [leakyRelu_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hsum_lt),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hzi : 0 ≤ z i
      · have hz0 : z i = 0 := le_antisymm (hneg i hi) hzi
        simp [hz0]
      · rw [leakyRelu_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hzi]

/-- Exact ReLU restriction commutation on sign-consistent aggregates: when all neurons $i \in G_j$
have nonnegative (or all nonpositive) pre-activations, $(\pi(G) \mathrm{ReLU}(z))_j =
\mathrm{ReLU}((\pi(G) z)_j)$. -/
theorem aggRestriction_mulVec_relu_eq_of_same_sign {I J : Type*} [Fintype I]
    {G : J → Finset I} (z : I → ℝ) {j : J}
    (hsign : (∀ i ∈ G j, 0 ≤ z i) ∨ (∀ i ∈ G j, z i ≤ 0)) :
    (aggRestriction G *ᵥ fun i ↦ NeuralNetwork.relu (z i)) j =
      NeuralNetwork.relu ((aggRestriction G *ᵥ z) j) := by
  simpa only [← leakyRelu_zero_slope] using
    aggRestriction_mulVec_leakyRelu_eq_of_same_sign (G := G) 0 z hsign

/-- Sharpness witness for ReLU restriction commutation: when two paired neurons have opposite-sign
pre-activations $z = (1, -1)$, $(\pi \mathrm{ReLU}(z))_0 = 1/2 \neq 0 =
\mathrm{ReLU}((\pi z)_0)$. -/
theorem exists_aggRestriction_relu_ne_of_opposite_sign :
    ∃ (G : Fin 1 → Finset (Fin 2)) (z : Fin 2 → ℝ),
      Matrix.IsAggregatePartition G ∧ (G 0).card = 2 ∧
        (aggRestriction G *ᵥ fun i ↦ NeuralNetwork.relu (z i)) 0 ≠
          NeuralNetwork.relu ((aggRestriction G *ᵥ z) 0) := by
  refine ⟨fun _ ↦ Finset.univ, ![1, -1], ?_, by decide, ?_⟩
  · rw [Matrix.isAggregatePartition_iff, Matrix.isAggregateFamily_iff]
    exact ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun i ↦ ⟨0, Finset.mem_univ i⟩⟩
  · rw [aggRestriction_mulVec, aggRestriction_mulVec, Fin.sum_univ_two, Fin.sum_univ_two]
    have hr1 : NeuralNetwork.relu (1 : ℝ) = 1 :=
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
    have hr2 : NeuralNetwork.relu (-1 : ℝ) = 0 :=
      NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hr1, hr2]
    norm_num [NeuralNetwork.relu_zero]

/-- Row-norm-weighted aggregation prolongation $\tilde{P}(d, G) = \mathrm{diag}(d) P(G)$. -/
noncomputable def weightedAggProlongation {I J : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (G : J → Finset I) : Matrix I J ℝ :=
  Matrix.diagonal d * Matrix.aggProlongation G

theorem weightedAggProlongation_def {I J : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (G : J → Finset I) :
    weightedAggProlongation d G = Matrix.diagonal d * Matrix.aggProlongation G := by
  rfl

@[simp, grind =]
theorem weightedAggProlongation_apply {I J : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (G : J → Finset I) (i : I) (j : J) :
    weightedAggProlongation d G i j = if i ∈ G j then d i else 0 := by
  rw [weightedAggProlongation_def, Matrix.diagonal_mul, Matrix.aggProlongation_apply]
  split_ifs <;> simp

/-- Diagonal structure of $P(G)^T \mathrm{diag}(d) P(G)$ under an aggregate family $G$:
its $j$-th diagonal entry is $\sum_{i \in G_j} d_i$. -/
theorem transpose_aggProlongation_mul_diagonal_mul_aggProlongation {I J : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq J] {G : J → Finset I}
    (hG : Matrix.IsAggregateFamily G) (d : I → ℝ) :
    (Matrix.aggProlongation G : Matrix I J ℝ)ᵀ * Matrix.diagonal d *
        (Matrix.aggProlongation G : Matrix I J ℝ) =
      Matrix.diagonal fun j ↦ ∑ i ∈ G j, d i := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hleft : ∀ i : I,
      ((Matrix.aggProlongation G : Matrix I J ℝ)ᵀ * Matrix.diagonal d) j₁ i =
        if i ∈ G j₁ then d i else 0 := by
    intro i
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.aggProlongation_apply]
    split_ifs <;> simp
  simp_rw [hleft, Matrix.aggProlongation_apply]
  by_cases hEq : j₁ = j₂
  · subst hEq
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_self]
  · simp only [hEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i ∈ G j₁
    · have h2 : i ∉ G j₂ := Finset.disjoint_left.mp (hG hEq) h1
      simp [h1, h2]
    · simp [h1]

/-- Row-norm-weighted aggregation restriction
$\tilde{\pi}(d, G) = (P(G)^T \mathrm{diag}(d) P(G))^{-1} P(G)^T$. -/
noncomputable def weightedAggRestriction {I J : Type*} [Fintype J] [DecidableEq J]
    (d : I → ℝ) (G : J → Finset I) : Matrix J I ℝ :=
  Matrix.diagonal (fun j ↦ (∑ i ∈ G j, d i)⁻¹) *
    (Matrix.aggProlongation G : Matrix I J ℝ)ᵀ

theorem weightedAggRestriction_def {I J : Type*} [Fintype J] [DecidableEq J]
    (d : I → ℝ) (G : J → Finset I) :
    weightedAggRestriction d G =
      Matrix.diagonal (fun j ↦ (∑ i ∈ G j, d i)⁻¹) *
        (Matrix.aggProlongation G : Matrix I J ℝ)ᵀ := by
  rfl

@[simp, grind =]
theorem weightedAggRestriction_apply {I J : Type*} [Fintype J] [DecidableEq J] [DecidableEq I]
    (d : I → ℝ) (G : J → Finset I) (j : J) (i : I) :
    weightedAggRestriction d G j i = if i ∈ G j then (∑ l ∈ G j, d l)⁻¹ else 0 := by
  rw [weightedAggRestriction_def, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.aggProlongation_apply]
  split_ifs <;> simp

/-- Weighted projection identity $\tilde{\pi}(d, G) \tilde{P}(d, G) = I$ when every aggregate has
strictly positive total weight $\sum_{i \in G_j} d_i > 0$. -/
theorem weightedAggRestriction_mul_weightedAggProlongation {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : I → ℝ} {G : J → Finset I} (hG : Matrix.IsAggregateFamily G)
    (hd : ∀ j : J, 0 < ∑ i ∈ G j, d i) :
    weightedAggRestriction d G * weightedAggProlongation d G = 1 := by
  have hmid :
      weightedAggRestriction d G * weightedAggProlongation d G =
        Matrix.diagonal (fun j ↦ (∑ i ∈ G j, d i)⁻¹) *
          ((Matrix.aggProlongation G : Matrix I J ℝ)ᵀ * Matrix.diagonal d *
            (Matrix.aggProlongation G : Matrix I J ℝ)) := by
    rw [weightedAggRestriction_def, weightedAggProlongation_def]
    simp only [Matrix.mul_assoc]
  rw [hmid, transpose_aggProlongation_mul_diagonal_mul_aggProlongation hG d,
    Matrix.diagonal_mul_diagonal]
  ext j₁ j₂
  by_cases h : j₁ = j₂
  · subst h
    simp [inv_mul_cancel₀ (hd j₁).ne']
  · simp [h]

/-- For unit weights $D = I$, `weightedAggProlongation` reduces to `Matrix.aggProlongation`. -/
@[simp, grind =]
theorem weightedAggProlongation_const_one {I J : Type*} [Fintype I] [DecidableEq I]
    (G : J → Finset I) :
    weightedAggProlongation (fun _ ↦ (1 : ℝ)) G = Matrix.aggProlongation G := by
  rw [weightedAggProlongation_def, Matrix.diagonal_one, Matrix.one_mul]

/-- For unit weights $D = I$, `weightedAggRestriction` reduces to `aggRestriction`. -/
@[simp, grind =]
theorem weightedAggRestriction_const_one {I J : Type*} [Fintype J] [DecidableEq J]
    (G : J → Finset I) :
    weightedAggRestriction (fun _ ↦ (1 : ℝ)) G = aggRestriction G := by
  rw [weightedAggRestriction_def, aggRestriction_eq_diagonal_inv_mul_transpose]
  simp

/-- Euclidean $\ell^2$ row norms $d_i = \|W_{i,:}\|_2$ of a weight matrix $W$. -/
noncomputable def matrixRowNorms {I K : Type*} [Fintype K] (W : Matrix I K ℝ) (i : I) : ℝ :=
  ‖WithLp.toLp 2 (W i)‖

theorem matrixRowNorms_def {I K : Type*} [Fintype K] (W : Matrix I K ℝ) :
    matrixRowNorms W = fun i ↦ ‖WithLp.toLp 2 (W i)‖ := by
  rfl

@[simp, grind =]
theorem matrixRowNorms_apply {I K : Type*} [Fintype K] (W : Matrix I K ℝ) (i : I) :
    matrixRowNorms W i = ‖WithLp.toLp 2 (W i)‖ := by
  rfl

/-- Collinear neuron invariance under the row-norm-weighted projector
$Q = \tilde{P}(d, G) \tilde{\pi}(d, G)$: if all neurons $i \in G_j$ share a common row direction
$W_i = d_i u$ with $\sum_{i \in G_j} d_i \neq 0$, then $(Q W)_{i_0} = W_{i_0}$ for every
$i_0 \in G_j$. -/
theorem weightedAggProjector_row_invariant {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : I → ℝ} {G : J → Finset I} (hG : Matrix.IsAggregateFamily G)
    (W : Matrix I K ℝ) {j : J} (hd : ∑ i ∈ G j, d i ≠ 0) {u : K → ℝ}
    (hcol : ∀ i ∈ G j, W i = d i • u) {i₀ : I} (hi₀ : i₀ ∈ G j) :
    ((weightedAggProlongation d G * weightedAggRestriction d G) * W) i₀ = W i₀ := by
  ext k
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsingle : ∀ j' : J, j' ≠ j →
      weightedAggProlongation d G i₀ j' * (weightedAggRestriction d G * W) j' k = 0 := by
    intro j' hj'
    have hnot : i₀ ∉ G j' := Finset.disjoint_left.mp (hG hj'.symm) hi₀
    simp [weightedAggProlongation_apply, hnot]
  rw [Fintype.sum_eq_single j hsingle, weightedAggProlongation_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h, Matrix.mul_apply]
  have hsum : ∑ i : I, weightedAggRestriction d G j i * W i k = u k := by
    simp_rw [weightedAggRestriction_apply, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hterm : ∀ i ∈ G j, (∑ l ∈ G j, d l)⁻¹ * W i k = (∑ l ∈ G j, d l)⁻¹ * (d i * u k) := by
      intro i hi
      rw [hcol i hi, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_mul,
      inv_mul_cancel_left₀ hd]
  rw [hsum, hcol i₀ hi₀, Pi.smul_apply, smul_eq_mul]

/-- Euclidean row-norm specialization of `weightedAggProjector_row_invariant` for positively
collinear rows $W_i = a_i u$ along a unit vector $\|u\|_2 = 1$. -/
theorem weightedAggProjector_row_invariant_of_unit_dir {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    {G : J → Finset I} (hG : Matrix.IsAggregateFamily G) (W : Matrix I K ℝ)
    {j : J} {u : K → ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1) {a : I → ℝ}
    (ha_nonneg : ∀ i ∈ G j, 0 ≤ a i) (ha_pos : 0 < ∑ i ∈ G j, a i)
    (hcol : ∀ i ∈ G j, W i = a i • u) {i₀ : I} (hi₀ : i₀ ∈ G j) :
    ((weightedAggProlongation (matrixRowNorms W) G *
        weightedAggRestriction (matrixRowNorms W) G) * W) i₀ = W i₀ := by
  have hnorm_eq : ∀ i ∈ G j, matrixRowNorms W i = a i := by
    intro i hi
    rw [matrixRowNorms_apply, hcol i hi]
    change ‖a i • WithLp.toLp 2 u‖ = a i
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (ha_nonneg i hi)]
  have hsum_eq : ∑ i ∈ G j, matrixRowNorms W i = ∑ i ∈ G j, a i :=
    Finset.sum_congr rfl hnorm_eq
  refine weightedAggProjector_row_invariant (u := u) hG W ?_ ?_ hi₀
  · rw [hsum_eq]; exact ha_pos.ne'
  · intro i hi; rw [hnorm_eq i hi, hcol i hi]

/-- Edge-case witness justifying the positive aggregate weight guard: if all rows in an aggregate
$G_j$ vanish, the $(j, j)$ entry of $P(G)^T \mathrm{diag}(d) P(G)$ is zero, so $P^T D P$ is
non-invertible. -/
theorem weightedAgg_gram_zero_of_zero_rows {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {G : J → Finset I} (hG : Matrix.IsAggregateFamily G) (W : Matrix I K ℝ)
    {j : J} (hzero : ∀ i ∈ G j, W i = 0) :
    ((Matrix.aggProlongation G : Matrix I J ℝ)ᵀ * Matrix.diagonal (matrixRowNorms W) *
        (Matrix.aggProlongation G : Matrix I J ℝ)) j j = 0 := by
  classical
  rw [transpose_aggProlongation_mul_diagonal_mul_aggProlongation hG, Matrix.diagonal_apply_eq]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [matrixRowNorms_apply, hzero i hi]
  exact norm_zero

end AggregationOperators

/-! ### 2. Greedy Heavy Edge Matching (HEM) Coarsening Algorithm -/

section GreedyHEM

/-- Cosine-angle strength-of-connection matrix $S_{i,j} = \frac{\langle W_i, W_j \rangle}
{\|W_i\|_2 \|W_j\|_2}$ between neuron weight rows (returning $0$ if either row vanishes). -/
noncomputable def cosineStrengthMatrix {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let wi := WithLp.toLp 2 (W i)
    let wj := WithLp.toLp 2 (W j)
    let denom := ‖wi‖ * ‖wj‖
    if denom = 0 then 0 else ⟪wi, wj⟫_ℝ / denom

@[simp, grind =]
theorem cosineStrengthMatrix_apply {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    cosineStrengthMatrix W i j =
      if ‖WithLp.toLp 2 (W i)‖ * ‖WithLp.toLp 2 (W j)‖ = 0 then 0
      else ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 (W j)⟫_ℝ /
        (‖WithLp.toLp 2 (W i)‖ * ‖WithLp.toLp 2 (W j)‖) := by
  rfl

theorem cosineStrengthMatrix_diag_of_ne_zero {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    {i : Fin n} (hi : W i ≠ 0) :
    cosineStrengthMatrix W i i = 1 := by
  rw [cosineStrengthMatrix_apply]
  have hlp : WithLp.toLp 2 (W i) ≠ 0 := fun h ↦ hi (congr_arg WithLp.ofLp h)
  have hpos : 0 < ‖WithLp.toLp 2 (W i)‖ := norm_pos_iff.mpr hlp
  have hmul : ‖WithLp.toLp 2 (W i)‖ * ‖WithLp.toLp 2 (W i)‖ ≠ 0 :=
    mul_ne_zero hpos.ne' hpos.ne'
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmul, real_inner_self_eq_norm_mul_norm,
    div_self hmul]

/-- Intermediate state of the greedy Heavy Edge Matching scan over `Fin n`. -/
structure HEMState (n : ℕ) where
  /-- Set of fine neurons matched so far. -/
  matched : Finset (Fin n)
  /-- Symmetric partner map $\pi$ (unmatched indices map to themselves). -/
  partner : Fin n → Fin n
  /-- Ordered list of disjoint aggregates formed so far. -/
  aggs : List (Finset (Fin n))

/-- Unmatched candidate neighbors of neuron $i$ with connection strength strictly above $\theta$. -/
noncomputable def hemCandidates {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (matched : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ j ∉ matched ∧ θ < S i j

@[simp, grind =]
theorem mem_hemCandidates_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (matched : Finset (Fin n)) (i j : Fin n) :
    j ∈ hemCandidates S θ matched i ↔ j ≠ i ∧ j ∉ matched ∧ θ < S i j := by
  simp [hemCandidates]

/-- Canonical heaviest unmatched neighbor of $i$ among `hemCandidates S θ matched i`, breaking
ties by smallest `Fin n` index. -/
noncomputable def hemBestPartner {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (matched : Finset (Fin n)) (i : Fin n)
    (hc : (hemCandidates S θ matched i).Nonempty) : Fin n :=
  let cands := hemCandidates S θ matched i
  let maximizers := cands.filter fun j ↦ ∀ k ∈ cands, S i k ≤ S i j
  have hmax : maximizers.Nonempty := by
    rcases Finset.exists_max_image cands (fun j ↦ S i j) hc with ⟨j, hj, hle⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hle⟩⟩
  maximizers.min' hmax

/-- Optimality of `hemBestPartner`: the chosen partner $j \neq i$ is unmatched, satisfies
$S_{i,j} > \theta$, and maximizes $S_{i,k}$ over all unmatched neurons $k \neq i$. -/
theorem hemBestPartner_spec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (matched : Finset (Fin n)) (i : Fin n)
    (hc : (hemCandidates S θ matched i).Nonempty) :
    let j := hemBestPartner S θ matched i hc
    j ≠ i ∧ j ∉ matched ∧ θ < S i j ∧
      ∀ k : Fin n, k ≠ i → k ∉ matched → S i k ≤ S i j := by
  intro j
  let cands := hemCandidates S θ matched i
  let maximizers := cands.filter fun m ↦ ∀ k ∈ cands, S i k ≤ S i m
  have hmax : maximizers.Nonempty := by
    rcases Finset.exists_max_image cands (fun m ↦ S i m) hc with ⟨m, hm, hle⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hle⟩⟩
  have hj_mem : j ∈ maximizers := Finset.min'_mem maximizers hmax
  rcases Finset.mem_filter.mp hj_mem with ⟨hj_cand, hj_max⟩
  rcases (mem_hemCandidates_iff S θ matched i j).mp hj_cand with ⟨hji, hj_unm, hθ⟩
  refine ⟨hji, hj_unm, hθ, fun k hki hk_unm ↦ ?_⟩
  by_cases hθk : θ < S i k
  · exact hj_max k ((mem_hemCandidates_iff S θ matched i k).mpr ⟨hki, hk_unm, hθk⟩)
  · linarith

/-- Single outer-loop iteration of greedy HEM at fine neuron $i$. -/
noncomputable def hemStep {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (st : HEMState n) (i : Fin n) : HEMState n := by
  classical
  exact
    if hi : i ∈ st.matched then st
    else
      if hc : (hemCandidates S θ st.matched i).Nonempty then
        let j := hemBestPartner S θ st.matched i hc
        { matched := insert j (insert i st.matched)
          partner := fun k ↦ if k = i then j else if k = j then i else st.partner k
          aggs := st.aggs ++ [{i, j}] }
      else
        { matched := insert i st.matched
          partner := st.partner
          aggs := st.aggs ++ [{i}] }

private structure HEMInv {n : ℕ} (st : HEMState n) : Prop where
  involutive : Function.Involutive st.partner
  unmatched_id : ∀ k : Fin n, k ∉ st.matched → st.partner k = k
  pairwise_disj : st.aggs.Pairwise Disjoint
  mem_matched_iff : ∀ k : Fin n, k ∈ st.matched ↔ ∃ a ∈ st.aggs, k ∈ a
  agg_eq_pair : ∀ a ∈ st.aggs, a.Nonempty ∧ ∀ k ∈ a, a = {k, st.partner k}

private lemma hemInv_init (n : ℕ) :
    HEMInv ({ matched := ∅, partner := id, aggs := [] } : HEMState n) where
  involutive _ := rfl
  unmatched_id _ _ := rfl
  pairwise_disj := List.Pairwise.nil
  mem_matched_iff _ := by simp
  agg_eq_pair _ ha := absurd ha List.not_mem_nil

private lemma hemInv_step {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    {st : HEMState n} (hinv : HEMInv st) (i : Fin n) :
    HEMInv (hemStep S θ st i) ∧ i ∈ (hemStep S θ st i).matched ∧
      st.matched ⊆ (hemStep S θ st i).matched := by
  classical
  dsimp only [hemStep]
  split_ifs with hi hc
  · exact ⟨hinv, hi, fun _ hk ↦ hk⟩
  · have hbp := hemBestPartner_spec S θ st.matched i hc
    dsimp only at hbp
    set j := hemBestPartner S θ st.matched i hc
    rcases hbp with ⟨hji, hj, _, _⟩
    refine ⟨?_, by simp, fun k hk ↦ by simp [hk]⟩
    refine
      { involutive := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [hji]
          · by_cases hkj : k = j
            · subst hkj; simp [hji]
            · have hpi : st.partner k ≠ i := fun h ↦ hi (by
                have hk_in : k ∈ st.matched := by
                  by_contra hnk; exact hki (by rw [← h, hinv.unmatched_id k hnk])
                rcases (hinv.mem_matched_iff k).mp hk_in with ⟨a, ha, hka⟩
                have hpa : st.partner k ∈ a := by
                  rw [(hinv.agg_eq_pair a ha).2 k hka]; simp
                exact (hinv.mem_matched_iff i).mpr ⟨a, ha, h ▸ hpa⟩)
              have hpj : st.partner k ≠ j := fun h ↦ hj (by
                have hk_in : k ∈ st.matched := by
                  by_contra hnk; exact hkj (by rw [← h, hinv.unmatched_id k hnk])
                rcases (hinv.mem_matched_iff k).mp hk_in with ⟨a, ha, hka⟩
                have hpa : st.partner k ∈ a := by
                  rw [(hinv.agg_eq_pair a ha).2 k hka]; simp
                exact (hinv.mem_matched_iff j).mpr ⟨a, ha, h ▸ hpa⟩)
              simp [hki, hkj, hpi, hpj, hinv.involutive k]
        unmatched_id := fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hk (by simp [h])
          have hkj : k ≠ j := fun h ↦ hk (by simp [h])
          have hkm : k ∉ st.matched := fun h ↦ hk (by simp [h])
          simp [hki, hkj, hinv.unmatched_id k hkm]
        pairwise_disj := by
          rw [List.pairwise_append]
          refine ⟨hinv.pairwise_disj, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton] at hb; subst hb; rw [Finset.disjoint_left]
          intro k hka hkij
          have hk_m : k ∈ st.matched := (hinv.mem_matched_iff k).mpr ⟨a, ha, hka⟩
          rcases Finset.mem_insert.mp hkij with rfl | hkj
          · exact hi hk_m
          · rw [Finset.mem_singleton] at hkj; subst hkj; exact hj hk_m
        mem_matched_iff := fun u ↦ by
          simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, hinv.mem_matched_iff]
          constructor
          · rintro (huj | hui | ⟨a, ha, hua⟩)
            · rw [huj]; exact ⟨({i, j} : Finset (Fin n)), Or.inr rfl, by simp⟩
            · rw [hui]; exact ⟨({i, j} : Finset (Fin n)), Or.inr rfl, by simp⟩
            · exact ⟨a, Or.inl ha, hua⟩
          · rintro ⟨a, ha | rfl, hua⟩
            · exact Or.inr (Or.inr ⟨a, ha, hua⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hua
              rcases hua with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
        agg_eq_pair := fun a ha ↦ by
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · refine ⟨(hinv.agg_eq_pair a ha).1, fun k hka ↦ ?_⟩
            have hk_m : k ∈ st.matched := (hinv.mem_matched_iff k).mpr ⟨a, ha, hka⟩
            have hki : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk_m)
            have hkj : k ≠ j := fun h ↦ hj (by rw [← h]; exact hk_m)
            simp only [hki, hkj, ↓reduceIte]
            exact (hinv.agg_eq_pair a ha).2 k hka
          · refine ⟨⟨i, by simp⟩, fun k hk ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · simp
            · simp [hji, Finset.pair_comm] }
  · refine ⟨?_, by simp, fun k hk ↦ by simp [hk]⟩
    refine
      { involutive := hinv.involutive
        unmatched_id := fun k hk ↦ hinv.unmatched_id k fun hm ↦ hk (by simp [hm])
        pairwise_disj := by
          rw [List.pairwise_append]
          refine ⟨hinv.pairwise_disj, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton] at hb; subst hb; rw [Finset.disjoint_singleton_right]
          exact fun hia ↦ hi ((hinv.mem_matched_iff i).mpr ⟨a, ha, hia⟩)
        mem_matched_iff := fun u ↦ by
          simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, hinv.mem_matched_iff]
          constructor
          · rintro (hui | ⟨a, ha, hua⟩)
            · rw [hui]; exact ⟨({i} : Finset (Fin n)), Or.inr rfl, by simp⟩
            · exact ⟨a, Or.inl ha, hua⟩
          · rintro ⟨a, ha | rfl, hua⟩
            · exact Or.inr ⟨a, ha, hua⟩
            · rw [Finset.mem_singleton] at hua; exact Or.inl hua
        agg_eq_pair := fun a ha ↦ by
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hinv.agg_eq_pair a ha
          · refine ⟨⟨i, by simp⟩, fun k hk ↦ ?_⟩
            rw [Finset.mem_singleton] at hk; subst hk
            rw [hinv.unmatched_id k hi]; ext m; simp }

/-- Bundled output `(n_c, partner, ζ, G)` of the greedy Heavy Edge Matching algorithm. -/
structure HEMResult (n : ℕ) where
  /-- Number of coarse aggregates $n_k^c$. -/
  n_c : ℕ
  /-- Partner matching map $\pi : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$. -/
  partner : Fin n → Fin n
  /-- Aggregate index assignment $\zeta : \mathrm{Fin}\,n \to \mathrm{Fin}\,n_k^c$. -/
  ζ : Fin n → Fin n_c
  /-- Coarse aggregate family $G : \mathrm{Fin}\,n_k^c \to \mathrm{Finset}(\mathrm{Fin}\,n)$. -/
  G : Fin n_c → Finset (Fin n)

private lemma hemFold_spec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    let final := (List.finRange n).foldl (hemStep S θ)
      { matched := ∅, partner := id, aggs := [] }
    HEMInv final ∧ ∀ i : Fin n, i ∈ final.matched := by
  suffices ∀ (l : List (Fin n)) (st : HEMState n), HEMInv st →
      HEMInv (l.foldl (hemStep S θ) st) ∧
        (∀ k ∈ st.matched, k ∈ (l.foldl (hemStep S θ) st).matched) ∧
        (∀ i ∈ l, i ∈ (l.foldl (hemStep S θ) st).matched) by
    rcases this (List.finRange n) { matched := ∅, partner := id, aggs := [] } (hemInv_init n) with
      ⟨hinv, _, hall⟩
    exact ⟨hinv, fun i ↦ hall i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact fun st hst ↦ ⟨hst, fun _ hk ↦ hk, fun _ hi ↦ absurd hi List.not_mem_nil⟩
  | cons a tail ih =>
      intro st hst
      rcases hemInv_step S θ hst a with ⟨hst1, ha1, hsub1⟩
      rcases ih (hemStep S θ st a) hst1 with ⟨hfin, hsub2, htail⟩
      refine ⟨hfin, fun k hk ↦ hsub2 k (hsub1 hk), fun i hi ↦ ?_⟩
      rcases List.mem_cons.mp hi with rfl | hit
      · exact hsub2 i ha1
      · exact htail i hit

/-- Greedy Heavy Edge Matching (HEM) coarsening algorithm over `Fin n`. -/
noncomputable def greedyHEM {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : HEMResult n := by
  let final := (List.finRange n).foldl (hemStep S θ)
    { matched := ∅, partner := id, aggs := [] }
  have hspec := hemFold_spec S θ
  let G : Fin final.aggs.length → Finset (Fin n) := fun c ↦ final.aggs[c.1]
  have hcov : ∀ i : Fin n, ∃ c : Fin final.aggs.length, i ∈ G c := by
    intro i
    rcases (hspec.1.mem_matched_iff i).mp (hspec.2 i) with ⟨a, ha, hia⟩
    rcases List.mem_iff_getElem.mp ha with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, hia⟩
  exact
    { n_c := final.aggs.length
      partner := final.partner
      ζ := fun i ↦ Classical.choose (hcov i)
      G := G }

/-- Exit invariants of `greedyHEM`:
1. `partner` is an involution ($\pi(\pi(i)) = i$),
2. `G` is an aggregate partition of `Fin n` (`Matrix.IsAggregatePartition`),
3. every neuron $i$ belongs to $G(\zeta(i))$ and $\zeta(\pi(i)) = \zeta(i)$,
4. every aggregate has cardinality $1$ or $2$, and $G(\zeta(i)) = \{i\} \leftrightarrow
   \pi(i) = i$. -/
theorem greedyHEM_spec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    let res := greedyHEM S θ
    Function.Involutive res.partner ∧
      Matrix.IsAggregatePartition res.G ∧
      (∀ i : Fin n, i ∈ res.G (res.ζ i)) ∧
      (∀ i : Fin n, res.ζ (res.partner i) = res.ζ i) ∧
      (∀ c : Fin res.n_c, 1 ≤ (res.G c).card ∧ (res.G c).card ≤ 2) ∧
      (∀ i : Fin n, res.G (res.ζ i) = {i} ↔ res.partner i = i) := by
  intro res
  let final := (List.finRange n).foldl (hemStep S θ)
    { matched := ∅, partner := id, aggs := [] }
  have hspec := hemFold_spec S θ
  have hfam : Matrix.IsAggregateFamily res.G := by
    rw [Matrix.isAggregateFamily_iff]
    intro c₁ c₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hspec.1.pairwise_disj c₁.1 c₂.1 c₁.2 c₂.2 hlt
    · exact (List.pairwise_iff_getElem.mp hspec.1.pairwise_disj c₂.1 c₁.1 c₂.2 c₁.2 hgt).symm
  have hmem : ∀ i : Fin n, i ∈ res.G (res.ζ i) := by
    intro i
    have hcov : ∃ c : Fin final.aggs.length, i ∈ final.aggs[c.1] := by
      rcases (hspec.1.mem_matched_iff i).mp (hspec.2 i) with ⟨a, ha, hia⟩
      rcases List.mem_iff_getElem.mp ha with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, hia⟩
    exact Classical.choose_spec hcov
  have hpart : Matrix.IsAggregatePartition res.G := ⟨hfam, fun i ↦ ⟨res.ζ i, hmem i⟩⟩
  have hpair : ∀ c : Fin res.n_c,
      (res.G c).Nonempty ∧ ∀ k ∈ res.G c, res.G c = {k, res.partner k} :=
    fun c ↦ hspec.1.agg_eq_pair (res.G c) (List.getElem_mem c.2)
  refine ⟨hspec.1.involutive, hpart, hmem, ?_, ?_, ?_⟩
  · intro i
    have hpi : res.partner i ∈ res.G (res.ζ i) := by
      rw [(hpair (res.ζ i)).2 i (hmem i)]; simp
    exact hfam.eq_of_mem_of_mem (hmem (res.partner i)) hpi
  · intro c
    rcases hpair c with ⟨⟨k, hk⟩, hkp⟩
    exact ⟨Finset.Nonempty.card_pos ⟨k, hk⟩, hkp k hk ▸ Finset.card_le_two⟩
  · intro i
    rw [(hpair (res.ζ i)).2 i (hmem i)]
    exact ⟨fun hEq ↦ Finset.mem_singleton.mp (hEq ▸ by simp),
      fun hEq ↦ by rw [hEq, Finset.pair_eq_singleton]⟩

/-- Immediate consequence of `greedyHEM_spec`: the restriction and prolongation matrices induced
by `greedyHEM` satisfy the exact layer projection property $\pi P = I$. -/
theorem aggRestriction_mul_aggProlongation_greedyHEM {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    aggRestriction (greedyHEM S θ).G *
      (Matrix.aggProlongation (greedyHEM S θ).G :
        Matrix (Fin n) (Fin (greedyHEM S θ).n_c) ℝ) = 1 := by
  rcases greedyHEM_spec S θ with ⟨_, hpart, _, _, hcard, _⟩
  exact aggRestriction_mul_aggProlongation hpart.1 fun c ↦ Finset.card_pos.mp (hcard c).1

/-- Witness explaining why $k \neq i$ is essential in the greedy HEM maximality condition when
using cosine-similarity strengths: for non-collinear nonzero rows, $S_{i,i} = 1 > S_{i,j}$, so
comparing $S_{i,j} \ge S_{i,k}$ at $k = i$ would reject every non-collinear edge. -/
theorem exists_cosineStrengthMatrix_diag_gt_offDiag :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ),
      0 < cosineStrengthMatrix W 0 1 ∧
        cosineStrengthMatrix W 0 1 < cosineStrengthMatrix W 0 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else 0
  have h0 : ‖WithLp.toLp 2 (W 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [W]
  have h1 : ‖WithLp.toLp 2 (W 1)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [W]
  have hin : ⟪WithLp.toLp 2 (W 0), WithLp.toLp 2 (W 1)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    norm_num [W]
  have hn0 : 1 < ‖WithLp.toLp 2 (W 0)‖ := by nlinarith [norm_nonneg (WithLp.toLp 2 (W 0))]
  have hn1 : ‖WithLp.toLp 2 (W 1)‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 (W 1))]
  have hmul : ‖WithLp.toLp 2 (W 0)‖ * ‖WithLp.toLp 2 (W 1)‖ ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  have hne0 : W 0 ≠ 0 := fun h ↦ by
    have h00 : W 0 0 = 0 := congr_fun h 0
    norm_num [W] at h00
  refine ⟨W, ?_, ?_⟩
  · rw [cosineStrengthMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmul, hin]
    exact div_pos one_pos (by nlinarith)
  · rw [cosineStrengthMatrix_diag_of_ne_zero W hne0, cosineStrengthMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hmul, hin, hn1, mul_one]
    exact (div_lt_one (by linarith)).mpr hn0

end GreedyHEM

end Papers.arxiv_2211_06515
