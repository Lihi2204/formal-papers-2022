module

/- Source paper attribution (adapted work):
   Adapted from: Sen Xue and Chuanhou Gao,
   "Use statistical analysis to approximate integrated order batching problem",
   arXiv:2206.11464 (2022-06-22), https://arxiv.org/abs/2206.11464.
   Copyright (c) 2022 Sen Xue and Chuanhou Gao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_11464.Approximation
public import Papers.arxiv_2206_11464.Correlation
public import Papers.arxiv_2206_11464.Formulations
public import Papers.arxiv_2206_11464.Heuristic
public import Papers.arxiv_2206_11464.Sampling
public import Papers.arxiv_2206_11464.Warehouse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses for Order Batching and Statistical Approximation

This module establishes joint intended-domain non-vacuity across all main theorems of the
`arxiv-2206.11464` formalization on concrete, non-degenerate mathematical objects:

1. `Papers.arxiv_2206_11464.witness_sampleWarehouse_pipeline`: exercises the full combinatorial
   and MIP pipeline on `sampleWarehouse : Warehouse (Fin 4) (Fin 5) (Fin 2)`, combining warehouse
   parameter validity, `y`-projections onto `M_{IJ}`, exact partitioned-permutation cardinality,
   pattern compression, ambient and affine dimension reduction bounds, weighted objective
   infimum equivalence, and strict improvement with local-minimum convergence of VPG local search
   under the genuine return-routing objective `returnFixMinVal sampleWarehouse` and default pair
   list `vpgDefaultList sampleWarehouse [0, 1, 2, 3]`.
2. `Papers.arxiv_2206_11464.witness_bivarGaussian_props12`: constructs a concrete non-degenerate
   correlated bivariate Gaussian pair `(X, Y)` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` with means
   `(10, 5)`, standard deviations `(3, 2)`, correlation `1 / 2`, and level `α = 1 / 10`, verifying
   joint probability-measure, `HasLaw`, positive-definiteness, Pearson correlation, conditional
   expectation, and `(1 - α)`-level conditional upper quantile identities.
3. `Papers.arxiv_2206_11464.witness_empCondCDF_prop3`: constructs a genuinely correlated i.i.d.
   sequence `(Xᵢ, Yᵢ)` on the infinite product space `(ℕ → Fin 3, Measure.infinitePi ...)` with
   positive conditioning probability `P(Y₀ ≤ 0) = 2 / 3`, non-trivial conditional probability
   `P(X₀ ≤ 0 | Y₀ ≤ 0) = 1 / 2`, and almost-sure convergence of the empirical conditional CDF ratio.

## Main declarations

- `Papers.arxiv_2206_11464.witness_sampleWarehouse_pipeline`
- `Papers.arxiv_2206_11464.witness_bivarGaussian_props12`
- `Papers.arxiv_2206_11464.witness_empCondCDF_prop3`
- `Papers.arxiv_2206_11464.mcrpWitnessWarehouse`
- `Papers.arxiv_2206_11464.witness_isMCRPFeasible`

## Source correspondence

Anchored to `main.tex`:

- Sections 2, 3.1, 4, and 5 (`\label{des}`,
  Algorithm 1 `\label{ag}`): `Papers.arxiv_2206_11464.witness_sampleWarehouse_pipeline`.
- Section 3.2 (`\label{jointbinormal}`, Proposition 1, Repaired Proposition 2):
  `Papers.arxiv_2206_11464.witness_bivarGaussian_props12`.
- Section 3.2 (Repaired Proposition 3): `Papers.arxiv_2206_11464.witness_empCondCDF_prop3`.
- Sections 3.2 and 4.1:
  `Papers.arxiv_2206_11464.mcrpWitnessWarehouse`,
  `Papers.arxiv_2206_11464.witness_isMCRPFeasible`.

## Formalization notes

The concrete witnesses inhabit the standard/repaired formulations (`sshapeRepairedFeasible`,
`bivarCondMean`, `bivarCondStd`, `condDistrib_bivarGaussian_real_Iio_quantile`, and
`tendsto_empJointCDF_div_empMarginalCDF_ae`) recorded in
`Papers/arxiv_2206_11464/Formulations.lean` and `Papers/arxiv_2206_11464/Correlation.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2206_11464

open Filter MeasureTheory ProbabilityTheory
open scoped Function ProbabilityTheory Topology

/-! ### 1. Warehouse, MIP, Approximation, and VPG Pipeline Witness -/

section SampleWarehousePipeline

private lemma sampleWarehouse_numAisles_eq : sampleWarehouse.numAisles = 3 := rfl
private lemma sampleWarehouse_tau_eq : sampleWarehouse.tau = 2 / 5 := rfl
private lemma sampleWarehouse_itemAisle_val (k : Fin 5) :
    (sampleWarehouse.itemAisle k).1 = ![0, 0, 1, 1, 2] k := by
  fin_cases k <;> rfl
private lemma sampleWarehouse_itemPos_eq : sampleWarehouse.itemPos = ![12, 30, 8, 18, 7] := rfl
private lemma sampleWarehouse_orderItems_eq :
    sampleWarehouse.orderItems = ![{0, 2}, {0, 1, 4}, {0, 1, 3}, {3}] := rfl
private lemma samplePartitionedPerm_batches_eq :
    samplePartitionedPerm.batches = fun j : Fin 2 ↦ if j = 0 then {0, 1} else {2, 3} := rfl

private def sampleFurthestPosVal (i b : ℕ) : ℝ :=
  match i, b with
  | 0, 0 => 12 | 0, 1 => 8 | 0, 2 => 0
  | 1, 0 => 30 | 1, 1 => 0 | 1, 2 => 7
  | 2, 0 => 30 | 2, 1 => 18 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 18 | 3, 2 => 0
  | _, _ => 0

private lemma sampleWarehouse_furthestPos_eq (i : Fin 4) (b : Fin sampleWarehouse.numAisles) :
    furthestPos sampleWarehouse i b = sampleFurthestPosVal i.1 b.1 := by
  have hb_lt : b.1 < 3 := sampleWarehouse_numAisles_eq ▸ b.isLt
  have hb_cases : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by omega
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rw [furthestPos_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rcases hi_cases with rfl | rfl | rfl | rfl <;>
        rcases hb_cases with hb | hb | hb <;>
        simp [hb, sampleFurthestPosVal]
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hi_cases with rfl | rfl | rfl | rfl <;>
        rw [sampleWarehouse_orderItems_eq] at hk <;>
        rcases hb_cases with hb | hb | hb <;>
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Finset.mem_insert, Finset.mem_singleton] at hk <;>
        try contradiction
      all_goals
        split_ifs with hais
        · have hval := congrArg Fin.val hais
          rw [sampleWarehouse_itemAisle_val, hb] at hval
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
          first
          | contradiction
          | (rw [sampleWarehouse_itemPos_eq]; norm_num [sampleFurthestPosVal, hb])
        · simp [sampleFurthestPosVal, hb]
  · rw [Finset.le_fold_max]
    rcases hi_cases with rfl | rfl | rfl | rfl <;>
      rcases hb_cases with hb | hb | hb
    · right; refine ⟨0, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 0 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · right; refine ⟨2, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 2 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · left; simp [sampleFurthestPosVal, hb]
    · right; refine ⟨1, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 1 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · left; simp [sampleFurthestPosVal, hb]
    · right; refine ⟨4, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 4 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · right; refine ⟨1, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 1 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · right; refine ⟨3, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 3 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · left; simp [sampleFurthestPosVal, hb]
    · left; simp [sampleFurthestPosVal, hb]
    · right; refine ⟨3, by rw [sampleWarehouse_orderItems_eq]; decide, ?_⟩
      have hais : sampleWarehouse.itemAisle 3 = b :=
        Fin.ext (by rw [sampleWarehouse_itemAisle_val, hb]; rfl)
      simp [hais, sampleWarehouse_itemPos_eq, sampleFurthestPosVal, hb]
    · left; simp [sampleFurthestPosVal, hb]

private lemma sampleY0_eq_one_iff (i : Fin 4) (j : Fin 2) :
    partitionedPermToAssign samplePartitionedPerm i j = 1 ↔
      (j = 0 ∧ (i = 0 ∨ i = 1)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3)) := by
  rw [partitionedPermToAssign_eq_one_iff, samplePartitionedPerm_batches_eq]
  fin_cases j <;> fin_cases i <;> decide

private lemma sampleY0_swap_eq_one_iff (i : Fin 4) (j : Fin 2) :
    swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i j = 1 ↔
      (j = 0 ∧ (i = 2 ∨ i = 1)) ∨ (j = 1 ∧ (i = 0 ∨ i = 3)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [swapOrderAssign_apply_left, sampleY0_eq_one_iff]
    fin_cases j <;> decide
  · rw [swapOrderAssign_apply_of_ne (i₁ := 0) (i₂ := 2) _ (by decide) (by decide),
      sampleY0_eq_one_iff]
    fin_cases j <;> decide
  · rw [swapOrderAssign_apply_right, sampleY0_eq_one_iff]
    fin_cases j <;> decide
  · rw [swapOrderAssign_apply_of_ne (i₁ := 0) (i₂ := 2) _ (by decide) (by decide),
      sampleY0_eq_one_iff]
    fin_cases j <;> decide

private lemma fold_max_two_orders {y : Fin 4 → Fin 2 → ℝ} {j : Fin 2} {i₀ i₁ : Fin 4}
    {dec : ∀ i, Decidable (y i j = 1)}
    (hiff : ∀ i, y i j = 1 ↔ i = i₀ ∨ i = i₁) (b : Fin sampleWarehouse.numAisles) :
    Finset.univ.fold max (0 : ℝ)
        (fun i ↦ @ite ℝ (y i j = 1) (dec i) (furthestPos sampleWarehouse i b) 0) =
      max (furthestPos sampleWarehouse i₀ b) (furthestPos sampleWarehouse i₁ b) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨le_max_of_le_left (furthestPos_nonneg sampleWarehouse i₀ b), fun i _ ↦ ?_⟩
    cases dec i with
    | isFalse _ => exact le_max_of_le_left (furthestPos_nonneg sampleWarehouse i₀ b)
    | isTrue hi =>
      rcases (hiff i).mp hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  · rw [max_le_iff]
    constructor
    · rw [Finset.le_fold_max]
      right
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      cases dec i₀ with
      | isFalse h => exact absurd ((hiff i₀).mpr (Or.inl rfl)) h
      | isTrue _ => rfl
    · rw [Finset.le_fold_max]
      right
      refine ⟨i₁, Finset.mem_univ i₁, ?_⟩
      cases dec i₁ with
      | isFalse h => exact absurd ((hiff i₁).mpr (Or.inr rfl)) h
      | isTrue _ => rfl

private lemma sum_aisles_sampleWarehouse (f : Fin sampleWarehouse.numAisles → ℝ)
    (v₀ v₁ v₂ : ℝ)
    (h0 : ∀ b, b.1 = 0 → f b = v₀)
    (h1 : ∀ b, b.1 = 1 → f b = v₁)
    (h2 : ∀ b, b.1 = 2 → f b = v₂) :
    ∑ b : Fin sampleWarehouse.numAisles, f b = v₀ + v₁ + v₂ := by
  let e : Fin sampleWarehouse.numAisles ≃ Fin 3 := finCongr sampleWarehouse_numAisles_eq
  rw [Fintype.sum_equiv e f (fun b ↦ f (e.symm b)) (fun b ↦ by simp)]
  rw [Fin.sum_univ_three]
  rw [h0 _ rfl, h1 _ rfl, h2 _ rfl]

private lemma ite_one_zero_pos {P : Prop} {dP : Decidable P} (h : P) :
    @ite ℝ P dP 1 0 = 1 := by
  cases dP with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma ite_one_zero_neg {P : Prop} {dP : Decidable P} (h : ¬ P) :
    @ite ℝ P dP 1 0 = 0 := by
  cases dP with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private lemma returnFixMinVal_sampleY0 :
    returnFixMinVal sampleWarehouse (partitionedPermToAssign samplePartitionedPerm) = 572 / 5 := by
  rw [returnFixMinVal_def, sampleWarehouse_tau_eq]
  have hz_iff : ∀ j : Fin 2, ∀ k : Fin 5,
      (∃ i ∈ ordersWithItem sampleWarehouse k,
        partitionedPermToAssign samplePartitionedPerm i j = 1) ↔
        (j = 0 ∧ k ∈ ({0, 1, 2, 4} : Finset (Fin 5)) ∨
         j = 1 ∧ k ∈ ({0, 1, 3} : Finset (Fin 5))) := by
    intro j k
    simp_rw [mem_ordersWithItem_iff, sampleY0_eq_one_iff, sampleWarehouse_orderItems_eq]
    fin_cases j <;> fin_cases k <;> decide
  have hz_val : ∀ j : Fin 2, ∀ k : Fin 5, ∀ (d : Decidable _),
      @ite ℝ (∃ i ∈ ordersWithItem sampleWarehouse k,
        partitionedPermToAssign samplePartitionedPerm i j = 1) d 1 0 =
      if j = 0 ∧ k ∈ ({0, 1, 2, 4} : Finset (Fin 5)) ∨
         j = 1 ∧ k ∈ ({0, 1, 3} : Finset (Fin 5)) then (1 : ℝ) else 0 := by
    intro j k d
    by_cases h : j = 0 ∧ k ∈ ({0, 1, 2, 4} : Finset (Fin 5)) ∨
        j = 1 ∧ k ∈ ({0, 1, 3} : Finset (Fin 5))
    · rw [ite_one_zero_pos ((hz_iff j k).mpr h)]
      exact (ite_one_zero_pos h).symm
    · rw [ite_one_zero_neg (mt (hz_iff j k).mp h)]
      exact (ite_one_zero_neg h).symm
  have hd0 : ∀ b : Fin sampleWarehouse.numAisles, ∀ v : ℝ,
      max (furthestPos sampleWarehouse 0 b) (furthestPos sampleWarehouse 1 b) = v →
      ∀ (dec : ∀ i, Decidable (partitionedPermToAssign samplePartitionedPerm i 0 = 1)),
      2 * Finset.univ.fold max (0 : ℝ) (fun i ↦
        @ite ℝ (partitionedPermToAssign samplePartitionedPerm i 0 = 1) (dec i)
          (furthestPos sampleWarehouse i b) 0) = 2 * v := by
    intro b v hv dec
    rw [fold_max_two_orders (i₀ := 0) (i₁ := 1) (dec := dec)
      (fun i ↦ by rw [sampleY0_eq_one_iff]; fin_cases i <;> decide) b, hv]
  have hd1 : ∀ b : Fin sampleWarehouse.numAisles, ∀ v : ℝ,
      max (furthestPos sampleWarehouse 2 b) (furthestPos sampleWarehouse 3 b) = v →
      ∀ (dec : ∀ i, Decidable (partitionedPermToAssign samplePartitionedPerm i 1 = 1)),
      2 * Finset.univ.fold max (0 : ℝ) (fun i ↦
        @ite ℝ (partitionedPermToAssign samplePartitionedPerm i 1 = 1) (dec i)
          (furthestPos sampleWarehouse i b) 0) = 2 * v := by
    intro b v hv dec
    rw [fold_max_two_orders (i₀ := 2) (i₁ := 3) (dec := dec)
      (fun i ↦ by rw [sampleY0_eq_one_iff]; fin_cases i <;> decide) b, hv]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_five]
  rw [hz_val 0 0, hz_val 0 1, hz_val 0 2, hz_val 0 3, hz_val 0 4,
    hz_val 1 0, hz_val 1 1, hz_val 1 2, hz_val 1 3, hz_val 1 4]
  rw [sum_aisles_sampleWarehouse _ (2 * max 12 30) (2 * max 8 0) (2 * max 0 7)]
  · rw [sum_aisles_sampleWarehouse _ (2 * max 30 0) (2 * max 18 18) (2 * max 0 0)]
    · norm_num
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _

private lemma returnFixMinVal_sampleY0_swap :
    returnFixMinVal sampleWarehouse
      (swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2) = 524 / 5 := by
  rw [returnFixMinVal_def, sampleWarehouse_tau_eq]
  have hz_iff : ∀ j : Fin 2, ∀ k : Fin 5,
      (∃ i ∈ ordersWithItem sampleWarehouse k,
        swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i j = 1) ↔
        (j = 0 ∧ k ∈ ({0, 1, 3, 4} : Finset (Fin 5)) ∨
         j = 1 ∧ k ∈ ({0, 2, 3} : Finset (Fin 5))) := by
    intro j k
    simp_rw [mem_ordersWithItem_iff, sampleY0_swap_eq_one_iff, sampleWarehouse_orderItems_eq]
    fin_cases j <;> fin_cases k <;> decide
  have hz_val : ∀ j : Fin 2, ∀ k : Fin 5, ∀ (d : Decidable _),
      @ite ℝ (∃ i ∈ ordersWithItem sampleWarehouse k,
        swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i j = 1) d 1 0 =
      if j = 0 ∧ k ∈ ({0, 1, 3, 4} : Finset (Fin 5)) ∨
         j = 1 ∧ k ∈ ({0, 2, 3} : Finset (Fin 5)) then (1 : ℝ) else 0 := by
    intro j k d
    by_cases h : j = 0 ∧ k ∈ ({0, 1, 3, 4} : Finset (Fin 5)) ∨
        j = 1 ∧ k ∈ ({0, 2, 3} : Finset (Fin 5))
    · rw [ite_one_zero_pos ((hz_iff j k).mpr h)]
      exact (ite_one_zero_pos h).symm
    · rw [ite_one_zero_neg (mt (hz_iff j k).mp h)]
      exact (ite_one_zero_neg h).symm
  have hd0 : ∀ b : Fin sampleWarehouse.numAisles, ∀ v : ℝ,
      max (furthestPos sampleWarehouse 2 b) (furthestPos sampleWarehouse 1 b) = v →
      ∀ (dec : ∀ i, Decidable
        (swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i 0 = 1)),
      2 * Finset.univ.fold max (0 : ℝ) (fun i ↦
        @ite ℝ (swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i 0 = 1)
          (dec i) (furthestPos sampleWarehouse i b) 0) = 2 * v := by
    intro b v hv dec
    rw [fold_max_two_orders (i₀ := 2) (i₁ := 1) (dec := dec)
      (fun i ↦ by rw [sampleY0_swap_eq_one_iff]; fin_cases i <;> decide) b, hv]
  have hd1 : ∀ b : Fin sampleWarehouse.numAisles, ∀ v : ℝ,
      max (furthestPos sampleWarehouse 0 b) (furthestPos sampleWarehouse 3 b) = v →
      ∀ (dec : ∀ i, Decidable
        (swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i 1 = 1)),
      2 * Finset.univ.fold max (0 : ℝ) (fun i ↦
        @ite ℝ (swapOrderAssign (partitionedPermToAssign samplePartitionedPerm) 0 2 i 1 = 1)
          (dec i) (furthestPos sampleWarehouse i b) 0) = 2 * v := by
    intro b v hv dec
    rw [fold_max_two_orders (i₀ := 0) (i₁ := 3) (dec := dec)
      (fun i ↦ by rw [sampleY0_swap_eq_one_iff]; fin_cases i <;> decide) b, hv]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_five]
  rw [hz_val 0 0, hz_val 0 1, hz_val 0 2, hz_val 0 3, hz_val 0 4,
    hz_val 1 0, hz_val 1 1, hz_val 1 2, hz_val 1 3, hz_val 1 4]
  rw [sum_aisles_sampleWarehouse _ (2 * max 30 30) (2 * max 18 0) (2 * max 0 7)]
  · rw [sum_aisles_sampleWarehouse _ (2 * max 12 0) (2 * max 8 18) (2 * max 0 0)]
    · norm_num
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
    · intro b hb
      exact hd1 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _
  · intro b hb
    exact hd0 b _ (by simp [sampleWarehouse_furthestPos_eq, sampleFurthestPosVal, hb]) _

private lemma mem_vpgDefaultList_sampleWarehouse_zero_two :
    ((0 : Fin 4), (2 : Fin 4)) ∈ vpgDefaultList sampleWarehouse [0, 1, 2, 3] := by
  rw [vpgDefaultList_def, mem_vpgList_iff]
  refine ⟨0, 2, by decide, by decide, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · rw [isKDifferentPair_iff]
    have ha0 : orderAisles sampleWarehouse 0 = orderAisles sampleWarehouse 2 := by
      rw [orderAisles_def, orderAisles_def, sampleWarehouse_orderItems_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val]
      ext b
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl | rfl, rfl⟩
        · refine ⟨0, Or.inl rfl, rfl⟩
        · refine ⟨3, Or.inr (Or.inr rfl), Fin.ext ?_⟩
          rw [sampleWarehouse_itemAisle_val, sampleWarehouse_itemAisle_val]; rfl
      · rintro ⟨k, rfl | rfl | rfl, rfl⟩
        · refine ⟨0, Or.inl rfl, rfl⟩
        · refine ⟨0, Or.inl rfl, Fin.ext ?_⟩
          rw [sampleWarehouse_itemAisle_val, sampleWarehouse_itemAisle_val]; rfl
        · refine ⟨2, Or.inr rfl, Fin.ext ?_⟩
          rw [sampleWarehouse_itemAisle_val, sampleWarehouse_itemAisle_val]; rfl
    rw [ha0, Finset.sdiff_self, Finset.card_empty]
    exact ⟨Nat.zero_le 2, Nat.zero_le 2⟩
  · rw [sampleWarehouse_orderItems_eq]
    decide
  · rw [sampleWarehouse_orderItems_eq]
    decide

/-- Joint intended-domain non-vacuity witness across the warehouse model, MIP projections,
partitioned-permutation sampling space, pattern-aggregated approximation, dimension reduction,
and VPG local search on `sampleWarehouse`. -/
theorem witness_sampleWarehouse_pipeline :
    HasValidWeight sampleWarehouse ∧
      IsBalanced (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      HasSufficientBigM sampleWarehouse ∧
      Antitone sampleWarehouse.aisleLen ∧
      Prod.fst '' returnFeasible sampleWarehouse =
        partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      Prod.fst '' sshapeFeasible sampleWarehouse =
        partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      Prod.fst '' sshapeRepairedFeasible sampleWarehouse =
        partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      Fintype.card (PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity) = 6 ∧
      (realizedPatterns sampleWarehouse).card < Fintype.card (Fin 4) ∧
      Module.finrank ℝ (ApproxPoint sampleWarehouse) <
        Module.finrank ℝ (ReturnPoint (Fin 4) (Fin 5) (Fin 2) sampleWarehouse.numAisles) ∧
      Fintype.card (Fin 2) * sampleWarehouse.numAisles ≤
        polytopeDim (returnFeasible sampleWarehouse) ∧
      sInf (approxObjOne sampleWarehouse '' approxFeasible sampleWarehouse) =
        sInf (batchAisleWeightedCost sampleWarehouse (fun _ ↦ 1) ''
          partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity) ∧
      sInf (approxObjTwo sampleWarehouse '' approxFeasible sampleWarehouse) =
        sInf (batchAisleWeightedCost sampleWarehouse sampleWarehouse.aisleLen ''
          partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity) ∧
      ∃ y₀ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity,
        ∃ y₁ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity,
          ∃ fuel : ℕ,
            vpgSearch (returnFixMinVal sampleWarehouse)
              (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) fuel y₀ = (true, y₁) ∧
            returnFixMinVal sampleWarehouse y₁ < returnFixMinVal sampleWarehouse y₀ ∧
            IsVPGLocalMinimum (returnFixMinVal sampleWarehouse)
              (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) y₁ := by
  refine ⟨sampleWarehouse_hasValidWeight, sampleWarehouse_balanced,
    sampleWarehouse_hasSufficientBigM, sampleWarehouse_antitone_len,
    projY_returnFeasible sampleWarehouse sampleWarehouse_hasSufficientBigM,
    projY_sshapeFeasible sampleWarehouse sampleWarehouse_hasSufficientBigM,
    projY_sshapeRepairedFeasible sampleWarehouse sampleWarehouse_hasSufficientBigM,
    card_partitionedPerm_sampleWarehouse, card_realizedPatterns_sampleWarehouse_lt,
    sampleWarehouse_finrank_approxPoint_lt_returnPoint,
    card_mul_le_polytopeDim_returnFeasible sampleWarehouse
      sampleWarehouse_balanced sampleWarehouse_hasSufficientBigM,
    sInf_approxObjOne_eq sampleWarehouse sampleWarehouse_balanced sampleWarehouse_hasSufficientBigM,
    sInf_approxObjTwo_eq sampleWarehouse sampleWarehouse_balanced sampleWarehouse_hasSufficientBigM,
    ?_⟩
  let y₀ : Fin 4 → Fin 2 → ℝ := partitionedPermToAssign samplePartitionedPerm
  have hy₀_mem : y₀ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity :=
    partitionedPermToAssign_mem samplePartitionedPerm
  have hy₀ : IsBatchAssign sampleWarehouse.capacity y₀ :=
    partitionedPermToAssign_isBatchAssign samplePartitionedPerm
  let pairs := vpgDefaultList sampleWarehouse [0, 1, 2, 3]
  let obj := returnFixMinVal sampleWarehouse
  have hNot : ¬ IsVPGLocalMinimum obj pairs y₀ := by
    intro hMin
    have h02 := hMin (0, 2) mem_vpgDefaultList_sampleWarehouse_zero_two
    dsimp [obj, y₀] at h02
    rw [returnFixMinVal_sampleY0, returnFixMinVal_sampleY0_swap] at h02
    norm_num at h02
  obtain ⟨fuel, _, hConv, hFeas, _, hMin⟩ := exists_vpgSearch_converged obj pairs hy₀
  refine ⟨y₀, hy₀_mem, (vpgSearch obj pairs fuel y₀).2, hFeas, fuel,
    Prod.ext hConv rfl, vpgSearch_obj_lt_of_not_isVPGLocalMinimum obj pairs hNot hConv, hMin⟩

end SampleWarehousePipeline

/-! ### 2. Correlated Bivariate Gaussian Witness -/

section BivarGaussianWitness

/-- Joint non-vacuity witness on a non-degenerate correlated bivariate Gaussian pair with means
`10` and `5`, standard deviations `3` and `2`, correlation `1 / 2`, and level `1 / 10`, verifying
probability-space, `HasLaw`, positive-definiteness, Pearson correlation, conditional expectation,
and `(1 - α)`-level conditional upper-quantile identities. -/
theorem witness_bivarGaussian_props12 :
    let Ω := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
    let P : Measure Ω :=
      multivariateGaussian (bivarMeanVec 10 5) (bivarGaussianCov 3 2 (1 / 2))
    let X : Ω → ℝ := fun ω ↦ ω (Sum.inl 0)
    let Y : Ω → ℝ := fun ω ↦ ω (Sum.inr 0)
    let α : ℝ := 1 / 10
    IsProbabilityMeasure P ∧
      HasLaw (bivarPair X Y)
        (multivariateGaussian (bivarMeanVec 10 5) (bivarGaussianCov 3 2 (1 / 2))) P ∧
      (bivarGaussianCov 3 2 (1 / 2)).PosDef ∧
      |pearsonCorr X Y P| ≤ 1 ∧
      pearsonCorr X Y P = 1 / 2 ∧
      (P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω ↦ bivarCondMean 10 5 3 2 (1 / 2) (Y ω)) ∧
      ∀ᵐ y₀ ∂(P.map Y),
        (condDistrib X Y P y₀).real
          (Set.Iio (bivarUpperBound 10 5 3 2 (1 / 2) α y₀)) = 1 - α := by
  intro Ω P X Y α
  have hP : IsProbabilityMeasure P := inferInstance
  have hpair_id : bivarPair X Y = id := by
    ext ω i
    rcases i with i | i
    · rw [bivarPair_apply_inl, Fin.eq_zero i]
      rfl
    · rw [bivarPair_apply_inr, Fin.eq_zero i]
      rfl
  have hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec 10 5) (bivarGaussianCov 3 2 (1 / 2))) P := by
    rw [hpair_id]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hPosDef : (bivarGaussianCov 3 2 (1 / 2)).PosDef :=
    posDef_bivarGaussianCov (by norm_num) (by norm_num) (by norm_num)
  have hS : (bivarGaussianCov 3 2 (1 / 2)).PosSemidef := hPosDef.posSemidef
  have hcorr : pearsonCorr X Y P = 1 / 2 := by
    rw [pearsonCorr_def, covariance_eval_multivariateGaussian hS (Sum.inl 0) (Sum.inr 0),
      variance_eval_multivariateGaussian hS (Sum.inl 0),
      variance_eval_multivariateGaussian hS (Sum.inr 0),
      bivarGaussianCov_inl_inr, bivarGaussianCov_inl_inl, bivarGaussianCov_inr_inr,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have habs_corr : |pearsonCorr X Y P| ≤ 1 := by
    rw [hcorr]
    norm_num
  have hY_meas : Measurable Y := by
    dsimp only [Ω, Y]
    fun_prop
  have hce := condExp_bivarGaussian hY_meas hXY
    (by norm_num) (by norm_num) (by norm_num)
  have hquant := condDistrib_bivarGaussian_real_Iio_quantile hXY
    (by norm_num) (by norm_num) (by norm_num) (α := α) (by norm_num) (by norm_num)
  exact ⟨hP, hXY, hPosDef, habs_corr, hcorr, hce, hquant⟩

end BivarGaussianWitness

/-! ### 3. Empirical Conditional CDF Witness -/

section EmpCondCDFWitness

/-- Joint non-vacuity witness for empirical conditional CDF convergence on an infinite product space
`ℕ → Fin 3` with uniform single-coordinate marginals, constructing a correlated i.i.d. sequence
`(Xᵢ, Yᵢ)` with `P(Y₀ ≤ 0) = 2 / 3`, conditional probability `P(X₀ ≤ 0 | Y₀ ≤ 0) = 1 / 2`, and
almost-sure strong consistency of the empirical conditional ratio. -/
theorem witness_empCondCDF_prop3 :
    let Ω := ℕ → Fin 3
    let P : Measure Ω :=
      Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 3)))
    let X : ℕ → Ω → ℝ := fun i ω ↦ if (ω i).1 = 0 then (0 : ℝ) else 1
    let Y : ℕ → Ω → ℝ := fun i ω ↦ if (ω i).1 = 2 then (1 : ℝ) else 0
    IsProbabilityMeasure P ∧
      Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)) ∧
      (∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) ∧
      P.real {ω | Y 0 ω ≤ 0} = 2 / 3 ∧
      (P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} = 1 / 2 ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ empJointCDF X Y n 0 0 ω / empMarginalCDF Y n 0 ω) atTop
          (𝓝 ((P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0})) := by
  intro Ω P X Y
  have hP : IsProbabilityMeasure P := inferInstance
  let f : Fin 3 → ℝ × ℝ :=
    fun a ↦ (if a.1 = 0 then (0 : ℝ) else 1, if a.1 = 2 then (1 : ℝ) else 0)
  have hf : Measurable f := measurable_of_finite f
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)) := by
    have hi : iIndepFun (fun i ω ↦ f (ω i)) P :=
      iIndepFun_infinitePi (X := fun _ ↦ f) fun _ ↦ hf
    intro i j hij
    exact hi.indepFun hij
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P := by
    intro i
    refine
      { aemeasurable_fst := (hf.comp (measurable_pi_apply i)).aemeasurable
        aemeasurable_snd := (hf.comp (measurable_pi_apply 0)).aemeasurable
        map_eq := ?_ }
    have hcomp (k : ℕ) : (fun ω : Ω ↦ (X k ω, Y k ω)) = f ∘ (fun ω ↦ ω k) := rfl
    rw [hcomp i, hcomp 0, ← Measure.map_map hf (measurable_pi_apply i),
      ← Measure.map_map hf (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hY0_set :
      {ω : Ω | Y 0 ω ≤ 0} = (fun ω ↦ ω 0) ⁻¹' (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Y]
    generalize ω 0 = x
    fin_cases x <;> norm_num
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 3))) 0
  have huniv : (Set.univ : Set (Fin 3)) = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    simp
  have hY0_prob : P.real {ω | Y 0 ω ≤ 0} = 2 / 3 := by
    rw [hY0_set, measureReal_def,
      hmp.measure_preimage (Finset.measurableSet _).nullMeasurableSet,
      huniv, uniformOn_apply_finset]
    have hcard : (Finset.univ ∩ ({0, 1} : Finset (Fin 3))).card = 2 := by decide
    have hcard_univ : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [hcard, hcard_univ, ENNReal.toReal_div]
    norm_num
  have hXY0_set : {ω : Ω | X 0 ω ≤ 0 ∧ Y 0 ω ≤ 0} =
      (fun ω ↦ ω 0) ⁻¹' (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_singleton, Set.mem_singleton_iff,
      X, Y]
    generalize ω 0 = x
    fin_cases x <;> norm_num
  have hXY0_prob : P.real {ω | X 0 ω ≤ 0 ∧ Y 0 ω ≤ 0} = 1 / 3 := by
    rw [hXY0_set, measureReal_def,
      hmp.measure_preimage (Finset.measurableSet _).nullMeasurableSet,
      huniv, uniformOn_apply_finset]
    have hcard : (Finset.univ ∩ ({0} : Finset (Fin 3))).card = 1 := by decide
    have hcard_univ : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [hcard, hcard_univ, ENNReal.toReal_div]
    norm_num
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_of_finite (fun a : Fin 3 ↦ if a.1 = 0 then (0 : ℝ) else 1)).comp
      (measurable_pi_apply i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_of_finite (fun a : Fin 3 ↦ if a.1 = 2 then (1 : ℝ) else 0)).comp
      (measurable_pi_apply i)
  have hY_pos : 0 < P.real {ω | Y 0 ω ≤ 0} := by
    rw [hY0_prob]
    norm_num
  have hcond_prob : (P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} = 1 / 2 := by
    rw [cond_real_le_eq_div (X := X 0) (hY_meas 0) hY_pos, hXY0_prob, hY0_prob]
    norm_num
  have htend := tendsto_empJointCDF_div_empMarginalCDF_ae hX_meas hY_meas hindep hident
    (z := 0) (Y₀ := 0) hY_pos
  exact ⟨hP, hindep, hident, hY0_prob, hcond_prob, htend⟩

end EmpCondCDFWitness

/-! ### 4. Max-Correlation-Reformulation (MCRP) Feasibility Witness -/

section MCRPFeasibilityWitness

/-- Concrete parallel-aisle warehouse instance with `2` aisles of lengths `10` and `6`,
`2` items on distinct aisles at positions `5` and `3`, singleton orders, and unit big-`M`. -/
noncomputable def mcrpWitnessWarehouse : Warehouse (Fin 2) (Fin 2) (Fin 2) where
  numAisles := 2
  aisleLen := ![10, 6]
  aisleLen_nonneg b := by fin_cases b <;> norm_num
  itemAisle := ![0, 1]
  itemPos := ![5, 3]
  itemPos_nonneg k := by fin_cases k <;> norm_num
  itemPos_le_aisleLen k := by fin_cases k <;> norm_num
  orderItems := ![{0}, {1}]
  orderItems_nonempty i := by fin_cases i <;> simp
  capacity := 1
  tau := 1 / 2
  bigMK := fun _ ↦ 1
  bigMB := fun _ ↦ 1

private lemma pi_single_single_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (a a' : α)
    (b b' : β) :
    (Pi.single a (Pi.single b (1 : ℝ)) : α → β → ℝ) a' b' =
      if a' = a ∧ b' = b then 1 else 0 := by
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]

private lemma sum_mul_pi_single_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α × β → ℝ) (a : α) (b : β) :
    (∑ ab : α × β,
      f ab * (Pi.single ab.1 (Pi.single ab.2 (1 : ℝ)) : α → β → ℝ) a b) = f (a, b) := by
  rw [Finset.sum_eq_single (a, b)]
  · simp [pi_single_single_apply]
  · rintro ⟨a', b'⟩ _ hne; rw [pi_single_single_apply]
    simp [show ¬ (a = a' ∧ b = b') from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)]
  · simp

private lemma mcrpWitness_dim_return (hw : HasValidWeight mcrpWitnessWarehouse)
    (hM : HasSufficientBigM mcrpWitnessWarehouse) :
    7 ≤ polytopeDim (returnFeasible mcrpWitnessWarehouse) := by
  classical
  let W := mcrpWitnessWarehouse
  have hcap : W.capacity = 1 := rfl
  let y₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let y₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then 1 else 0
  have hy₀ : IsBatchAssign W.capacity y₀ := ⟨fun _ _ ↦ by dsimp [y₀]; split_ifs <;> simp,
    fun i ↦ by fin_cases i <;> simp [y₀], fun j ↦ by fin_cases j <;> simp [y₀, hcap]⟩
  have hy₁ : IsBatchAssign W.capacity y₁ := ⟨fun _ _ ↦ by dsimp [y₁]; split_ifs <;> simp,
    fun i ↦ by fin_cases i <;> simp [y₁], fun j ↦ by fin_cases j <;> simp [y₁, hcap]⟩
  let lift : (Fin 2 → Fin 2 → ℝ) → ReturnPoint (Fin 2) (Fin 2) (Fin 2) W.numAisles :=
    fun y ↦ (y, returnCanonicalZ W y, returnCanonicalD W y)
  have hp₀ := (isMinOn_returnObj_fixedY W hw hM hy₀).1
  have hp₁ := (isMinOn_returnObj_fixedY W hw hM hy₁).1
  have h0 := (mem_returnFeasible_iff W _).mp hp₀
  have hadd (δz : Fin 2 → Fin 2 → ℝ) (δd : Fin 2 → Fin W.numAisles → ℝ) (hznn : ∀ j k, 0 ≤ δz j k)
      (hzbin : ∀ j k, (lift y₀).2.1 j k + δz j k = 0 ∨ (lift y₀).2.1 j k + δz j k = 1)
      (hdnn : ∀ j b, 0 ≤ δd j b) : lift y₀ + (0, δz, δd) ∈ returnFeasible W := by
    rw [show lift y₀ + (0, δz, δd) = (y₀, (lift y₀).2.1 + δz, (lift y₀).2.2 + δd) from
      Prod.ext (add_zero _) rfl, mem_returnFeasible_iff]
    refine ⟨h0.1, fun j k ↦ (h0.2.1 j k).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hznn j k)) (by norm_num [W, mcrpWitnessWarehouse])),
      fun i j b ↦ (h0.2.2.1 i j b).trans (le_add_of_nonneg_right (hdnn j b)),
      hzbin, fun j b ↦ add_nonneg (h0.2.2.2.2 j b) (hdnn j b)⟩
  have hz_off : ∀ j k : Fin 2, j ≠ k → (lift y₀).2.1 j k = 0 := by
    intro j k hjk; dsimp [lift]; rw [returnCanonicalZ_def]; split_ifs with hex
    · obtain ⟨i, hi, hi1⟩ := hex; rw [mem_ordersWithItem_iff] at hi
      fin_cases i <;> simp [W, mcrpWitnessWarehouse] at hi <;> simp [y₀] at hi1 <;>
        subst j <;> simp_all
    · rfl
  let u : Fin 3 ⊕ (Fin 2 × Fin W.numAisles) →
      ReturnPoint (Fin 2) (Fin 2) (Fin 2) W.numAisles
    | Sum.inl 0 => lift y₁ - lift y₀
    | Sum.inl 1 => (0, Pi.single 0 (Pi.single 1 (1 : ℝ)), 0)
    | Sum.inl 2 => (0, Pi.single 1 (Pi.single 0 (1 : ℝ)), 0)
    | Sum.inr jb => (0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ)))
  let S : AffineSubspace ℝ (ReturnPoint (Fin 2) (Fin 2) (Fin 2) W.numAisles) :=
    affineSpan ℝ (convexHull ℝ (returnFeasible W))
  have hp₀_S : lift y₀ ∈ S := subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₀)
  have hu_dir : ∀ idx, u idx ∈ S.direction := by
    have hmem : ∀ q ∈ returnFeasible W, q - lift y₀ ∈ S.direction := fun q hq ↦ by
      simpa [S, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hq)) hp₀_S
    have hz : ∀ j₀ k₀ : Fin 2, j₀ ≠ k₀ →
        (0, Pi.single j₀ (Pi.single k₀ (1 : ℝ)), (0 : Fin 2 → Fin W.numAisles → ℝ)) ∈
          S.direction := fun j₀ k₀ hjk ↦ by
      simpa using hmem _ (hadd (Pi.single j₀ (Pi.single k₀ (1 : ℝ))) 0
        (fun j k ↦ by rw [pi_single_single_apply]; split_ifs <;> norm_num)
        (fun j k ↦ by
          rw [pi_single_single_apply]; split_ifs with h
          · right; rw [h.1, h.2, hz_off j₀ k₀ hjk, zero_add]
          · rw [add_zero]; exact h0.2.2.2.1 j k) (fun _ _ ↦ le_rfl))
    rintro (k | jb)
    · fin_cases k
      · exact hmem _ hp₁
      · exact hz 0 1 (by decide)
      · exact hz 1 0 (by decide)
    · simpa [u] using hmem _ (hadd 0 (Pi.single jb.1 (Pi.single jb.2 (1 : ℝ)))
        (fun _ _ ↦ le_rfl)
        (fun j k ↦ by rw [Pi.zero_apply, Pi.zero_apply, add_zero]; exact h0.2.2.2.1 j k)
        (fun j b ↦ by rw [pi_single_single_apply]; split_ifs <;> norm_num))
  let v : Fin 3 ⊕ (Fin 2 × Fin W.numAisles) → S.direction := fun idx ↦ ⟨u idx, hu_dir idx⟩
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have hsum (f : ReturnPoint (Fin 2) (Fin 2) (Fin 2) W.numAisles → ℝ) :
        f ((∑ i : Fin 3, (c (Sum.inl i) • v (Sum.inl i) : S.direction)) +
          ∑ jb, (c (Sum.inr jb) • v (Sum.inr jb) : S.direction)) = f (0 : S.direction) := by
      simpa [Fintype.sum_sum_type] using congrArg (fun x : S.direction ↦ f x) hc
    have hc0 : c (Sum.inl 0) = 0 := by
      simpa [Fin.sum_univ_three, v, u, lift, y₁, y₀, Prod.fst_sum] using hsum (·.1 0 0)
    have hc1 : c (Sum.inl 1) = 0 := by
      simpa [Fin.sum_univ_three, v, u, hc0, Prod.snd_sum, Prod.fst_sum,
        pi_single_single_apply] using hsum (·.2.1 0 1)
    have hc2 : c (Sum.inl 2) = 0 := by
      simpa [Fin.sum_univ_three, v, u, hc0, hc1, Prod.snd_sum, Prod.fst_sum,
        pi_single_single_apply] using hsum (·.2.1 1 0)
    rcases idx with k | ⟨j, b⟩
    · fin_cases k <;> assumption
    · simpa [Fin.sum_univ_three, v, u, hc0, hc1, hc2, Prod.snd_sum,
        sum_mul_pi_single_single (fun jb ↦ c (Sum.inr jb)) j b] using hsum (·.2.2 j b)
  rw [polytopeDim_def]
  exact (by have hna : W.numAisles = 2 := rfl; simp [hna] :
    Fintype.card (Fin 3 ⊕ (Fin 2 × Fin W.numAisles)) = 7) ▸ hv_lin.fintype_card_le_finrank

/-- Concrete non-degenerate MCRP feasibility witness on `mcrpWitnessWarehouse` with affine
dimension compression ratio `6 / 7` (`dim(P^A) ≤ 6` and `7 ≤ dim(P^R)`) and bijection onto
`partitionSet (Fin 2) (Fin 2) 1`. -/
public theorem witness_isMCRPFeasible :
    HasValidWeight mcrpWitnessWarehouse ∧
      IsBalanced (Fin 2) (Fin 2) mcrpWitnessWarehouse.capacity ∧
      HasSufficientBigM mcrpWitnessWarehouse ∧
      Antitone mcrpWitnessWarehouse.aisleLen ∧
      IsMCRPFeasible (returnFeasible mcrpWitnessWarehouse)
        (approxFeasible mcrpWitnessWarehouse) Prod.fst
        (partitionSet (Fin 2) (Fin 2) mcrpWitnessWarehouse.capacity) (6 / 7) := by
  have hw : HasValidWeight mcrpWitnessWarehouse := by
    rw [hasValidWeight_iff]; norm_num [mcrpWitnessWarehouse]
  have hM : HasSufficientBigM mcrpWitnessWarehouse := by
    rw [hasSufficientBigM_def]; dsimp [mcrpWitnessWarehouse]
    exact ⟨fun _ ↦ by exact_mod_cast Nat.min_le_left 1 _,
      fun _ ↦ by exact_mod_cast Nat.min_le_left 1 _⟩
  have hdim : (polytopeDim (approxFeasible mcrpWitnessWarehouse) : ℝ) ≤
      (6 / 7 : ℝ) * (polytopeDim (returnFeasible mcrpWitnessWarehouse) : ℝ) := by
    have hsub := polytopeDim_approxFeasible_le_sub mcrpWitnessWarehouse (by simp)
    have hpat := card_realizedPatterns_le_card_orders mcrpWitnessWarehouse
    have hna : mcrpWitnessWarehouse.numAisles = 2 := rfl
    simp only [Fintype.card_fin, hna] at hsub hpat
    exact ((Nat.cast_le.mpr (by omega : polytopeDim (approxFeasible mcrpWitnessWarehouse) ≤ 6) :
      (polytopeDim (approxFeasible mcrpWitnessWarehouse) : ℝ) ≤ 6).trans_eq
        (show (6 : ℝ) = (6 / 7 : ℝ) * 7 by norm_num)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast mcrpWitness_dim_return hw hM) (by norm_num))
  refine ⟨hw, by rw [isBalanced_iff]; simp [mcrpWitnessWarehouse], hM, fun a b hab ↦ ?_,
    ⟨by norm_num, by norm_num, hdim, ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> simp [mcrpWitnessWarehouse] at hab ⊢; norm_num
  · rw [projX_approxFeasible mcrpWitnessWarehouse hM]
    have hpat_ne : aislePattern mcrpWitnessWarehouse 0 ≠ aislePattern mcrpWitnessWarehouse 1 :=
      fun h ↦ absurd (congrArg Fin.val (Finset.mem_singleton.mp
        (h ▸ Finset.mem_singleton_self _ :
          mcrpWitnessWarehouse.itemAisle 1 ∈ aislePattern mcrpWitnessWarehouse 0))) (by decide)
    refine ⟨(Equiv.Set.imageOfInjOn (aggAssign mcrpWitnessWarehouse)
      (partitionSet (Fin 2) (Fin 2) mcrpWitnessWarehouse.capacity)
      (injective_aggAssign_of_card_le_one mcrpWitnessWarehouse fun t _ ↦ ?_)).symm⟩
    rw [Finset.card_le_one]; intro i₁ hi₁ i₂ hi₂
    have h := (mem_patternOrders_iff.mp hi₁).trans (mem_patternOrders_iff.mp hi₂).symm
    fin_cases i₁ <;> fin_cases i₂ <;>
      first | rfl | exact absurd h hpat_ne | exact absurd h.symm hpat_ne

end MCRPFeasibilityWitness

end Papers.arxiv_2206_11464
