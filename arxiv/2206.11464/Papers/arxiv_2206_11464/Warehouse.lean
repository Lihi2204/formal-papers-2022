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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Warehouse Layout and Order Batching Partition Polytope

Formalization of the parallel-aisle warehouse model, derived item/aisle order incidence sets,
furthest aisle-position function `r_{ib}`, big-`M` sufficiency conditions, and the integer
order-to-batch partition polytope `M_{IJ}` from Section 2 of Sen Xue and Chuanhou Gao,
*"Use statistical analysis to approximate integrated order batching problem"*, `arXiv:2206.11464`
(`main.tex`).

## Main declarations

- **Warehouse model**: `Papers.arxiv_2206_11464.Warehouse`.
- **Predicates and derived quantities**: `Papers.arxiv_2206_11464.HasValidWeight`,
  `Papers.arxiv_2206_11464.IsBalanced`, `Papers.arxiv_2206_11464.ordersWithItem`,
  `Papers.arxiv_2206_11464.ordersInAisle`, `Papers.arxiv_2206_11464.furthestPos`,
  `Papers.arxiv_2206_11464.furthestPos_nonneg`, `Papers.arxiv_2206_11464.le_furthestPos`,
  `Papers.arxiv_2206_11464.furthestPos_le_aisleLen`,
  `Papers.arxiv_2206_11464.furthestPos_eq_zero_of_notMem`,
  `Papers.arxiv_2206_11464.exists_itemPos_eq_furthestPos_of_mem`,
  `Papers.arxiv_2206_11464.HasSufficientBigM`.
- **Partition polytope `M_{IJ}`**: `Papers.arxiv_2206_11464.IsBatchAssign`,
  `Papers.arxiv_2206_11464.partitionSet`, `Papers.arxiv_2206_11464.IsBatchAssign.card_eq_mul`,
  `Papers.arxiv_2206_11464.IsBatchAssign.existsUnique_eq_one`,
  `Papers.arxiv_2206_11464.IsBatchAssign.batchOf`,
  `Papers.arxiv_2206_11464.IsBatchAssign.batchOrders`,
  `Papers.arxiv_2206_11464.IsBatchAssign.card_batchOrders`,
  `Papers.arxiv_2206_11464.IsBatchAssign.batchOrders_disjoint`,
  `Papers.arxiv_2206_11464.IsBatchAssign.biUnion_batchOrders_eq_univ`,
  `Papers.arxiv_2206_11464.exists_isBatchAssign_of_card_eq`.
- **Concrete non-degenerate warehouse instance**: `Papers.arxiv_2206_11464.sampleWarehouse`,
  `Papers.arxiv_2206_11464.sampleWarehouse_hasValidWeight`,
  `Papers.arxiv_2206_11464.sampleWarehouse_balanced`,
  `Papers.arxiv_2206_11464.sampleWarehouse_hasSufficientBigM`,
  `Papers.arxiv_2206_11464.sampleWarehouse_antitone_len`.

## Source correspondence

Anchored to `main.tex`:

- Section 2.1 (`\label{des}`, lines 150–178): parallel-aisle warehouse layout, item storage
  locations, nonempty customer orders, and batch capacity (`Papers.arxiv_2206_11464.Warehouse`).
- Section 2.2 (lines 179–265): model parameters `I, K, B, J, L, I_k, I_b, r_{ib}, C, τ` and
  big-`M` constants `M_k, M_b` (`Papers.arxiv_2206_11464.ordersWithItem`,
  `Papers.arxiv_2206_11464.ordersInAisle`, `Papers.arxiv_2206_11464.furthestPos`,
  `Papers.arxiv_2206_11464.HasValidWeight`, `Papers.arxiv_2206_11464.HasSufficientBigM`).
- Equation (17) (line 272): integer points `M_{IJ}` of the order-partition polytope
  (`Papers.arxiv_2206_11464.IsBatchAssign`, `Papers.arxiv_2206_11464.partitionSet`,
  `Papers.arxiv_2206_11464.IsBatchAssign.card_eq_mul`,
  `Papers.arxiv_2206_11464.IsBatchAssign.batchOf`,
  `Papers.arxiv_2206_11464.IsBatchAssign.batchOrders`,
  `Papers.arxiv_2206_11464.exists_isBatchAssign_of_card_eq`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_11464

/-! ### Warehouse structure -/

/-- A parallel-aisle warehouse instance for the order batching and order packing problem,
indexed by finite order set `I`, item set `K`, and batch set `J`. -/
@[ext]
structure Warehouse (I K J : Type*) [Fintype I] [Fintype K] [Fintype J] where
  /-- Number of parallel picking aisles. -/
  numAisles : ℕ
  /-- Physical length `l_b` of each aisle `b`. -/
  aisleLen : Fin numAisles → ℝ
  /-- Every aisle has nonnegative length. -/
  aisleLen_nonneg : ∀ b, 0 ≤ aisleLen b
  /-- Aisle index in which item `k` is stored. -/
  itemAisle : K → Fin numAisles
  /-- Distance `t` of item `k` along its storage aisle from the front cross-aisle. -/
  itemPos : K → ℝ
  /-- Item positions along an aisle are nonnegative. -/
  itemPos_nonneg : ∀ k, 0 ≤ itemPos k
  /-- Every item lies within the length of its storage aisle. -/
  itemPos_le_aisleLen : ∀ k, itemPos k ≤ aisleLen (itemAisle k)
  /-- Set of items requested by each order `i`. -/
  orderItems : I → Finset K
  /-- Every customer order contains at least one item. -/
  orderItems_nonempty : ∀ i, (orderItems i).Nonempty
  /-- Fixed number `C` of orders assigned to each batch. -/
  capacity : ℕ
  /-- Objective weight `τ` on packing cost relative to travel distance. -/
  tau : ℝ
  /-- Big-`M` constant `M_k` linking item `k` to batch indicator `z_{jk}`. -/
  bigMK : K → ℝ
  /-- Big-`M` constant `M_b` linking aisle `b` to batch traversal indicator `δ_{jb}`. -/
  bigMB : Fin numAisles → ℝ

/-! ### Predicates and derived quantities -/

section WarehouseDerived

/-- Objective weight `W.tau` is valid when `0 ≤ W.tau ∧ W.tau ≤ 1`. -/
def HasValidWeight {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) : Prop :=
  0 ≤ W.tau ∧ W.tau ≤ 1

lemma hasValidWeight_def {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) :
    HasValidWeight W = (0 ≤ W.tau ∧ W.tau ≤ 1) :=
  rfl

@[simp]
lemma hasValidWeight_iff {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) :
    HasValidWeight W ↔ 0 ≤ W.tau ∧ W.tau ≤ 1 :=
  Iff.rfl

/-- Order set `I` and batch set `J` are balanced for batch capacity `C` when `|I| = C * |J|`. -/
def IsBalanced (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) : Prop :=
  Fintype.card I = C * Fintype.card J

lemma isBalanced_def (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    IsBalanced I J C = (Fintype.card I = C * Fintype.card J) :=
  rfl

@[simp]
lemma isBalanced_iff (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    IsBalanced I J C ↔ Fintype.card I = C * Fintype.card J :=
  Iff.rfl

/-- Set `I_k` of orders containing item `k`. -/
noncomputable def ordersWithItem {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (k : K) : Finset I := by
  classical exact Finset.univ.filter fun i ↦ k ∈ W.orderItems i

lemma ordersWithItem_def {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (k : K) :
    ordersWithItem W k = by classical exact Finset.univ.filter fun i ↦ k ∈ W.orderItems i :=
  rfl

@[simp, grind =]
lemma mem_ordersWithItem_iff {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    {W : Warehouse I K J} {k : K} {i : I} :
    i ∈ ordersWithItem W k ↔ k ∈ W.orderItems i := by
  classical simp [ordersWithItem_def]

/-- Set `I_b` of orders containing at least one item located in aisle `b`. -/
noncomputable def ordersInAisle {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (b : Fin W.numAisles) : Finset I := by
  classical exact Finset.univ.filter fun i ↦ ∃ k ∈ W.orderItems i, W.itemAisle k = b

lemma ordersInAisle_def {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (b : Fin W.numAisles) :
    ordersInAisle W b =
      by classical exact Finset.univ.filter fun i ↦ ∃ k ∈ W.orderItems i, W.itemAisle k = b :=
  rfl

@[simp, grind =]
lemma mem_ordersInAisle_iff {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    {W : Warehouse I K J} {b : Fin W.numAisles} {i : I} :
    i ∈ ordersInAisle W b ↔ ∃ k ∈ W.orderItems i, W.itemAisle k = b := by
  classical simp [ordersInAisle_def]

/-- Furthest item position `r_{ib}` in aisle `b` among items of order `i` (and `0` if none). -/
noncomputable def furthestPos {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (i : I) (b : Fin W.numAisles) : ℝ :=
  Finset.fold max 0 (fun k ↦ if W.itemAisle k = b then W.itemPos k else 0) (W.orderItems i)

lemma furthestPos_def {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (i : I) (b : Fin W.numAisles) :
    furthestPos W i b =
      Finset.fold max 0 (fun k ↦ if W.itemAisle k = b then W.itemPos k else 0)
        (W.orderItems i) :=
  rfl

/-- Every furthest aisle position `r_{ib}` is nonnegative. -/
theorem furthestPos_nonneg {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (i : I) (b : Fin W.numAisles) :
    0 ≤ furthestPos W i b := by
  rw [furthestPos_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Any item `k` of order `i` located in aisle `b` has position at most `furthestPos W i b`. -/
theorem le_furthestPos {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    {W : Warehouse I K J} {i : I} {b : Fin W.numAisles} {k : K}
    (hk : k ∈ W.orderItems i) (hb : W.itemAisle k = b) :
    W.itemPos k ≤ furthestPos W i b := by
  rw [furthestPos_def, Finset.le_fold_max]
  right
  exact ⟨k, hk, by simp [hb]⟩

/-- The furthest item position `furthestPos W i b` never exceeds the aisle length
`W.aisleLen b`. -/
theorem furthestPos_le_aisleLen {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) (i : I) (b : Fin W.numAisles) :
    furthestPos W i b ≤ W.aisleLen b := by
  rw [furthestPos_def, Finset.fold_max_le]
  refine ⟨W.aisleLen_nonneg b, fun k _ ↦ ?_⟩
  split_ifs with hb
  · exact hb ▸ W.itemPos_le_aisleLen k
  · exact W.aisleLen_nonneg b

/-- If order `i` has no items in aisle `b`, then `furthestPos W i b = 0`. -/
theorem furthestPos_eq_zero_of_notMem {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    {W : Warehouse I K J} {i : I} {b : Fin W.numAisles}
    (hi : i ∉ ordersInAisle W b) :
    furthestPos W i b = 0 := by
  refine le_antisymm ?_ (furthestPos_nonneg W i b)
  rw [furthestPos_def, Finset.fold_max_le]
  refine ⟨le_rfl, fun k hk ↦ ?_⟩
  have hne : W.itemAisle k ≠ b := fun hb ↦ hi (mem_ordersInAisle_iff.mpr ⟨k, hk, hb⟩)
  simp [hne]

/-- If order `i` contains an item in aisle `b`, some such item attains `furthestPos W i b`. -/
theorem exists_itemPos_eq_furthestPos_of_mem {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    {W : Warehouse I K J} {i : I} {b : Fin W.numAisles}
    (hi : i ∈ ordersInAisle W b) :
    ∃ k ∈ W.orderItems i, W.itemAisle k = b ∧ W.itemPos k = furthestPos W i b := by
  classical
  obtain ⟨k₀, hk₀, hb₀⟩ := mem_ordersInAisle_iff.mp hi
  let S : Finset K := (W.orderItems i).filter fun k ↦ W.itemAisle k = b
  have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hb₀⟩⟩
  obtain ⟨k, hkS, hkmax⟩ := S.exists_mem_eq_sup' hS W.itemPos
  obtain ⟨hk_mem, hk_aisle⟩ := Finset.mem_filter.mp hkS
  refine ⟨k, hk_mem, hk_aisle, le_antisymm (le_furthestPos hk_mem hk_aisle) ?_⟩
  rw [furthestPos_def, Finset.fold_max_le]
  refine ⟨hkmax ▸ W.itemPos_nonneg k, fun k' hk' ↦ ?_⟩
  split_ifs with hb'
  · rw [← hkmax]
    exact Finset.le_sup' W.itemPos (Finset.mem_filter.mpr ⟨hk', hb'⟩)
  · exact hkmax ▸ W.itemPos_nonneg k

/-- Big-`M` constants `W.bigMK` and `W.bigMB` are sufficient when each dominates the maximum
possible number of assigned orders `min W.capacity |I_k|` (respectively
`min W.capacity |I_b|`). -/
def HasSufficientBigM {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) : Prop :=
  (∀ k, (min W.capacity (ordersWithItem W k).card : ℝ) ≤ W.bigMK k) ∧
  (∀ b, (min W.capacity (ordersInAisle W b).card : ℝ) ≤ W.bigMB b)

lemma hasSufficientBigM_def {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (W : Warehouse I K J) :
    HasSufficientBigM W =
      ((∀ k, (min W.capacity (ordersWithItem W k).card : ℝ) ≤ W.bigMK k) ∧
      (∀ b, (min W.capacity (ordersInAisle W b).card : ℝ) ≤ W.bigMB b)) :=
  rfl

end WarehouseDerived

/-! ### Partition polytope integer points `M_{IJ}` -/

section PartitionPolytope

/-- Feasibility predicate for an integer point `y : I → J → ℝ` of the order-batching partition
polytope `M_{IJ}` with batch capacity `C`. -/
def IsBatchAssign {I J : Type*} [Fintype I] [Fintype J] (C : ℕ) (y : I → J → ℝ) : Prop :=
  (∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, ∑ j, y i j = 1) ∧ (∀ j, ∑ i, y i j = (C : ℝ))

lemma isBatchAssign_def {I J : Type*} [Fintype I] [Fintype J] (C : ℕ) (y : I → J → ℝ) :
    IsBatchAssign C y = ((∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, ∑ j, y i j = 1) ∧
      (∀ j, ∑ i, y i j = (C : ℝ))) :=
  rfl

@[simp, grind =]
lemma isBatchAssign_iff {I J : Type*} [Fintype I] [Fintype J] (C : ℕ) (y : I → J → ℝ) :
    IsBatchAssign C y ↔ (∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, ∑ j, y i j = 1) ∧
      (∀ j, ∑ i, y i j = (C : ℝ)) :=
  Iff.rfl

/-- The feasible set `M_{IJ}` of integer order-to-batch assignment vectors `y : I → J → ℝ`. -/
def partitionSet (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) : Set (I → J → ℝ) :=
  { y : I → J → ℝ | @IsBatchAssign I J _ _ C y }

lemma partitionSet_def (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    partitionSet I J C = { y : I → J → ℝ | @IsBatchAssign I J _ _ C y } :=
  rfl

@[simp, grind =]
lemma mem_partitionSet_iff {I J : Type*} [Fintype I] [Fintype J] {C : ℕ} {y : I → J → ℝ} :
    y ∈ partitionSet I J C ↔ IsBatchAssign C y :=
  Iff.rfl

/-- Any feasible batch assignment forces `|I| = C * |J|`. -/
theorem IsBatchAssign.card_eq_mul {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) :
    Fintype.card I = C * Fintype.card J := by
  have hsum : (Fintype.card I : ℝ) = (C * Fintype.card J : ℕ) := by
    calc
      (Fintype.card I : ℝ) = ∑ _i : I, (1 : ℝ) := by simp
      _ = ∑ i : I, ∑ j : J, y i j := by simp_rw [hy.2.1]
      _ = ∑ j : J, ∑ i : I, y i j := Finset.sum_comm
      _ = ∑ _j : J, (C : ℝ) := by simp_rw [hy.2.2]
      _ = (Fintype.card J : ℝ) * (C : ℝ) := by simp
      _ = (C * Fintype.card J : ℕ) := by push_cast; rw [mul_comm]
  exact Nat.cast_injective hsum

/-- In a feasible batch assignment, every order `i` is assigned to a unique batch `j`. -/
theorem IsBatchAssign.existsUnique_eq_one {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) (i : I) :
    ∃! j, y i j = 1 := by
  classical
  have hnonneg : ∀ j, 0 ≤ y i j := fun j ↦ by
    rcases hy.1 i j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hex : ∃ j, y i j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j, y i j = 0 := fun j ↦ (hy.1 i j).resolve_right (hnone j)
    have hsum := hy.2.1 i
    simp [hzero] at hsum
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have hsum : (1 : ℝ) = 1 + ∑ j ∈ Finset.univ.erase j₀, y i j := by
    calc
      (1 : ℝ) = ∑ j, y i j := (hy.2.1 i).symm
      _ = y i j₀ + ∑ j ∈ Finset.univ.erase j₀, y i j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      _ = 1 + ∑ j ∈ Finset.univ.erase j₀, y i j := by rw [hj₀]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, y i j = 0 := by simpa using hsum.symm
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hrest
  have hj₁0 : y i j₁ = 0 := hall j₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩)
  exact zero_ne_one (hj₁0.symm.trans hj₁)

/-- The unique batch assigned to order `i` under a feasible batch assignment `y`. -/
noncomputable def IsBatchAssign.batchOf {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) (i : I) : J :=
  (hy.existsUnique_eq_one i).choose

/-- Applying `y` at order `i` and its unique assigned batch `hy.batchOf i` yields `1`. -/
theorem IsBatchAssign.apply_batchOf_eq_one {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) (i : I) :
    y i (hy.batchOf i) = 1 :=
  (hy.existsUnique_eq_one i).choose_spec.1

/-- Order `i` is assigned to batch `j` under `y` if and only if `y i j = 1`. -/
theorem IsBatchAssign.batchOf_eq_iff {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {i : I} {j : J} :
    hy.batchOf i = j ↔ y i j = 1 :=
  ⟨fun h ↦ h ▸ hy.apply_batchOf_eq_one i,
    fun h ↦ ((hy.existsUnique_eq_one i).choose_spec.2 j h).symm⟩

/-- Off its uniquely assigned batch `hy.batchOf i`, `y i j` vanishes. -/
theorem IsBatchAssign.eq_zero_of_ne_batchOf {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {i : I} {j : J}
    (hj : j ≠ hy.batchOf i) :
    y i j = 0 :=
  (hy.1 i j).resolve_right fun h1 ↦ hj (hy.batchOf_eq_iff.mpr h1).symm

/-- Finset of orders assigned to batch `j` under a feasible batch assignment `y`. -/
noncomputable def IsBatchAssign.batchOrders {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) (j : J) : Finset I := by
  classical exact Finset.univ.filter fun i ↦ hy.batchOf i = j

@[simp, grind =]
lemma IsBatchAssign.mem_batchOrders_iff {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {j : J} {i : I} :
    i ∈ hy.batchOrders j ↔ hy.batchOf i = j := by
  classical simp [IsBatchAssign.batchOrders]

/-- Every batch `j` contains exactly `C` orders under `y`. -/
theorem IsBatchAssign.card_batchOrders {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) (j : J) :
    (hy.batchOrders j).card = C := by
  classical
  have hsum : ((hy.batchOrders j).card : ℝ) = (C : ℝ) := by
    calc
      ((hy.batchOrders j).card : ℝ) = ∑ _i ∈ hy.batchOrders j, (1 : ℝ) := by simp
      _ = ∑ i : I, (if i ∈ hy.batchOrders j then (1 : ℝ) else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : I, y i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · exact ((hy.mem_batchOrders_iff.mp hi) ▸ hy.apply_batchOf_eq_one i).symm
        · exact (hy.eq_zero_of_ne_batchOf (Ne.symm (hy.mem_batchOrders_iff.not.mp hi))).symm
      _ = (C : ℝ) := hy.2.2 j
  exact Nat.cast_injective hsum

/-- Distinct batches under `y` receive disjoint sets of orders. -/
theorem IsBatchAssign.batchOrders_disjoint {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {j₁ j₂ : J} (hj : j₁ ≠ j₂) :
    Disjoint (hy.batchOrders j₁) (hy.batchOrders j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hj ((hy.mem_batchOrders_iff.mp hi₁).symm.trans (hy.mem_batchOrders_iff.mp hi₂))

/-- The batch order sets `hy.batchOrders j` cover all orders in `I`. -/
theorem IsBatchAssign.biUnion_batchOrders_eq_univ {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) :
    (Finset.univ : Finset J).biUnion hy.batchOrders = Finset.univ := by
  ext i
  simp [hy.mem_batchOrders_iff]

/-- Whenever `|I| = C * |J|`, the partition polytope integer point set `M_{IJ}` is nonempty. -/
theorem exists_isBatchAssign_of_card_eq {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (hcard : Fintype.card I = C * Fintype.card J) :
    (partitionSet I J C).Nonempty := by
  classical
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let φ : I ≃ Fin C × J :=
    eI.trans ((finCongr hcard).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin C)) eJ.symm)))
  refine ⟨fun i j ↦ if (φ i).2 = j then 1 else 0, ?_⟩
  rw [mem_partitionSet_iff, isBatchAssign_iff]
  refine ⟨fun i j ↦ by split_ifs <;> simp, fun i ↦ by simp, fun j ↦ ?_⟩
  have hsum : ∑ i : I, (if (φ i).2 = j then (1 : ℝ) else 0) =
      ∑ p : Fin C × J, (if p.2 = j then (1 : ℝ) else 0) :=
    Fintype.sum_equiv φ _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp

end PartitionPolytope

/-! ### Concrete non-degenerate warehouse instance -/

section SampleWarehouse

/-- Concrete non-degenerate warehouse instance with `3` aisles of descending lengths
`36, 20, 10`, `4` nonempty orders, `5` items distributed across all `3` aisles,
batch capacity `2`, weight `τ = 2 / 5`, and capacity-tight big-`M` bounds. -/
noncomputable def sampleWarehouse : Warehouse (Fin 4) (Fin 5) (Fin 2) where
  numAisles := 3
  aisleLen := ![36, 20, 10]
  aisleLen_nonneg b := by fin_cases b <;> norm_num
  itemAisle := ![0, 0, 1, 1, 2]
  itemPos := ![12, 30, 8, 18, 7]
  itemPos_nonneg k := by fin_cases k <;> norm_num
  itemPos_le_aisleLen k := by fin_cases k <;> norm_num
  orderItems := ![{0, 2}, {0, 1, 4}, {0, 1, 3}, {3}]
  orderItems_nonempty i := by fin_cases i <;> simp
  capacity := 2
  tau := 2 / 5
  bigMK := fun _ ↦ 2
  bigMB := fun _ ↦ 2

/-- `sampleWarehouse` has a valid packing weight `τ = 2 / 5 ∈ [0, 1]`. -/
theorem sampleWarehouse_hasValidWeight : HasValidWeight sampleWarehouse := by
  rw [hasValidWeight_iff]
  norm_num [sampleWarehouse]

/-- `sampleWarehouse` has balanced order and batch counts (`4 = 2 * 2`). -/
theorem sampleWarehouse_balanced : IsBalanced (Fin 4) (Fin 2) sampleWarehouse.capacity := by
  rw [isBalanced_iff]
  simp [sampleWarehouse]

/-- `sampleWarehouse` satisfies the sufficient big-`M` inequalities. -/
theorem sampleWarehouse_hasSufficientBigM : HasSufficientBigM sampleWarehouse := by
  rw [hasSufficientBigM_def]
  refine ⟨fun k ↦ ?_, fun b ↦ ?_⟩ <;> simp [sampleWarehouse]

/-- The aisle lengths `36, 20, 10` of `sampleWarehouse` are antitone (nonincreasing). -/
theorem sampleWarehouse_antitone_len : Antitone sampleWarehouse.aisleLen := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [sampleWarehouse] at hab ⊢ <;> norm_num

end SampleWarehouse

end Papers.arxiv_2206_11464
