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

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Papers.arxiv_2206_11464.Warehouse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valuable Pairs Generation and Local Search Heuristic

Formalization of the integrated local search heuristic from Section 5 of
Sen Xue and Chuanhou Gao, *"Use statistical analysis to approximate integrated order batching
problem"*, `arXiv:2206.11464` (`main.tex`).

## Main declarations

- **Aisle sets and $k$-different pairs**: `Papers.arxiv_2206_11464.orderAisles`,
  `Papers.arxiv_2206_11464.orderAisles_def`, `Papers.arxiv_2206_11464.mem_orderAisles_iff`,
  `Papers.arxiv_2206_11464.orderAisles_nonempty`,
  `Papers.arxiv_2206_11464.mem_orderAisles_iff_mem_ordersInAisle`,
  `Papers.arxiv_2206_11464.IsKDifferentPair`, `Papers.arxiv_2206_11464.isKDifferentPair_def`,
  `Papers.arxiv_2206_11464.isKDifferentPair_iff`,
  `Papers.arxiv_2206_11464.instDecidableIsKDifferentPair`,
  `Papers.arxiv_2206_11464.isKDifferentPair_symm`,
  `Papers.arxiv_2206_11464.isKDifferentPair_self`.
- **Valuable Pairs Generation (Algorithm 1)**: `Papers.arxiv_2206_11464.vpgPairsAt`,
  `Papers.arxiv_2206_11464.vpgPairsAt_def`, `Papers.arxiv_2206_11464.mem_vpgPairsAt_iff`,
  `Papers.arxiv_2206_11464.length_vpgPairsAt_le`, `Papers.arxiv_2206_11464.vpgList`,
  `Papers.arxiv_2206_11464.vpgList_def`, `Papers.arxiv_2206_11464.mem_vpgList_iff`,
  `Papers.arxiv_2206_11464.length_vpgList_le`, `Papers.arxiv_2206_11464.vpgDefaultList`,
  `Papers.arxiv_2206_11464.vpgDefaultList_def`.
- **Order pair swapping and aisle-count stability**: `Papers.arxiv_2206_11464.swapOrderAssign`,
  `Papers.arxiv_2206_11464.swapOrderAssign_def`,
  `Papers.arxiv_2206_11464.swapOrderAssign_apply_left`,
  `Papers.arxiv_2206_11464.swapOrderAssign_apply_right`,
  `Papers.arxiv_2206_11464.swapOrderAssign_apply_of_ne`,
  `Papers.arxiv_2206_11464.swapOrderAssign_self`,
  `Papers.arxiv_2206_11464.swapOrderAssign_comm`,
  `Papers.arxiv_2206_11464.swapOrderAssign_involutive`,
  `Papers.arxiv_2206_11464.swapOrderAssign_swapOrderAssign`,
  `Papers.arxiv_2206_11464.IsBatchAssign.swapOrderAssign`,
  `Papers.arxiv_2206_11464.IsBatchAssign.swapOrderAssign_eq_self_of_batchOf_eq`,
  `Papers.arxiv_2206_11464.batchVisitedAisles`,
  `Papers.arxiv_2206_11464.batchVisitedAisles_def`,
  `Papers.arxiv_2206_11464.mem_batchVisitedAisles_iff`,
  `Papers.arxiv_2206_11464.totalVisitedAisles`,
  `Papers.arxiv_2206_11464.totalVisitedAisles_def`,
  `Papers.arxiv_2206_11464.batchVisitedAisles_swap_eq_of_ne`,
  `Papers.arxiv_2206_11464.batchVisitedAisles_swap_sdiff_card_le`,
  `Papers.arxiv_2206_11464.card_batchVisitedAisles_swap_le`,
  `Papers.arxiv_2206_11464.totalVisitedAisles_swap_le`.
- **VPG local search and finite-image convergence**: `Papers.arxiv_2206_11464.vpgSwapOps`,
  `Papers.arxiv_2206_11464.vpgSwapOps_def`, `Papers.arxiv_2206_11464.vpgSearch`,
  `Papers.arxiv_2206_11464.vpgSearch_def`, `Papers.arxiv_2206_11464.IsVPGLocalMinimum`,
  `Papers.arxiv_2206_11464.isVPGLocalMinimum_def`,
  `Papers.arxiv_2206_11464.isVPGLocalMinimum_iff`,
  `Papers.arxiv_2206_11464.isVPGLocalMinimum_iff_isLocalMinimum`,
  `Papers.arxiv_2206_11464.vpgSearch_preserves`,
  `Papers.arxiv_2206_11464.vpgSearch_obj_le`,
  `Papers.arxiv_2206_11464.vpgSearch_isLocalMinimum_of_fst`,
  `Papers.arxiv_2206_11464.vpgSearch_obj_lt_of_not_isVPGLocalMinimum`,
  `Papers.arxiv_2206_11464.exists_vpgSearch_converged`,
  `Papers.arxiv_2206_11464.exists_vpgSearch_sampleWarehouse`,
  `Papers.arxiv_2206_11464.exists_vpgSearch_strict_sampleWarehouse`.

## Source correspondence

Anchored to `main.tex`:

- Section 5 (`\label{int}`, lines 523–531): per-order visited aisle sets `A_i` and
  $k$-different order pairs `|A_1 \setminus A_2| \le k`, `|A_2 \setminus A_1| \le k`
  (`Papers.arxiv_2206_11464.orderAisles`, `Papers.arxiv_2206_11464.IsKDifferentPair`).
- Algorithm 1 (`\label{ag}`, lines 533–557): Valuable Pairs Generation (VPG) double loop
  filtering $k$-different order pairs with more than `m` items
  (`Papers.arxiv_2206_11464.vpgPairsAt`, `Papers.arxiv_2206_11464.vpgList`,
  `Papers.arxiv_2206_11464.mem_vpgList_iff`, `Papers.arxiv_2206_11464.length_vpgList_le`).
- Section 5 (lines 530, 558): default parameters `k = 2`, `m = 1`
  (`Papers.arxiv_2206_11464.vpgDefaultList`), order-pair swap invariance on `M_{IJ}`
  (`Papers.arxiv_2206_11464.IsBatchAssign.swapOrderAssign`), bounded aisle perturbation under
  $k$-different swaps (`Papers.arxiv_2206_11464.totalVisitedAisles_swap_le`), and VPG local
  search convergence (`Papers.arxiv_2206_11464.vpgSearch`,
  `Papers.arxiv_2206_11464.exists_vpgSearch_converged`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_11464

/-! ### Aisle sets and `k`-different order pairs -/

section AisleSets

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- The set `A_i` of aisles visited by order `i` in warehouse `W`. -/
def orderAisles (W : Warehouse I K J) (i : I) : Finset (Fin W.numAisles) :=
  (W.orderItems i).image W.itemAisle

/-- Definitional formula for `orderAisles`. -/
lemma orderAisles_def (W : Warehouse I K J) (i : I) :
    orderAisles W i = (W.orderItems i).image W.itemAisle :=
  rfl

@[simp, grind =]
lemma mem_orderAisles_iff {W : Warehouse I K J} {i : I} {b : Fin W.numAisles} :
    b ∈ orderAisles W i ↔ ∃ k ∈ W.orderItems i, W.itemAisle k = b := by
  simp [orderAisles_def]

/-- Every order visits at least one aisle because `W.orderItems i` is nonempty. -/
theorem orderAisles_nonempty (W : Warehouse I K J) (i : I) :
    (orderAisles W i).Nonempty :=
  (W.orderItems_nonempty i).image W.itemAisle

/-- Order `i` visits aisle `b` if and only if `i ∈ ordersInAisle W b`. -/
theorem mem_orderAisles_iff_mem_ordersInAisle {W : Warehouse I K J} {i : I}
    {b : Fin W.numAisles} :
    b ∈ orderAisles W i ↔ i ∈ ordersInAisle W b := by
  simp

/-- Orders `i₁` and `i₂` form a `k`-different pair when both symmetric set differences
`A₁ \ A₂` and `A₂ \ A₁` of their visited aisles have cardinality at most `k`. -/
def IsKDifferentPair (W : Warehouse I K J) (k : ℕ) (i₁ i₂ : I) : Prop :=
  (orderAisles W i₁ \ orderAisles W i₂).card ≤ k ∧
    (orderAisles W i₂ \ orderAisles W i₁).card ≤ k

/-- Definitional formula for `IsKDifferentPair`. -/
lemma isKDifferentPair_def (W : Warehouse I K J) (k : ℕ) (i₁ i₂ : I) :
    IsKDifferentPair W k i₁ i₂ =
      ((orderAisles W i₁ \ orderAisles W i₂).card ≤ k ∧
        (orderAisles W i₂ \ orderAisles W i₁).card ≤ k) :=
  rfl

/-- Characterization of `IsKDifferentPair` in terms of aisle-difference cardinalities. -/
lemma isKDifferentPair_iff {W : Warehouse I K J} {k : ℕ} {i₁ i₂ : I} :
    IsKDifferentPair W k i₁ i₂ ↔
      (orderAisles W i₁ \ orderAisles W i₂).card ≤ k ∧
        (orderAisles W i₂ \ orderAisles W i₁).card ≤ k :=
  Iff.rfl

/-- Decidability of `IsKDifferentPair` inherited from `Finset` cardinality bounds on `ℕ`. -/
instance instDecidableIsKDifferentPair (W : Warehouse I K J) (k : ℕ) (i₁ i₂ : I) :
    Decidable (IsKDifferentPair W k i₁ i₂) :=
  inferInstanceAs
    (Decidable ((orderAisles W i₁ \ orderAisles W i₂).card ≤ k ∧
      (orderAisles W i₂ \ orderAisles W i₁).card ≤ k))

/-- Being a `k`-different pair is symmetric in the two orders. -/
theorem isKDifferentPair_symm {W : Warehouse I K J} {k : ℕ} {i₁ i₂ : I}
    (h : IsKDifferentPair W k i₁ i₂) :
    IsKDifferentPair W k i₂ i₁ :=
  ⟨h.2, h.1⟩

@[simp]
theorem isKDifferentPair_self (W : Warehouse I K J) (k : ℕ) (i : I) :
    IsKDifferentPair W k i i := by
  rw [isKDifferentPair_iff]
  simp

end AisleSets

/-! ### Algorithm 1: Valuable Pairs Generation (`vpgList`) -/

section VPG

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Inner loop of the Valuable Pairs Generation (VPG) enumeration at outer index `p`: pairs
`orders[p]` with all subsequent entries `orders[q]` (`p < q`) that form a `k`-different pair
and both contain strictly more than `m` items. -/
def vpgPairsAt (W : Warehouse I K J) (orders : List I) (k m p : ℕ) : List (I × I) :=
  if hp : p < orders.length then
    let a := orders[p]
    ((orders.drop (p + 1)).filter fun b ↦
      decide (IsKDifferentPair W k a b ∧ m < (W.orderItems a).card ∧
        m < (W.orderItems b).card)).map (a, ·)
  else
    []

/-- Definitional formula for `vpgPairsAt`. -/
lemma vpgPairsAt_def (W : Warehouse I K J) (orders : List I) (k m p : ℕ) :
    vpgPairsAt W orders k m p =
      if hp : p < orders.length then
        let a := orders[p]
        ((orders.drop (p + 1)).filter fun b ↦
          decide (IsKDifferentPair W k a b ∧ m < (W.orderItems a).card ∧
            m < (W.orderItems b).card)).map (a, ·)
      else [] :=
  rfl

/-- Membership characterization for the inner VPG loop `vpgPairsAt`. -/
theorem mem_vpgPairsAt_iff {W : Warehouse I K J} {orders : List I} {k m p : ℕ} {a b : I} :
    (a, b) ∈ vpgPairsAt W orders k m p ↔
      ∃ (hp : p < orders.length) (q : ℕ) (hq : q < orders.length),
        p < q ∧ orders[p] = a ∧ orders[q] = b ∧ IsKDifferentPair W k a b ∧
          m < (W.orderItems a).card ∧ m < (W.orderItems b).card := by
  rw [vpgPairsAt_def]
  split_ifs with hp
  · constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b', hb', hpair⟩
      have hpa : orders[p] = a := (Prod.ext_iff.mp hpair).1
      have hbb' : b' = b := (Prod.ext_iff.mp hpair).2
      subst hbb'
      rw [List.mem_filter, decide_eq_true_eq] at hb'
      rcases hb' with ⟨hdrop, hkd, hca, hcb⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hdrop
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at hget
      refine ⟨hp, p + 1 + j, by omega, by omega, hpa, hget, ?_, ?_, hcb⟩
      · simpa [hpa] using hkd
      · simpa [hpa] using hca
    · rintro ⟨_, q, hq, hpq, hpa, hqb, hkd, hca, hcb⟩
      rw [List.mem_map]
      refine ⟨b, List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩, Prod.ext hpa rfl⟩
      · refine List.mem_iff_getElem.mpr ⟨q - (p + 1), ?_, ?_⟩
        · rw [List.length_drop]; omega
        · rw [List.getElem_drop]
          have hidx : p + 1 + (q - (p + 1)) = q := by omega
          simpa [hidx] using hqb
      · simpa [hpa] using ⟨hkd, hca, hcb⟩
  · constructor
    · intro hmem; simp at hmem
    · rintro ⟨hp', _⟩; exact absurd hp' hp

/-- Length upper bound for the inner VPG loop `vpgPairsAt`. -/
theorem length_vpgPairsAt_le (W : Warehouse I K J) (orders : List I) (k m p : ℕ) :
    (vpgPairsAt W orders k m p).length ≤ orders.length - (p + 1) := by
  rw [vpgPairsAt_def]
  split_ifs
  · calc
      (((orders.drop (p + 1)).filter _).map _).length
          = ((orders.drop (p + 1)).filter _).length := List.length_map _
      _ ≤ (orders.drop (p + 1)).length := List.length_filter_le _ _
      _ = orders.length - (p + 1) := List.length_drop
  · simp

/-- Valuable Pairs Generation (VPG) outer loop over `p = 0 .. orders.length - 2`, collecting all
`k`-different pairs `(orders[p], orders[q])` (`p < q`) whose orders each contain strictly more
than `m` items. -/
def vpgList (W : Warehouse I K J) (orders : List I) (k m : ℕ) : List (I × I) :=
  (List.range (orders.length - 1)).flatMap (vpgPairsAt W orders k m)

/-- Definitional formula for `vpgList`. -/
lemma vpgList_def (W : Warehouse I K J) (orders : List I) (k m : ℕ) :
    vpgList W orders k m = (List.range (orders.length - 1)).flatMap (vpgPairsAt W orders k m) :=
  rfl

/-- Exact membership characterization of `vpgList`. -/
theorem mem_vpgList_iff {W : Warehouse I K J} {orders : List I} {k m : ℕ} {a b : I} :
    (a, b) ∈ vpgList W orders k m ↔
      ∃ p q : ℕ, ∃ (hp : p < orders.length) (hq : q < orders.length),
        p < q ∧ orders[p] = a ∧ orders[q] = b ∧ IsKDifferentPair W k a b ∧
          m < (W.orderItems a).card ∧ m < (W.orderItems b).card := by
  rw [vpgList_def, List.mem_flatMap]
  constructor
  · rintro ⟨p, _, hpMem⟩
    obtain ⟨hp, q, hq, rest⟩ := mem_vpgPairsAt_iff.mp hpMem
    exact ⟨p, q, hp, hq, rest⟩
  · rintro ⟨p, q, hp, hq, hpq, hpa, hqb, hkd, hca, hcb⟩
    refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
    exact mem_vpgPairsAt_iff.mpr ⟨hp, q, hq, hpq, hpa, hqb, hkd, hca, hcb⟩

private lemma list_sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

private lemma two_mul_sum_range_sub (t : ℕ) :
    2 * ((List.range t).map (fun p ↦ t - p)).sum = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.sub_zero, Function.comp_def, Nat.reduceSubDiff, List.sum_cons]
    have hmul : 2 * (t + 1 + ((List.range t).map fun x ↦ t - x).sum) =
        2 * (t + 1) + 2 * ((List.range t).map fun x ↦ t - x).sum := by ring
    rw [hmul, ih]
    ring

private lemma sum_range_sub (t : ℕ) :
    ((List.range t).map (fun p ↦ t - p)).sum = t * (t + 1) / 2 := by
  have h := two_mul_sum_range_sub t
  omega

/-- The number of pairs generated by `vpgList` is at most `n * (n - 1) / 2`, where
`n = orders.length`. -/
theorem length_vpgList_le (W : Warehouse I K J) (orders : List I) (k m : ℕ) :
    (vpgList W orders k m).length ≤ orders.length * (orders.length - 1) / 2 := by
  rw [vpgList_def, List.length_flatMap]
  have hle :
      ((List.range (orders.length - 1)).map fun p ↦ (vpgPairsAt W orders k m p).length).sum ≤
        ((List.range (orders.length - 1)).map fun p ↦ orders.length - 1 - p).sum := by
    refine list_sum_map_le_sum_map _ _ _ fun p _ ↦ ?_
    calc
      (vpgPairsAt W orders k m p).length ≤ orders.length - (p + 1) :=
        length_vpgPairsAt_le W orders k m p
      _ = orders.length - 1 - p := by omega
  refine hle.trans_eq ?_
  rw [sum_range_sub (orders.length - 1)]
  cases orders with
  | nil => simp
  | cons x xs =>
    simp [Nat.mul_comm]

/-- Default VPG pair list with parameters `k = 2` and `m = 1`. -/
def vpgDefaultList (W : Warehouse I K J) (orders : List I) : List (I × I) :=
  vpgList W orders 2 1

/-- Definitional formula for `vpgDefaultList`. -/
lemma vpgDefaultList_def (W : Warehouse I K J) (orders : List I) :
    vpgDefaultList W orders = vpgList W orders 2 1 :=
  rfl

end VPG

/-! ### Order pair swapping and aisle-count stability -/

section SwapStability

/-- Swap the batch assignment rows of orders `i₁` and `i₂` in `y : I → J → ℝ`. -/
noncomputable def swapOrderAssign {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) : I → J → ℝ := by
  classical exact fun i j ↦ if i = i₁ then y i₂ j else if i = i₂ then y i₁ j else y i j

/-- Definitional formula for `swapOrderAssign`. -/
lemma swapOrderAssign_def {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) :
    swapOrderAssign y i₁ i₂ =
      by classical exact fun i j ↦ if i = i₁ then y i₂ j else if i = i₂ then y i₁ j else y i j :=
  rfl

@[simp]
lemma swapOrderAssign_apply_left {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) (j : J) :
    swapOrderAssign y i₁ i₂ i₁ j = y i₂ j := by
  classical simp [swapOrderAssign_def]

@[simp]
lemma swapOrderAssign_apply_right {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) (j : J) :
    swapOrderAssign y i₁ i₂ i₂ j = y i₁ j := by
  classical
  rw [swapOrderAssign_def]
  dsimp only
  split_ifs with h₁ h₂
  · rw [h₁]
  · rfl
  · exact absurd rfl h₂

@[simp]
lemma swapOrderAssign_apply_of_ne {I J : Type*} (y : I → J → ℝ) {i₁ i₂ i : I}
    (h₁ : i ≠ i₁) (h₂ : i ≠ i₂) (j : J) :
    swapOrderAssign y i₁ i₂ i j = y i j := by
  classical simp [swapOrderAssign_def, h₁, h₂]

@[simp]
theorem swapOrderAssign_self {I J : Type*} (y : I → J → ℝ) (i : I) :
    swapOrderAssign y i i = y := by
  classical
  funext i' j
  rw [swapOrderAssign_def]
  dsimp only
  split_ifs with h <;> simp [h]

/-- Swapping order pair `(i₁, i₂)` is symmetric in `i₁` and `i₂`. -/
theorem swapOrderAssign_comm {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) :
    swapOrderAssign y i₁ i₂ = swapOrderAssign y i₂ i₁ := by
  classical
  funext i j
  rw [swapOrderAssign_def, swapOrderAssign_def]
  dsimp only
  split_ifs with h₁ h₂ h₃ <;> simp_all

/-- Swapping order pair `(i₁, i₂)` is an involution on `I → J → ℝ`. -/
theorem swapOrderAssign_involutive {I J : Type*} (i₁ i₂ : I) :
    Function.Involutive (fun y : I → J → ℝ ↦ swapOrderAssign y i₁ i₂) := by
  classical
  intro y
  funext i j
  by_cases h₁ : i = i₁
  · subst h₁; simp
  · by_cases h₂ : i = i₂
    · subst h₂; simp
    · simp [h₁, h₂]

@[simp]
theorem swapOrderAssign_swapOrderAssign {I J : Type*} (y : I → J → ℝ) (i₁ i₂ : I) :
    swapOrderAssign (swapOrderAssign y i₁ i₂) i₁ i₂ = y :=
  swapOrderAssign_involutive i₁ i₂ y

private lemma swapOrderAssign_eq_comp_swap {I J : Type*} (y : I → J → ℝ) (i₁ i₂ i : I) (j : J) :
    swapOrderAssign y i₁ i₂ i j = y (by classical exact Equiv.swap i₁ i₂ i) j := by
  classical
  by_cases h₁ : i = i₁
  · subst h₁; simp
  · by_cases h₂ : i = i₂
    · subst h₂; simp
    · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Swapping any pair of orders `(i₁, i₂)` preserves feasibility in the partition polytope
`M_{IJ}`. -/
theorem IsBatchAssign.swapOrderAssign {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    {y : I → J → ℝ} (hy : IsBatchAssign C y) (i₁ i₂ : I) :
    IsBatchAssign C (Papers.arxiv_2206_11464.swapOrderAssign y i₁ i₂) := by
  classical
  rw [isBatchAssign_iff] at hy ⊢
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [swapOrderAssign_eq_comp_swap]
    exact hy.1 _ j
  · simp_rw [swapOrderAssign_eq_comp_swap]
    exact hy.2.1 _
  · simp_rw [swapOrderAssign_eq_comp_swap]
    rw [Fintype.sum_equiv (Equiv.swap i₁ i₂)
      (fun x ↦ y (Equiv.swap i₁ i₂ x) j) (fun x ↦ y x j) fun _ ↦ rfl]
    exact hy.2.2 j

private lemma IsBatchAssign.batchOf_swapOrderAssign {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {i₁ i₂ : I}
    (hy' : IsBatchAssign C (Papers.arxiv_2206_11464.swapOrderAssign y i₁ i₂)) (i : I) :
    hy'.batchOf i = hy.batchOf (by classical exact Equiv.swap i₁ i₂ i) := by
  rw [hy'.batchOf_eq_iff, swapOrderAssign_eq_comp_swap, ← hy.batchOf_eq_iff]

/-- Swapping two orders `i₁` and `i₂` assigned to the same batch leaves `y` unchanged. -/
theorem IsBatchAssign.swapOrderAssign_eq_self_of_batchOf_eq {I J : Type*} [Fintype I] [Fintype J]
    {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y) {i₁ i₂ : I}
    (h : hy.batchOf i₁ = hy.batchOf i₂) :
    Papers.arxiv_2206_11464.swapOrderAssign y i₁ i₂ = y := by
  classical
  have hrow : ∀ j : J, y i₁ j = y i₂ j := fun j ↦ by
    by_cases hj : j = hy.batchOf i₁
    · subst hj
      rw [hy.apply_batchOf_eq_one i₁, h, hy.apply_batchOf_eq_one i₂]
    · have hj₂ : j ≠ hy.batchOf i₂ := h ▸ hj
      rw [hy.eq_zero_of_ne_batchOf hj, hy.eq_zero_of_ne_batchOf hj₂]
  funext i j
  rw [swapOrderAssign_def]
  dsimp only
  split_ifs with h₁ h₂
  · rw [h₁, hrow j]
  · rw [h₂, hrow j]
  · rfl

section VisitedAisles

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Finset of aisles visited by batch `j` under feasible batch assignment `y`. -/
noncomputable def batchVisitedAisles (W : Warehouse I K J) {y : I → J → ℝ}
    (hy : IsBatchAssign W.capacity y) (j : J) : Finset (Fin W.numAisles) :=
  (hy.batchOrders j).biUnion (orderAisles W)

/-- Definitional formula for `batchVisitedAisles`. -/
lemma batchVisitedAisles_def (W : Warehouse I K J) {y : I → J → ℝ}
    (hy : IsBatchAssign W.capacity y) (j : J) :
    batchVisitedAisles W hy j = (hy.batchOrders j).biUnion (orderAisles W) :=
  rfl

/-- Membership characterization of `batchVisitedAisles`. -/
lemma mem_batchVisitedAisles_iff {W : Warehouse I K J} {y : I → J → ℝ}
    {hy : IsBatchAssign W.capacity y} {j : J} {b : Fin W.numAisles} :
    b ∈ batchVisitedAisles W hy j ↔ ∃ i ∈ hy.batchOrders j, b ∈ orderAisles W i := by
  rw [batchVisitedAisles_def, Finset.mem_biUnion]

/-- Total number of `(batch, aisle)` visits across all batches `j : J` under assignment `y`. -/
noncomputable def totalVisitedAisles (W : Warehouse I K J) {y : I → J → ℝ}
    (hy : IsBatchAssign W.capacity y) : ℕ :=
  ∑ j : J, (batchVisitedAisles W hy j).card

/-- Definitional formula for `totalVisitedAisles`. -/
lemma totalVisitedAisles_def (W : Warehouse I K J) {y : I → J → ℝ}
    (hy : IsBatchAssign W.capacity y) :
    totalVisitedAisles W hy = ∑ j : J, (batchVisitedAisles W hy j).card :=
  rfl

private lemma batchVisitedAisles_congr (W : Warehouse I K J) {y₁ y₂ : I → J → ℝ} (h : y₁ = y₂)
    (hy₁ : IsBatchAssign W.capacity y₁) (hy₂ : IsBatchAssign W.capacity y₂) (j : J) :
    batchVisitedAisles W hy₁ j = batchVisitedAisles W hy₂ j := by
  subst h
  rfl

private lemma mem_batchOrders_swap_iff {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y)
    {i₁ i₂ : I} (hy' : IsBatchAssign C (swapOrderAssign y i₁ i₂)) (j : J) (i : I) :
    i ∈ hy'.batchOrders j ↔ (by classical exact Equiv.swap i₁ i₂ i) ∈ hy.batchOrders j := by
  simp [hy'.mem_batchOrders_iff, hy.mem_batchOrders_iff, hy.batchOf_swapOrderAssign hy' i]

/-- Swapping `i₁` and `i₂` leaves the visited aisles of every batch `j` distinct from both
`hy.batchOf i₁` and `hy.batchOf i₂` unchanged. -/
theorem batchVisitedAisles_swap_eq_of_ne {W : Warehouse I K J} {y : I → J → ℝ} {i₁ i₂ : I}
    (hy : IsBatchAssign W.capacity y)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) {j : J}
    (hj₁ : j ≠ hy.batchOf i₁) (hj₂ : j ≠ hy.batchOf i₂) :
    batchVisitedAisles W hy' j = batchVisitedAisles W hy j := by
  classical
  have hOrders : hy'.batchOrders j = hy.batchOrders j := by
    ext i
    rw [mem_batchOrders_swap_iff hy hy' j i]
    by_cases h₁ : i = i₁
    · subst h₁
      simp [hy.mem_batchOrders_iff, hj₁.symm, hj₂.symm]
    · by_cases h₂ : i = i₂
      · subst h₂
        simp [hy.mem_batchOrders_iff, hj₁.symm, hj₂.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp_rw [batchVisitedAisles_def, hOrders]

private lemma batchVisitedAisles_swap_sdiff_card_le_aux {W : Warehouse I K J} {k : ℕ}
    {y : I → J → ℝ} {i₁ i₂ : I} (hy : IsBatchAssign W.capacity y)
    (hk : IsKDifferentPair W k i₁ i₂)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) (j : J) :
    (batchVisitedAisles W hy' j \ batchVisitedAisles W hy j).card ≤ k := by
  classical
  by_cases hj : j ≠ hy.batchOf i₁ ∧ j ≠ hy.batchOf i₂
  · rw [batchVisitedAisles_swap_eq_of_ne hy hy' hj.1 hj.2, Finset.sdiff_self]
    simp
  · by_cases hsame : hy.batchOf i₁ = hy.batchOf i₂
    · have hinv : swapOrderAssign y i₁ i₂ = y := hy.swapOrderAssign_eq_self_of_batchOf_eq hsame
      rw [batchVisitedAisles_congr W hinv hy' hy j, Finset.sdiff_self]
      simp
    · rw [not_and_or, not_ne_iff, not_ne_iff] at hj
      rcases hj with rfl | rfl
      · have hsub :
            batchVisitedAisles W hy' (hy.batchOf i₁) \
              batchVisitedAisles W hy (hy.batchOf i₁) ⊆
              orderAisles W i₂ \ orderAisles W i₁ := by
          intro b hb
          rw [Finset.mem_sdiff, mem_batchVisitedAisles_iff, mem_batchVisitedAisles_iff] at hb
          rcases hb with ⟨⟨i, hi', hb'⟩, hnot⟩
          rw [mem_batchOrders_swap_iff hy hy'] at hi'
          by_cases h₂ : i = i₂
          · subst h₂
            refine Finset.mem_sdiff.mpr ⟨hb', fun hb₁ ↦ ?_⟩
            exact hnot ⟨i₁, hy.mem_batchOrders_iff.mpr rfl, hb₁⟩
          · exfalso
            by_cases h₁ : i = i₁
            · subst h₁
              rw [Equiv.swap_apply_left, hy.mem_batchOrders_iff] at hi'
              exact hsame hi'.symm
            · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hi'
              exact hnot ⟨i, hi', hb'⟩
        exact (Finset.card_le_card hsub).trans (isKDifferentPair_iff.mp hk).2
      · have hsub :
            batchVisitedAisles W hy' (hy.batchOf i₂) \
              batchVisitedAisles W hy (hy.batchOf i₂) ⊆
              orderAisles W i₁ \ orderAisles W i₂ := by
          intro b hb
          rw [Finset.mem_sdiff, mem_batchVisitedAisles_iff, mem_batchVisitedAisles_iff] at hb
          rcases hb with ⟨⟨i, hi', hb'⟩, hnot⟩
          rw [mem_batchOrders_swap_iff hy hy'] at hi'
          by_cases h₁ : i = i₁
          · subst h₁
            refine Finset.mem_sdiff.mpr ⟨hb', fun hb₂ ↦ ?_⟩
            exact hnot ⟨i₂, hy.mem_batchOrders_iff.mpr rfl, hb₂⟩
          · exfalso
            by_cases h₂ : i = i₂
            · subst h₂
              rw [Equiv.swap_apply_right, hy.mem_batchOrders_iff] at hi'
              exact hsame hi'
            · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hi'
              exact hnot ⟨i, hi', hb'⟩
        exact (Finset.card_le_card hsub).trans (isKDifferentPair_iff.mp hk).1

/-- Swapping a `k`-different pair `(i₁, i₂)` changes the visited aisle set of every batch `j`
by at most `k` aisles in both directions. -/
theorem batchVisitedAisles_swap_sdiff_card_le {W : Warehouse I K J} {k : ℕ}
    {y : I → J → ℝ} {i₁ i₂ : I} (hy : IsBatchAssign W.capacity y)
    (hk : IsKDifferentPair W k i₁ i₂)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) (j : J) :
    (batchVisitedAisles W hy' j \ batchVisitedAisles W hy j).card ≤ k ∧
      (batchVisitedAisles W hy j \ batchVisitedAisles W hy' j).card ≤ k := by
  refine ⟨batchVisitedAisles_swap_sdiff_card_le_aux hy hk hy' j, ?_⟩
  have hinv := swapOrderAssign_swapOrderAssign y i₁ i₂
  have hy'' : IsBatchAssign W.capacity (swapOrderAssign (swapOrderAssign y i₁ i₂) i₁ i₂) :=
    hinv.symm ▸ hy
  have hrev := batchVisitedAisles_swap_sdiff_card_le_aux hy' hk hy'' j
  rwa [batchVisitedAisles_congr W hinv hy'' hy j] at hrev

/-- Swapping a `k`-different pair `(i₁, i₂)` changes the visited aisle count of every batch `j`
by at most `k`. -/
theorem card_batchVisitedAisles_swap_le {W : Warehouse I K J} {k : ℕ}
    {y : I → J → ℝ} {i₁ i₂ : I} (hy : IsBatchAssign W.capacity y)
    (hk : IsKDifferentPair W k i₁ i₂)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) (j : J) :
    (batchVisitedAisles W hy' j).card ≤ (batchVisitedAisles W hy j).card + k ∧
      (batchVisitedAisles W hy j).card ≤ (batchVisitedAisles W hy' j).card + k := by
  obtain ⟨h₁, h₂⟩ := batchVisitedAisles_swap_sdiff_card_le hy hk hy' j
  refine ⟨(Finset.card_le_card_sdiff_add_card (t := batchVisitedAisles W hy j)).trans
      (by omega),
    (Finset.card_le_card_sdiff_add_card
      (t := batchVisitedAisles W hy' j)).trans (by omega)⟩

private lemma totalVisitedAisles_swap_le_aux {W : Warehouse I K J} {k : ℕ}
    {y : I → J → ℝ} {i₁ i₂ : I} (hy : IsBatchAssign W.capacity y)
    (hk : IsKDifferentPair W k i₁ i₂)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) :
    totalVisitedAisles W hy' ≤ totalVisitedAisles W hy + 2 * k := by
  classical
  have hterm : ∀ j : J,
      (batchVisitedAisles W hy' j).card ≤
        (batchVisitedAisles W hy j).card +
          (if j = hy.batchOf i₁ then k else 0) +
          (if j = hy.batchOf i₂ then k else 0) := by
    intro j
    by_cases hj₁ : j = hy.batchOf i₁
    · have hle := (card_batchVisitedAisles_swap_le hy hk hy' j).1
      rw [hj₁] at hle ⊢
      simp only [↓reduceIte]
      omega
    · by_cases hj₂ : j = hy.batchOf i₂
      · have hle := (card_batchVisitedAisles_swap_le hy hk hy' j).1
        rw [hj₂] at hle ⊢
        simp only [↓reduceIte]
        omega
      · rw [batchVisitedAisles_swap_eq_of_ne hy hy' hj₁ hj₂]
        simp [hj₁, hj₂]
  calc
    totalVisitedAisles W hy'
        = ∑ j : J, (batchVisitedAisles W hy' j).card := rfl
    _ ≤ ∑ j : J, ((batchVisitedAisles W hy j).card +
          (if j = hy.batchOf i₁ then k else 0) +
          (if j = hy.batchOf i₂ then k else 0)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : J, (batchVisitedAisles W hy j).card) +
          (∑ j : J, (if j = hy.batchOf i₁ then k else 0)) +
          (∑ j : J, (if j = hy.batchOf i₂ then k else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = totalVisitedAisles W hy + k + k := by
        simp [totalVisitedAisles_def]
    _ = totalVisitedAisles W hy + 2 * k := by omega

/-- Swapping a `k`-different pair `(i₁, i₂)` changes the total number of `(batch, aisle)` visits
across all batches by at most `2 * k`. -/
theorem totalVisitedAisles_swap_le {W : Warehouse I K J} {k : ℕ}
    {y : I → J → ℝ} {i₁ i₂ : I} (hy : IsBatchAssign W.capacity y)
    (hk : IsKDifferentPair W k i₁ i₂)
    (hy' : IsBatchAssign W.capacity (swapOrderAssign y i₁ i₂)) :
    totalVisitedAisles W hy' ≤ totalVisitedAisles W hy + 2 * k ∧
      totalVisitedAisles W hy ≤ totalVisitedAisles W hy' + 2 * k := by
  refine ⟨totalVisitedAisles_swap_le_aux hy hk hy', ?_⟩
  have hinv := swapOrderAssign_swapOrderAssign y i₁ i₂
  have hy'' : IsBatchAssign W.capacity (swapOrderAssign (swapOrderAssign y i₁ i₂) i₁ i₂) :=
    hinv.symm ▸ hy
  have hrev := totalVisitedAisles_swap_le_aux hy' hk hy''
  have hEq : totalVisitedAisles W hy'' = totalVisitedAisles W hy := by
    simp only [totalVisitedAisles_def]
    refine Finset.sum_congr rfl fun j _ ↦
      congrArg Finset.card (batchVisitedAisles_congr W hinv hy'' hy j)
  rwa [hEq] at hrev

end VisitedAisles

end SwapStability

/-! ### VPG local search via Variable Neighborhood Descent -/

section VPGSearch

open PaperLib

/-- Neighborhood swap operators generated from a VPG pair list `pairs : List (I × I)`. -/
noncomputable def vpgSwapOps {I J : Type*} (pairs : List (I × I)) :
    Fin pairs.length → (I → J → ℝ) → (I → J → ℝ) :=
  fun idx y ↦ swapOrderAssign y (pairs[idx]).1 (pairs[idx]).2

/-- Definitional formula for `vpgSwapOps`. -/
lemma vpgSwapOps_def {I J : Type*} (pairs : List (I × I)) :
    vpgSwapOps (J := J) pairs = fun idx y ↦ swapOrderAssign y (pairs[idx]).1 (pairs[idx]).2 :=
  rfl

/-- Fuel-bounded VPG sweep-and-swap local search via `Optimization.vndLoop`. -/
noncomputable def vpgSearch {I J : Type*} (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I))
    (fuel : ℕ) (y : I → J → ℝ) : Bool × (I → J → ℝ) :=
  Optimization.vndLoop obj (vpgSwapOps pairs) fuel y

/-- Definitional formula for `vpgSearch`. -/
lemma vpgSearch_def {I J : Type*} (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I))
    (fuel : ℕ) (y : I → J → ℝ) :
    vpgSearch obj pairs fuel y = Optimization.vndLoop obj (vpgSwapOps pairs) fuel y :=
  rfl

/-- A batch assignment `y` is a VPG local minimum for `obj` and `pairs` if no pairwise order swap
from `pairs` strictly decreases `obj`. -/
def IsVPGLocalMinimum {I J : Type*} (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I))
    (y : I → J → ℝ) : Prop :=
  ∀ p ∈ pairs, obj y ≤ obj (swapOrderAssign y p.1 p.2)

/-- Definitional formula for `IsVPGLocalMinimum`. -/
lemma isVPGLocalMinimum_def {I J : Type*} (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I))
    (y : I → J → ℝ) :
    IsVPGLocalMinimum obj pairs y = ∀ p ∈ pairs, obj y ≤ obj (swapOrderAssign y p.1 p.2) :=
  rfl

/-- Characterization of `IsVPGLocalMinimum`. -/
lemma isVPGLocalMinimum_iff {I J : Type*} {obj : (I → J → ℝ) → ℝ} {pairs : List (I × I)}
    {y : I → J → ℝ} :
    IsVPGLocalMinimum obj pairs y ↔ ∀ p ∈ pairs, obj y ≤ obj (swapOrderAssign y p.1 p.2) :=
  Iff.rfl

/-- Equivalence between `IsVPGLocalMinimum` and `Optimization.IsLocalMinimum` under
`vpgSwapOps`. -/
theorem isVPGLocalMinimum_iff_isLocalMinimum {I J : Type*} (obj : (I → J → ℝ) → ℝ)
    (pairs : List (I × I)) (y : I → J → ℝ) :
    IsVPGLocalMinimum obj pairs y ↔ Optimization.IsLocalMinimum obj (vpgSwapOps pairs) y := by
  rw [isVPGLocalMinimum_iff, Optimization.isLocalMinimum_iff]
  constructor
  · intro h idx
    exact h pairs[idx] (List.getElem_mem idx.isLt)
  · intro h p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact h ⟨idx, hidx⟩

/-- The integer order-partition polytope `partitionSet I J C` is finite whenever `I` and `J` are
finite. -/
private lemma finite_partitionSet (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    (partitionSet I J C).Finite := by
  classical
  let encode : (I → J → Bool) → (I → J → ℝ) := fun b i j ↦ if b i j then 1 else 0
  refine (Set.finite_range encode).subset fun y hy ↦ ?_
  rw [mem_partitionSet_iff, isBatchAssign_iff] at hy
  refine ⟨fun i j ↦ decide (y i j = 1), funext fun i ↦ funext fun j ↦ ?_⟩
  rcases hy.1 i j with h0 | h1
  · simp [encode, h0]
  · simp [encode, h1]

/-- `vpgSearch` preserves feasibility in the partition polytope `M_{IJ}`. -/
theorem vpgSearch_preserves {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I)) (fuel : ℕ) {y : I → J → ℝ}
    (hy : IsBatchAssign C y) :
    IsBatchAssign C (vpgSearch obj pairs fuel y).2 := by
  rw [vpgSearch_def]
  exact Optimization.vndLoop_preserves
    (fun idx _ hz ↦ hz.swapOrderAssign (pairs[idx]).1 (pairs[idx]).2) fuel hy

/-- `vpgSearch` never worsens the objective value `obj`. -/
theorem vpgSearch_obj_le {I J : Type*} (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I))
    (fuel : ℕ) (y : I → J → ℝ) :
    obj (vpgSearch obj pairs fuel y).2 ≤ obj y :=
  Optimization.vndLoop_snd_le obj (vpgSwapOps pairs) fuel y

/-- Whenever `vpgSearch` signals convergence (`.1 = true`), its returned assignment is a VPG local
minimum. -/
theorem vpgSearch_isLocalMinimum_of_fst {I J : Type*} (obj : (I → J → ℝ) → ℝ)
    (pairs : List (I × I)) {fuel : ℕ} {y : I → J → ℝ}
    (hConv : (vpgSearch obj pairs fuel y).1 = true) :
    IsVPGLocalMinimum obj pairs (vpgSearch obj pairs fuel y).2 := by
  rw [vpgSearch_def] at hConv ⊢
  exact (isVPGLocalMinimum_iff_isLocalMinimum obj pairs _).mpr
    (Optimization.vndLoop_isLocalMinimum_of_fst hConv)

/-- Finite-image convergence theorem for VPG local search: from any feasible batch assignment
`y ∈ M_{IJ}`, `vpgSearch` converges in at most `(obj '' partitionSet I J C).ncard` iterations to
a feasible VPG local minimum with objective value at most `obj y`. -/
theorem exists_vpgSearch_converged {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (obj : (I → J → ℝ) → ℝ) (pairs : List (I × I)) {y : I → J → ℝ}
    (hy : IsBatchAssign C y) :
    ∃ fuel ≤ (obj '' partitionSet I J C).ncard,
      (vpgSearch obj pairs fuel y).1 = true ∧
      (vpgSearch obj pairs fuel y).2 ∈ partitionSet I J C ∧
      obj (vpgSearch obj pairs fuel y).2 ≤ obj y ∧
      IsVPGLocalMinimum obj pairs (vpgSearch obj pairs fuel y).2 := by
  have hFin : (obj '' {z | z ∈ partitionSet I J C}).Finite :=
    (finite_partitionSet I J C).image obj
  have hN : ∀ idx : Fin pairs.length, ∀ z, z ∈ partitionSet I J C →
      vpgSwapOps pairs idx z ∈ partitionSet I J C := fun idx z hz ↦
    mem_partitionSet_iff.mpr ((mem_partitionSet_iff.mp hz).swapOrderAssign _ _)
  obtain ⟨fuel, hFuel, hConv, hFeas, hLe, hMin⟩ :=
    Optimization.exists_vndLoop_converged_of_finite hFin hN (mem_partitionSet_iff.mpr hy)
  exact ⟨fuel, hFuel, hConv, hFeas, hLe,
    (isVPGLocalMinimum_iff_isLocalMinimum obj pairs _).mpr hMin⟩

/-- Non-vacuity witness on `sampleWarehouse`: VPG local search with default `k = 2, m = 1`
converges from a feasible assignment in `partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity` to
a feasible VPG local minimum. -/
theorem exists_vpgSearch_sampleWarehouse (obj : (Fin 4 → Fin 2 → ℝ) → ℝ) :
    ∃ (y₀ : Fin 4 → Fin 2 → ℝ)
      (fuel : ℕ),
      y₀ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      fuel ≤ (obj '' partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity).ncard ∧
      (vpgSearch obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) fuel y₀).1 = true ∧
      (vpgSearch obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) fuel y₀).2 ∈
        partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      obj (vpgSearch obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) fuel y₀).2 ≤ obj y₀ ∧
      IsVPGLocalMinimum obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3])
        (vpgSearch obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3]) fuel y₀).2 := by
  obtain ⟨y₀, hy₀⟩ := exists_isBatchAssign_of_card_eq
    ((isBalanced_iff _ _ _).mp sampleWarehouse_balanced)
  obtain ⟨fuel, hFuel, hConv, hFeas, hLe, hMin⟩ :=
    exists_vpgSearch_converged obj (vpgDefaultList sampleWarehouse [0, 1, 2, 3])
      (mem_partitionSet_iff.mp hy₀)
  exact ⟨y₀, fuel, hy₀, hFuel, hConv, hFeas, hLe, hMin⟩

/-- Whenever `y` is not a VPG local minimum and `vpgSearch` converges at `fuel`, the objective
value strictly decreases. -/
theorem vpgSearch_obj_lt_of_not_isVPGLocalMinimum {I J : Type*} (obj : (I → J → ℝ) → ℝ)
    (pairs : List (I × I)) {fuel : ℕ} {y : I → J → ℝ}
    (hNot : ¬ IsVPGLocalMinimum obj pairs y)
    (hConv : (vpgSearch obj pairs fuel y).1 = true) :
    obj (vpgSearch obj pairs fuel y).2 < obj y := by
  cases fuel with
  | zero =>
    rw [vpgSearch_def, Optimization.vndLoop_zero] at hConv
    simp at hConv
  | succ n =>
    have hsweep : (Optimization.vndSweep obj (vpgSwapOps pairs) y).1 = true := by
      by_contra hfalse
      have hf : (Optimization.vndSweep obj (vpgSwapOps pairs) y).1 = false :=
        Bool.eq_false_iff.mpr hfalse
      have hmin := Optimization.vndSweep_fst_eq_false_iff_isLocalMinimum.mp hf
      exact hNot ((isVPGLocalMinimum_iff_isLocalMinimum obj pairs y).mpr hmin)
    rw [vpgSearch_def, Optimization.vndLoop_succ]
    dsimp only
    simp only [hsweep, ↓reduceIte]
    exact lt_of_le_of_lt
      (Optimization.vndLoop_snd_le obj (vpgSwapOps pairs) n _)
      (Optimization.vndSweep_snd_lt_of_fst hsweep)

/-- Non-tautology witness on `sampleWarehouse`: there exist an objective `obj` and a feasible
assignment `y₀ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity` such that `y₀` is not
a VPG local minimum and VPG search converges with strict improvement. -/
theorem exists_vpgSearch_strict_sampleWarehouse :
    ∃ (obj : (Fin 4 → Fin 2 → ℝ) → ℝ) (y₀ : Fin 4 → Fin 2 → ℝ) (fuel : ℕ),
      y₀ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      ¬ IsVPGLocalMinimum obj [(0, 2)] y₀ ∧
      fuel ≤ (obj '' partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity).ncard ∧
      (vpgSearch obj [(0, 2)] fuel y₀).1 = true ∧
      (vpgSearch obj [(0, 2)] fuel y₀).2 ∈
        partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      obj (vpgSearch obj [(0, 2)] fuel y₀).2 < obj y₀ ∧
      IsVPGLocalMinimum obj [(0, 2)] (vpgSearch obj [(0, 2)] fuel y₀).2 := by
  have hbal : Fintype.card (Fin 4) = sampleWarehouse.capacity * Fintype.card (Fin 2) :=
    (isBalanced_iff _ _ _).mp sampleWarehouse_balanced
  have hcap : sampleWarehouse.capacity = 2 := by
    simp only [Fintype.card_fin] at hbal
    omega
  let obj : (Fin 4 → Fin 2 → ℝ) → ℝ := fun y ↦ y 0 0 + y 2 1
  let y₀ : Fin 4 → Fin 2 → ℝ := fun i j ↦ if (i.1 < 2 ↔ j.1 = 0) then 1 else 0
  have hy₀ : IsBatchAssign sampleWarehouse.capacity y₀ := by
    rw [hcap, isBatchAssign_iff]
    refine ⟨fun i j ↦ by dsimp only [y₀]; split_ifs <;> simp, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      dsimp only [y₀]
      by_cases hi : i.1 < 2 <;> simp [hi]
    · rw [Fin.sum_univ_four]
      dsimp only [y₀]
      by_cases hj : j.1 = 0 <;> simp [hj] <;> norm_num
  have hNot : ¬ IsVPGLocalMinimum obj [(0, 2)] y₀ := by
    intro h
    have h0 := h (0, 2) (by simp)
    have hval : obj (swapOrderAssign y₀ 0 2) = 0 := by simp [obj, y₀]
    have hval0 : obj y₀ = 2 := by
      dsimp only [obj, y₀]
      norm_num
    rw [hval0, hval] at h0
    norm_num at h0
  obtain ⟨fuel, hFuel, hConv, hFeas, _, hMin⟩ :=
    exists_vpgSearch_converged obj [(0, 2)] hy₀
  exact ⟨obj, y₀, fuel, mem_partitionSet_iff.mpr hy₀, hNot, hFuel, hConv, hFeas,
    vpgSearch_obj_lt_of_not_isVPGLocalMinimum obj [(0, 2)] hNot hConv, hMin⟩

end VPGSearch

end Papers.arxiv_2206_11464
