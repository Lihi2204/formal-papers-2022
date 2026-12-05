module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17168.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Bellman characterization of `P_η(k, n)` and `P(k, n)`

This module establishes coordinate elimination on decision trees over `Fin n`, proves that the
minimum non-empty decision-tree cost `minLayerCost η k n` ($P_\eta(k, n)$) equals an exact
dynamic-programming recurrence `bellmanP η k n` attained by an explicit decision tree, derives the
unique zero characterization of `layerThreshold k n` ($P(k, n)$), and proves Proposition
`prop:condition` (`arxiv.tex:618-625`).

## Main definitions

* `Papers.arxiv_2203_17168.bellmanP`, `bellmanV`: exact Bellman DP values for `P_η(k, n)` and
  `min 0 (P_η(k, n))`.
* `Papers.arxiv_2203_17168.IsLeafCylinder`, `cylinderOnes`, `IsReachableCylinder`: leaf
  cylinders of a decision tree over `Fin n`.

## Main results

* `Papers.arxiv_2203_17168.minLayerCost_eq_bellmanP`: `P_η(k, n) = bellmanP η k n`.
* `Papers.arxiv_2203_17168.minLayerCost_layerThreshold`: `P_{P(k, n)}(k, n) = 0`.
* `Papers.arxiv_2203_17168.prop_condition`: Proposition `prop:condition`.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Finset
open scoped BigOperators

/-! ### Coordinate elimination on decision trees over `Fin (n + 1)` -/

/-- Map an index `j ≠ r` in `Fin (n + 1)` back to `Fin n` inverting `Fin.succAbove r`. -/
def dropIdx {n : ℕ} (r j : Fin (n + 1)) (h : j ≠ r) : Fin n :=
  if hlt : j < r then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem succAbove_dropIdx {n : ℕ} (r j : Fin (n + 1)) (h : j ≠ r) :
    r.succAbove (dropIdx r j h) = j := by
  ext
  unfold dropIdx
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · simp
    · simp only [Fin.lt_def, Fin.val_castSucc]; exact hlt
  · rw [Fin.succAbove_of_le_castSucc]
    · simp only [Fin.val_succ]
      have hgt : r.val < j.val := by
        have hne : j.val ≠ r.val := fun heq ↦ h (Fin.ext heq)
        have hle : r.val ≤ j.val := not_lt.mp hlt
        omega
      omega
    · simp only [Fin.le_def, Fin.val_castSucc]
      have hne : j.val ≠ r.val := fun heq ↦ h (Fin.ext heq)
      have hle : r.val ≤ j.val := not_lt.mp hlt
      omega

theorem dropIdx_succAbove {n : ℕ} (r : Fin (n + 1)) (i : Fin n) :
    dropIdx r (r.succAbove i) (Fin.succAbove_ne r i) = i :=
  Fin.succAbove_right_injective (succAbove_dropIdx r (r.succAbove i) (Fin.succAbove_ne r i))

/-- Fix coordinate `r` of a decision tree over `Fin (n + 1)` to Boolean value `b` and reindex the
remaining `n` coordinates via `dropIdx r`. -/
@[expose] def dropCoord {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool) :
    DecisionTree (Fin (n + 1)) β → DecisionTree (Fin n) β
  | .leaf v => .leaf v
  | .node j t₀ t₁ =>
    if h : j = r then
      cond b (dropCoord r b t₁) (dropCoord r b t₀)
    else
      .node (dropIdx r j h) (dropCoord r b t₀) (dropCoord r b t₁)

@[simp]
theorem dropCoord_leaf {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool) (v : β) :
    dropCoord r b (.leaf v) = .leaf v := rfl

theorem dropCoord_node_ne {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool)
    {j : Fin (n + 1)} (h : j ≠ r) (t₀ t₁ : DecisionTree (Fin (n + 1)) β) :
    dropCoord r b (.node j t₀ t₁) =
      .node (dropIdx r j h) (dropCoord r b t₀) (dropCoord r b t₁) := by
  simp [dropCoord, h]

theorem dropCoord_node_eq {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool)
    (t₀ t₁ : DecisionTree (Fin (n + 1)) β) :
    dropCoord r b (.node r t₀ t₁) = cond b (dropCoord r b t₁) (dropCoord r b t₀) := by
  simp [dropCoord]

theorem queries_dropCoord {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool)
    (t : DecisionTree (Fin (n + 1)) β) (x : Fin n → Bool) :
    ((dropCoord r b t).queries x).image r.succAbove =
      (t.queries (r.insertNth b x)).erase r := by
  induction t with
  | leaf v => simp [dropCoord]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [dropCoord]
    split_ifs with hj
    · subst hj
      simp only [DecisionTree.queries_node, Fin.insertNth_apply_same]
      cases b with
      | false =>
        simp only [Bool.cond_false, ih₀, Finset.erase_insert_eq_erase]
      | true =>
        simp only [Bool.cond_true, ih₁, Finset.erase_insert_eq_erase]
    · have hjeq : j = r.succAbove (dropIdx r j hj) := (succAbove_dropIdx r j hj).symm
      have hy : Fin.insertNth (α := fun _ ↦ Bool) r b x j = x (dropIdx r j hj) := by
        conv_lhs => rw [hjeq]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r b x (dropIdx r j hj)
      simp only [DecisionTree.queries_node, Finset.image_insert, ← hjeq, hy]
      cases x (dropIdx r j hj) with
      | false =>
        simp only [Bool.cond_false, ih₀]
        rw [Finset.erase_insert_of_ne hj]
      | true =>
        simp only [Bool.cond_true, ih₁]
        rw [Finset.erase_insert_of_ne hj]

theorem detGenCost_dropCoord {n : ℕ} {β : Type*} (r : Fin (n + 1)) (b : Bool) (η : ℝ)
    (t : DecisionTree (Fin (n + 1)) β) (x : Fin n → Bool) :
    detGenCost (dropCoord r b t) (layerCostFn η n) x =
      ∑ j ∈ (t.queries (r.insertNth b x)).erase r,
        layerCostFn η (n + 1) (r.insertNth b x) j := by
  rw [detGenCost_eq_sum, ← queries_dropCoord r b t x,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [layerCostFn_apply, Fin.insertNth_apply_succAbove]

theorem detGenCost_node_insertNth {n : ℕ} {β : Type*} (r : Fin (n + 1))
    (t₀ t₁ : DecisionTree (Fin (n + 1)) β) (b : Bool) (η : ℝ) (x : Fin n → Bool) :
    detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth b x) =
      (if b then -η else 1) +
        detGenCost (dropCoord r b (cond b t₁ t₀)) (layerCostFn η n) x := by
  rw [detGenCost_eq_sum, DecisionTree.queries_node, Fin.insertNth_apply_same]
  cases b with
  | false =>
    simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    have hsplit := Finset.add_sum_erase
      (s := insert r (t₀.queries (r.insertNth false x)))
      (f := fun j ↦ layerCostFn η (n + 1) (r.insertNth false x) j)
      (Finset.mem_insert_self r _)
    rw [← hsplit, Finset.erase_insert_eq_erase, ← detGenCost_dropCoord r false η t₀ x]
    simp [Fin.insertNth_apply_same]
  | true =>
    simp only [Bool.cond_true, ↓reduceIte]
    have hsplit := Finset.add_sum_erase
      (s := insert r (t₁.queries (r.insertNth true x)))
      (f := fun j ↦ layerCostFn η (n + 1) (r.insertNth true x) j)
      (Finset.mem_insert_self r _)
    rw [← hsplit, Finset.erase_insert_eq_erase, ← detGenCost_dropCoord r true η t₁ x]
    simp [Fin.insertNth_apply_same]

private theorem detGenCost_mapQueries_succAbove {n : ℕ} {β : Type*} (r : Fin (n + 1))
    (t : DecisionTree (Fin n) β) (b : Bool) (η : ℝ) (x : Fin n → Bool) :
    detGenCost (t.mapQueries r.succAbove) (layerCostFn η (n + 1)) (r.insertNth b x) =
      detGenCost t (layerCostFn η n) x := by
  have hq : ∀ (s : DecisionTree (Fin n) β),
      (s.mapQueries r.succAbove).queries (r.insertNth b x) =
        (s.queries x).image r.succAbove := by
    intro s
    induction s with
    | leaf v => simp [DecisionTree.mapQueries]
    | node i l rt ihl ihr =>
      simp only [DecisionTree.mapQueries, DecisionTree.queries_node, Fin.insertNth_apply_succAbove,
        Finset.image_insert]
      cases x i <;> simp [ihl, ihr]
  rw [detGenCost_eq_sum, hq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h),
    detGenCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [layerCostFn_apply, Fin.insertNth_apply_succAbove]

theorem weight_insertNth {n : ℕ} (r : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) :
    BitString.weight (r.insertNth b x) = b.toNat + BitString.weight x := by
  rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat,
    Fin.sum_univ_succAbove _ r]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem sum_weightLayer_split {n k : ℕ} (r : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y ∈ BitString.weightLayer (n + 1) k, f y =
      (∑ x ∈ BitString.weightLayer n k, f (r.insertNth false x)) +
        if 1 ≤ k then ∑ x ∈ BitString.weightLayer n (k - 1), f (r.insertNth true x) else 0 := by
  classical
  have hpart : BitString.weightLayer (n + 1) k =
      ((BitString.weightLayer (n + 1) k).filter fun y ↦ y r = false) ∪
        ((BitString.weightLayer (n + 1) k).filter fun y ↦ y r = true) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    cases y r <;> simp
  have hdisj : Disjoint
      ((BitString.weightLayer (n + 1) k).filter fun y ↦ y r = false)
      ((BitString.weightLayer (n + 1) k).filter fun y ↦ y r = true) := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have h0 := (Finset.mem_filter.mp hy0).2
    have h1 := (Finset.mem_filter.mp hy1).2
    rw [h0] at h1
    exact Bool.false_ne_true h1
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun y _ ↦ r.removeNth y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
      rw [BitString.mem_weightLayer]
      have hw := weight_insertNth r false (r.removeNth y)
      have hins : r.insertNth false (r.removeNth y) = y := by
        ext j
        by_cases hj : j = r
        · subst hj; simp [hy.2]
        · rw [← succAbove_dropIdx r j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      rw [hins, hy.1] at hw
      simpa using hw.symm
    · intro y₁ hy₁ y₂ hy₂ hrem
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      ext j
      by_cases hj : j = r
      · subst hj; rw [h1, h2]
      · rw [← succAbove_dropIdx r j hj]
        simpa only [Fin.removeNth_apply] using congrFun hrem (dropIdx r j hj)
    · intro x hx
      rw [BitString.mem_weightLayer] at hx
      refine ⟨r.insertNth false x, ?_, Fin.removeNth_insertNth (α := fun _ ↦ Bool) r false x⟩
      rw [Finset.mem_filter, BitString.mem_weightLayer]
      exact ⟨by rw [weight_insertNth, hx]; simp,
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) r false x⟩
    · intro y hy
      have h0 := (Finset.mem_filter.mp hy).2
      congr 1
      ext j
      by_cases hj : j = r
      · subst hj; simp [h0]
      · rw [← succAbove_dropIdx r j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
  · split_ifs with hk
    · refine Finset.sum_bij (fun y _ ↦ r.removeNth y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
        rw [BitString.mem_weightLayer]
        have hw := weight_insertNth r true (r.removeNth y)
        have hins : r.insertNth true (r.removeNth y) = y := by
          ext j
          by_cases hj : j = r
          · subst hj; simp [hy.2]
          · rw [← succAbove_dropIdx r j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        rw [hins, hy.1] at hw
        simp only [Bool.toNat_true] at hw
        omega
      · intro y₁ hy₁ y₂ hy₂ hrem
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        ext j
        by_cases hj : j = r
        · subst hj; rw [h1, h2]
        · rw [← succAbove_dropIdx r j hj]
          simpa only [Fin.removeNth_apply] using congrFun hrem (dropIdx r j hj)
      · intro x hx
        rw [BitString.mem_weightLayer] at hx
        refine ⟨r.insertNth true x, ?_, Fin.removeNth_insertNth (α := fun _ ↦ Bool) r true x⟩
        rw [Finset.mem_filter, BitString.mem_weightLayer]
        refine ⟨?_, Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true x⟩
        rw [weight_insertNth, hx]
        simp only [Bool.toNat_true]
        omega
      · intro y hy
        have h1 := (Finset.mem_filter.mp hy).2
        congr 1
        ext j
        by_cases hj : j = r
        · subst hj; simp [h1]
        · rw [← succAbove_dropIdx r j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
      have hpos : 1 ≤ BitString.weight y := by
        rw [BitString.weight]
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩
      omega

/-- Key splitting identity for `layerTreeCost` of a root node `.node r t₀ t₁` over `Fin (n + 1)`. -/
theorem layerTreeCost_node_split {n k : ℕ} (hk : k ≤ n + 1) (η : ℝ)
    (r : Fin (n + 1)) (t₀ t₁ : DecisionTree (Fin (n + 1)) Bool) :
    layerTreeCost k (n + 1) hk η (.node r t₀ t₁) =
      (if h0 : k ≤ n then
        ((n + 1 - k : ℝ) / (n + 1 : ℝ)) * (1 + layerTreeCost k n h0 η (dropCoord r false t₀))
      else 0) +
      (if h1 : 1 ≤ k then
        ((k : ℝ) / (n + 1 : ℝ)) *
          (-η + layerTreeCost (k - 1) n (by omega) η (dropCoord r true t₁))
      else 0) := by
  rw [layerTreeCost_eq_sum, sum_weightLayer_split r]
  have hchoose_pos : (0 : ℝ) < ((n + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [mul_add]
  congr 1
  · split_ifs with h0
    · have hsum0 :
          ∑ x ∈ BitString.weightLayer n k,
            detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth false x) =
          (n.choose k : ℝ) * (1 + layerTreeCost k n h0 η (dropCoord r false t₀)) := by
        have hterm : ∀ x ∈ BitString.weightLayer n k,
            detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth false x) =
              1 + detGenCost (dropCoord r false t₀) (layerCostFn η n) x := by
          intro x _
          simpa using detGenCost_node_insertNth r t₀ t₁ false η x
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          BitString.card_weightLayer, nsmul_eq_mul, mul_one, layerTreeCost_eq_sum, mul_add]
        have hck : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h0).ne'
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hck, one_mul]
      rw [hsum0, ← mul_assoc]
      congr 1
      have hid : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
        have h2 := Nat.add_one_mul_choose_eq n (n - k)
        have hsym1 : n.choose (n - k) = n.choose k := Nat.choose_symm h0
        have hsym2 : (n + 1).choose (n + 1 - k) = (n + 1).choose k := Nat.choose_symm hk
        have hsub : n - k + 1 = n + 1 - k := by omega
        rw [hsub, hsym1, hsym2] at h2
        rw [Nat.mul_comm]
        exact h2.symm
      have hidR : ((n + 1 - k : ℝ)) * ((n + 1).choose k : ℝ) =
          ((n + 1 : ℝ)) * (n.choose k : ℝ) := by
        have hcast : ((n + 1 - k : ℕ) : ℝ) = (n + 1 - k : ℝ) := by
          rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hid
      field_simp [hchoose_pos.ne', hn1_pos.ne']
      linarith
    · have hgt : n < k := not_le.mp h0
      have hemp : BitString.weightLayer n k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [BitString.mem_weightLayer] at hx
        have hle := BitString.weight_le_length x
        omega
      simp [hemp]
  · split_ifs with h1
    · have hkm1 : k - 1 ≤ n := by omega
      have hsum1 :
          ∑ x ∈ BitString.weightLayer n (k - 1),
            detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth true x) =
          (n.choose (k - 1) : ℝ) *
            (-η + layerTreeCost (k - 1) n hkm1 η (dropCoord r true t₁)) := by
        have hterm : ∀ x ∈ BitString.weightLayer n (k - 1),
            detGenCost (.node r t₀ t₁) (layerCostFn η (n + 1)) (r.insertNth true x) =
              -η + detGenCost (dropCoord r true t₁) (layerCostFn η n) x := by
          intro x _
          simpa using detGenCost_node_insertNth r t₀ t₁ true η x
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          BitString.card_weightLayer, nsmul_eq_mul, layerTreeCost_eq_sum, mul_add]
        have hck : (n.choose (k - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm1).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hck, one_mul]
      rw [hsum1, ← mul_assoc]
      congr 1
      have hid : k * (n + 1).choose k = (n + 1) * n.choose (k - 1) := by
        have h2 := Nat.add_one_mul_choose_eq n (k - 1)
        have hksub : k - 1 + 1 = k := by omega
        rw [hksub] at h2
        rw [Nat.mul_comm]
        exact h2.symm
      have hidR : (k : ℝ) * ((n + 1).choose k : ℝ) =
          ((n + 1 : ℝ)) * (n.choose (k - 1) : ℝ) := by
        exact_mod_cast hid
      field_simp [hchoose_pos.ne', hn1_pos.ne']
      linarith
    · simp

/-! ### Exact Bellman recurrence for `P_η(k, n)` -/

/-- Exact dynamic-programming value for `P_η(k, n)` (for `k ≤ n` and `n > 0`; `0` otherwise). -/
@[expose] noncomputable def bellmanP (η : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if k = 0 then 1
    else if k ≤ n then
      ((n + 1 - k : ℝ) / (n + 1 : ℝ)) * (1 + min 0 (bellmanP η k n)) +
        ((k : ℝ) / (n + 1 : ℝ)) * (-η + min 0 (bellmanP η (k - 1) n))
    else if k = n + 1 then
      -η + min 0 (bellmanP η n n)
    else 0

/-- Optimal cost allowing the empty tree: `V_η(k, n) = min(0, P_η(k, n))`. -/
noncomputable abbrev bellmanV (η : ℝ) (k n : ℕ) : ℝ := min 0 (bellmanP η k n)

@[simp]
theorem bellmanP_zero_right (η : ℝ) (k : ℕ) : bellmanP η k 0 = 0 := by
  rfl

@[simp]
theorem bellmanP_zero_left (η : ℝ) (n : ℕ) : bellmanP η 0 (n + 1) = 1 := by
  rfl

theorem bellmanP_self_succ (η : ℝ) (n : ℕ) :
    bellmanP η (n + 1) (n + 1) = -η + min 0 (bellmanP η n n) := by
  rw [bellmanP]
  have h2 : ¬ n + 1 ≤ n := by omega
  simp [h2]

theorem bellmanP_self {η : ℝ} (hη : 0 ≤ η) : ∀ n : ℕ, bellmanP η n n = -(n : ℝ) * η
  | 0 => by simp
  | n + 1 => by
    rw [bellmanP_self_succ, bellmanP_self hη n]
    have hle : -(n : ℝ) * η ≤ 0 := by nlinarith
    rw [min_eq_right hle]
    push_cast
    ring

theorem bellmanP_interior {η : ℝ} {k n : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ n) :
    bellmanP η k (n + 1) =
      ((n + 1 - k : ℝ) / (n + 1 : ℝ)) * (1 + bellmanV η k n) +
        ((k : ℝ) / (n + 1 : ℝ)) * (-η + bellmanV η (k - 1) n) := by
  rw [bellmanP]
  have hne : k ≠ 0 := by omega
  simp [hne, hkn, bellmanV]

@[simp]
theorem bellmanV_zero_left (η : ℝ) (n : ℕ) : bellmanV η 0 n = 0 := by
  cases n with
  | zero => simp [bellmanV]
  | succ n => simp [bellmanV]

theorem bellmanV_zero_right (η : ℝ) (k : ℕ) : bellmanV η k 0 = 0 := by
  simp [bellmanV]

theorem bellmanV_eq_zero_of_nonneg {η : ℝ} {k n : ℕ} (h : 0 ≤ bellmanP η k n) :
    bellmanV η k n = 0 :=
  min_eq_left h

theorem bellmanV_self {η : ℝ} (hη : 0 ≤ η) (n : ℕ) : bellmanV η n n = -(n : ℝ) * η := by
  rw [bellmanV, bellmanP_self hη n]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact min_eq_right (by nlinarith)

theorem bellmanV_interior {η : ℝ} {k n : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ n) :
    bellmanV η k (n + 1) =
      min 0 (((n + 1 - k : ℝ) / (n + 1 : ℝ)) * (1 + bellmanV η k n) +
        ((k : ℝ) / (n + 1 : ℝ)) * (-η + bellmanV η (k - 1) n)) := by
  rw [bellmanV, bellmanP_interior hk0 hkn]

theorem mul_bellmanV_of_nonneg {c : ℝ} (hc : 0 ≤ c) (η : ℝ) (k n : ℕ) :
    c * bellmanV η k n = min 0 (c * bellmanP η k n) := by
  rw [bellmanV, mul_min_of_nonneg _ _ hc, mul_zero]

/-- Lower bound: every non-empty decision tree over `X_{k,n}` has cost at least `bellmanP η k n`,
and every decision tree (empty or not) has cost at least `bellmanV η k n`. -/
theorem bellmanP_le_layerTreeCost (η : ℝ) :
    ∀ {n k : ℕ} (hk : k ≤ n) (_hn : 0 < n) (Q : DecisionTree (Fin n) Bool),
      IsNonEmptyTree Q → bellmanP η k n ≤ layerTreeCost k n hk η Q
  | 0, _, _, hn, _, _ => (Nat.lt_irrefl 0 hn).elim
  | n + 1, k, hk, _, .leaf _, hne => False.elim hne
  | n + 1, k, hk, _, .node r t₀ t₁, _ => by
    rw [layerTreeCost_node_split hk η r t₀ t₁]
    have hsub (j : ℕ) (hj : j ≤ n) (t : DecisionTree (Fin n) Bool) :
        bellmanV η j n ≤ layerTreeCost j n hj η t := by
      cases t with
      | leaf b =>
        rw [layerTreeCost_eq_sum]
        simp only [detGenCost_leaf, Finset.sum_const_zero, mul_zero]
        exact min_le_left _ _
      | node i l rt =>
        have hnpos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          exact Fin.elim0 i
        exact (min_le_right _ _).trans
          (bellmanP_le_layerTreeCost η hj hnpos (.node i l rt) trivial)
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ≤ n := Nat.zero_le n
      have hnot1 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceDIte, hnot1, add_zero, bellmanP_zero_left,
        Nat.cast_zero, sub_zero]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [div_self hn1, one_mul]
      have hl : 0 ≤ layerTreeCost 0 n h0 η (dropCoord r false t₀) := by
        simpa [bellmanV_zero_left] using hsub 0 h0 (dropCoord r false t₀)
      linarith
    · by_cases hkn : k ≤ n
      · have hk1 : 1 ≤ k := by omega
        rw [bellmanP_interior hk1 hkn]
        simp only [hkn, ↓reduceDIte, hk1]
        have h0 := hsub k hkn (dropCoord r false t₀)
        have h1 := hsub (k - 1) (by omega) (dropCoord r true t₁)
        have hc0 : 0 ≤ (n + 1 - k : ℝ) / (n + 1 : ℝ) := by
          have : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk
          exact div_nonneg (by linarith) (by positivity)
        have hc1 : 0 ≤ (k : ℝ) / (n + 1 : ℝ) := by positivity
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) hc0)
          (mul_le_mul_of_nonneg_left (by linarith) hc1)
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have hnot : ¬ n + 1 ≤ n := by omega
        have hk1 : 1 ≤ n + 1 := by omega
        simp only [hnot, ↓reduceDIte, hk1, zero_add, Nat.add_sub_cancel, bellmanP_self_succ]
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        rw [div_self hn1, one_mul]
        have h1 := hsub n le_rfl (dropCoord r true t₁)
        linarith

/-- Attainment: for every `k ≤ n` with `0 < n`, there exists a non-empty decision tree achieving
`bellmanP η k n` exactly. -/
theorem exists_layerTreeCost_eq_bellmanP (η : ℝ) :
    ∀ {n k : ℕ} (hk : k ≤ n) (_hn : 0 < n),
      ∃ Q : DecisionTree (Fin n) Bool, IsNonEmptyTree Q ∧
        layerTreeCost k n hk η Q = bellmanP η k n
  | 0, _, _, hn => (Nat.lt_irrefl 0 hn).elim
  | n + 1, k, hk, _ => by
    have hexV : ∀ (j : ℕ) (hj : j ≤ n),
        ∃ t : DecisionTree (Fin n) Bool, layerTreeCost j n hj η t = bellmanV η j n := by
      intro j hj
      by_cases h0 : 0 ≤ bellmanP η j n
      · refine ⟨.leaf false, ?_⟩
        rw [layerTreeCost_eq_sum]
        simp only [detGenCost_leaf, Finset.sum_const_zero, mul_zero]
        exact (min_eq_left h0).symm
      · have hlt : bellmanP η j n < 0 := not_le.mp h0
        have hnpos : 0 < n := by
          by_contra hn0
          have heq : n = 0 := by omega
          subst heq
          simp at hlt
        obtain ⟨t, _, ht⟩ := exists_layerTreeCost_eq_bellmanP η hj hnpos
        exact ⟨t, ht.trans (min_eq_right hlt.le).symm⟩
    let r0 : Fin (n + 1) := 0
    have hdrop_map (t : DecisionTree (Fin n) Bool) (b : Bool) :
        ∀ x : Fin n → Bool,
          detGenCost (dropCoord r0 b (t.mapQueries r0.succAbove)) (layerCostFn η n) x =
            detGenCost t (layerCostFn η n) x := by
      intro x
      rw [detGenCost_dropCoord]
      have hq : ∀ (s : DecisionTree (Fin n) Bool),
          ((s.mapQueries r0.succAbove).queries (r0.insertNth b x)).erase r0 =
            (s.queries x).image r0.succAbove := by
        intro s
        induction s with
        | leaf v => simp [DecisionTree.mapQueries]
        | node i l rt ihl ihr =>
          simp only [DecisionTree.mapQueries, DecisionTree.queries_node,
            Fin.insertNth_apply_succAbove, Finset.image_insert]
          rw [Finset.erase_insert_of_ne (Fin.succAbove_ne r0 i)]
          cases x i <;> simp [ihl, ihr]
      rw [hq, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h), detGenCost_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [layerCostFn_apply, Fin.insertNth_apply_succAbove]
    have hcost_map (j : ℕ) (hj : j ≤ n) (t : DecisionTree (Fin n) Bool) (b : Bool) :
        layerTreeCost j n hj η (dropCoord r0 b (t.mapQueries r0.succAbove)) =
          layerTreeCost j n hj η t := by
      rw [layerTreeCost_eq_sum, layerTreeCost_eq_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ hdrop_map t b x
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨.node r0 (.leaf false) (.leaf false), trivial, ?_⟩
      rw [layerTreeCost_node_split hk η r0, bellmanP_zero_left]
      have h0 : 0 ≤ n := Nat.zero_le n
      have hnot1 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceDIte, hnot1, add_zero, Nat.cast_zero, sub_zero, dropCoord]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [div_self hn1, one_mul, layerTreeCost_eq_sum]
      simp
    · by_cases hkn : k ≤ n
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨t₀, ht₀⟩ := hexV k hkn
        obtain ⟨t₁, ht₁⟩ := hexV (k - 1) (by omega)
        refine ⟨.node r0 (t₀.mapQueries r0.succAbove) (t₁.mapQueries r0.succAbove), trivial, ?_⟩
        rw [layerTreeCost_node_split hk η r0, bellmanP_interior hk1 hkn]
        simp only [hkn, ↓reduceDIte, hk1, hcost_map, ht₀, ht₁]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        obtain ⟨t₁, ht₁⟩ := hexV n le_rfl
        refine ⟨.node r0 (.leaf false) (t₁.mapQueries r0.succAbove), trivial, ?_⟩
        rw [layerTreeCost_node_split hk η r0, bellmanP_self_succ]
        have hnot : ¬ n + 1 ≤ n := by omega
        have hk1 : 1 ≤ n + 1 := by omega
        simp only [hnot, ↓reduceDIte, hk1, zero_add, Nat.add_sub_cancel, hcost_map, ht₁]
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        rw [div_self hn1, one_mul]

/-- `minLayerCost η k n` coincides with `bellmanP η k n` for all `k ≤ n` and `0 < n`. -/
theorem minLayerCost_eq_bellmanP (η : ℝ) {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    minLayerCost η k n = bellmanP η k n := by
  rw [minLayerCost_eq_sInf η hk hn]
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ, hcost⟩ := exists_layerTreeCost_eq_bellmanP η hk hn
    have hbdd : BddBelow {c | ∃ t, IsNonEmptyTree t ∧ layerTreeCost k n hk η t = c} :=
      ⟨bellmanP η k n, fun c ⟨t, ht, htc⟩ ↦ htc ▸ bellmanP_le_layerTreeCost η hk hn t ht⟩
    exact csInf_le hbdd ⟨Q, hQ, hcost⟩
  · obtain ⟨Q, hQ, hcost⟩ := exists_layerTreeCost_eq_bellmanP η hk hn
    exact le_csInf ⟨_, Q, hQ, hcost⟩ fun c ⟨t, ht, htc⟩ ↦
      htc ▸ bellmanP_le_layerTreeCost η hk hn t ht

/-- Every non-empty tree has cost at least `minLayerCost η k n`. -/
theorem minLayerCost_le_layerTreeCost (η : ℝ) {k n : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q) :
    minLayerCost η k n ≤ layerTreeCost k n hk η Q := by
  rw [minLayerCost_eq_bellmanP η hk hn]
  exact bellmanP_le_layerTreeCost η hk hn Q hQ

/-- Every decision tree (empty or non-empty) has cost at least `min 0 (minLayerCost η k n)`. -/
theorem min_zero_minLayerCost_le_layerTreeCost (η : ℝ) {k n : ℕ} (hk : k ≤ n)
    (Q : DecisionTree (Fin n) Bool) :
    min 0 (minLayerCost η k n) ≤ layerTreeCost k n hk η Q := by
  cases Q with
  | leaf b =>
    rw [layerTreeCost_eq_sum]
    simp only [detGenCost_leaf, Finset.sum_const_zero, mul_zero]
    exact min_le_left _ _
  | node r t₀ t₁ =>
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact Fin.elim0 r
    exact (min_le_right _ _).trans (minLayerCost_le_layerTreeCost η hk hn _ trivial)

/-- Existence of an optimal non-empty decision tree achieving `minLayerCost η k n`. -/
theorem exists_optimal_layerTree (η : ℝ) {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    ∃ Q : DecisionTree (Fin n) Bool, IsNonEmptyTree Q ∧
      layerTreeCost k n hk η Q = minLayerCost η k n := by
  rw [minLayerCost_eq_bellmanP η hk hn]
  exact exists_layerTreeCost_eq_bellmanP η hk hn

/-! ### Continuity, strict anti-monotonicity in `η`, and characterization of `P(k, n)` -/

theorem continuous_bellmanP : ∀ (n k : ℕ), Continuous (fun η ↦ bellmanP η k n)
  | 0, _ => continuous_const
  | n + 1, k => by
    unfold bellmanP
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul (continuous_const.add
        (continuous_const.min (continuous_bellmanP n k)))).add
        (continuous_const.mul (continuous_neg.add
          (continuous_const.min (continuous_bellmanP n (k - 1)))))
    · exact continuous_neg.add (continuous_const.min (continuous_bellmanP n n))
    · exact continuous_const

theorem bellmanP_strictAnti :
    ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → StrictAnti (fun η ↦ bellmanP η k n)
  | 0, _, hk1, hkn => by omega
  | n + 1, k, hk1, hkn => by
    intro η₁ η₂ hlt
    dsimp only
    by_cases hle : k ≤ n
    · rw [bellmanP_interior hk1 hle, bellmanP_interior hk1 hle]
      have h0 : bellmanV η₂ k n ≤ bellmanV η₁ k n := by
        exact min_le_min_left 0 (bellmanP_strictAnti hk1 hle hlt).le
      have h1 : bellmanV η₂ (k - 1) n ≤ bellmanV η₁ (k - 1) n := by
        by_cases hk2 : 2 ≤ k
        · exact min_le_min_left 0 (bellmanP_strictAnti (by omega) (by omega) hlt).le
        · have hk1' : k = 1 := by omega
          subst hk1'
          simp
      have hc0 : 0 ≤ (n + 1 - k : ℝ) / (n + 1 : ℝ) := by
        have : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hkn
        exact div_nonneg (by linarith) (by positivity)
      have hc1 : 0 < (k : ℝ) / (n + 1 : ℝ) := by positivity
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (by linarith) hc0)
        (mul_lt_mul_of_pos_left (by linarith) hc1)
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [bellmanP_self_succ, bellmanP_self_succ]
      have hprev : min 0 (bellmanP η₂ n n) ≤ min 0 (bellmanP η₁ n n) := by
        cases n with
        | zero => simp
        | succ m => exact min_le_min_left 0 (bellmanP_strictAnti (by omega) le_rfl hlt).le
      linarith

theorem bellmanP_zero_eta {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    bellmanP 0 k n = ((n - k : ℝ) / (n : ℝ)) := by
  have hnonneg : ∀ (m j : ℕ), 0 ≤ bellmanP 0 j m := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjm : j ≤ m
        · rw [bellmanP_interior (by omega) hjm]
          have h1 : bellmanV 0 j m = 0 := min_eq_left (ih j)
          have h2 : bellmanV 0 (j - 1) m = 0 := min_eq_left (ih (j - 1))
          rw [h1, h2]
          have : (j : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : j ≤ m + 1)
          have hc0 : 0 ≤ (m + 1 - j : ℝ) / (m + 1 : ℝ) :=
            div_nonneg (by linarith) (by positivity)
          linarith [mul_nonneg hc0 zero_le_one]
        · by_cases hjeq : j = m + 1
          · subst hjeq
            rw [bellmanP_self_succ, min_eq_left (ih m)]
            norm_num
          · unfold bellmanP
            simp [hj0, hjm, hjeq]
  cases n with
  | zero => omega
  | succ m =>
    by_cases hk0 : k = 0
    · subst hk0
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      simp [div_self hm1]
    · by_cases hkm : k ≤ m
      · rw [bellmanP_interior (by omega) hkm,
          show bellmanV 0 k m = 0 from min_eq_left (hnonneg m k),
          show bellmanV 0 (k - 1) m = 0 from min_eq_left (hnonneg m (k - 1))]
        push_cast
        ring
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        rw [bellmanP_self_succ, min_eq_left (hnonneg m m)]
        push_cast
        ring

/-- Single-query upper bound on `P_η(k, n)`: querying one variable gives `(n - k) / n - k/n * η`. -/
theorem bellmanP_le_single_query (η : ℝ) {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    bellmanP η k n ≤ ((n - k : ℝ) - (k : ℝ) * η) / (n : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    let r0 : Fin (m + 1) := 0
    have hle := bellmanP_le_layerTreeCost η hk (Nat.succ_pos m)
      (.node r0 (.leaf false) (.leaf false)) trivial
    rw [layerTreeCost_node_split hk η r0] at hle
    have hleaf : ∀ (j : ℕ) (hj : j ≤ m) (b : Bool),
        layerTreeCost j m hj η (dropCoord r0 b (.leaf false)) = 0 := by
      intro j hj b
      simp [dropCoord, layerTreeCost_eq_sum]
    by_cases hk0 : k = 0
    · subst hk0
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      simp [bellmanP_zero_left, div_self hm1]
    · by_cases hkm : k ≤ m
      · have hk1 : 1 ≤ k := by omega
        simp only [hkm, ↓reduceDIte, hk1, hleaf, add_zero] at hle
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        push_cast at hle ⊢
        field_simp [hm1] at hle ⊢
        linarith
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hnot : ¬ m + 1 ≤ m := by omega
        have hk1 : 1 ≤ m + 1 := by omega
        simp only [hnot, ↓reduceDIte, hk1, hleaf, zero_add, add_zero, Nat.add_sub_cancel] at hle
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        push_cast at hle ⊢
        rw [div_self hm1, one_mul] at hle
        field_simp [hm1]
        linarith

/-- For every `0 < k ≤ n`, `P(k, n)` is the unique nonnegative zero of `η ↦ P_η(k, n)`. -/
theorem minLayerCost_layerThreshold {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    minLayerCost (layerThreshold k n) k n = 0 ∧ 0 ≤ layerThreshold k n := by
  have hn : 0 < n := by omega
  let B : ℝ := (n - k : ℝ) / (k : ℝ)
  have hB_nonneg : 0 ≤ B := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    exact div_nonneg (by linarith) (by positivity)
  have h0 : 0 ≤ bellmanP 0 k n := by
    rw [bellmanP_zero_eta hkn hn]
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    exact div_nonneg (by linarith) (by positivity)
  have hB : bellmanP B k n ≤ 0 := by
    refine (bellmanP_le_single_query B hkn hn).trans ?_
    have hkpos : (k : ℝ) ≠ 0 := by positivity
    have hnum : (n - k : ℝ) - (k : ℝ) * B = 0 := by
      dsimp [B]; field_simp [hkpos]; ring
    rw [hnum, zero_div]
  have hcont : ContinuousOn (fun η ↦ bellmanP η k n) (Set.Icc 0 B) :=
    (continuous_bellmanP n k).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (bellmanP B k n) (bellmanP 0 k n) := ⟨hB, h0⟩
  obtain ⟨η₀, ⟨hη₀_lo, _⟩, hη₀_eq⟩ := intermediate_value_Icc' hB_nonneg hcont hmem
  have hset : { η : ℝ | 0 ≤ η ∧ 0 ≤ minLayerCost η k n } = Set.Icc 0 η₀ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, minLayerCost_eq_bellmanP η hkn hn]
    refine ⟨fun ⟨hlo, hval⟩ ↦ ⟨hlo, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hlo, ?_⟩⟩
    · by_contra hgt
      have hlt : bellmanP η k n < bellmanP η₀ k n := bellmanP_strictAnti hk1 hkn (not_le.mp hgt)
      linarith
    · rcases eq_or_lt_of_le hhi with rfl | hlt
      · exact hη₀_eq.ge
      · exact (bellmanP_strictAnti hk1 hkn hlt).le.trans' hη₀_eq.ge
  have hsup : layerThreshold k n = η₀ := by
    rw [layerThreshold_eq_sSup, hset, csSup_Icc hη₀_lo]
  rw [hsup, minLayerCost_eq_bellmanP η₀ hkn hn]
  exact ⟨hη₀_eq, hη₀_lo⟩

theorem layerThreshold_nonneg {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ layerThreshold k n :=
  (minLayerCost_layerThreshold hk1 hkn).2

/-- Threshold characterization: `0 ≤ P_η(k, n) ↔ η ≤ P(k, n)` for `0 < k ≤ n`. -/
theorem zero_le_minLayerCost_iff {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (η : ℝ) :
    0 ≤ minLayerCost η k n ↔ η ≤ layerThreshold k n := by
  have hn : 0 < n := by omega
  have hzero := (minLayerCost_layerThreshold hk1 hkn).1
  rw [minLayerCost_eq_bellmanP η hkn hn]
  rw [minLayerCost_eq_bellmanP _ hkn hn] at hzero
  constructor
  · intro h
    by_contra hgt
    have := bellmanP_strictAnti hk1 hkn (not_le.mp hgt)
    linarith
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact hzero.ge
    · exact (bellmanP_strictAnti hk1 hkn hlt).le.trans' hzero.ge

/-- Strict positivity characterization: `0 < P_η(k, n) ↔ η < P(k, n)` for `0 < k ≤ n`. -/
theorem zero_lt_minLayerCost_iff {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (η : ℝ) :
    0 < minLayerCost η k n ↔ η < layerThreshold k n := by
  have hn : 0 < n := by omega
  have hzero := (minLayerCost_layerThreshold hk1 hkn).1
  rw [minLayerCost_eq_bellmanP η hkn hn]
  rw [minLayerCost_eq_bellmanP _ hkn hn] at hzero
  constructor
  · intro h
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · linarith
    · have := bellmanP_strictAnti hk1 hkn hlt
      linarith
  · intro h
    have := bellmanP_strictAnti hk1 hkn h
    linarith

/-- Negativity characterization: `P_η(k, n) < 0 ↔ P(k, n) < η` for `0 < k ≤ n`. -/
theorem minLayerCost_lt_zero_iff {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (η : ℝ) :
    minLayerCost η k n < 0 ↔ layerThreshold k n < η := by
  rw [← not_le, ← not_le, zero_le_minLayerCost_iff hk1 hkn]

/-- Nonpositivity characterization: `P_η(k, n) ≤ 0 ↔ P(k, n) ≤ η` for `0 < k ≤ n`. -/
theorem minLayerCost_le_zero_iff {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (η : ℝ) :
    minLayerCost η k n ≤ 0 ↔ layerThreshold k n ≤ η := by
  rw [← not_lt, ← not_lt, zero_lt_minLayerCost_iff hk1 hkn]

/-- Uniqueness: if `P_η(k, n) = 0` for `0 < k ≤ n`, then `P(k, n) = η`. -/
theorem layerThreshold_eq_of_minLayerCost_eq_zero {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {η : ℝ}
    (h : minLayerCost η k n = 0) : layerThreshold k n = η :=
  le_antisymm ((minLayerCost_le_zero_iff hk1 hkn η).mp h.le)
    ((zero_le_minLayerCost_iff hk1 hkn η).mp h.ge)

/-- `P(n, n) = 0` for every `n ≥ 1`. -/
theorem layerThreshold_self {n : ℕ} (hn : 1 ≤ n) : layerThreshold n n = 0 := by
  apply layerThreshold_eq_of_minLayerCost_eq_zero hn le_rfl
  rw [minLayerCost_eq_bellmanP 0 le_rfl (by omega), bellmanP_self le_rfl]
  ring

/-- `0 < P(k, n)` whenever `0 < k < n`. -/
theorem layerThreshold_pos {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : 0 < layerThreshold k n := by
  have hn : 0 < n := by omega
  rw [← zero_lt_minLayerCost_iff hk1 hkn.le, minLayerCost_eq_bellmanP 0 hkn.le hn,
    bellmanP_zero_eta hkn.le hn]
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) hnR

/-! ### Proposition `prop:condition`, Theorem `thm:monotone`, Corollary `cor:monotone` -/

/-- A root-to-leaf path (cylinder) in a decision tree over `Fin n`: a list of `(coordinate, bit)`
pairs with distinct coordinates traversed from the root down to a leaf. -/
@[expose] def IsLeafCylinder {n : ℕ} {β : Type*} :
    DecisionTree (Fin n) β → List (Fin n × Bool) → Prop
  | .leaf _, p => p = []
  | .node _ _ _, [] => False
  | .node r t₀ t₁, (j, b) :: rest =>
    j = r ∧ (∀ pair ∈ rest, pair.1 ≠ r) ∧
      IsLeafCylinder (cond b t₁ t₀) rest

/-- Number of `true` entries in a cylinder `z`. -/
def cylinderOnes {n : ℕ} (z : List (Fin n × Bool)) : ℕ :=
  (z.filter fun p ↦ p.2).length

@[simp]
theorem cylinderOnes_nil {n : ℕ} : cylinderOnes (n := n) [] = 0 := by rfl

theorem cylinderOnes_le_length {n : ℕ} (z : List (Fin n × Bool)) :
    cylinderOnes z ≤ z.length :=
  List.length_filter_le _ _

@[simp]
theorem cylinderOnes_cons_false {n : ℕ} (r : Fin n) (z : List (Fin n × Bool)) :
    cylinderOnes ((r, false) :: z) = cylinderOnes z := by
  simp [cylinderOnes]

@[simp]
theorem cylinderOnes_cons_true {n : ℕ} (r : Fin n) (z : List (Fin n × Bool)) :
    cylinderOnes ((r, true) :: z) = cylinderOnes z + 1 := by
  simp [cylinderOnes]

/-- Reachability of a cylinder `z` on the weight-`k` layer `X_{k,n}`: `k_z ≤ k` and
`n_z - k_z ≤ n - k` (equivalently, some input in `X_{k,n}` agrees with `z`). -/
@[expose] def IsReachableCylinder (k n : ℕ) (z : List (Fin n × Bool)) : Prop :=
  cylinderOnes z ≤ k ∧ z.length - cylinderOnes z ≤ n - k

/-- Reindex a cylinder avoiding coordinate `r` into `Fin n` via `dropIdx r`. -/
def dropCylinder {n : ℕ} (r : Fin (n + 1)) :
    (z : List (Fin (n + 1) × Bool)) → (∀ p ∈ z, p.1 ≠ r) → List (Fin n × Bool)
  | [], _ => []
  | (j, b) :: rest, hno =>
    (dropIdx r j (hno (j, b) (List.mem_cons_self ..)), b) ::
      dropCylinder r rest fun p hp ↦ hno p (List.mem_cons_of_mem _ hp)

@[simp]
theorem length_dropCylinder {n : ℕ} (r : Fin (n + 1)) :
    ∀ (z : List (Fin (n + 1) × Bool)) (hno : ∀ p ∈ z, p.1 ≠ r),
      (dropCylinder r z hno).length = z.length
  | [], _ => rfl
  | (_, _) :: rest, hno => by
    simp [dropCylinder, length_dropCylinder r rest]

@[simp]
theorem cylinderOnes_dropCylinder {n : ℕ} (r : Fin (n + 1)) :
    ∀ (z : List (Fin (n + 1) × Bool)) (hno : ∀ p ∈ z, p.1 ≠ r),
      cylinderOnes (dropCylinder r z hno) = cylinderOnes z
  | [], _ => rfl
  | (_, false) :: rest, hno => by
    simp [dropCylinder, cylinderOnes_dropCylinder r rest]
  | (_, true) :: rest, hno => by
    simp [dropCylinder, cylinderOnes_dropCylinder r rest]

theorem map_snd_dropCylinder {n : ℕ} (r : Fin (n + 1)) :
    ∀ (z : List (Fin (n + 1) × Bool)) (hno : ∀ p ∈ z, p.1 ≠ r),
      (dropCylinder r z hno).map Prod.snd = z.map Prod.snd
  | [], _ => rfl
  | (_, _) :: rest, hno => by
    simp [dropCylinder, map_snd_dropCylinder r rest]

theorem optimal_subtrees {n k : ℕ} (hk : k ≤ n + 1) (η : ℝ)
    (r : Fin (n + 1)) (t₀ t₁ : DecisionTree (Fin (n + 1)) Bool)
    (hopt : layerTreeCost k (n + 1) hk η (.node r t₀ t₁) = minLayerCost η k (n + 1)) :
    (∀ h0 : k ≤ n, layerTreeCost k n h0 η (dropCoord r false t₀) = bellmanV η k n) ∧
      (∀ h1 : 1 ≤ k,
        layerTreeCost (k - 1) n (by omega) η (dropCoord r true t₁) = bellmanV η (k - 1) n) := by
  rw [minLayerCost_eq_bellmanP η hk (Nat.succ_pos n), layerTreeCost_node_split hk η r t₀ t₁] at hopt
  have hge0 (h0 : k ≤ n) :
      bellmanV η k n ≤ layerTreeCost k n h0 η (dropCoord r false t₀) := by
    have h := min_zero_minLayerCost_le_layerTreeCost η h0 (dropCoord r false t₀)
    by_cases hn0 : n = 0
    · subst hn0
      rw [minLayerCost_zero_right] at h
      simpa [bellmanV] using h
    · rwa [minLayerCost_eq_bellmanP η h0 (by omega)] at h
  have hge1 (h1 : 1 ≤ k) :
      bellmanV η (k - 1) n ≤ layerTreeCost (k - 1) n (by omega) η (dropCoord r true t₁) := by
    have h := min_zero_minLayerCost_le_layerTreeCost η (by omega : k - 1 ≤ n) (dropCoord r true t₁)
    by_cases hn0 : n = 0
    · subst hn0
      rw [minLayerCost_zero_right] at h
      simpa [bellmanV] using h
    · rwa [minLayerCost_eq_bellmanP η (by omega) (by omega)] at h
  constructor
  · intro h0
    by_cases hk0 : k = 0
    · subst hk0
      have hnot1 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceDIte, hnot1, add_zero, bellmanP_zero_left,
        Nat.cast_zero, sub_zero] at hopt
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [div_self hn1, one_mul] at hopt
      rw [bellmanV_zero_left]
      linarith
    · have hk1 : 1 ≤ k := by omega
      rw [bellmanP_interior hk1 h0] at hopt
      simp only [h0, ↓reduceDIte, hk1] at hopt
      have h1 := hge1 hk1
      have hc0 : 0 < (n + 1 - k : ℝ) / (n + 1 : ℝ) := by
        have : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (by omega : k < n + 1)
        exact div_pos (by linarith) (by positivity)
      have hc1 : 0 ≤ (k : ℝ) / (n + 1 : ℝ) := by positivity
      have h0le := hge0 h0
      nlinarith
  · intro h1
    by_cases h0 : k ≤ n
    · rw [bellmanP_interior h1 h0] at hopt
      simp only [h0, ↓reduceDIte, h1] at hopt
      have h0le := hge0 h0
      have h1le := hge1 h1
      have hc0 : 0 ≤ (n + 1 - k : ℝ) / (n + 1 : ℝ) := by
        have : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk
        exact div_nonneg (by linarith) (by positivity)
      have hc1 : 0 < (k : ℝ) / (n + 1 : ℝ) := by positivity
      nlinarith
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      simp only [h0, ↓reduceDIte, h1, zero_add, Nat.add_sub_cancel, bellmanP_self_succ] at hopt
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast at hopt
      rw [div_self hn1, one_mul] at hopt
      have : bellmanV η n n = min 0 (bellmanP η n n) := rfl
      simp only [Nat.add_sub_cancel]
      linarith

theorem isLeafCylinder_dropCoord {n : ℕ} {β : Type*} {r : Fin (n + 1)} {b : Bool}
    {t : DecisionTree (Fin (n + 1)) β} {z : List (Fin (n + 1) × Bool)}
    (hz : IsLeafCylinder t z) (hno : ∀ p ∈ z, p.1 ≠ r) :
    IsLeafCylinder (dropCoord r b t) (dropCylinder r z hno) := by
  induction t generalizing z with
  | leaf v =>
    simp only [IsLeafCylinder] at hz
    subst hz
    simp [dropCoord, dropCylinder, IsLeafCylinder]
  | node j t₀ t₁ ih₀ ih₁ =>
    cases z with
    | nil => exact False.elim hz
    | cons head tail =>
      rcases head with ⟨j', hb⟩
      rcases hz with ⟨rfl, htail, hsub⟩
      have hne : j' ≠ r := hno (j', hb) (List.mem_cons_self ..)
      simp only [dropCoord, hne, ↓reduceDIte, dropCylinder, IsLeafCylinder]
      refine ⟨trivial, ?_, ?_⟩
      · intro pair hpair
        have hmem : ∀ (l : List (Fin (n + 1) × Bool)) (hnoL : ∀ p ∈ l, p.1 ≠ r)
            (hneqL : ∀ p ∈ l, p.1 ≠ j') {q : Fin n × Bool},
            q ∈ dropCylinder r l hnoL → q.1 ≠ dropIdx r j' hne := by
          intro l
          induction l with
          | nil => intro _ _ _ h; simp [dropCylinder] at h
          | cons hd tl ihtl =>
            intro hnoL hneqL q hq
            rcases hd with ⟨a, c⟩
            simp only [dropCylinder, List.mem_cons] at hq
            rcases hq with rfl | hq
            · intro heq
              have := congrArg r.succAbove heq
              rw [succAbove_dropIdx, succAbove_dropIdx] at this
              exact hneqL (a, c) (List.mem_cons_self ..) this
            · exact ihtl _ (fun p hp ↦ hneqL p (List.mem_cons_of_mem _ hp)) hq
        exact hmem tail (fun p hp ↦ hno p (List.mem_cons_of_mem _ hp)) htail hpair
      · cases hb with
        | false => exact ih₀ hsub (fun p hp ↦ hno p (List.mem_cons_of_mem _ hp))
        | true => exact ih₁ hsub (fun p hp ↦ hno p (List.mem_cons_of_mem _ hp))

/-- Helper for `prop_condition` allowing any tree optimal for `bellmanV η k n`. -/
private theorem bellmanP_nonneg_of_leafCylinder {η : ℝ} :
    ∀ {n k : ℕ} (hk : k ≤ n) (Q : DecisionTree (Fin n) Bool)
      (_hopt : layerTreeCost k n hk η Q = bellmanV η k n)
      {z : List (Fin n × Bool)} (_hz : IsLeafCylinder Q z)
      (_hreach : IsReachableCylinder k n z),
      0 ≤ minLayerCost η (k - cylinderOnes z) (n - z.length)
  | n, k, hk, .leaf v, hopt, z, hz, _ => by
    simp only [IsLeafCylinder] at hz
    subst hz
    simp only [cylinderOnes_nil, List.length_nil, Nat.sub_zero]
    rw [layerTreeCost_eq_sum] at hopt
    simp only [detGenCost_leaf, Finset.sum_const_zero, mul_zero] at hopt
    have hge : 0 ≤ bellmanP η k n := min_eq_left_iff.mp hopt.symm
    by_cases hn0 : n = 0
    · subst hn0; rw [minLayerCost_zero_right]
    · rw [minLayerCost_eq_bellmanP η hk (by omega)]; exact hge
  | 0, _, _, .node r _ _, _, _, _, _ => Fin.elim0 r
  | n + 1, k, hk, .node r t₀ t₁, hopt, [], hz, _ => False.elim hz
  | n + 1, k, hk, .node r t₀ t₁, hopt, (j, b) :: rest, hz, hreach => by
    rcases hz with ⟨rfl, hno, hsub⟩
    have hPopt : layerTreeCost k (n + 1) hk η (.node j t₀ t₁) = minLayerCost η k (n + 1) := by
      have hge := minLayerCost_le_layerTreeCost η hk (Nat.succ_pos n) (.node j t₀ t₁) trivial
      rw [minLayerCost_eq_bellmanP η hk (Nat.succ_pos n)] at hge ⊢
      exact le_antisymm (hopt.le.trans (min_le_right _ _)) hge
    obtain ⟨hopt0, hopt1⟩ := optimal_subtrees hk η j t₀ t₁ hPopt
    let rest' : List (Fin n × Bool) := dropCylinder j rest hno
    have hlen' : rest'.length = rest.length := length_dropCylinder j rest hno
    have hones' : cylinderOnes rest' = cylinderOnes rest := cylinderOnes_dropCylinder j rest hno
    cases b with
    | false =>
      have h0 : k ≤ n := by
        rcases hreach with ⟨h1, h2⟩
        simp only [cylinderOnes_cons_false, List.length_cons] at h1 h2
        have hle := cylinderOnes_le_length rest
        omega
      have hreach' : IsReachableCylinder k n rest' := by
        rcases hreach with ⟨h1, h2⟩
        simp only [cylinderOnes_cons_false, List.length_cons] at h1 h2
        have hle := cylinderOnes_le_length rest
        exact ⟨by rw [hones']; exact h1, by rw [hlen', hones']; omega⟩
      have hih := bellmanP_nonneg_of_leafCylinder h0 (dropCoord j false t₀) (hopt0 h0)
        (isLeafCylinder_dropCoord (b := false) hsub hno) hreach'
      have heq1 : k - cylinderOnes ((j, false) :: rest) = k - cylinderOnes rest' := by
        rw [cylinderOnes_cons_false, hones']
      have heq2 : n + 1 - ((j, false) :: rest).length = n - rest'.length := by
        rw [List.length_cons, hlen']; omega
      rwa [heq1, heq2]
    | true =>
      have h1 : 1 ≤ k := by
        rcases hreach with ⟨h1, _⟩
        simp only [cylinderOnes_cons_true] at h1
        omega
      have hkm1 : k - 1 ≤ n := by omega
      have hreach' : IsReachableCylinder (k - 1) n rest' := by
        rcases hreach with ⟨h1', h2'⟩
        simp only [cylinderOnes_cons_true, List.length_cons] at h1' h2'
        have hle := cylinderOnes_le_length rest
        exact ⟨by rw [hones']; omega, by rw [hlen', hones']; omega⟩
      have hih := bellmanP_nonneg_of_leafCylinder hkm1 (dropCoord j true t₁) (hopt1 h1)
        (isLeafCylinder_dropCoord (b := true) hsub hno) hreach'
      have heq1 : k - cylinderOnes ((j, true) :: rest) = k - 1 - cylinderOnes rest' := by
        rw [cylinderOnes_cons_true, hones']; omega
      have heq2 : n + 1 - ((j, true) :: rest).length = n - rest'.length := by
        rw [List.length_cons, hlen']; omega
      rwa [heq1, heq2]

/-- **Proposition `prop:condition` (`arxiv.tex:618-625`)**: for every reachable leaf cylinder `z`
of an optimal non-empty decision tree `Q` for `P_η(k, n)`, we have
`P_η(k - k_z, n - n_z) ≥ 0`. -/
theorem prop_condition {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) (η : ℝ)
    (Q : DecisionTree (Fin n) Bool) (hQ : IsNonEmptyTree Q)
    (hopt : layerTreeCost k n hk η Q = minLayerCost η k n)
    {z : List (Fin n × Bool)} (hz : IsLeafCylinder Q z)
    (hreach : IsReachableCylinder k n z) :
    0 ≤ minLayerCost η (k - cylinderOnes z) (n - z.length) := by
  cases n with
  | zero => omega
  | succ m =>
    cases Q with
    | leaf _ => exact False.elim hQ
    | node r t₀ t₁ =>
      cases z with
      | nil => exact False.elim hz
      | cons head tail =>
        rcases head with ⟨j, b⟩
        rcases hz with ⟨rfl, hno, hsub⟩
        obtain ⟨hopt0, hopt1⟩ := optimal_subtrees hk η j t₀ t₁ hopt
        let rest' : List (Fin m × Bool) := dropCylinder j tail hno
        have hlen' : rest'.length = tail.length := length_dropCylinder j tail hno
        have hones' : cylinderOnes rest' = cylinderOnes tail :=
          cylinderOnes_dropCylinder j tail hno
        cases b with
        | false =>
          have h0 : k ≤ m := by
            rcases hreach with ⟨h1, h2⟩
            simp only [cylinderOnes_cons_false, List.length_cons] at h1 h2
            have hle := cylinderOnes_le_length tail
            omega
          have hreach' : IsReachableCylinder k m rest' := by
            rcases hreach with ⟨h1, h2⟩
            simp only [cylinderOnes_cons_false, List.length_cons] at h1 h2
            have hle := cylinderOnes_le_length tail
            exact ⟨by rw [hones']; exact h1, by rw [hlen', hones']; omega⟩
          have hih := bellmanP_nonneg_of_leafCylinder h0 (dropCoord j false t₀) (hopt0 h0)
            (isLeafCylinder_dropCoord (b := false) hsub hno) hreach'
          have heq1 : k - cylinderOnes ((j, false) :: tail) = k - cylinderOnes rest' := by
            rw [cylinderOnes_cons_false, hones']
          have heq2 : m + 1 - ((j, false) :: tail).length = m - rest'.length := by
            rw [List.length_cons, hlen']; omega
          rwa [heq1, heq2]
        | true =>
          have h1 : 1 ≤ k := by
            rcases hreach with ⟨h1, _⟩
            simp only [cylinderOnes_cons_true] at h1
            omega
          have hkm1 : k - 1 ≤ m := by omega
          have hreach' : IsReachableCylinder (k - 1) m rest' := by
            rcases hreach with ⟨h1', h2'⟩
            simp only [cylinderOnes_cons_true, List.length_cons] at h1' h2'
            have hle := cylinderOnes_le_length tail
            exact ⟨by rw [hones']; omega, by rw [hlen', hones']; omega⟩
          have hih := bellmanP_nonneg_of_leafCylinder hkm1 (dropCoord j true t₁) (hopt1 h1)
            (isLeafCylinder_dropCoord (b := true) hsub hno) hreach'
          have heq1 : k - cylinderOnes ((j, true) :: tail) = k - 1 - cylinderOnes rest' := by
            rw [cylinderOnes_cons_true, hones']; omega
          have heq2 : m + 1 - ((j, true) :: tail).length = m - rest'.length := by
            rw [List.length_cons, hlen']; omega
          rwa [heq1, heq2]

end Papers.arxiv_2203_17168
