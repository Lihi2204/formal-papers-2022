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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2206_11464.Warehouse
public import Papers.arxiv_2206_11464.Formulations
public import Papers.arxiv_2206_11464.Correlation

import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Pattern-Aggregated Approximation MIP and Dimension Reduction

Formalization of the pattern-aggregated approximation formulation `P^A_{IJB}` from Section 4 of
Sen Xue and Chuanhou Gao, *"Use statistical analysis to approximate integrated
order batching problem"*, `arXiv:2206.11464` (`main.tex`),
including order aisle patterns, surjectivity of order aggregation onto `P^A_{IJB}`, exact
multinomial fiber cardinalities via `OrderedTuplePartition`, objective equivalence with batch aisle
costs, ambient/affine dimension reduction bounds, and concrete sanity theorems on `sampleWarehouse`.

## Main declarations

- **Order aisle patterns**: `Papers.arxiv_2206_11464.aislePattern`,
  `Papers.arxiv_2206_11464.realizedPatterns`, `Papers.arxiv_2206_11464.patternOrders`,
  `Papers.arxiv_2206_11464.patternsInAisle`,
  `Papers.arxiv_2206_11464.card_realizedPatterns_le_card_orders`,
  `Papers.arxiv_2206_11464.card_realizedPatterns_lt_iff`,
  `Papers.arxiv_2206_11464.card_realizedPatterns_le_two_pow`,
  `Papers.arxiv_2206_11464.sum_card_patternOrders`,
  `Papers.arxiv_2206_11464.ordersInAisle_eq_biUnion_patternOrders`.
- **Pattern-aggregated MIP `P^A_{IJB}`**: `Papers.arxiv_2206_11464.ApproxPoint`,
  `Papers.arxiv_2206_11464.approxFeasible`, `Papers.arxiv_2206_11464.approxObjWeighted`,
  `Papers.arxiv_2206_11464.approxObjOne`, `Papers.arxiv_2206_11464.approxObjTwo`,
  `Papers.arxiv_2206_11464.finite_approxFeasible`.
- **Aggregation, lifting, and fiber cardinality**: `Papers.arxiv_2206_11464.aggAssign`,
  `Papers.arxiv_2206_11464.aggAssignLinearMap`, `Papers.arxiv_2206_11464.aggAssign_mem_projX`,
  `Papers.arxiv_2206_11464.exists_lift_of_mem_approxFeasible`,
  `Papers.arxiv_2206_11464.projX_approxFeasible`,
  `Papers.arxiv_2206_11464.card_aggFiber_eq`,
  `Papers.arxiv_2206_11464.not_injective_aggAssign_of_two_same_pattern`,
  `Papers.arxiv_2206_11464.injective_aggAssign_of_card_le_one`,
  `Papers.arxiv_2206_11464.batchAisleWeightedCost`,
  `Papers.arxiv_2206_11464.sInf_approxObjWeighted_eq`,
  `Papers.arxiv_2206_11464.sInf_approxObjOne_eq`,
  `Papers.arxiv_2206_11464.sInf_approxObjTwo_eq`.
- **Dimension reduction**: `Papers.arxiv_2206_11464.finrank_approxPoint_eq`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_le_returnPoint`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_lt_returnPoint`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_le_sshapePoint`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_lt_sshapePoint`,
  `Papers.arxiv_2206_11464.polytopeDim_approxFeasible_le_finrank`,
  `Papers.arxiv_2206_11464.polytopeDim_approxFeasible_le_sub`,
  `Papers.arxiv_2206_11464.polytopeDim_aggAssign_le`,
  `Papers.arxiv_2206_11464.card_mul_le_polytopeDim_returnFeasible`,
  `Papers.arxiv_2206_11464.card_mul_add_one_le_polytopeDim_returnFeasible`,
  `Papers.arxiv_2206_11464.polytopeDim_approxFeasible_lt_returnFeasible_of_card_patterns_eq_one`.
- **Concrete sanity theorems on `sampleWarehouse`**:
  `Papers.arxiv_2206_11464.card_realizedPatterns_sampleWarehouse_lt`,
  `Papers.arxiv_2206_11464.sampleWarehouse_aggAssign_not_injective`,
  `Papers.arxiv_2206_11464.sampleWarehouse_finrank_approxPoint_lt_returnPoint`.

## Source correspondence

Anchored to `main.tex`:

- Section 4.1 (`\label{sol1}`, lines 451–453): aisle patterns, pattern index set `T`, pattern
  order classes `Q_t`, and aisle pattern sets `T_b` (`Papers.arxiv_2206_11464.aislePattern`,
  `Papers.arxiv_2206_11464.realizedPatterns`, `Papers.arxiv_2206_11464.patternOrders`,
  `Papers.arxiv_2206_11464.patternsInAisle`, `Papers.arxiv_2206_11464.projX_approxFeasible`).
- Equations (`\ref{peq0}`–`\ref{peq4}`, lines 455–468): pattern-aggregated MIP `P^A_{IJB}` and
  phase-1 objective AP1 (`Papers.arxiv_2206_11464.ApproxPoint`,
  `Papers.arxiv_2206_11464.approxFeasible`, `Papers.arxiv_2206_11464.approxObjOne`).
- Section 4.2 (`\label{sol2}`, lines 499–501): aisle-length-weighted phase-2 objective AP2
  (`Papers.arxiv_2206_11464.approxObjWeighted`, `Papers.arxiv_2206_11464.approxObjTwo`).
- Equation (`\ref{MCRPdim}`, line 349) and line 451: dimension reduction bounds comparing
  `ApproxPoint`, `ReturnPoint`, and `SshapePoint`, together with affine dimension bounds on
  `approxFeasible W` and `returnFeasible W`
  (`Papers.arxiv_2206_11464.finrank_approxPoint_eq`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_le_returnPoint`,
  `Papers.arxiv_2206_11464.finrank_approxPoint_le_sshapePoint`,
  `Papers.arxiv_2206_11464.polytopeDim_approxFeasible_le_sub`,
  `Papers.arxiv_2206_11464.polytopeDim_aggAssign_le`,
  `Papers.arxiv_2206_11464.card_mul_add_one_le_polytopeDim_returnFeasible`,
  `Papers.arxiv_2206_11464.polytopeDim_approxFeasible_lt_returnFeasible_of_card_patterns_eq_one`).

## Formalization notes

- In `main.tex` line 451, the text states that the total number
  of aisle patterns `|T|` must be strictly less than the number of orders `|I|`. In general
  `|T| ≤ |I|` (`Papers.arxiv_2206_11464.card_realizedPatterns_le_card_orders`), with strict
  inequality `|T| < |I|` if and only if two distinct orders share the same aisle pattern
  (`Papers.arxiv_2206_11464.card_realizedPatterns_lt_iff`).
- Lines 451–452 state that replacing `y_{ij}` with `x_{tj}` does not exclude feasible solutions.
  Formally, `aggAssign` maps `partitionSet` surjectively onto the `x`-projection of `P^A_{IJB}`
  under `HasSufficientBigM` (`Papers.arxiv_2206_11464.projX_approxFeasible`), with exact
  multinomial fiber cardinalities (`Papers.arxiv_2206_11464.card_aggFiber_eq`), and objective
  infimum equivalence holds under `IsBalanced`, `HasSufficientBigM`, and nonnegative aisle
  weights `0 ≤ w b` (`Papers.arxiv_2206_11464.sInf_approxObjWeighted_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2206_11464

/-! ### 1. Order Aisle Patterns -/

section OrderAislePatterns

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- The finset of aisles visited by order `i` in warehouse `W`. -/
def aislePattern (W : Warehouse I K J) (i : I) : Finset (Fin W.numAisles) :=
  (W.orderItems i).image W.itemAisle

/-- Unfolding identity for `aislePattern`. -/
lemma aislePattern_def (W : Warehouse I K J) (i : I) :
    aislePattern W i = (W.orderItems i).image W.itemAisle :=
  rfl

@[simp, grind =]
lemma mem_aislePattern_iff {W : Warehouse I K J} {i : I} {b : Fin W.numAisles} :
    b ∈ aislePattern W i ↔ ∃ k ∈ W.orderItems i, W.itemAisle k = b := by
  simp [aislePattern_def]

/-- Order `i` has aisle `b` in its aisle pattern if and only if `i ∈ ordersInAisle W b`. -/
theorem mem_aislePattern_iff_mem_ordersInAisle {W : Warehouse I K J} {i : I}
    {b : Fin W.numAisles} :
    b ∈ aislePattern W i ↔ i ∈ ordersInAisle W b := by
  rw [mem_aislePattern_iff, mem_ordersInAisle_iff]

/-- Every order has a nonempty aisle pattern because `W.orderItems i` is nonempty. -/
theorem aislePattern_nonempty (W : Warehouse I K J) (i : I) :
    (aislePattern W i).Nonempty :=
  (W.orderItems_nonempty i).image W.itemAisle

/-- The finset `T` of all realized order aisle patterns in warehouse `W`. -/
def realizedPatterns (W : Warehouse I K J) : Finset (Finset (Fin W.numAisles)) :=
  Finset.univ.image (aislePattern W)

/-- Unfolding identity for `realizedPatterns`. -/
lemma realizedPatterns_def (W : Warehouse I K J) :
    realizedPatterns W = Finset.univ.image (aislePattern W) :=
  rfl

/-- Membership characterization for `realizedPatterns W`. -/
lemma mem_realizedPatterns_iff {W : Warehouse I K J} {t : Finset (Fin W.numAisles)} :
    t ∈ realizedPatterns W ↔ ∃ i : I, aislePattern W i = t := by
  simp [realizedPatterns_def]

/-- The set `Q_t` of orders sharing aisle pattern `t`. -/
def patternOrders (W : Warehouse I K J) (t : Finset (Fin W.numAisles)) : Finset I :=
  Finset.univ.filter fun i ↦ aislePattern W i = t

/-- Unfolding identity for `patternOrders`. -/
lemma patternOrders_def (W : Warehouse I K J) (t : Finset (Fin W.numAisles)) :
    patternOrders W t = Finset.univ.filter fun i ↦ aislePattern W i = t :=
  rfl

@[simp, grind =]
lemma mem_patternOrders_iff {W : Warehouse I K J} {t : Finset (Fin W.numAisles)} {i : I} :
    i ∈ patternOrders W t ↔ aislePattern W i = t := by
  simp [patternOrders_def]

/-- Every realized pattern `t ∈ realizedPatterns W` is attained by at least one order. -/
theorem patternOrders_nonempty_of_mem {W : Warehouse I K J} {t : Finset (Fin W.numAisles)}
    (ht : t ∈ realizedPatterns W) :
    (patternOrders W t).Nonempty := by
  obtain ⟨i, hi⟩ := mem_realizedPatterns_iff.mp ht
  exact ⟨i, mem_patternOrders_iff.mpr hi⟩

/-- Distinct aisle patterns determine disjoint order sets. -/
theorem patternOrders_disjoint (W : Warehouse I K J) {t₁ t₂ : Finset (Fin W.numAisles)}
    (ht : t₁ ≠ t₂) :
    Disjoint (patternOrders W t₁) (patternOrders W t₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact ht ((mem_patternOrders_iff.mp hi₁).symm.trans (mem_patternOrders_iff.mp hi₂))

/-- The order sets `patternOrders W t` over `t ∈ realizedPatterns W` cover all orders in `I`. -/
theorem biUnion_patternOrders_eq_univ [DecidableEq I] (W : Warehouse I K J) :
    (realizedPatterns W).biUnion (patternOrders W) = Finset.univ := by
  ext i
  simp [mem_realizedPatterns_iff]

/-- The set `T_b` of realized aisle patterns that visit aisle `b`. -/
def patternsInAisle (W : Warehouse I K J) (b : Fin W.numAisles) :
    Finset (Finset (Fin W.numAisles)) :=
  { t ∈ realizedPatterns W | b ∈ t }

/-- Unfolding identity for `patternsInAisle`. -/
lemma patternsInAisle_def (W : Warehouse I K J) (b : Fin W.numAisles) :
    patternsInAisle W b = { t ∈ realizedPatterns W | b ∈ t } :=
  rfl

@[simp, grind =]
lemma mem_patternsInAisle_iff {W : Warehouse I K J} {b : Fin W.numAisles}
    {t : Finset (Fin W.numAisles)} :
    t ∈ patternsInAisle W b ↔ t ∈ realizedPatterns W ∧ b ∈ t := by
  simp [patternsInAisle_def]

/-- The number of realized aisle patterns never exceeds the number of orders. -/
theorem card_realizedPatterns_le_card_orders (W : Warehouse I K J) :
    (realizedPatterns W).card ≤ Fintype.card I := by
  rw [realizedPatterns_def]
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- There are strictly fewer realized aisle patterns than orders if and only if two distinct
orders share the same aisle pattern. -/
theorem card_realizedPatterns_lt_iff (W : Warehouse I K J) :
    (realizedPatterns W).card < Fintype.card I ↔
      ∃ i₁ i₂ : I, i₁ ≠ i₂ ∧ aislePattern W i₁ = aislePattern W i₂ := by
  rw [realizedPatterns_def, ← Finset.card_univ (α := I), lt_iff_le_and_ne]
  have hle : (Finset.univ.image (aislePattern W)).card ≤ (Finset.univ : Finset I).card :=
    Finset.card_image_le
  rw [ne_eq, Finset.card_image_iff]
  constructor
  · rintro ⟨_, hnot⟩
    rw [Set.InjOn] at hnot
    push Not at hnot
    obtain ⟨i₁, _, i₂, _, heq, hne⟩ := hnot
    exact ⟨i₁, i₂, hne, heq⟩
  · rintro ⟨i₁, i₂, hne, heq⟩
    refine ⟨hle, fun hinj ↦ hne (hinj (Finset.mem_univ i₁) (Finset.mem_univ i₂) heq)⟩

/-- The number of realized aisle patterns is at most `2 ^ W.numAisles`. -/
theorem card_realizedPatterns_le_two_pow (W : Warehouse I K J) :
    (realizedPatterns W).card ≤ 2 ^ W.numAisles := by
  calc
    (realizedPatterns W).card ≤ Fintype.card (Finset (Fin W.numAisles)) :=
      Finset.card_le_univ (realizedPatterns W)
    _ = 2 ^ W.numAisles := by rw [Fintype.card_finset, Fintype.card_fin]

/-- The cardinalities of the pattern order classes `patternOrders W t` sum to `|I|`. -/
theorem sum_card_patternOrders (W : Warehouse I K J) :
    ∑ t ∈ realizedPatterns W, (patternOrders W t).card = Fintype.card I := by
  classical
  have hpart : ∀ i ∈ (Finset.univ : Finset I), aislePattern W i ∈ realizedPatterns W :=
    fun i _ ↦ mem_realizedPatterns_iff.mpr ⟨i, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := aislePattern W) hpart
  rw [Finset.card_univ] at hsum
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hsum.symm
  rfl

/-- The orders visiting aisle `b` are the union of `patternOrders W t` over `t ∈ T_b`. -/
theorem ordersInAisle_eq_biUnion_patternOrders [DecidableEq I] (W : Warehouse I K J)
    (b : Fin W.numAisles) :
    ordersInAisle W b = (patternsInAisle W b).biUnion (patternOrders W) := by
  ext i
  rw [Finset.mem_biUnion, ← mem_aislePattern_iff_mem_ordersInAisle]
  simp only [mem_patternsInAisle_iff, mem_patternOrders_iff]
  exact ⟨fun hb ↦ ⟨aislePattern W i, ⟨mem_realizedPatterns_iff.mpr ⟨i, rfl⟩, hb⟩, rfl⟩,
    fun ⟨_, ⟨_, hb⟩, hpat⟩ ↦ hpat ▸ hb⟩

end OrderAislePatterns

/-! ### 2. Pattern-Aggregated MIP `P^A_{IJB}` -/

section PatternAggregatedMIP

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Decision-variable space `(x, δ)` for the pattern-aggregated MIP formulation `P^A_{IJB}`. -/
abbrev ApproxPoint (W : Warehouse I K J) :=
  (↥(realizedPatterns W) → J → ℝ) × (J → Fin W.numAisles → ℝ)

/-- Feasible set `P^A_{IJB}` of the pattern-aggregated approximation MIP. -/
def approxFeasible (W : Warehouse I K J) : Set (ApproxPoint W) :=
  { p | (∀ t : ↥(realizedPatterns W), ∑ j : J, p.1 t j = ((patternOrders W t.1).card : ℝ)) ∧
    (∀ j : J, ∑ t : ↥(realizedPatterns W), p.1 t j = (W.capacity : ℝ)) ∧
    (∀ j b, ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then p.1 t j else 0) ≤
      W.bigMB b * p.2 j b) ∧
    (∀ t j, ∃ n : ℕ, n ≤ (patternOrders W t.1).card ∧ p.1 t j = (n : ℝ)) ∧
    (∀ j b, p.2 j b = 0 ∨ p.2 j b = 1) }

/-- Unfolding identity for `approxFeasible`. -/
lemma approxFeasible_def (W : Warehouse I K J) :
    approxFeasible W =
      { p | (∀ t : ↥(realizedPatterns W), ∑ j : J, p.1 t j = ((patternOrders W t.1).card : ℝ)) ∧
        (∀ j : J, ∑ t : ↥(realizedPatterns W), p.1 t j = (W.capacity : ℝ)) ∧
        (∀ j b, ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then p.1 t j else 0) ≤
          W.bigMB b * p.2 j b) ∧
        (∀ t j, ∃ n : ℕ, n ≤ (patternOrders W t.1).card ∧ p.1 t j = (n : ℝ)) ∧
        (∀ j b, p.2 j b = 0 ∨ p.2 j b = 1) } :=
  rfl

@[simp, grind =]
lemma mem_approxFeasible_iff (W : Warehouse I K J) (p : ApproxPoint W) :
    p ∈ approxFeasible W ↔
      (∀ t : ↥(realizedPatterns W), ∑ j : J, p.1 t j = ((patternOrders W t.1).card : ℝ)) ∧
      (∀ j : J, ∑ t : ↥(realizedPatterns W), p.1 t j = (W.capacity : ℝ)) ∧
      (∀ j b, ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then p.1 t j else 0) ≤
        W.bigMB b * p.2 j b) ∧
      (∀ t j, ∃ n : ℕ, n ≤ (patternOrders W t.1).card ∧ p.1 t j = (n : ℝ)) ∧
      (∀ j b, p.2 j b = 0 ∨ p.2 j b = 1) :=
  Iff.rfl

/-- Equivalence between the pattern-aisle indicator sum and summing over `patternsInAisle W b`.
-/
lemma sum_ite_mem_eq_sum_patternsInAisle (W : Warehouse I K J)
    (x : ↥(realizedPatterns W) → J → ℝ) (j : J) (b : Fin W.numAisles) :
    ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then x t j else 0) =
      ∑ t : ↥(realizedPatterns W) with t.1 ∈ patternsInAisle W b, x t j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.2]

/-- Weighted aisle-visit objective for the pattern-aggregated MIP `P^A_{IJB}`. -/
def approxObjWeighted (W : Warehouse I K J) (w : Fin W.numAisles → ℝ)
    (p : ApproxPoint W) : ℝ :=
  ∑ j : J, ∑ b : Fin W.numAisles, w b * p.2 j b

/-- Unfolding identity for `approxObjWeighted`. -/
lemma approxObjWeighted_def (W : Warehouse I K J) (w : Fin W.numAisles → ℝ)
    (p : ApproxPoint W) :
    approxObjWeighted W w p = ∑ j : J, ∑ b : Fin W.numAisles, w b * p.2 j b :=
  rfl

/-- Phase-1 unit-weight objective AP1 minimizing the total number of aisle visits. -/
def approxObjOne (W : Warehouse I K J) : ApproxPoint W → ℝ :=
  approxObjWeighted W (fun _ ↦ 1)

/-- Unfolding identity for `approxObjOne`. -/
lemma approxObjOne_def (W : Warehouse I K J) :
    approxObjOne W = approxObjWeighted W (fun _ ↦ 1) :=
  rfl

/-- Pointwise evaluation formula for `approxObjOne`. -/
lemma approxObjOne_apply (W : Warehouse I K J) (p : ApproxPoint W) :
    approxObjOne W p = ∑ j : J, ∑ b : Fin W.numAisles, p.2 j b := by
  simp [approxObjOne_def, approxObjWeighted_def]

/-- Phase-2 aisle-length-weighted objective AP2. -/
def approxObjTwo (W : Warehouse I K J) : ApproxPoint W → ℝ :=
  approxObjWeighted W W.aisleLen

/-- Unfolding identity for `approxObjTwo`. -/
lemma approxObjTwo_def (W : Warehouse I K J) :
    approxObjTwo W = approxObjWeighted W W.aisleLen :=
  rfl

/-- Pointwise evaluation formula for `approxObjTwo`. -/
lemma approxObjTwo_apply (W : Warehouse I K J) (p : ApproxPoint W) :
    approxObjTwo W p = ∑ j : J, ∑ b : Fin W.numAisles, W.aisleLen b * p.2 j b :=
  rfl

/-- The feasible set `P^A_{IJB}` of the pattern-aggregated MIP is finite. -/
theorem finite_approxFeasible (W : Warehouse I K J) : (approxFeasible W).Finite := by
  classical
  let encode :
      ((↥(realizedPatterns W) → J → Fin (Fintype.card I + 1)) ×
        (J → Fin W.numAisles → Bool)) → ApproxPoint W :=
    fun c ↦ (fun t j ↦ (c.1 t j : ℝ), fun j b ↦ if c.2 j b then 1 else 0)
  refine (Set.finite_range encode).subset ?_
  rintro ⟨x, δ⟩ hmem
  rw [mem_approxFeasible_iff] at hmem
  rcases hmem with ⟨_, _, _, hx, hδ⟩
  dsimp only at hx hδ
  have hcode : ∀ t j, ∃ m : Fin (Fintype.card I + 1), (m : ℝ) = x t j := fun t j ↦ by
    obtain ⟨n, hn_le, hn_eq⟩ := hx t j
    have hn_lt : n < Fintype.card I + 1 := by
      have hcard_le : (patternOrders W t.1).card ≤ Fintype.card I :=
        Finset.card_le_univ (patternOrders W t.1)
      omega
    exact ⟨⟨n, hn_lt⟩, hn_eq.symm⟩
  choose cX hcX using hcode
  refine ⟨(cX, fun j b ↦ decide (δ j b = 1)), ?_⟩
  refine Prod.ext (funext fun t ↦ funext fun j ↦ hcX t j)
    (funext fun j ↦ funext fun b ↦ ?_)
  rcases hδ j b with h0 | h1
  · simp [encode, h0]
  · simp [encode, h1]

end PatternAggregatedMIP

/-! ### 3. Aggregation Surjection, Lifting, Multinomial Fibers, & Objective Equivalence -/

section AggregationAndLifting

open PaperLib (OrderedTuplePartition)

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Pattern-aggregation map sending an order-batch assignment `y : I → J → ℝ` to the pattern
count matrix `x_{tj} = ∑_{i ∈ Q_t} y_{ij}`. -/
def aggAssign (W : Warehouse I K J) (y : I → J → ℝ) : ↥(realizedPatterns W) → J → ℝ :=
  fun t j ↦ ∑ i ∈ patternOrders W t.1, y i j

/-- Unfolding identity for `aggAssign`. -/
lemma aggAssign_def (W : Warehouse I K J) (y : I → J → ℝ) :
    aggAssign W y = fun t j ↦ ∑ i ∈ patternOrders W t.1, y i j :=
  rfl

/-- `aggAssign W` as a real linear map from `I → J → ℝ` to `↥(realizedPatterns W) → J → ℝ`. -/
def aggAssignLinearMap (W : Warehouse I K J) :
    (I → J → ℝ) →ₗ[ℝ] (↥(realizedPatterns W) → J → ℝ) where
  toFun := aggAssign W
  map_add' y₁ y₂ := by
    ext t j
    simp [aggAssign_def, Finset.sum_add_distrib]
  map_smul' c y := by
    ext t j
    simp [aggAssign_def, Finset.mul_sum]

@[simp]
lemma aggAssignLinearMap_apply (W : Warehouse I K J) (y : I → J → ℝ) :
    aggAssignLinearMap W y = aggAssign W y :=
  rfl

private lemma sum_ite_mem_aggAssign (W : Warehouse I K J) (y : I → J → ℝ) (j : J)
    (b : Fin W.numAisles) :
    ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then aggAssign W y t j else 0) =
      ∑ i ∈ ordersInAisle W b, y i j := by
  classical
  have h1 :
      ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then aggAssign W y t j else 0) =
        ∑ t ∈ realizedPatterns W, (if b ∈ t then ∑ i ∈ patternOrders W t, y i j else 0) := by
    rw [← Finset.sum_coe_sort (realizedPatterns W)]
    rfl
  rw [h1, ← Finset.sum_filter]
  have hfilt : (realizedPatterns W).filter (fun t ↦ b ∈ t) = patternsInAisle W b := rfl
  rw [hfilt, ordersInAisle_eq_biUnion_patternOrders, Finset.sum_biUnion]
  intro t₁ _ t₂ _ hne
  exact patternOrders_disjoint W hne

private noncomputable def approxCanonicalDelta (W : Warehouse I K J) (y : I → J → ℝ)
    (j : J) (b : Fin W.numAisles) : ℝ := by
  classical exact if ∃ i ∈ ordersInAisle W b, y i j = 1 then 1 else 0

private lemma approxCanonicalDelta_def (W : Warehouse I K J) (y : I → J → ℝ)
    (j : J) (b : Fin W.numAisles) :
    approxCanonicalDelta W y j b =
      by classical exact if ∃ i ∈ ordersInAisle W b, y i j = 1 then 1 else 0 :=
  rfl

private lemma sum_subset_batchAssign_le_helper {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y)
    (s : Finset I) (j : J) :
    ∑ i ∈ s, y i j ≤ (min C s.card : ℝ) := by
  rw [isBatchAssign_iff] at hy
  have hnonneg : ∀ i, 0 ≤ y i j := fun i ↦ by
    rcases hy.1 i j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hle1 : ∀ i, y i j ≤ 1 := fun i ↦ by
    rcases hy.1 i j with h0 | h1
    · rw [h0]; exact zero_le_one
    · rw [h1]
  have hcap : ∑ i ∈ s, y i j ≤ (C : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg hnonneg).trans_eq (hy.2.2 j)
  have hcard : ∑ i ∈ s, y i j ≤ (s.card : ℝ) := by
    calc
      ∑ i ∈ s, y i j ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = (s.card : ℝ) := by simp
  exact le_min hcap hcard

private lemma approxCanonical_mem (W : Warehouse I K J) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) :
    (aggAssign W y, approxCanonicalDelta W y) ∈ approxFeasible W := by
  classical
  rw [mem_approxFeasible_iff]
  dsimp only
  have hy_raw := (isBatchAssign_iff W.capacity y).mp hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    calc
      ∑ j : J, aggAssign W y t j = ∑ j : J, ∑ i ∈ patternOrders W t.1, y i j := rfl
      _ = ∑ i ∈ patternOrders W t.1, ∑ j : J, y i j := Finset.sum_comm
      _ = ∑ _i ∈ patternOrders W t.1, (1 : ℝ) := by simp_rw [hy_raw.2.1]
      _ = ((patternOrders W t.1).card : ℝ) := by simp
  · intro j
    calc
      ∑ t : ↥(realizedPatterns W), aggAssign W y t j =
          ∑ t ∈ realizedPatterns W, ∑ i ∈ patternOrders W t, y i j := by
        rw [← Finset.sum_coe_sort (realizedPatterns W)]
        rfl
      _ = ∑ i ∈ (realizedPatterns W).biUnion (patternOrders W), y i j := by
        rw [Finset.sum_biUnion]
        intro t₁ _ t₂ _ hne
        exact patternOrders_disjoint W hne
      _ = ∑ i : I, y i j := by rw [biUnion_patternOrders_eq_univ]
      _ = (W.capacity : ℝ) := hy_raw.2.2 j
  · intro j b
    rw [sum_ite_mem_aggAssign, approxCanonicalDelta_def]
    rw [hasSufficientBigM_def] at hM
    split_ifs with hex
    · rw [mul_one]
      exact (sum_subset_batchAssign_le_helper hy (ordersInAisle W b) j).trans (hM.2 b)
    · rw [mul_zero]
      have hzero : ∀ i ∈ ordersInAisle W b, y i j = 0 := fun i hi ↦ by
        have hne : y i j ≠ 1 := fun h1 ↦ hex ⟨i, hi, h1⟩
        exact (hy_raw.1 i j).resolve_right hne
      simp [Finset.sum_eq_zero hzero]
  · intro t j
    let S := (patternOrders W t.1).filter fun i ↦ y i j = 1
    refine ⟨S.card, Finset.card_filter_le _ _, ?_⟩
    calc
      aggAssign W y t j = ∑ i ∈ patternOrders W t.1, (if y i j = 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hy_raw.1 i j with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = ∑ _i ∈ S, (1 : ℝ) := by rw [Finset.sum_filter]
      _ = (S.card : ℝ) := by simp
  · intro j b
    rw [approxCanonicalDelta_def]
    split_ifs <;> simp

/-- Under `HasSufficientBigM W`, pattern aggregation maps `M_{IJ}` into the `x`-projection of
`P^A_{IJB}`. -/
theorem aggAssign_mem_projX (W : Warehouse I K J) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : y ∈ partitionSet I J W.capacity) :
    aggAssign W y ∈ Prod.fst '' approxFeasible W :=
  ⟨(aggAssign W y, approxCanonicalDelta W y),
    approxCanonical_mem W hM (mem_partitionSet_iff.mp hy), rfl⟩

private lemma exists_nat_matrix_of_mem_approxFeasible {W : Warehouse I K J}
    {x : ↥(realizedPatterns W) → J → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hx : (x, δ) ∈ approxFeasible W) :
    ∃ n : ↥(realizedPatterns W) → J → ℕ,
      (∀ t j, n t j ≤ (patternOrders W t.1).card ∧ x t j = (n t j : ℝ)) := by
  rw [mem_approxFeasible_iff] at hx
  rcases hx with ⟨_, _, _, hx_nat, _⟩
  choose n hn using hx_nat
  exact ⟨n, hn⟩

private lemma colorOf_pattern_congr
    {W : Warehouse I K J} {n : ↥(realizedPatterns W) → J → ℕ}
    (eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card)
    (eJ : J ≃ Fin (Fintype.card J))
    (P : (t : ↥(realizedPatterns W)) →
      OrderedTuplePartition (patternOrders W t.1).card (Fintype.card J)
        (fun l ↦ n t (eJ.symm l)))
    {t₁ t₂ : ↥(realizedPatterns W)} (ht : t₁ = t₂)
    {i : I} (hi₁ : i ∈ patternOrders W t₁.1) (hi₂ : i ∈ patternOrders W t₂.1) :
    (P t₁).colorOf (eP t₁ ⟨i, hi₁⟩) = (P t₂).colorOf (eP t₂ ⟨i, hi₂⟩) := by
  cases ht
  rfl

private noncomputable def aggFiberInvFun (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hx : (x, δ) ∈ approxFeasible W)
    (n : ↥(realizedPatterns W) → J → ℕ)
    (hn : ∀ t j, x t j = (n t j : ℝ))
    (eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card)
    (eJ : J ≃ Fin (Fintype.card J))
    (P : (t : ↥(realizedPatterns W)) →
      OrderedTuplePartition (patternOrders W t.1).card (Fintype.card J)
        (fun l ↦ n t (eJ.symm l))) :
    { y ∈ partitionSet I J W.capacity | aggAssign W y = x } := by
  classical
  have hpeq1 : ∀ j, ∑ t, x t j = (W.capacity : ℝ) := ((mem_approxFeasible_iff W (x, δ)).mp hx).2.1
  let tOf : I → ↥(realizedPatterns W) :=
    fun i ↦ ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩
  let batch : I → J := fun i ↦
    eJ.symm ((P (tOf i)).colorOf (eP (tOf i) ⟨i, mem_patternOrders_iff.mpr rfl⟩))
  let y : I → J → ℝ := fun i j ↦ if batch i = j then 1 else 0
  have hagg : aggAssign W y = x := by
    ext t j
    rw [hn t j]
    have hsum_y :
        aggAssign W y t j =
          (((patternOrders W t.1).filter fun i ↦ batch i = j).card : ℝ) := by
      calc
        aggAssign W y t j =
            ∑ i ∈ patternOrders W t.1, (if batch i = j then (1 : ℝ) else 0) := rfl
        _ = (((patternOrders W t.1).filter fun i ↦ batch i = j).card : ℝ) := by
          simp [Finset.sum_boole]
    rw [hsum_y]
    congr 1
    have hcard_eq :
        ((patternOrders W t.1).filter fun i ↦ batch i = j).card =
          (Finset.univ.filter fun a : Fin (patternOrders W t.1).card ↦
            (P t).colorOf a = eJ j).card := by
      refine Finset.card_bij
        (fun i hi ↦ eP t ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val ((eP t).injective h))
        (fun a ha ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hti : tOf i = t := Subtype.ext (mem_patternOrders_iff.mp hi.1)
        have hcol := colorOf_pattern_congr eP eJ P hti (mem_patternOrders_iff.mpr rfl) hi.1
        have hbij : eJ.symm ((P t).colorOf (eP t ⟨i, hi.1⟩)) = j := by
          simpa [batch, hcol] using hi.2
        exact eJ.symm_apply_eq.mp hbij
      · rw [Finset.mem_filter] at ha
        let i : I := ((eP t).symm a).1
        have hi_mem : i ∈ patternOrders W t.1 := ((eP t).symm a).2
        have hti : tOf i = t := Subtype.ext (mem_patternOrders_iff.mp hi_mem)
        refine ⟨i, Finset.mem_filter.mpr ⟨hi_mem, ?_⟩, (eP t).apply_symm_apply a⟩
        have hcol := colorOf_pattern_congr eP eJ P hti (mem_patternOrders_iff.mpr rfl) hi_mem
        dsimp [batch]
        rw [hcol]
        have ha_eq : eP t ⟨i, hi_mem⟩ = a := (eP t).apply_symm_apply a
        rw [ha_eq, ha.2, eJ.symm_apply_apply]
    rw [hcard_eq, (P t).card_filter_colorOf (eJ j), eJ.symm_apply_apply]
  have hyPart : y ∈ partitionSet I J W.capacity := by
    rw [mem_partitionSet_iff, isBatchAssign_iff]
    refine ⟨fun i j ↦ by dsimp [y]; split_ifs <;> simp, fun i ↦ by simp [y], fun j ↦ ?_⟩
    calc
      ∑ i : I, y i j = ∑ i ∈ (realizedPatterns W).biUnion (patternOrders W), y i j := by
        rw [biUnion_patternOrders_eq_univ]
      _ = ∑ t ∈ realizedPatterns W, ∑ i ∈ patternOrders W t, y i j := by
        rw [Finset.sum_biUnion]
        intro t₁ _ t₂ _ hne
        exact patternOrders_disjoint W hne
      _ = ∑ t : ↥(realizedPatterns W), aggAssign W y t j := by
        rw [← Finset.sum_coe_sort (realizedPatterns W)]
        rfl
      _ = ∑ t : ↥(realizedPatterns W), x t j := by rw [hagg]
      _ = (W.capacity : ℝ) := hpeq1 j
  exact ⟨y, hyPart, hagg⟩

private noncomputable def aggFiberToFun (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ}
    (n : ↥(realizedPatterns W) → J → ℕ)
    (hn : ∀ t j, x t j = (n t j : ℝ))
    (eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card)
    (eJ : J ≃ Fin (Fintype.card J))
    (y : { y ∈ partitionSet I J W.capacity | aggAssign W y = x })
    (t : ↥(realizedPatterns W)) :
    OrderedTuplePartition (patternOrders W t.1).card (Fintype.card J)
      (fun l ↦ n t (eJ.symm l)) := by
  classical
  let hy := (mem_partitionSet_iff).mp y.2.1
  refine OrderedTuplePartition.ofColorWord (fun a ↦ eJ (hy.batchOf ((eP t).symm a).1))
    (fun l ↦ ?_)
  have hsum_nat :
      ((Finset.univ.filter fun a : Fin (patternOrders W t.1).card ↦
        eJ (hy.batchOf ((eP t).symm a).1) = l).card : ℝ) =
        ((n t (eJ.symm l) : ℕ) : ℝ) := by
    rw [← hn t (eJ.symm l)]
    have hcard_eq :
        (Finset.univ.filter fun a : Fin (patternOrders W t.1).card ↦
          eJ (hy.batchOf ((eP t).symm a).1) = l).card =
        ((patternOrders W t.1).filter fun i ↦ hy.batchOf i = eJ.symm l).card := by
      refine Finset.card_bij
        (fun a _ ↦ ((eP t).symm a).1)
        (fun a ha ↦ ?_)
        (fun a₁ _ a₂ _ h ↦ ?_)
        (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at ha ⊢
        refine ⟨((eP t).symm a).2, ?_⟩
        rw [← ha.2, eJ.symm_apply_apply]
      · exact (eP t).symm.injective (Subtype.ext h)
      · rw [Finset.mem_filter] at hi
        refine ⟨eP t ⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [hi.2]
        · simp
    rw [hcard_eq]
    calc
      (((patternOrders W t.1).filter
          fun i ↦ hy.batchOf i = eJ.symm l).card : ℝ) =
          ∑ i ∈ patternOrders W t.1,
            (if hy.batchOf i = eJ.symm l then (1 : ℝ) else 0) := by
        simp [Finset.sum_boole]
      _ = ∑ i ∈ patternOrders W t.1, y.1 i (eJ.symm l) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hbi : hy.batchOf i = eJ.symm l
        · simp [hbi, hy.batchOf_eq_iff.mp hbi]
        · simp [hbi, hy.eq_zero_of_ne_batchOf (Ne.symm hbi)]
      _ = aggAssign W y.1 t (eJ.symm l) := rfl
      _ = x t (eJ.symm l) := congrFun (congrFun y.2.2 t) (eJ.symm l)
  exact Nat.cast_injective hsum_nat

private lemma aggFiberToFun_colorOf (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ}
    (n : ↥(realizedPatterns W) → J → ℕ)
    (hn : ∀ t j, x t j = (n t j : ℝ))
    (eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card)
    (eJ : J ≃ Fin (Fintype.card J))
    (y : { y ∈ partitionSet I J W.capacity | aggAssign W y = x })
    (t : ↥(realizedPatterns W)) (a : Fin (patternOrders W t.1).card) :
    (aggFiberToFun W n hn eP eJ y t).colorOf a =
      eJ ((mem_partitionSet_iff.mp y.2.1).batchOf ((eP t).symm a).1) := by
  dsimp only [aggFiberToFun]
  exact OrderedTuplePartition.colorOf_ofColorWord _ _ a

private noncomputable def aggFiberEquiv (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hx : (x, δ) ∈ approxFeasible W)
    (n : ↥(realizedPatterns W) → J → ℕ)
    (hn : ∀ t j, x t j = (n t j : ℝ))
    (eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card)
    (eJ : J ≃ Fin (Fintype.card J)) :
    { y ∈ partitionSet I J W.capacity | aggAssign W y = x } ≃
      ((t : ↥(realizedPatterns W)) →
        OrderedTuplePartition (patternOrders W t.1).card (Fintype.card J)
          (fun l ↦ n t (eJ.symm l))) where
  toFun := aggFiberToFun W n hn eP eJ
  invFun := aggFiberInvFun W hx n hn eP eJ
  left_inv y := by
    apply Subtype.ext
    dsimp only [aggFiberInvFun]
    have hy := (mem_partitionSet_iff).mp y.2.1
    ext i j
    have hbatch :
        eJ.symm ((aggFiberToFun W n hn eP eJ y
          ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩).colorOf
            (eP ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩
              ⟨i, mem_patternOrders_iff.mpr rfl⟩)) = hy.batchOf i := by
      rw [aggFiberToFun_colorOf]
      simp
    split_ifs with hbi
    · rw [hbatch] at hbi
      exact (hy.batchOf_eq_iff.mp hbi).symm
    · rw [hbatch] at hbi
      exact (hy.eq_zero_of_ne_batchOf (Ne.symm hbi)).symm
  right_inv P := by
    ext t l a
    dsimp only [aggFiberToFun]
    rw [OrderedTuplePartition.mem_parts_iff, OrderedTuplePartition.colorOf_ofColorWord]
    let i : I := ((eP t).symm a).1
    have hi_mem : i ∈ patternOrders W t.1 := ((eP t).symm a).2
    have hti : (⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩ :
        ↥(realizedPatterns W)) = t := Subtype.ext (mem_patternOrders_iff.mp hi_mem)
    have hyPart := (aggFiberInvFun W hx n hn eP eJ P).2.1
    have hy : IsBatchAssign W.capacity (aggFiberInvFun W hx n hn eP eJ P).1 :=
      mem_partitionSet_iff.mp hyPart
    have hbatch_eq :
        hy.batchOf i =
          eJ.symm ((P ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩).colorOf
            (eP ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩
              ⟨i, mem_patternOrders_iff.mpr rfl⟩)) := by
      rw [hy.batchOf_eq_iff]
      dsimp [aggFiberInvFun]
      simp
    rw [hbatch_eq, eJ.apply_symm_apply,
      colorOf_pattern_congr eP eJ P hti (mem_patternOrders_iff.mpr rfl) hi_mem]
    have ha_eq : eP t ⟨i, hi_mem⟩ = a := (eP t).apply_symm_apply a
    rw [ha_eq]
    exact (P t).colorOf_eq_iff

private lemma aggAssign_aisle_visit_iff {W : Warehouse I K J} {y : I → J → ℝ}
    (hy : y ∈ partitionSet I J W.capacity) (j : J) (b : Fin W.numAisles) :
    (∃ i ∈ ordersInAisle W b, y i j = 1) ↔
      0 < ∑ t : ↥(realizedPatterns W), if b ∈ t.1 then aggAssign W y t j else 0 := by
  rw [sum_ite_mem_aggAssign]
  have hy_raw := ((isBatchAssign_iff W.capacity y).mp (mem_partitionSet_iff.mp hy)).1
  have hnonneg : ∀ i ∈ ordersInAisle W b, 0 ≤ y i j := fun i _ ↦ by
    rcases hy_raw i j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  constructor
  · rintro ⟨i, hi, hi1⟩
    have h1 : (1 : ℝ) ≤ ∑ i' ∈ ordersInAisle W b, y i' j := by
      calc
        (1 : ℝ) = y i j := hi1.symm
        _ ≤ ∑ i' ∈ ordersInAisle W b, y i' j := Finset.single_le_sum hnonneg hi
    linarith
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i ∈ ordersInAisle W b, y i j = 0 := fun i hi ↦
      (hy_raw i j).resolve_right (hnone i hi)
    rw [Finset.sum_eq_zero hzero] at hpos
    exact lt_irrefl 0 hpos

/-- Every feasible point `(x, δ) ∈ P^A_{IJB}` lifts to a feasible batch assignment `y ∈ M_{IJ}`
whose aggregated counts equal `x`, and whose visited aisles match the positive pattern-sum aisles.
-/
theorem exists_lift_of_mem_approxFeasible (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hx : (x, δ) ∈ approxFeasible W) :
    ∃ y ∈ partitionSet I J W.capacity, aggAssign W y = x ∧
      ∀ j b, (∃ i ∈ ordersInAisle W b, y i j = 1) ↔
        0 < ∑ t : ↥(realizedPatterns W), (if b ∈ t.1 then x t j else 0) := by
  obtain ⟨n, hn⟩ := exists_nat_matrix_of_mem_approxFeasible hx
  let eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card :=
    fun t ↦ (Fintype.equivFin (patternOrders W t.1)).trans
      (finCongr (Fintype.card_coe (patternOrders W t.1)))
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hsum : ∀ t : ↥(realizedPatterns W),
      ∑ l : Fin (Fintype.card J), n t (eJ.symm l) = (patternOrders W t.1).card := by
    intro t
    have hreal : (∑ j : J, (n t j : ℝ)) = ((patternOrders W t.1).card : ℝ) := by
      calc
        (∑ j : J, (n t j : ℝ)) = ∑ j : J, x t j := by
          refine Finset.sum_congr rfl fun j _ ↦ (hn t j).2.symm
        _ = ((patternOrders W t.1).card : ℝ) := ((mem_approxFeasible_iff W _).mp hx).1 t
    have hnat : ∑ j : J, n t j = (patternOrders W t.1).card := by
      exact_mod_cast hreal
    calc
      ∑ l : Fin (Fintype.card J), n t (eJ.symm l) = ∑ j : J, n t j :=
        Fintype.sum_equiv eJ.symm _ _ fun _ ↦ rfl
      _ = (patternOrders W t.1).card := hnat
  have hpart : ∀ t : ↥(realizedPatterns W),
      Nonempty (OrderedTuplePartition (patternOrders W t.1).card (Fintype.card J)
        (fun l ↦ n t (eJ.symm l))) :=
    fun t ↦ OrderedTuplePartition.nonempty_iff.mpr (hsum t)
  let equiv := aggFiberEquiv W hx n (fun t j ↦ (hn t j).2) eP eJ
  obtain ⟨y, hyPart, hyAgg⟩ := equiv.symm fun t ↦ (hpart t).some
  refine ⟨y, hyPart, hyAgg, fun j b ↦ ?_⟩
  rw [aggAssign_aisle_visit_iff hyPart j b, hyAgg]

/-- Under `HasSufficientBigM W`, the `x`-projection of `P^A_{IJB}` equals the image of `M_{IJ}`
under `aggAssign W`. -/
theorem projX_approxFeasible (W : Warehouse I K J) (hM : HasSufficientBigM W) :
    Prod.fst '' approxFeasible W = aggAssign W '' partitionSet I J W.capacity := by
  ext x
  refine ⟨?_, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ aggAssign_mem_projX W hM hy⟩
  rintro ⟨⟨_, δ⟩, hp, rfl⟩
  obtain ⟨y, hy, hxy, _⟩ := exists_lift_of_mem_approxFeasible W hp
  exact ⟨y, hy, hxy⟩

/-- Every aggregation fiber `{ y ∈ partitionSet I J W.capacity | aggAssign W y = x }` over a
feasible `(x, δ) ∈ P^A_{IJB}` is finite and has exact cardinality equal to the product of
multinomial coefficients `∏ t, Nat.multinomial Finset.univ (n t)` (at least `1`). -/
theorem card_aggFiber_eq (W : Warehouse I K J)
    {x : ↥(realizedPatterns W) → J → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hx : (x, δ) ∈ approxFeasible W) (n : ↥(realizedPatterns W) → J → ℕ)
    (hn : ∀ t j, x t j = (n t j : ℝ)) :
    { y ∈ partitionSet I J W.capacity | aggAssign W y = x }.Finite ∧
      { y ∈ partitionSet I J W.capacity | aggAssign W y = x }.ncard =
        ∏ t : ↥(realizedPatterns W), Nat.multinomial Finset.univ (n t) ∧
      1 ≤ ∏ t : ↥(realizedPatterns W), Nat.multinomial Finset.univ (n t) := by
  let S : Set (I → J → ℝ) := { y ∈ partitionSet I J W.capacity | aggAssign W y = x }
  have hfin : S.Finite := (finite_partitionSet I J W.capacity).subset fun _ hy ↦ hy.1
  let eP : ∀ t : ↥(realizedPatterns W),
      patternOrders W t.1 ≃ Fin (patternOrders W t.1).card :=
    fun t ↦ (Fintype.equivFin (patternOrders W t.1)).trans
      (finCongr (Fintype.card_coe (patternOrders W t.1)))
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let equiv := aggFiberEquiv W hx n hn eP eJ
  have hsum : ∀ t : ↥(realizedPatterns W),
      ∑ l : Fin (Fintype.card J), n t (eJ.symm l) = (patternOrders W t.1).card := by
    intro t
    have hreal : (∑ j : J, (n t j : ℝ)) = ((patternOrders W t.1).card : ℝ) := by
      calc
        (∑ j : J, (n t j : ℝ)) = ∑ j : J, x t j := by
          refine Finset.sum_congr rfl fun j _ ↦ (hn t j).symm
        _ = ((patternOrders W t.1).card : ℝ) := ((mem_approxFeasible_iff W _).mp hx).1 t
    have hnat : ∑ j : J, n t j = (patternOrders W t.1).card := by
      exact_mod_cast hreal
    calc
      ∑ l : Fin (Fintype.card J), n t (eJ.symm l) = ∑ j : J, n t j :=
        Fintype.sum_equiv eJ.symm _ _ fun _ ↦ rfl
      _ = (patternOrders W t.1).card := hnat
  have hncard : S.ncard = ∏ t : ↥(realizedPatterns W), Nat.multinomial Finset.univ (n t) := by
    rw [← Nat.card_coe_set_eq S, Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [OrderedTuplePartition.card_orderedTuplePartition (hsum t)]
    simp only [Nat.multinomial]
    rw [Fintype.sum_equiv eJ.symm (fun l ↦ n t (eJ.symm l)) (fun j ↦ n t j) fun _ ↦ rfl,
      Fintype.prod_equiv eJ.symm (fun l ↦ Nat.factorial (n t (eJ.symm l)))
        (fun j ↦ Nat.factorial (n t j)) fun _ ↦ rfl]
  have hpos : 1 ≤ ∏ t : ↥(realizedPatterns W), Nat.multinomial Finset.univ (n t) :=
    Finset.one_le_prod fun t _ ↦ Nat.multinomial_pos Finset.univ (n t)
  exact ⟨hfin, hncard, hpos⟩

/-- Whenever `2 ≤ |J|`, `|I| = C * |J|`, and some realized pattern contains at least `2` orders,
the pattern aggregation map `aggAssign W` is not injective on `M_{IJ}`. -/
theorem not_injective_aggAssign_of_two_same_pattern (W : Warehouse I K J)
    (hJ : 2 ≤ Fintype.card J) (hbal : IsBalanced I J W.capacity)
    (hpat : ∃ t ∈ realizedPatterns W, 2 ≤ (patternOrders W t).card) :
    ¬ Set.InjOn (aggAssign W) (partitionSet I J W.capacity) := by
  classical
  obtain ⟨t₀, _, ht₀⟩ := hpat
  obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) ht₀)
  have hJ_gt : 1 < (Finset.univ : Finset J).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨j₁, _, j₂, _, hj_ne⟩ := Finset.one_lt_card.mp hJ_gt
  have hI_ge : 2 ≤ Fintype.card I := by
    calc
      2 ≤ (patternOrders W t₀).card := ht₀
      _ ≤ Fintype.card I := Finset.card_le_univ _
  have hbal_eq : Fintype.card I = W.capacity * Fintype.card J :=
    (isBalanced_iff I J W.capacity).mp hbal
  have hcap_pos : 0 < W.capacity := by
    by_contra h0
    have hc0 : W.capacity = 0 := Nat.eq_zero_of_not_pos h0
    rw [hc0, zero_mul] at hbal_eq
    omega
  have hcard_eq : Fintype.card I = Fintype.card (Fin W.capacity × J) := by
    rw [hbal_eq, Fintype.card_prod, Fintype.card_fin]
  let φ₀ : I ≃ Fin W.capacity × J := Fintype.equivOfCardEq hcard_eq
  let c0 : Fin W.capacity := ⟨0, hcap_pos⟩
  let p₁ : Fin W.capacity × J := (c0, j₁)
  let p₂ : Fin W.capacity × J := (c0, j₂)
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hj_ne (congrArg Prod.snd h)
  let φ₁ : I ≃ Fin W.capacity × J := φ₀.trans (Equiv.swap (φ₀ i₁) p₁)
  have hφ₁_i₁ : φ₁ i₁ = p₁ := by simp [φ₁]
  have hφ₁_i₂_ne : φ₁ i₂ ≠ p₁ := by
    intro h
    exact hi_ne.symm (φ₁.injective (h.trans hφ₁_i₁.symm))
  let φ : I ≃ Fin W.capacity × J := φ₁.trans (Equiv.swap (φ₁ i₂) p₂)
  have hφ_i₁ : φ i₁ = p₁ := by
    dsimp [φ]
    rw [hφ₁_i₁, Equiv.swap_apply_of_ne_of_ne hφ₁_i₂_ne.symm hp_ne]
  have hφ_i₂ : φ i₂ = p₂ := by
    dsimp [φ]
    simp
  let y₁ : I → J → ℝ := fun i j ↦ if (φ i).2 = j then 1 else 0
  have hy₁ : y₁ ∈ partitionSet I J W.capacity := by
    rw [mem_partitionSet_iff, isBatchAssign_iff]
    refine ⟨fun i j ↦ by dsimp [y₁]; split_ifs <;> simp, fun i ↦ by simp [y₁], fun j ↦ ?_⟩
    have hsum : ∑ i : I, (if (φ i).2 = j then (1 : ℝ) else 0) =
        ∑ p : Fin W.capacity × J, (if p.2 = j then (1 : ℝ) else 0) :=
      Fintype.sum_equiv φ _ _ fun _ ↦ rfl
    change ∑ i : I, (if (φ i).2 = j then (1 : ℝ) else 0) = (W.capacity : ℝ)
    rw [hsum, Fintype.sum_prod_type]
    simp
  let y₂ : I → J → ℝ := fun i j ↦ y₁ (Equiv.swap i₁ i₂ i) j
  have hy₂ : y₂ ∈ partitionSet I J W.capacity := by
    rw [mem_partitionSet_iff, isBatchAssign_iff]
    have hy₁_raw := (isBatchAssign_iff W.capacity y₁).mp (mem_partitionSet_iff.mp hy₁)
    refine ⟨fun i j ↦ hy₁_raw.1 _ j, fun i ↦ hy₁_raw.2.1 _, fun j ↦ ?_⟩
    change ∑ i : I, y₁ (Equiv.swap i₁ i₂ i) j = (W.capacity : ℝ)
    rw [Fintype.sum_equiv (Equiv.swap i₁ i₂) (fun i ↦ y₁ (Equiv.swap i₁ i₂ i) j)
      (fun i ↦ y₁ i j) fun _ ↦ rfl]
    exact hy₁_raw.2.2 j
  have hagg : aggAssign W y₁ = aggAssign W y₂ := by
    ext t j
    rw [aggAssign_def, aggAssign_def]
    dsimp only [y₂]
    by_cases ht : t.1 = t₀
    · refine Finset.sum_bij (fun i _ ↦ Equiv.swap i₁ i₂ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_patternOrders_iff] at hi ⊢
        by_cases h1 : i = i₁
        · subst h1
          rw [Equiv.swap_apply_left, ht, ← mem_patternOrders_iff.mp hi₂]
        · by_cases h2 : i = i₂
          · subst h2
            rw [Equiv.swap_apply_right, ht, ← mem_patternOrders_iff.mp hi₁]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hi]
      · intro a₁ _ a₂ _ h
        exact (Equiv.swap i₁ i₂).injective h
      · intro b hb
        refine ⟨Equiv.swap i₁ i₂ b, ?_, by simp⟩
        rw [mem_patternOrders_iff] at hb ⊢
        by_cases h1 : b = i₁
        · subst h1
          rw [Equiv.swap_apply_left, ht, ← mem_patternOrders_iff.mp hi₂]
        · by_cases h2 : b = i₂
          · subst h2
            rw [Equiv.swap_apply_right, ht, ← mem_patternOrders_iff.mp hi₁]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hb]
      · intro i _
        simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne1 : i ≠ i₁ := by
        intro h1
        subst h1
        exact ht ((mem_patternOrders_iff.mp hi).symm.trans (mem_patternOrders_iff.mp hi₁))
      have hne2 : i ≠ i₂ := by
        intro h2
        subst h2
        exact ht ((mem_patternOrders_iff.mp hi).symm.trans (mem_patternOrders_iff.mp hi₂))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hy_ne : y₁ ≠ y₂ := by
    intro heq
    have hval := congrFun (congrFun heq i₁) j₁
    have hy1_1 : y₁ i₁ j₁ = 1 := by simp [y₁, hφ_i₁, p₁]
    have hy2_0 : y₂ i₁ j₁ = 0 := by
      dsimp [y₂]
      rw [Equiv.swap_apply_left]
      simp [y₁, hφ_i₂, p₂, hj_ne.symm]
    rw [hy1_1, hy2_0] at hval
    exact one_ne_zero hval
  intro hinj
  exact hy_ne (hinj hy₁ hy₂ hagg)

/-- If every realized aisle pattern contains at most one order, `aggAssign W` is injective on
`partitionSet I J W.capacity`. -/
theorem injective_aggAssign_of_card_le_one (W : Warehouse I K J)
    (hle : ∀ t ∈ realizedPatterns W, (patternOrders W t).card ≤ 1) :
    Set.InjOn (aggAssign W) (partitionSet I J W.capacity) := by
  intro y₁ _ y₂ _ heq
  ext i j
  let t : ↥(realizedPatterns W) := ⟨aislePattern W i, mem_realizedPatterns_iff.mpr ⟨i, rfl⟩⟩
  have hsingle : patternOrders W t.1 = {i} := by
    have hmem : i ∈ patternOrders W t.1 := mem_patternOrders_iff.mpr rfl
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun i' hi' ↦ Finset.card_le_one.mp (hle t.1 t.2) i' hi' i hmem⟩
  have hagg := congrFun (congrFun heq t) j
  simpa [aggAssign_def, hsingle] using hagg

/-- Weighted batch-aisle traversal cost on the order-partition polytope `M_{IJ}`. -/
noncomputable def batchAisleWeightedCost (W : Warehouse I K J) (w : Fin W.numAisles → ℝ)
    (y : I → J → ℝ) : ℝ :=
  ∑ j : J, ∑ b : Fin W.numAisles,
    w b * (by classical exact if ∃ i ∈ ordersInAisle W b, y i j = 1 then (1 : ℝ) else 0)

/-- Unfolding identity for `batchAisleWeightedCost`. -/
lemma batchAisleWeightedCost_def (W : Warehouse I K J) (w : Fin W.numAisles → ℝ)
    (y : I → J → ℝ) :
    batchAisleWeightedCost W w y =
      ∑ j : J, ∑ b : Fin W.numAisles,
        w b * (by classical exact if ∃ i ∈ ordersInAisle W b, y i j = 1 then (1 : ℝ) else 0) :=
  rfl

/-- Under nonnegative aisle weights `0 ≤ w b`, balanced cardinalities, and sufficient big-`M`
bounds, the infimum of `approxObjWeighted W w` over `P^A_{IJB}` equals the infimum of
`batchAisleWeightedCost W w` over `M_{IJ}`. -/
theorem sInf_approxObjWeighted_eq (W : Warehouse I K J) (w : Fin W.numAisles → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    sInf (approxObjWeighted W w '' approxFeasible W) =
      sInf (batchAisleWeightedCost W w '' partitionSet I J W.capacity) := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_isBatchAssign_of_card_eq ((isBalanced_iff I J W.capacity).mp hbal)
  have hneY : (batchAisleWeightedCost W w '' partitionSet I J W.capacity).Nonempty :=
    ⟨batchAisleWeightedCost W w y₀, y₀, hy₀, rfl⟩
  have hneA : (approxObjWeighted W w '' approxFeasible W).Nonempty := by
    refine ⟨approxObjWeighted W w (aggAssign W y₀, approxCanonicalDelta W y₀),
      (aggAssign W y₀, approxCanonicalDelta W y₀),
      approxCanonical_mem W hM (mem_partitionSet_iff.mp hy₀), rfl⟩
  have hbddA : BddBelow (approxObjWeighted W w '' approxFeasible W) :=
    ((finite_approxFeasible W).image (approxObjWeighted W w)).bddBelow
  have hbddY : BddBelow (batchAisleWeightedCost W w '' partitionSet I J W.capacity) :=
    ((finite_partitionSet I J W.capacity).image (batchAisleWeightedCost W w)).bddBelow
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf hbddA hneY ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(aggAssign W y, approxCanonicalDelta W y),
      approxCanonical_mem W hM (mem_partitionSet_iff.mp hy), ?_⟩
    simp only [approxObjWeighted_def, batchAisleWeightedCost_def, approxCanonicalDelta_def]
  · refine le_csInf hneA ?_
    rintro _ ⟨⟨x, δ⟩, hp, rfl⟩
    obtain ⟨y, hy, _, hvis⟩ := exists_lift_of_mem_approxFeasible W hp
    obtain ⟨_, _, hMle, _, hδ⟩ := (mem_approxFeasible_iff W (x, δ)).mp hp
    dsimp only at hMle hδ
    have hle : batchAisleWeightedCost W w y ≤ approxObjWeighted W w (x, δ) := by
      rw [batchAisleWeightedCost_def, approxObjWeighted_def]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hw b)
      dsimp only
      split_ifs with hex
      · have hpos := (hvis j b).mp hex
        rcases hδ j b with h0 | h1
        · exfalso
          have hM := hMle j b
          rw [h0, mul_zero] at hM
          linarith
        · rw [h1]
      · rcases hδ j b with h0 | h1
        · rw [h0]
        · rw [h1]; exact zero_le_one
    exact (csInf_le hbddY ⟨y, hy, rfl⟩).trans hle

/-- Specialization of `sInf_approxObjWeighted_eq` to the unit-weight objective `approxObjOne`
(AP1). -/
theorem sInf_approxObjOne_eq (W : Warehouse I K J) (hbal : IsBalanced I J W.capacity)
    (hM : HasSufficientBigM W) :
    sInf (approxObjOne W '' approxFeasible W) =
      sInf (batchAisleWeightedCost W (fun _ ↦ 1) '' partitionSet I J W.capacity) := by
  rw [approxObjOne_def]
  exact sInf_approxObjWeighted_eq W (fun _ ↦ 1) (fun _ ↦ zero_le_one) hbal hM

/-- Specialization of `sInf_approxObjWeighted_eq` to the aisle-length-weighted objective
`approxObjTwo` (AP2). -/
theorem sInf_approxObjTwo_eq (W : Warehouse I K J) (hbal : IsBalanced I J W.capacity)
    (hM : HasSufficientBigM W) :
    sInf (approxObjTwo W '' approxFeasible W) =
      sInf (batchAisleWeightedCost W W.aisleLen '' partitionSet I J W.capacity) := by
  rw [approxObjTwo_def]
  exact sInf_approxObjWeighted_eq W W.aisleLen W.aisleLen_nonneg hbal hM

end AggregationAndLifting

/-! ### 4. Dimension Reduction -/

section DimensionReduction

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

private lemma finrank_fun_fun_eq (α β : Type*) [Fintype α] [Fintype β] :
    Module.finrank ℝ (α → β → ℝ) = Fintype.card α * Fintype.card β := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

/-- Ambient real vector-space dimension of `ApproxPoint W`. -/
theorem finrank_approxPoint_eq (W : Warehouse I K J) :
    Module.finrank ℝ (ApproxPoint W) =
      (realizedPatterns W).card * Fintype.card J + W.numAisles * Fintype.card J := by
  change Module.finrank ℝ ((↥(realizedPatterns W) → J → ℝ) × (J → Fin W.numAisles → ℝ)) = _
  rw [Module.finrank_prod, finrank_fun_fun_eq, finrank_fun_fun_eq, Fintype.card_coe,
    Fintype.card_fin, mul_comm (Fintype.card J) W.numAisles]

private lemma finrank_returnPoint_eq (W : Warehouse I K J) :
    Module.finrank ℝ (ReturnPoint I K J W.numAisles) =
      Fintype.card I * Fintype.card J + Fintype.card K * Fintype.card J +
        W.numAisles * Fintype.card J := by
  change Module.finrank ℝ ((I → J → ℝ) × (J → K → ℝ) × (J → Fin W.numAisles → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_prod, finrank_fun_fun_eq, finrank_fun_fun_eq,
    finrank_fun_fun_eq, Fintype.card_fin, mul_comm (Fintype.card J) (Fintype.card K),
    mul_comm (Fintype.card J) W.numAisles, add_assoc]

private lemma finrank_sshapePoint_eq (W : Warehouse I K J) :
    Module.finrank ℝ (SshapePoint I K J W.numAisles) =
      Fintype.card I * Fintype.card J + Fintype.card K * Fintype.card J +
        4 * (W.numAisles * Fintype.card J) := by
  change Module.finrank ℝ
      ((I → J → ℝ) × (J → K → ℝ) × (J → Fin W.numAisles → ℝ) ×
        (J → Fin W.numAisles → ℝ) × (J → Fin W.numAisles → ℝ) ×
        (J → Fin W.numAisles → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, finrank_fun_fun_eq, finrank_fun_fun_eq, finrank_fun_fun_eq,
    Fintype.card_fin, mul_comm (Fintype.card J) (Fintype.card K),
    mul_comm (Fintype.card J) W.numAisles]
  ring

/-- The ambient dimension of `ApproxPoint W` is at most that of `ReturnPoint I K J W.numAisles`.
-/
theorem finrank_approxPoint_le_returnPoint (W : Warehouse I K J) :
    Module.finrank ℝ (ApproxPoint W) ≤ Module.finrank ℝ (ReturnPoint I K J W.numAisles) := by
  rw [finrank_approxPoint_eq, finrank_returnPoint_eq]
  have hcard := Nat.mul_le_mul_right (Fintype.card J) (card_realizedPatterns_le_card_orders W)
  omega

/-- Whenever `0 < |J|` and either `0 < |K|` or `|T| < |I|`, `ApproxPoint W` has strictly smaller
ambient dimension than `ReturnPoint I K J W.numAisles`. -/
theorem finrank_approxPoint_lt_returnPoint (W : Warehouse I K J) (hJ : 0 < Fintype.card J)
    (hred : 0 < Fintype.card K ∨ (realizedPatterns W).card < Fintype.card I) :
    Module.finrank ℝ (ApproxPoint W) < Module.finrank ℝ (ReturnPoint I K J W.numAisles) := by
  rw [finrank_approxPoint_eq, finrank_returnPoint_eq]
  rcases hred with hK | hpat
  · have hcard := Nat.mul_le_mul_right (Fintype.card J) (card_realizedPatterns_le_card_orders W)
    have hKJ : 0 < Fintype.card K * Fintype.card J := Nat.mul_pos hK hJ
    omega
  · have hlt := Nat.mul_lt_mul_of_pos_right hpat hJ
    omega

/-- The ambient dimension of `ApproxPoint W` is at most that of `SshapePoint I K J W.numAisles`.
-/
theorem finrank_approxPoint_le_sshapePoint (W : Warehouse I K J) :
    Module.finrank ℝ (ApproxPoint W) ≤ Module.finrank ℝ (SshapePoint I K J W.numAisles) := by
  rw [finrank_approxPoint_eq, finrank_sshapePoint_eq]
  have hcard := Nat.mul_le_mul_right (Fintype.card J) (card_realizedPatterns_le_card_orders W)
  omega

/-- Whenever `0 < |J|` and either `0 < W.numAisles` or `0 < |K|`, `ApproxPoint W` has strictly
smaller ambient dimension than `SshapePoint I K J W.numAisles`. -/
theorem finrank_approxPoint_lt_sshapePoint (W : Warehouse I K J) (hJ : 0 < Fintype.card J)
    (hred : 0 < W.numAisles ∨ 0 < Fintype.card K) :
    Module.finrank ℝ (ApproxPoint W) < Module.finrank ℝ (SshapePoint I K J W.numAisles) := by
  rw [finrank_approxPoint_eq, finrank_sshapePoint_eq]
  have hcard := Nat.mul_le_mul_right (Fintype.card J) (card_realizedPatterns_le_card_orders W)
  rcases hred with hB | hK
  · have hBJ : 0 < W.numAisles * Fintype.card J := Nat.mul_pos hB hJ
    omega
  · have hKJ : 0 < Fintype.card K * Fintype.card J := Nat.mul_pos hK hJ
    omega

/-- The affine polytope dimension of `approxFeasible W` is at most
`(realizedPatterns W).card * |J| + W.numAisles * |J|`. -/
theorem polytopeDim_approxFeasible_le_finrank (W : Warehouse I K J) :
    polytopeDim (approxFeasible W) ≤
      (realizedPatterns W).card * Fintype.card J + W.numAisles * Fintype.card J :=
  (polytopeDim_le_finrank (approxFeasible W)).trans_eq (finrank_approxPoint_eq W)

/-- Pattern aggregation does not increase the affine polytope dimension of `M_{IJ}`. -/
theorem polytopeDim_aggAssign_le (W : Warehouse I K J) :
    polytopeDim (aggAssign W '' partitionSet I J W.capacity) ≤
      polytopeDim (partitionSet I J W.capacity) :=
  polytopeDim_image_linearMap_le (aggAssignLinearMap W) (partitionSet I J W.capacity)

private lemma returnFeasible_add_returnRay_mem [DecidableEq J] {W : Warehouse I K J}
    {p : ReturnPoint I K J W.numAisles} (hp : p ∈ returnFeasible W)
    (jb : J × Fin W.numAisles) :
    p + (0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ))) ∈ returnFeasible W := by
  rcases p with ⟨y, z, d⟩
  have h0 := (mem_returnFeasible_iff W (y, z, d)).mp hp
  dsimp only at h0
  have hnn : ∀ j' b',
      (0 : ℝ) ≤ (Pi.single jb.1 (Pi.single jb.2 (1 : ℝ)) : J → Fin W.numAisles → ℝ) j' b' := by
    intro j' b'
    by_cases hj : j' = jb.1 <;> by_cases hb : b' = jb.2 <;> simp [hj, hb]
  have hsum : (y, z, d) + (0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ))) =
      (y, z, d + Pi.single jb.1 (Pi.single jb.2 (1 : ℝ))) :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)
  rw [hsum, mem_returnFeasible_iff]
  exact ⟨h0.1, h0.2.1, fun i j' b' ↦ (h0.2.2.1 i j' b').trans (le_add_of_nonneg_right (hnn j' b')),
    h0.2.2.2.1, fun j' b' ↦ add_nonneg (h0.2.2.2.2 j' b') (hnn j' b')⟩

private lemma sum_mul_returnRay_coord [DecidableEq J] (W : Warehouse I K J)
    (c : J × Fin W.numAisles → ℝ) (j : J) (b : Fin W.numAisles) :
    (∑ jb : J × Fin W.numAisles,
      c jb * ((0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ))) :
        ReturnPoint I K J W.numAisles).2.2 j b) = c (j, b) := by
  rw [Finset.sum_eq_single (j, b)]
  · simp
  · rintro ⟨j', b'⟩ _ hne
    have h0 : (Pi.single j' (Pi.single b' (1 : ℝ)) : J → Fin W.numAisles → ℝ) j b = 0 := by
      by_cases hj : j = j'
      · subst hj; simp [show b ≠ b' from fun h ↦ hne (congrArg (j, ·) h.symm)]
      · simp [hj]
    simp [h0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Under balanced cardinalities and sufficient big-`M` bounds, the affine polytope dimension of
`returnFeasible W` is at least `|J| * W.numAisles` due to the unbounded nonnegative rays in `d`.
-/
theorem card_mul_le_polytopeDim_returnFeasible (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    Fintype.card J * W.numAisles ≤ polytopeDim (returnFeasible W) := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_isBatchAssign_of_card_eq ((isBalanced_iff I J W.capacity).mp hbal)
  obtain ⟨p₀, hp₀, _⟩ := (projY_returnFeasible W hM).symm ▸ hy₀
  let u : J × Fin W.numAisles → ReturnPoint I K J W.numAisles :=
    fun jb ↦ (0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ)))
  let S : AffineSubspace ℝ (ReturnPoint I K J W.numAisles) :=
    affineSpan ℝ (convexHull ℝ (returnFeasible W))
  have hu_dir : ∀ jb, u jb ∈ S.direction := fun jb ↦ by
    simpa [S, u, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (returnFeasible_add_returnRay_mem hp₀ jb)))
      (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₀))
  let v : J × Fin W.numAisles → S.direction := fun jb ↦ ⟨u jb, hu_dir jb⟩
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨j, b⟩
    have hval := congrArg (fun x : S.direction ↦ (x : ReturnPoint I K J W.numAisles).2.2 j b) hc
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Prod.snd_zero,
      Pi.zero_apply, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      v] at hval
    rw [sum_mul_returnRay_coord] at hval
    exact hval
  rw [polytopeDim_def]
  simpa [Fintype.card_prod, Fintype.card_fin] using hv_lin.fintype_card_le_finrank

/-- The affine polytope dimension of `approxFeasible W` is at most
`((realizedPatterns W).card - 1) * |J| + W.numAisles * |J|`. -/
theorem polytopeDim_approxFeasible_le_sub (W : Warehouse I K J)
    (hJ : 0 < Fintype.card J) :
    polytopeDim (approxFeasible W) ≤
      ((realizedPatterns W).card - 1) * Fintype.card J + W.numAisles * Fintype.card J := by
  classical
  by_cases hT : (realizedPatterns W).card = 0
  · simpa [hT] using polytopeDim_approxFeasible_le_finrank W
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hT)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hJ
  by_cases hne : (approxFeasible W).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let t₀' : ↥(realizedPatterns W) := ⟨t₀, ht₀⟩
    let E : Finset ↥(realizedPatterns W) := Finset.univ.erase t₀'
    let L : ApproxPoint W →ₗ[ℝ] ((↥E → ℝ) × (J → ℝ)) :=
      { toFun := fun p ↦
          (fun t ↦ ∑ j : J, p.1 t.1 j, fun j ↦ ∑ t : ↥(realizedPatterns W), p.1 t j)
        map_add' := fun p q ↦ Prod.ext (funext fun _ ↦ by simp [Finset.sum_add_distrib])
          (funext fun _ ↦ by simp [Finset.sum_add_distrib])
        map_smul' := fun r p ↦ Prod.ext (funext fun _ ↦ by simp [Finset.mul_sum])
          (funext fun _ ↦ by simp [Finset.mul_sum]) }
    have hsub : approxFeasible W ⊆
        (AffineSubspace.mk' p₀ (LinearMap.ker L) : Set (ApproxPoint W)) := fun p hp ↦ by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
        map_sub, sub_eq_zero]
      have hp1 := (mem_approxFeasible_iff W p).mp hp
      have hp0 := (mem_approxFeasible_iff W p₀).mp hp₀
      exact Prod.ext (funext fun t ↦ (hp1.1 t.1).trans (hp0.1 t.1).symm)
        (funext fun j ↦ (hp1.2.1 j).trans (hp0.2.1 j).symm)
    have hdim_le : polytopeDim (approxFeasible W) ≤ Module.finrank ℝ (LinearMap.ker L) := by
      rw [polytopeDim_def, affineSpan_convexHull]
      have hdir : (affineSpan ℝ (approxFeasible W)).direction ≤ LinearMap.ker L := by
        simpa [AffineSubspace.direction_mk'] using
          AffineSubspace.direction_le (affineSpan_le_of_subset_coe hsub)
      exact Submodule.finrank_mono hdir
    have hsurj : LinearMap.range L = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨r, s⟩
      let rExt : ↥(realizedPatterns W) → ℝ := fun t ↦ if ht : t ∈ E then r ⟨t, ht⟩ else 0
      let x : ↥(realizedPatterns W) → J → ℝ := fun t j ↦
        (if t = t₀' then s j else 0) +
          (if j = j₀ then (if t = t₀' then -(∑ t' ∈ E, rExt t') else rExt t) else 0)
      refine ⟨(x, 0), Prod.ext (funext fun t ↦ ?_) (funext fun j ↦ ?_)⟩
      · have ht_ne : t.1 ≠ t₀' := (Finset.mem_erase.mp t.2).1
        simp [L, x, ht_ne, rExt]
      · have hsum_s : (∑ t : ↥(realizedPatterns W), if t = t₀' then s j else 0) = s j := by simp
        have hsum_r : (∑ t : ↥(realizedPatterns W),
            if j = j₀ then (if t = t₀' then -(∑ t' ∈ E, rExt t') else rExt t) else 0) = 0 := by
          by_cases hj : j = j₀
          · subst hj
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀')]
            have hE : (∑ t ∈ E, if t = t₀' then -(∑ t' ∈ E, rExt t') else rExt t) =
                ∑ t' ∈ E, rExt t' :=
              Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
            change (if t₀' = t₀' then -(∑ t' ∈ E, rExt t') else rExt t₀') +
              ∑ t ∈ E, (if t = t₀' then -(∑ t' ∈ E, rExt t') else rExt t) = 0
            simp [hE]
          · simp [hj]
        change ∑ t : ↥(realizedPatterns W), x t j = s j
        simp only [x, Finset.sum_add_distrib, hsum_s, hsum_r, add_zero]
    have hker := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_approxPoint_eq W] at hker
    have hE_card : E.card = (realizedPatterns W).card - 1 := by
      simp [E]
    rw [hE_card] at hker
    have hmul : ((realizedPatterns W).card - 1) * Fintype.card J + Fintype.card J =
        (realizedPatterns W).card * Fintype.card J := by
      cases hc : (realizedPatterns W).card with
      | zero => exact absurd hc hT
      | succ n => simp [add_mul]
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, polytopeDim_empty]
    exact Nat.zero_le _

/-- Under `2 ≤ |J|`, `0 < W.capacity`, balanced cardinalities, and sufficient big-`M` bounds,
the affine polytope dimension of `returnFeasible W` is at least `|J| * W.numAisles + 1`. -/
theorem card_mul_add_one_le_polytopeDim_returnFeasible (W : Warehouse I K J)
    (hJ : 2 ≤ Fintype.card J) (hcap : 0 < W.capacity)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    Fintype.card J * W.numAisles + 1 ≤ polytopeDim (returnFeasible W) := by
  classical
  have hJ_gt : 1 < (Finset.univ : Finset J).card := by rw [Finset.card_univ]; omega
  obtain ⟨j₀, _, j₁, _, hj_ne⟩ := Finset.one_lt_card.mp hJ_gt
  have hcard_eq : Fintype.card I = Fintype.card (Fin W.capacity × J) := by
    rw [(isBalanced_iff I J W.capacity).mp hbal, Fintype.card_prod, Fintype.card_fin]
  let φ : I ≃ Fin W.capacity × J := Fintype.equivOfCardEq hcard_eq
  let i₀ : I := φ.symm (⟨0, hcap⟩, j₀)
  let i₁ : I := φ.symm (⟨0, hcap⟩, j₁)
  let y₀ : I → J → ℝ := fun i j ↦ if (φ i).2 = j then 1 else 0
  have hy₀ : y₀ ∈ partitionSet I J W.capacity := by
    rw [mem_partitionSet_iff, isBatchAssign_iff]
    refine ⟨fun i j ↦ by dsimp [y₀]; split_ifs <;> simp, fun i ↦ by simp [y₀], fun j ↦ ?_⟩
    change ∑ i : I, (if (φ i).2 = j then (1 : ℝ) else 0) = (W.capacity : ℝ)
    rw [Fintype.sum_equiv φ _ (fun p : Fin W.capacity × J ↦ if p.2 = j then (1 : ℝ) else 0)
      fun _ ↦ rfl, Fintype.sum_prod_type]
    simp
  let y₁ : I → J → ℝ := fun i j ↦ y₀ (Equiv.swap i₀ i₁ i) j
  have hy₁ : y₁ ∈ partitionSet I J W.capacity := by
    have h0 := (isBatchAssign_iff W.capacity y₀).mp (mem_partitionSet_iff.mp hy₀)
    refine mem_partitionSet_iff.mpr ((isBatchAssign_iff _ _).mpr ⟨fun _ _ ↦ h0.1 _ _,
      fun _ ↦ h0.2.1 _, fun j ↦ ?_⟩)
    change ∑ i : I, y₀ (Equiv.swap i₀ i₁ i) j = (W.capacity : ℝ)
    rw [Fintype.sum_equiv (Equiv.swap i₀ i₁) _ (fun i ↦ y₀ i j) fun _ ↦ rfl]
    exact h0.2.2 j
  obtain ⟨p₀, hp₀, hy₀_eq⟩ := (projY_returnFeasible W hM).symm ▸ hy₀
  obtain ⟨p₁, hp₁, hy₁_eq⟩ := (projY_returnFeasible W hM).symm ▸ hy₁
  let u : Option (J × Fin W.numAisles) → ReturnPoint I K J W.numAisles
    | none => p₁ - p₀
    | some jb => (0, 0, Pi.single jb.1 (Pi.single jb.2 (1 : ℝ)))
  let S : AffineSubspace ℝ (ReturnPoint I K J W.numAisles) :=
    affineSpan ℝ (convexHull ℝ (returnFeasible W))
  have hp₀_S : p₀ ∈ S := subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₀)
  have hu_dir : ∀ idx, u idx ∈ S.direction := by
    rintro (_ | jb)
    · simpa [S, u, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₁)) hp₀_S
    · simpa [S, u, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (returnFeasible_add_returnRay_mem hp₀ jb)))
        hp₀_S
  let v : Option (J × Fin W.numAisles) → S.direction := fun idx ↦ ⟨u idx, hu_dir idx⟩
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have hc_none : c none = 0 := by
      have hval := congrArg (fun x : S.direction ↦ (x : ReturnPoint I K J W.numAisles).1 i₀ j₀) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Prod.fst_zero,
        Pi.zero_apply, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        v] at hval
      rw [Fintype.sum_option] at hval
      have hdiff : (u none).1 i₀ j₀ = -1 := by
        have h1 : p₁.1 i₀ j₀ = 0 := by simp [hy₁_eq, y₁, y₀, i₀, i₁, hj_ne.symm]
        have h0 : p₀.1 i₀ j₀ = 1 := by simp [hy₀_eq, y₀, i₀]
        change p₁.1 i₀ j₀ - p₀.1 i₀ j₀ = -1
        rw [h1, h0]; norm_num
      have hrest : ∑ jb : J × Fin W.numAisles, c (some jb) * (u (some jb)).1 i₀ j₀ = 0 :=
        Finset.sum_eq_zero fun jb _ ↦ by simp [u]
      rw [hdiff, hrest, add_zero] at hval
      linarith
    rcases idx with _ | ⟨j, b⟩
    · exact hc_none
    · have hval :=
        congrArg (fun x : S.direction ↦ (x : ReturnPoint I K J W.numAisles).2.2 j b) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Prod.snd_zero,
        Pi.zero_apply, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        v] at hval
      rw [Fintype.sum_option, hc_none, zero_mul, zero_add] at hval
      rw [sum_mul_returnRay_coord W (fun jb ↦ c (some jb)) j b] at hval
      exact hval
  rw [polytopeDim_def]
  simpa [Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin] using hv_lin.fintype_card_le_finrank

/-- When only one aisle pattern is realized (`|T| = 1`), `2 ≤ |J|`, `0 < W.capacity`, and
balanced/big-`M` conditions hold, `approxFeasible W` has strictly smaller affine polytope dimension
than `returnFeasible W`. -/
theorem polytopeDim_approxFeasible_lt_returnFeasible_of_card_patterns_eq_one
    (W : Warehouse I K J) (hT : (realizedPatterns W).card = 1)
    (hJ : 2 ≤ Fintype.card J) (hcap : 0 < W.capacity)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    polytopeDim (approxFeasible W) < polytopeDim (returnFeasible W) := by
  have h1 := polytopeDim_approxFeasible_le_sub W (by omega)
  rw [hT, Nat.sub_self, zero_mul, zero_add] at h1
  have h2 := card_mul_add_one_le_polytopeDim_returnFeasible W hJ hcap hbal hM
  rw [mul_comm (Fintype.card J) W.numAisles] at h2
  omega

end DimensionReduction

/-! ### 5. Concrete Sanity Theorems on `sampleWarehouse` -/

section SampleWarehouseApproximation

private lemma sampleWarehouse_aislePattern_zero_eq_two :
    aislePattern sampleWarehouse 0 = aislePattern sampleWarehouse 2 := by
  have h0 : sampleWarehouse.orderItems 0 = {0, 2} := rfl
  have h2 : sampleWarehouse.orderItems 2 = {0, 1, 3} := rfl
  have ha1 : sampleWarehouse.itemAisle 1 = sampleWarehouse.itemAisle 0 := rfl
  have ha3 : sampleWarehouse.itemAisle 3 = sampleWarehouse.itemAisle 2 := rfl
  rw [aislePattern_def, aislePattern_def, h0, h2]
  ext b
  simp [ha1, ha3]

/-- In `sampleWarehouse`, orders `0` and `2` share the same aisle pattern `{0, 1}`, so the
number of realized patterns is strictly smaller than `4`. -/
theorem card_realizedPatterns_sampleWarehouse_lt :
    (realizedPatterns sampleWarehouse).card < Fintype.card (Fin 4) :=
  (card_realizedPatterns_lt_iff sampleWarehouse).mpr
    ⟨0, 2, by decide, sampleWarehouse_aislePattern_zero_eq_two⟩

/-- `aggAssign sampleWarehouse` is not injective on
`partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity`. -/
theorem sampleWarehouse_aggAssign_not_injective :
    ¬ Set.InjOn (aggAssign sampleWarehouse)
      (partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity) := by
  let t : Finset (Fin sampleWarehouse.numAisles) := aislePattern sampleWarehouse 0
  have ht : t ∈ realizedPatterns sampleWarehouse := mem_realizedPatterns_iff.mpr ⟨0, rfl⟩
  have hsub : ({0, 2} : Finset (Fin 4)) ⊆ patternOrders sampleWarehouse t := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_patternOrders_iff]
    rcases hi with rfl | rfl
    · rfl
    · exact sampleWarehouse_aislePattern_zero_eq_two.symm
  have hcard : 2 ≤ (patternOrders sampleWarehouse t).card := by
    calc
      2 = ({0, 2} : Finset (Fin 4)).card := by decide
      _ ≤ (patternOrders sampleWarehouse t).card := Finset.card_le_card hsub
  exact not_injective_aggAssign_of_two_same_pattern sampleWarehouse
    (by simp) sampleWarehouse_balanced ⟨t, ht, hcard⟩

/-- On `sampleWarehouse`, `ApproxPoint sampleWarehouse` has strictly smaller ambient dimension than
`ReturnPoint (Fin 4) (Fin 5) (Fin 2) sampleWarehouse.numAisles`. -/
theorem sampleWarehouse_finrank_approxPoint_lt_returnPoint :
    Module.finrank ℝ (ApproxPoint sampleWarehouse) <
      Module.finrank ℝ (ReturnPoint (Fin 4) (Fin 5) (Fin 2) sampleWarehouse.numAisles) :=
  finrank_approxPoint_lt_returnPoint sampleWarehouse (by simp)
    (Or.inr card_realizedPatterns_sampleWarehouse_lt)

end SampleWarehouseApproximation

end Papers.arxiv_2206_11464
