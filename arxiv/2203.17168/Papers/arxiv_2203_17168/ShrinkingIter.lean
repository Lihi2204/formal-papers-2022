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

public import Papers.arxiv_2203_17168.Directional
public import Papers.arxiv_2203_17168.Shrinking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated whole-level shrinking and reluctant-distribution analysis (Section 3.2)

This module proves the counterexample showing why the recursive top-down (Saks–Wigderson)
reluctant distribution rather than the flat uniform distribution over all reluctant inputs is
required whenever `n.choose k ≠ n.choose (k - 1)`, and lifts the single-gate shrinking inequality
from `Shrinking.lean` to whole-level shrinking and iterated generalized-cost lower bounds for
`uniformTree` ($F^d_{k,n}$) and `andOrTree` ($F^d_{\wedge,n}$, $F^d_{\vee,n}$).

## Main definitions

* `Papers.arxiv_2203_17168.gammaStep`, `gammaIter`: linear generalized-cost transfer recurrence
  `Γ_{k,n}(α, β)` and its `d`-fold iteration.
* `Papers.arxiv_2203_17168.andOrStep`, `andOrIter`: alternating `Γ_{n,n}` / `Γ_{1,n}` transfer
  recurrence for `n`-ary AND-OR trees.

## Main results

* `Papers.arxiv_2203_17168.expGenCost_shrink_le`: single-gate shrinking inequality
  (`arxiv.tex:578-587`).
* `Papers.arxiv_2203_17168.flatReluctantDist_shrinking_counterexample`: counterexample at
  `n = 2, k = 2, d = 1` showing both `prop:costdiff` and `arxiv.tex:578` fail under the flat
  uniform reluctant distribution.
* `Papers.arxiv_2203_17168.gammaIter_le_zeroErrorComplexity_uniformTree`: generalized-cost lower
  bound for `F^d_{k,n}`.
* `Papers.arxiv_2203_17168.andOrPair_le_zeroErrorComplexity_andOrTree`: exact matching lower
  bound for alternating `n`-ary AND-OR trees `F^d_{∧,n}` and `F^d_{∨,n}`.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Convexity Finset
open scoped BigOperators

/-! ### Proposition 2 (`arxiv.tex:578-587`): single-gate shrinking inequality -/

/-- Fix all off-gate leaves `w ≠ u` of a decision tree over `(T'.expandAt u n k).Leaf` to `σ'`,
yielding a decision tree over the `n` gate leaves `Fin n`. -/
private def restrictToGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) {β : Type*}
    (σ' : T'.Leaf → Bool) :
    DecisionTree (T'.expandAt u n k).Leaf β → DecisionTree (Fin n) β
  | .leaf v => .leaf v
  | .node l t₀ t₁ =>
    match ThresholdTree.expandLeafEquiv T' u n k l with
    | .inl ⟨w, _⟩ =>
      cond (σ' w) (restrictToGate T' u n k σ' t₁) (restrictToGate T' u n k σ' t₀)
    | .inr j =>
      .node j (restrictToGate T' u n k σ' t₀) (restrictToGate T' u n k σ' t₁)

private theorem mem_queries_restrictToGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) {β : Type*}
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) :
    ∀ (t : DecisionTree (T'.expandAt u n k).Leaf β) (j : Fin n),
      j ∈ (restrictToGate T' u n k σ' t).queries y ↔
        ThresholdTree.liftGate T' u n k j ∈ t.queries (ThresholdTree.mergeAssign T' u n k σ' y)
  | .leaf _, _ => by simp [restrictToGate]
  | .node l t₀ t₁, j => by
    set σ := ThresholdTree.mergeAssign T' u n k σ' y
    simp only [restrictToGate, DecisionTree.queries_node]
    cases h : ThresholdTree.expandLeafEquiv T' u n k l with
    | inl p =>
      rcases p with ⟨w, hw⟩
      have hl : l = ThresholdTree.liftOff T' u n k w hw :=
        ThresholdTree.eq_liftOff_of_expandLeafEquiv h
      have hσl : σ l = σ' w := by
        rw [hl]
        exact ThresholdTree.mergeAssign_liftOff T' u n k σ' y w hw
      have hne : ThresholdTree.liftGate T' u n k j ≠ l := by
        intro heq
        have := congrArg (ThresholdTree.expandLeafEquiv T' u n k) heq
        simp [h] at this
      rw [hσl, Finset.mem_insert]
      simp only [hne, false_or]
      cases σ' w with
      | false =>
        simp only [Bool.cond_false]
        exact mem_queries_restrictToGate T' u n k σ' y t₀ j
      | true =>
        simp only [Bool.cond_true]
        exact mem_queries_restrictToGate T' u n k σ' y t₁ j
    | inr i =>
      have hl : l = ThresholdTree.liftGate T' u n k i :=
        ThresholdTree.eq_liftGate_of_expandLeafEquiv h
      have hσl : σ l = y i := by rw [hl]; exact ThresholdTree.mergeAssign_liftGate T' u n k σ' y i
      have heq_ij : j = i ↔ ThresholdTree.liftGate T' u n k j = l := by
        rw [hl]
        constructor
        · intro heq; subst heq; rfl
        · intro heq
          have := congrArg (ThresholdTree.expandLeafEquiv T' u n k) heq
          simpa using this
      rw [hσl]
      simp only [DecisionTree.queries_node, Finset.mem_insert]
      cases y i with
      | false =>
        simp only [Bool.cond_false]
        exact or_congr heq_ij (mem_queries_restrictToGate T' u n k σ' y t₀ j)
      | true =>
        simp only [Bool.cond_true]
        exact or_congr heq_ij (mem_queries_restrictToGate T' u n k σ' y t₁ j)

/-- Swap the `false` and `true` branches at every internal node of a decision tree (corresponding
to bit-complementing the input `y ↦ fun j ↦ !y j`). -/
private def flipBranches {ι β : Type*} : DecisionTree ι β → DecisionTree ι β
  | .leaf v => .leaf v
  | .node j t₀ t₁ => .node j (flipBranches t₁) (flipBranches t₀)

private theorem queries_flipBranches {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (y : ι → Bool) :
    (flipBranches t).queries (fun j ↦ !y j) = t.queries y := by
  induction t with
  | leaf _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [flipBranches, DecisionTree.queries_node]
    cases y j <;> simp [ih₀, ih₁]

private theorem weight_not {n : ℕ} (y : Fin n → Bool) :
    BitString.weight (fun j ↦ !y j) = n - BitString.weight y := by
  have h := BitString.card_filter_eq_false_eq_card_sub_weight y
  rw [Fintype.card_fin] at h
  rw [BitString.weight, ← h]
  congr 1

/-- **Proposition (`arxiv.tex:578-587`)**: if local cost `c = (c₀, c₁)` is uniform `(cV₀, cV₁) ≥ 0`
on the `m + 1` leaves of the expanded gate `u`, `c' = (c'₀, c'₁)` agrees with `c` off `u` and
satisfies
`c'₁ u = k * cV₁ + α * k * cV₀` and `c'₀ u = (m + 1 - k + 1) * cV₀ + β * (m + 1 - k + 1) * cV₁`
for any `α, β` with `0 ≤ minLayerCost α k (m + 1)` and `0 ≤ minLayerCost β (m + 1 - k + 1) (m + 1)`,
then `cost_{μ'}(Q'; c') ≤ cost_μ(Q; c)` under `reluctantDist`. -/
theorem expGenCost_shrink_le {T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (p : StdSimplex ℝ Bool)
    {c₀ c₁ : (T'.expandAt u (m + 1) k).Leaf → ℝ} {c'₀ c'₁ : T'.Leaf → ℝ}
    {cV₀ cV₁ α β : ℝ} (hcV₀ : 0 ≤ cV₀) (hcV₁ : 0 ≤ cV₁)
    (hα : 0 ≤ minLayerCost α k (m + 1))
    (hβ : 0 ≤ minLayerCost β (m + 1 - k + 1) (m + 1))
    (hoff₀ : ∀ (w : T'.Leaf) (hw : w ≠ u), c'₀ w = c₀ (ThresholdTree.liftOff T' u (m + 1) k w hw))
    (hoff₁ : ∀ (w : T'.Leaf) (hw : w ≠ u), c'₁ w = c₁ (ThresholdTree.liftOff T' u (m + 1) k w hw))
    (hgate₀ : ∀ j : Fin (m + 1), c₀ (ThresholdTree.liftGate T' u (m + 1) k j) = cV₀)
    (hgate₁ : ∀ j : Fin (m + 1), c₁ (ThresholdTree.liftGate T' u (m + 1) k j) = cV₁)
    (hu₁ : c'₁ u = (k : ℝ) * cV₁ + α * (k : ℝ) * cV₀)
    (hu₀ : c'₀ u = ((m + 1 - k + 1 : ℕ) : ℝ) * cV₀ + β * ((m + 1 - k + 1 : ℕ) : ℝ) * cV₁)
    (Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf Bool) :
    expGenCost (shrinkRandTree T' u m k hk1 hkm Q) (localCost c'₀ c'₁) (T'.reluctantDist hT' p) ≤
      expGenCost Q (localCost c₀ c₁)
        ((T'.expandAt u (m + 1) k).reluctantDist
          (ThresholdTree.valid_expandAt hT' u hk1 hkm) p) := by
  classical
  rw [expGenCost_shrinkRandTree hT' u hk1 hkm p c'₀ c'₁ Q]
  have hT := ThresholdTree.valid_expandAt hT' u hk1 hkm
  let μ := (T'.expandAt u (m + 1) k).reluctantDist hT p
  -- It suffices to show `0 ≤ expGenCost Q (c - ψ) μ`
  suffices hdiff : 0 ≤ expGenCost Q
      (fun σ l ↦ localCost c₀ c₁ σ l - shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ l) μ by
    have hlin := expGenCost_sub Q (localCost c₀ c₁) (shrinkCostFn T' u (m + 1) k c'₀ c'₁) μ
    linarith
  rw [expGenCost_eq_sum_trees_fin]
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (Q.weights_nonneg t) ?_
  -- Partition `σ` by `projectAssign σ = σ'`
  let δ : CostFunction (T'.expandAt u (m + 1) k).Leaf :=
    fun σ l ↦ localCost c₀ c₁ σ l - shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ l
  change 0 ≤ ∑ σ : (T'.expandAt u (m + 1) k).Leaf → Bool, μ.weights σ * detGenCost t δ σ
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := ThresholdTree.projectAssign T' u (m + 1) k) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_nonneg fun σ' _ ↦ ?_
  -- Rewrite the fiber sum as a sum over `y ∈ weightLayer (m + 1) r`
  have hfib :
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ ThresholdTree.projectAssign T' u (m + 1) k σ = σ'),
        μ.weights σ * detGenCost t δ σ =
      (T'.reluctantDist hT' p).weights σ' *
        ((((m + 1).choose (if σ' u then k else k - 1) : ℝ))⁻¹ *
          ∑ y ∈ BitString.weightLayer (m + 1) (if σ' u then k else k - 1),
            detGenCost t δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)) := by
    have hsub :
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ ThresholdTree.projectAssign T' u (m + 1) k σ = σ'),
          μ.weights σ * detGenCost t δ σ =
        ∑ y ∈ BitString.weightLayer (m + 1) (if σ' u then k else k - 1),
          μ.weights (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) *
            detGenCost t δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := by
      symm
      refine Finset.sum_bij_ne_zero (fun y _ _ ↦ ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
        ?_ ?_ ?_ ?_
      · intro y hy _
        rw [BitString.mem_weightLayer] at hy
        have hthr : Cslib.threshold (m + 1) k y = σ' u := by
          cases hbu : σ' u with
          | true =>
            simp only [hbu, ↓reduceIte] at hy
            rw [Cslib.threshold_eq_true_iff]; omega
          | false =>
            simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hy
            rw [Bool.eq_false_iff, ne_eq, Cslib.threshold_eq_true_iff]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ThresholdTree.projectAssign_mergeAssign T' u (m + 1) k σ' y hthr⟩
      · intro y₁ _ _ y₂ _ _ heq
        have := congrArg (ThresholdTree.gateBits T' u (m + 1) k) heq
        simpa [ThresholdTree.gateBits_mergeAssign] using this
      · intro σ hσ hne
        have hproj : ThresholdTree.projectAssign T' u (m + 1) k σ = σ' :=
          (Finset.mem_filter.mp hσ).2
        have hgv : ThresholdTree.gateVal T' u (m + 1) k σ = σ' u := by
          have := congrFun hproj u
          simpa using this
        have hwt_ne : μ.weights σ ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
        have hlayer : ThresholdTree.gateBits T' u (m + 1) k σ ∈
            BitString.weightLayer (m + 1) (if σ' u then k else k - 1) := by
          rw [BitString.mem_weightLayer]
          by_contra hnw
          apply hwt_ne
          simp only [μ, ThresholdTree.weights_reluctantDist,
            ThresholdTree.reluctantWeight_expandAt hT' u hk1 hkm, hgv, hnw, ↓reduceIte, mul_zero,
            add_zero]
        refine ⟨ThresholdTree.gateBits T' u (m + 1) k σ, hlayer, ?_, ?_⟩
        · rw [← hproj, ThresholdTree.mergeAssign_projectAssign_gateBits]; exact hne
        · rw [← hproj, ThresholdTree.mergeAssign_projectAssign_gateBits]
      · intro _ _ _; rfl
    rw [hsub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [BitString.mem_weightLayer] at hy
    rw [ThresholdTree.weights_reluctantDist_expandAt_merge hT' u hk1 hkm p σ' y hy]
    ring
  rw [hfib]
  refine mul_nonneg ((T'.reluctantDist hT' p).weights_nonneg σ') ?_
  -- Pointwise value of `detGenCost t δ (mergeAssign σ' y)` vanishes off-gate and equals
  -- `cV₀ * detGenCost (restrictToGate σ' t) c_α y` (if `σ' u = true`) or
  -- `cV₁ * detGenCost (flipBranches (restrictToGate σ' t)) c_β (!y)` (if `σ' u = false`)
  have hδ_off (y : Fin (m + 1) → Bool) (w : T'.Leaf) (hw : w ≠ u) :
      δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
        (ThresholdTree.liftOff T' u (m + 1) k w hw) = 0 := by
    simp only [δ, localCost_apply, shrinkCostFn_liftOff, ThresholdTree.mergeAssign_liftOff]
    cases σ' w <;> simp [hoff₀ w hw, hoff₁ w hw]
  cases hbu : σ' u with
  | true =>
    simp only [↓reduceIte]
    have hpt (y : Fin (m + 1) → Bool) (hy : y ∈ BitString.weightLayer (m + 1) k) :
        detGenCost t δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) =
          cV₀ * detGenCost (restrictToGate T' u (m + 1) k σ' t) (layerCostFn α (m + 1)) y := by
      rw [BitString.mem_weightLayer] at hy
      have hgv : ThresholdTree.gateVal T' u (m + 1) k
          (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) = true := by
        simp only [ThresholdTree.gateVal_mergeAssign, Cslib.threshold_eq_true_iff]
        omega
      rw [detGenCost_eq_sum, detGenCost_eq_sum, Finset.mul_sum]
      have hL :
          ∑ l ∈ t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y),
            δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) l =
          ∑ l : (T'.expandAt u (m + 1) k).Leaf,
            if l ∈ t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) then
              δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) l else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hR :
          ∑ j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y,
            cV₀ * layerCostFn α (m + 1) y j =
          ∑ j : Fin (m + 1),
            if j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y then
              cV₀ * layerCostFn α (m + 1) y j else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hL, hR, ← Equiv.sum_comp (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm,
        Fintype.sum_sum_type]
      have hoff0 :
          ∑ w : { w : T'.Leaf // w ≠ u },
            (if (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inl w) ∈
                t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) then
              δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
                ((ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inl w))
            else 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          change (if ThresholdTree.liftOff T' u (m + 1) k w.1 w.2 ∈ _ then
            δ _ (ThresholdTree.liftOff T' u (m + 1) k w.1 w.2) else 0) = 0
          simp [hδ_off y w.1 w.2]
      rw [hoff0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem_iff := mem_queries_restrictToGate T' u (m + 1) k σ' y t j
      by_cases hmem : j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y
      · have hmem' : (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inr j) ∈
            t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := hmem_iff.mp hmem
        simp only [hmem, hmem', ↓reduceIte]
        change δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
            (ThresholdTree.liftGate T' u (m + 1) k j) = cV₀ * layerCostFn α (m + 1) y j
        simp only [δ, localCost_apply, shrinkCostFn_liftGate,
          ThresholdTree.mergeAssign_liftGate, hgv, layerCostFn_apply]
        cases y j with
        | false => simp [hgate₀ j]
        | true =>
          simp only [Bool.cond_true, ↓reduceIte, hgate₁ j, hu₁]
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          field_simp [hk0]
          ring
      · have hmem' : (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inr j) ∉
            t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := mt hmem_iff.mpr hmem
        simp only [hmem, hmem', ↓reduceIte]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← mul_assoc,
      mul_comm (((m + 1).choose k : ℝ))⁻¹, mul_assoc,
      ← layerTreeCost_eq_sum k (m + 1) hkm α (restrictToGate T' u (m + 1) k σ' t)]
    refine mul_nonneg hcV₀ ?_
    have hge := min_zero_minLayerCost_le_layerTreeCost α hkm (restrictToGate T' u (m + 1) k σ' t)
    rwa [min_eq_left hα] at hge
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpt (y : Fin (m + 1) → Bool) (hy : y ∈ BitString.weightLayer (m + 1) (k - 1)) :
        detGenCost t δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) =
          cV₁ * detGenCost (flipBranches (restrictToGate T' u (m + 1) k σ' t))
            (layerCostFn β (m + 1)) (fun j ↦ !y j) := by
      rw [BitString.mem_weightLayer] at hy
      have hgv : ThresholdTree.gateVal T' u (m + 1) k
          (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) = false := by
        simp only [ThresholdTree.gateVal_mergeAssign, Bool.eq_false_iff,
          ne_eq, Cslib.threshold_eq_true_iff]
        omega
      rw [detGenCost_eq_sum, detGenCost_eq_sum, queries_flipBranches, Finset.mul_sum]
      have hL :
          ∑ l ∈ t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y),
            δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) l =
          ∑ l : (T'.expandAt u (m + 1) k).Leaf,
            if l ∈ t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) then
              δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) l else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hR :
          ∑ j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y,
            cV₁ * layerCostFn β (m + 1) (fun j ↦ !y j) j =
          ∑ j : Fin (m + 1),
            if j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y then
              cV₁ * layerCostFn β (m + 1) (fun j ↦ !y j) j else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hL, hR, ← Equiv.sum_comp (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm,
        Fintype.sum_sum_type]
      have hoff0 :
          ∑ w : { w : T'.Leaf // w ≠ u },
            (if (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inl w) ∈
                t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) then
              δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
                ((ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inl w))
            else 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          change (if ThresholdTree.liftOff T' u (m + 1) k w.1 w.2 ∈ _ then
            δ _ (ThresholdTree.liftOff T' u (m + 1) k w.1 w.2) else 0) = 0
          simp [hδ_off y w.1 w.2]
      rw [hoff0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem_iff := mem_queries_restrictToGate T' u (m + 1) k σ' y t j
      by_cases hmem : j ∈ (restrictToGate T' u (m + 1) k σ' t).queries y
      · have hmem' : (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inr j) ∈
            t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := hmem_iff.mp hmem
        simp only [hmem, hmem', ↓reduceIte]
        change δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
            (ThresholdTree.liftGate T' u (m + 1) k j) =
          cV₁ * layerCostFn β (m + 1) (fun j ↦ !y j) j
        simp only [δ, localCost_apply, shrinkCostFn_liftGate,
          ThresholdTree.mergeAssign_liftGate, hgv, layerCostFn_apply]
        cases y j with
        | true => simp [hgate₁ j]
        | false =>
          simp only [Bool.cond_false, Bool.not_false, Bool.cond_true, Bool.false_eq_true,
            ↓reduceIte, hgate₀ j, hu₀]
          have hd0 : ((m + 1 - k + 1 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : m + 1 - k + 1 ≠ 0)
          field_simp [hd0]
          ring
      · have hmem' : (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm (Sum.inr j) ∉
            t.queries (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := mt hmem_iff.mpr hmem
        simp only [hmem, hmem', ↓reduceIte]
    -- Reindex `y ∈ weightLayer (m + 1) (k - 1)` to `ȳ ∈ weightLayer (m + 1) (m + 1 - k + 1)`
    have hsum_not :
        ∑ y ∈ BitString.weightLayer (m + 1) (k - 1),
          detGenCost t δ (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) =
        cV₁ * ∑ z ∈ BitString.weightLayer (m + 1) (m + 1 - k + 1),
          detGenCost (flipBranches (restrictToGate T' u (m + 1) k σ' t))
            (layerCostFn β (m + 1)) z := by
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun y _ j ↦ !y j) ?_ ?_ ?_ ?_
      · intro y hy
        rw [BitString.mem_weightLayer] at hy ⊢
        rw [weight_not, hy]; omega
      · intro y₁ _ y₂ _ heq
        funext j
        have := congrFun heq j
        simpa using this
      · intro z hz
        rw [BitString.mem_weightLayer] at hz
        refine ⟨fun j ↦ !z j, ?_, by funext j; simp⟩
        rw [BitString.mem_weightLayer, weight_not, hz]; omega
      · intro _ _; rfl
    have hch_symm : (m + 1).choose (k - 1) = (m + 1).choose (m + 1 - k + 1) := by
      have h1 := Nat.choose_symm (n := m + 1) (k := k - 1) (by omega)
      have h2 : m + 1 - (k - 1) = m + 1 - k + 1 := by omega
      rw [← h2, h1]
    rw [hsum_not, hch_symm, ← mul_assoc, mul_comm (((m + 1).choose (m + 1 - k + 1) : ℝ))⁻¹,
      mul_assoc, ← layerTreeCost_eq_sum (m + 1 - k + 1) (m + 1) (by omega) β
        (flipBranches (restrictToGate T' u (m + 1) k σ' t))]
    refine mul_nonneg hcV₁ ?_
    have hge := min_zero_minLayerCost_le_layerTreeCost β (by omega : m + 1 - k + 1 ≤ m + 1)
      (flipBranches (restrictToGate T' u (m + 1) k σ' t))
    rwa [min_eq_left hβ] at hge

/-! ### Counterexample for the flat uniform reluctant distribution (`arxiv.tex:349, 507, 578`) -/

/-- Validity of the trivial single-leaf tree `.leaf`. -/
theorem valid_leaf : ThresholdTree.leaf.Valid := trivial

/-- **Counterexample for flat uniform reluctant distributions (`arxiv.tex:349-350, 507-518, 578`)**:
for a single 2-input AND gate (`T' = .leaf`, `u = ()`, `n = 2, k = 2`, `Q` = standard 2-input AND
decision tree) with unit local cost `c = (1, 1)` and `c' = (3/2, 2)` (from `P(2, 2) = 0`,
`P(1, 2) = 1/2`), under the flat uniform reluctant distribution `flatReluctantDist` we have
`cost_{μ_flat}(Q; c) = 5 / 3 < 7 / 4 = cost_{μ'_flat}(Q'; c')`, refuting both
Proposition `prop:costdiff` (`cost_{μ'}(Q'; c') = cost_μ(Q; ψ)`) and Proposition (`arxiv.tex:578`).
-/
theorem flatReluctantDist_shrinking_counterexample :
    let u0 : ThresholdTree.leaf.Leaf := ()
    let T : ThresholdTree := ThresholdTree.leaf.expandAt u0 2 2
    let hT : T.Valid := ThresholdTree.valid_expandAt valid_leaf u0 (by omega) le_rfl
    let l0 : T.Leaf := ThresholdTree.liftGate .leaf u0 2 2 0
    let l1 : T.Leaf := ThresholdTree.liftGate .leaf u0 2 2 1
    let Qdet : DecisionTree T.Leaf Bool :=
      .node l0 (.leaf false) (.node l1 (.leaf false) (.leaf true))
    let Q : RandomizedDecisionTree T.Leaf Bool := StdSimplex.single Qdet
    let Q' := shrinkRandTree .leaf u0 1 2 (by omega) le_rfl Q
    let c₀ : T.Leaf → ℝ := fun _ ↦ 1
    let c₁ : T.Leaf → ℝ := fun _ ↦ 1
    let c'₀ : ThresholdTree.leaf.Leaf → ℝ := fun _ ↦ 3 / 2
    let c'₁ : ThresholdTree.leaf.Leaf → ℝ := fun _ ↦ 2
    Q.Computes 0 T.eval ∧
      expGenCost Q (localCost c₀ c₁) (T.flatReluctantDist hT) = 5 / 3 ∧
      expGenCost Q' (localCost c'₀ c'₁) (ThresholdTree.leaf.flatReluctantDist valid_leaf) = 7 / 4 ∧
      expGenCost Q (shrinkCostFn .leaf u0 2 2 c'₀ c'₁) (T.flatReluctantDist hT) = 5 / 3 ∧
      expGenCost Q (localCost c₀ c₁) (T.flatReluctantDist hT) <
        expGenCost Q' (localCost c'₀ c'₁) (ThresholdTree.leaf.flatReluctantDist valid_leaf) := by
  intro u0 T hT l0 l1 Qdet Q Q' c₀ c₁ c'₀ c'₁
  have hl0_ne_l1 : l0 ≠ l1 := by
    intro heq
    have := congrArg (ThresholdTree.expandLeafEquiv .leaf u0 2 2) heq
    simp [l0, l1] at this
  have hleaf_eq : ∀ l : T.Leaf, l = l0 ∨ l = l1 := by
    intro l
    cases h : ThresholdTree.expandLeafEquiv .leaf u0 2 2 l with
    | inl p =>
      rcases p with ⟨⟨⟩, hp⟩
      exact (hp rfl).elim
    | inr j =>
      fin_cases j
      · exact Or.inl (ThresholdTree.eq_liftGate_of_expandLeafEquiv h)
      · exact Or.inr (ThresholdTree.eq_liftGate_of_expandLeafEquiv h)
  -- Equivalence `T.Leaf → Bool ≃ Bool × Bool` via `(σ l0, σ l1)`
  let eAssign : (T.Leaf → Bool) ≃ Bool × Bool :=
    { toFun := fun σ ↦ (σ l0, σ l1)
      invFun := fun p l ↦ match ThresholdTree.expandLeafEquiv .leaf u0 2 2 l with
        | .inl q => (q.2 (by rcases q.1 with ⟨⟩; rfl)).elim
        | .inr j => if j = 0 then p.1 else p.2
      left_inv := fun σ ↦ funext fun l ↦ by
        rcases hleaf_eq l with rfl | rfl <;> simp [l0, l1]
      right_inv := fun ⟨a, b⟩ ↦ by simp [l0, l1] }
  have hwt (σ : T.Leaf → Bool) :
      BitString.weight (ThresholdTree.gateBits .leaf u0 2 2 σ) =
        (σ l0).toNat + (σ l1).toNat := by
    rw [BitString.weight]
    have hcard :
        (Finset.univ.filter fun j : Fin 2 ↦
            ThresholdTree.gateBits .leaf u0 2 2 σ j = true).card =
          (if σ l0 = true then 1 else 0) + (if σ l1 = true then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]
      rfl
    rw [hcard]
    cases σ l0 <;> cases σ l1 <;> decide
  have heval_T (σ : T.Leaf → Bool) : T.eval σ = (σ l0 && σ l1) := by
    dsimp only [T]
    rw [ThresholdTree.eval_expandAt, ThresholdTree.eval_leaf]
    have hpu : ThresholdTree.projectAssign .leaf u0 2 2 σ u0 =
        ThresholdTree.gateVal .leaf u0 2 2 σ :=
      ThresholdTree.projectAssign_self .leaf u0 2 2 σ
    change ThresholdTree.projectAssign .leaf u0 2 2 σ u0 = (σ l0 && σ l1)
    rw [hpu, ThresholdTree.gateVal_eq_threshold, Cslib.threshold, hwt σ]
    cases σ l0 <;> cases σ l1 <;> decide
  have hQcomp : Q.Computes 0 T.eval := by
    refine RandomizedDecisionTree.computes_single (fun σ ↦ ?_) le_rfl
    rw [heval_T]
    dsimp only [Qdet, DecisionTree.eval]
    cases σ l0 <;> cases σ l1 <;> rfl
  have hrel (σ : T.Leaf → Bool) : T.IsReluctant σ ↔ (σ l0 = true ∨ σ l1 = true) := by
    have hrel_u : T.IsReluctant σ ↔ ∃ l : T.Leaf, σ l = true := by
      change (BitString.weight (fun j : Fin 2 ↦ ThresholdTree.leaf.eval fun l ↦ σ ⟨j, l⟩) = 2 ∨
          BitString.weight (fun j : Fin 2 ↦ ThresholdTree.leaf.eval fun l ↦ σ ⟨j, l⟩) = 1) ∧
        (∀ _ : Fin 2, True) ↔ ∃ l : (ThresholdTree.unitGate 2 2).Leaf, σ l = true
      simp only [ThresholdTree.eval_leaf, BitString.weight, Finset.card_filter, Fin.sum_univ_two]
      constructor
      · intro h
        by_cases h0 : σ ⟨0, ()⟩ = true
        · exact ⟨⟨0, ()⟩, h0⟩
        · by_cases h1 : σ ⟨1, ()⟩ = true
          · exact ⟨⟨1, ()⟩, h1⟩
          · simp [h0, h1] at h
      · rintro ⟨⟨j, ⟨⟩⟩, hj⟩
        fin_cases j
        · have hj' : σ ⟨0, ()⟩ = true := hj
          cases σ ⟨1, ()⟩ <;> simp [hj']
        · have hj' : σ ⟨1, ()⟩ = true := hj
          cases σ ⟨0, ()⟩ <;> simp [hj']
    rw [hrel_u]
    constructor
    · rintro ⟨l, hl⟩
      rcases hleaf_eq l with rfl | rfl
      · exact Or.inl hl
      · exact Or.inr hl
    · rintro (h | h)
      · exact ⟨l0, h⟩
      · exact ⟨l1, h⟩
  have hcard_rel : (Finset.univ.filter T.IsReluctant).card = 3 := by
    have hbij : (Finset.univ.filter T.IsReluctant).card =
        (Finset.univ.filter fun p : Bool × Bool ↦ p.1 = true ∨ p.2 = true).card := by
      refine Finset.card_bij (fun σ _ ↦ eAssign σ) ?_ ?_ ?_
      · intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        exact ⟨Finset.mem_univ _, (hrel σ).mp hσ.2⟩
      · intro σ₁ _ σ₂ _ heq; exact eAssign.injective heq
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨eAssign.symm p, ?_, eAssign.apply_symm_apply p⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hrel _).mpr ?_⟩
        have h0 : eAssign (eAssign.symm p) = p := eAssign.apply_symm_apply p
        have hp1 : eAssign.symm p l0 = p.1 := congrArg Prod.fst h0
        have hp2 : eAssign.symm p l1 = p.2 := congrArg Prod.snd h0
        rw [hp1, hp2]; exact hp.2
    rw [hbij]; decide
  have hcost_Q : expGenCost Q (localCost c₀ c₁) (T.flatReluctantDist hT) = 5 / 3 := by
    dsimp only [Q]
    rw [expGenCost_eq_sum_trees_fin, StdSimplex.weights_single, Finsupp.sum_single_index (by simp),
      one_mul]
    rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hterm (a b : Bool) :
        (T.flatReluctantDist hT).weights (eAssign.symm (a, b)) *
          detGenCost Qdet (localCost c₀ c₁) (eAssign.symm (a, b)) =
        if a = true ∨ b = true then (3 : ℝ)⁻¹ * (if a then 2 else 1) else 0 := by
      rw [ThresholdTree.weights_flatReluctantDist, hcard_rel, detGenCost_eq_sum]
      have h0 : eAssign.symm (a, b) l0 = a := by simp [eAssign, l0]
      have h1 : eAssign.symm (a, b) l1 = b := by simp [eAssign, l1]
      have hrel' : T.IsReluctant (eAssign.symm (a, b)) ↔ a = true ∨ b = true := by
        rw [hrel, h0, h1]
      simp only [hrel', Qdet, DecisionTree.queries_node, h0]
      cases a <;> cases b <;>
        simp [h1, hl0_ne_l1, localCost_apply, c₀, c₁]
    simp only [hterm]
    norm_num
  have hcost_Qψ :
      expGenCost Q (shrinkCostFn .leaf u0 2 2 c'₀ c'₁) (T.flatReluctantDist hT) = 5 / 3 := by
    dsimp only [Q]
    rw [expGenCost_eq_sum_trees_fin, StdSimplex.weights_single, Finsupp.sum_single_index (by simp),
      one_mul]
    rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hterm (a b : Bool) :
        (T.flatReluctantDist hT).weights (eAssign.symm (a, b)) *
          detGenCost Qdet (shrinkCostFn .leaf u0 2 2 c'₀ c'₁) (eAssign.symm (a, b)) =
        if a = true ∨ b = true then
          (3 : ℝ)⁻¹ * (if a = true ∧ b = true then 2 else 3 / 2)
        else 0 := by
      rw [ThresholdTree.weights_flatReluctantDist, hcard_rel, detGenCost_eq_sum]
      have h0 : eAssign.symm (a, b) l0 = a := by simp [eAssign, l0]
      have h1 : eAssign.symm (a, b) l1 = b := by simp [eAssign, l1]
      have h0' : eAssign.symm (a, b) (ThresholdTree.liftGate .leaf u0 2 2 0) = a := h0
      have h1' : eAssign.symm (a, b) (ThresholdTree.liftGate .leaf u0 2 2 1) = b := h1
      have hrel' : T.IsReluctant (eAssign.symm (a, b)) ↔ a = true ∨ b = true := by
        rw [hrel, h0, h1]
      have hgv : ThresholdTree.gateVal .leaf u0 2 2 (eAssign.symm (a, b)) = (a && b) := by
        rw [ThresholdTree.gateVal_eq_threshold, Cslib.threshold, hwt, h0, h1]
        cases a <;> cases b <;> decide
      simp only [hrel', Qdet, DecisionTree.queries_node, h0]
      cases a <;> cases b <;>
        simp [h0', h1', hl0_ne_l1, shrinkCostFn_liftGate, hgv, l0, l1, c'₀, c'₁]
      norm_num
    simp only [hterm]
    norm_num
  have hcost_Q' :
      expGenCost Q' (localCost c'₀ c'₁) (ThresholdTree.leaf.flatReluctantDist valid_leaf) =
        7 / 4 := by
    -- On `.leaf`, `flatReluctantDist` equals `reluctantDist` with fair coin `(1/2, 1/2)`.
    let pHalf : StdSimplex ℝ Bool :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ)
        nonneg := fun _ ↦ by norm_num
        total := by rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simp }
    have hflat_eq :
        ThresholdTree.leaf.flatReluctantDist valid_leaf =
          ThresholdTree.leaf.reluctantDist valid_leaf pHalf := by
      apply StdSimplex.ext
      ext σ'
      rw [ThresholdTree.weights_flatReluctantDist, ThresholdTree.weights_reluctantDist]
      have hrelT' : ThresholdTree.leaf.IsReluctant σ' := trivial
      have hcardT' : (Finset.univ.filter ThresholdTree.leaf.IsReluctant).card = 2 := by
        have hfilt : Finset.univ.filter ThresholdTree.leaf.IsReluctant = Finset.univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact trivial
        have hleafcard : Fintype.card ThresholdTree.leaf.Leaf = 1 := by
          change Fintype.card Unit = 1
          simp
        rw [hfilt, Finset.card_univ, Fintype.card_fun, hleafcard, Fintype.card_bool]
        norm_num
      simp only [hrelT', ↓reduceIte, hcardT']
      cases hσ : σ' u0 <;> simp [pHalf, hσ, u0]
    dsimp only [Q', Q]
    rw [hflat_eq, expGenCost_shrinkRandTree valid_leaf u0 (by omega) le_rfl pHalf c'₀ c'₁]
    rw [expGenCost_eq_sum_trees_fin, StdSimplex.weights_single, Finsupp.sum_single_index (by simp),
      one_mul]
    rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hterm (a b : Bool) :
        (T.reluctantDist hT pHalf).weights (eAssign.symm (a, b)) *
          detGenCost Qdet (shrinkCostFn .leaf u0 2 2 c'₀ c'₁) (eAssign.symm (a, b)) =
        if a = true ∧ b = true then 1
        else if a = true ∨ b = true then 3 / 8
        else 0 := by
      have h0 : eAssign.symm (a, b) l0 = a := by simp [eAssign, l0]
      have h1 : eAssign.symm (a, b) l1 = b := by simp [eAssign, l1]
      have h0' : eAssign.symm (a, b) (ThresholdTree.liftGate .leaf u0 2 2 0) = a := h0
      have h1' : eAssign.symm (a, b) (ThresholdTree.liftGate .leaf u0 2 2 1) = b := h1
      have hgv : ThresholdTree.gateVal .leaf u0 2 2 (eAssign.symm (a, b)) = (a && b) := by
        rw [ThresholdTree.gateVal_eq_threshold, Cslib.threshold, hwt, h0, h1]
        cases a <;> cases b <;> decide
      have hproj : ThresholdTree.projectAssign .leaf u0 2 2 (eAssign.symm (a, b)) =
          fun _ ↦ a && b := by
        funext w
        have hw : w = u0 := by rcases w with ⟨⟩; rfl
        subst hw
        simp [hgv]
      dsimp only [T]
      rw [ThresholdTree.weights_reluctantDist,
        ThresholdTree.reluctantWeight_expandAt valid_leaf u0 (by omega) le_rfl false,
        ThresholdTree.reluctantWeight_expandAt valid_leaf u0 (by omega) le_rfl true]
      dsimp only
      rw [hproj, hgv, hwt, h0, h1, detGenCost_eq_sum]
      simp only [Qdet, DecisionTree.queries_node, h0]
      cases a <;> cases b <;>
        simp [pHalf, h0', h1', hl0_ne_l1, shrinkCostFn_liftGate, hgv, l0, l1, c'₀, c'₁] <;>
          norm_num
    dsimp only [T, hT] at hterm
    simp only [hterm]
    norm_num
  exact ⟨hQcomp, hcost_Q, hcost_Q', hcost_Qψ, by linarith⟩

/-! ### Whole-level shrinking and iterated lower bounds for `F^d_{k,n}` and `F^d_{∧,n}` -/

/-- One step of the generalized-cost transfer matrix `Γ_{k,n}(α, β)` applied to `(c₁, c₀)`. -/
@[expose] noncomputable def gammaStep (k n : ℕ) (α β : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((k : ℝ) * v.1 + α * (k : ℝ) * v.2,
   β * ((n - k + 1 : ℕ) : ℝ) * v.1 + ((n - k + 1 : ℕ) : ℝ) * v.2)

/-- `d`-fold iteration of `Γ_{k,n}(α, β)` applied to an initial pair `v = (c₁, c₀)`. -/
@[expose] noncomputable def gammaIter (k n : ℕ) (α β : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, v => v
  | d + 1, v => gammaStep k n α β (gammaIter k n α β d v)

@[simp]
theorem gammaIter_zero (k n : ℕ) (α β : ℝ) (v : ℝ × ℝ) : gammaIter k n α β 0 v = v := rfl

theorem gammaIter_succ (k n : ℕ) (α β : ℝ) (d : ℕ) (v : ℝ × ℝ) :
    gammaIter k n α β (d + 1) v = gammaStep k n α β (gammaIter k n α β d v) := rfl

theorem gammaStep_fst (k n : ℕ) (α β : ℝ) (v : ℝ × ℝ) :
    (gammaStep k n α β v).1 = (k : ℝ) * v.1 + α * (k : ℝ) * v.2 := rfl

theorem gammaStep_snd (k n : ℕ) (α β : ℝ) (v : ℝ × ℝ) :
    (gammaStep k n α β v).2 =
      β * ((n - k + 1 : ℕ) : ℝ) * v.1 + ((n - k + 1 : ℕ) : ℝ) * v.2 := rfl

theorem gammaIter_succ_right (k n : ℕ) (α β : ℝ) (d : ℕ) (v : ℝ × ℝ) :
    gammaIter k n α β (d + 1) v = gammaIter k n α β d (gammaStep k n α β v) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change gammaStep k n α β (gammaIter k n α β (d + 1) v) =
      gammaStep k n α β (gammaIter k n α β d (gammaStep k n α β v))
    rw [ih]

theorem gammaStep_nonneg {k n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {v : ℝ × ℝ}
    (hv1 : 0 ≤ v.1) (hv2 : 0 ≤ v.2) :
    0 ≤ (gammaStep k n α β v).1 ∧ 0 ≤ (gammaStep k n α β v).2 :=
  ⟨by dsimp [gammaStep]; positivity, by dsimp [gammaStep]; positivity⟩

/-- One step of the alternating AND-OR transfer matrix (`Γ_{n,n}` if `isAnd`, `Γ_{1,n}` otherwise).
-/
@[expose] noncomputable def andOrStep (isAnd : Bool) (n : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  if isAnd then
    ((n : ℝ) * v.1, (((n : ℝ) - 1) / 2) * v.1 + v.2)
  else
    (v.1 + (((n : ℝ) - 1) / 2) * v.2, (n : ℝ) * v.2)

/-- `d`-fold alternating AND-OR transfer applied to an initial pair `v = (c₁, c₀)`. -/
@[expose] noncomputable def andOrIter (n : ℕ) : Bool → ℕ → ℝ × ℝ → ℝ × ℝ
  | _, 0, v => v
  | rootAnd, d + 1, v => andOrStep rootAnd n (andOrIter n (!rootAnd) d v)

theorem andOrIter_one_one (n : ℕ) :
    ∀ (rootAnd : Bool) (d : ℕ), andOrIter n rootAnd d (1, 1) = andOrPair n rootAnd d
  | _, 0 => rfl
  | true, d + 1 => by
    simp only [andOrIter, andOrStep, ↓reduceIte, Bool.not_true, andOrIter_one_one n false d]
    rw [andOrPair_true_succ, ← andOrPair_fst, ← andOrPair_snd]
  | false, d + 1 => by
    simp only [andOrIter, andOrStep, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      andOrIter_one_one n true d]
    rw [andOrPair_false_succ, ← andOrPair_fst, ← andOrPair_snd]

theorem andOrIter_succ_right (n : ℕ) :
    ∀ (rootAnd : Bool) (d : ℕ) (v : ℝ × ℝ),
      andOrIter n rootAnd (d + 1) v =
        andOrIter n rootAnd d (andOrStep (if Even d then rootAnd else !rootAnd) n v)
  | rootAnd, 0, v => by simp [andOrIter]
  | rootAnd, d + 1, v => by
    change andOrStep rootAnd n (andOrIter n (!rootAnd) (d + 1) v) =
      andOrStep rootAnd n (andOrIter n (!rootAnd) d
        (andOrStep (if Even (d + 1) then rootAnd else !rootAnd) n v))
    rw [andOrIter_succ_right n (!rootAnd) d v]
    have hpar : (if Even d then !rootAnd else !(!rootAnd)) =
        (if Even (d + 1) then rootAnd else !rootAnd) := by
      by_cases h : Even d
      · have hnot : ¬ Even (d + 1) := by
          rcases h with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
        simp [h, hnot]
      · have hev : Even (d + 1) := by
          rcases Nat.even_or_odd d with h' | ⟨t, ht⟩
          · exact (h h').elim
          · exact ⟨t + 1, by omega⟩
        simp [h, hev]
    rw [hpar]

theorem andOrStep_nonneg {n : ℕ} (hn : 1 ≤ n) (isAnd : Bool) {v : ℝ × ℝ}
    (hv1 : 0 ≤ v.1) (hv2 : 0 ≤ v.2) :
    0 ≤ (andOrStep isAnd n v).1 ∧ 0 ≤ (andOrStep isAnd n v).2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  cases isAnd
  · exact ⟨by dsimp [andOrStep]; nlinarith, by dsimp [andOrStep]; positivity⟩
  · exact ⟨by dsimp [andOrStep]; positivity, by dsimp [andOrStep]; nlinarith⟩

/-- Partially expanded tree obtained by replacing each leaf `w ∈ S` of `T'` with `T^n_k`. -/
private def layerTree (T' : ThresholdTree) (S : Finset T'.Leaf) (n k : ℕ) : ThresholdTree :=
  T'.subst fun w ↦ if w ∈ S then ThresholdTree.unitGate n k else .leaf

private theorem valid_layerTree {T' : ThresholdTree} (hT' : T'.Valid) (S : Finset T'.Leaf)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (layerTree T' S n k).Valid :=
  ThresholdTree.valid_subst hT' fun w ↦ by
    split_ifs
    · exact ThresholdTree.valid_unitGate hk1 hkn
    · exact trivial

private theorem subst_cast_eq {T₁ T₂ : ThresholdTree} (h : T₁ = T₂)
    (g : T₁.Leaf → ThresholdTree) :
    T₁.subst g = T₂.subst (fun r ↦ g (cast (congrArg ThresholdTree.Leaf h.symm) r)) := by
  subst h; rfl

/-- Inserting one leaf `u ∉ S` into `layerTree T' S n k` is literally a single-gate expansion
`expandAt` at the corresponding unexpanded leaf `uS` of `layerTree T' S n k`. -/
private theorem layerTree_insert {T' : ThresholdTree} {S : Finset T'.Leaf} {u : T'.Leaf}
    (hu : u ∉ S) (n k : ℕ) :
    let f : T'.Leaf → ThresholdTree :=
      fun w ↦ if w ∈ S then ThresholdTree.unitGate n k else .leaf
    let uS : (T'.subst f).Leaf :=
      (ThresholdTree.substLeafEquiv T' f).symm
        ⟨u, cast (show Unit = (f u).Leaf by simp [f, hu, ThresholdTree.leaf_leaf]) ()⟩
    layerTree T' (insert u S) n k = (layerTree T' S n k).expandAt uS n k := by
  intro f uS
  dsimp only [layerTree]
  rw [ThresholdTree.expandAt_eq_subst, ThresholdTree.subst_subst]
  congr 1
  funext w
  by_cases hwu : w = u
  · subst hwu
    simp only [Finset.mem_insert_self, ↓reduceIte]
    have hif : f w = .leaf := by simp [f, hu]
    change ThresholdTree.unitGate n k = (f w).subst _
    rw [subst_cast_eq hif, ThresholdTree.subst_leaf]
    have harg : (ThresholdTree.substLeafEquiv T' f).symm
        ⟨w, cast (congrArg ThresholdTree.Leaf hif.symm) ()⟩ = uS := rfl
    exact (ite_eq_left_iff.mpr fun hne ↦ (hne harg).elim).symm
  · simp only [Finset.mem_insert, hwu, false_or]
    have hne : ∀ r : (f w).Leaf, (ThresholdTree.substLeafEquiv T' f).symm ⟨w, r⟩ ≠ uS := by
      intro r heq
      have h1 := congrArg (fun x ↦ (ThresholdTree.substLeafEquiv T' f x).1) heq
      simp only [Equiv.apply_symm_apply, uS] at h1
      exact hwu h1
    have hfun : (fun r : (f w).Leaf ↦
        if (ThresholdTree.substLeafEquiv T' f).symm ⟨w, r⟩ = uS then
          ThresholdTree.unitGate n k
        else .leaf) = fun _ ↦ .leaf := by
      funext r
      simp [hne r]
    change f w = (f w).subst _
    rw [hfun, ThresholdTree.subst_leaf_id]

/-- Helper transferring a shrinking step along a propositional equality `T = T'.expandAt u ...`.
-/
private theorem shrink_local_of_eq {T T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hEq : T = T'.expandAt u (m + 1) k)
    (p : StdSimplex ℝ Bool)
    {c₀ c₁ : T.Leaf → ℝ} {c'₀ c'₁ : T'.Leaf → ℝ}
    {cV₀ cV₁ α β : ℝ} (hcV₀ : 0 ≤ cV₀) (hcV₁ : 0 ≤ cV₁)
    (hα : 0 ≤ minLayerCost α k (m + 1))
    (hβ : 0 ≤ minLayerCost β (m + 1 - k + 1) (m + 1))
    (hoff₀ : ∀ (w : T'.Leaf) (hw : w ≠ u),
      c'₀ w = c₀ (hEq.symm ▸ ThresholdTree.liftOff T' u (m + 1) k w hw))
    (hoff₁ : ∀ (w : T'.Leaf) (hw : w ≠ u),
      c'₁ w = c₁ (hEq.symm ▸ ThresholdTree.liftOff T' u (m + 1) k w hw))
    (hgate₀ : ∀ j : Fin (m + 1), c₀ (hEq.symm ▸ ThresholdTree.liftGate T' u (m + 1) k j) = cV₀)
    (hgate₁ : ∀ j : Fin (m + 1), c₁ (hEq.symm ▸ ThresholdTree.liftGate T' u (m + 1) k j) = cV₁)
    (hu₁ : c'₁ u = (k : ℝ) * cV₁ + α * (k : ℝ) * cV₀)
    (hu₀ : c'₀ u = ((m + 1 - k + 1 : ℕ) : ℝ) * cV₀ + β * ((m + 1 - k + 1 : ℕ) : ℝ) * cV₁)
    {hT : T.Valid} (Q : RandomizedDecisionTree T.Leaf Bool) (hQ : Q.Computes 0 T.eval) :
    ∃ Q' : RandomizedDecisionTree T'.Leaf Bool, Q'.Computes 0 T'.eval ∧
      expGenCost Q' (localCost c'₀ c'₁) (T'.reluctantDist hT' p) ≤
        expGenCost Q (localCost c₀ c₁) (T.reluctantDist hT p) := by
  subst hEq
  refine ⟨shrinkRandTree T' u m k hk1 hkm Q, shrinkRandTree_computes hk1 hkm hQ, ?_⟩
  exact expGenCost_shrink_le hT' u hk1 hkm p hcV₀ hcV₁ hα hβ hoff₀ hoff₁ hgate₀ hgate₁ hu₁ hu₀ Q

/-- Whole-layer shrinking over any subset `S : Finset T'.Leaf`: shrinks every expanded gate `w ∈ S`
of `layerTree T' S n k` back to a leaf in `T'`, transforming uniform gate local cost `(c₁, c₀)` into
`gammaStep k n α β (c₁, c₀)`. -/
private theorem shrink_layerTree_subset {T' : ThresholdTree} (hT' : T'.Valid)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (p : StdSimplex ℝ Bool)
    {c₀ c₁ α β : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hα : 0 ≤ minLayerCost α k (m + 1))
    (hβ : 0 ≤ minLayerCost β (m + 1 - k + 1) (m + 1)) :
    ∀ (S : Finset T'.Leaf)
      (Q : RandomizedDecisionTree (layerTree T' S (m + 1) k).Leaf Bool),
      Q.Computes 0 (layerTree T' S (m + 1) k).eval →
      let v' := gammaStep k (m + 1) α β (c₁, c₀)
      let fS : T'.Leaf → ThresholdTree :=
        fun w ↦ if w ∈ S then ThresholdTree.unitGate (m + 1) k else .leaf
      let costS₀ : (layerTree T' S (m + 1) k).Leaf → ℝ :=
        fun l ↦ if (ThresholdTree.substLeafEquiv T' fS l).1 ∈ S then c₀ else v'.2
      let costS₁ : (layerTree T' S (m + 1) k).Leaf → ℝ :=
        fun l ↦ if (ThresholdTree.substLeafEquiv T' fS l).1 ∈ S then c₁ else v'.1
      ∃ Q' : RandomizedDecisionTree T'.Leaf Bool, Q'.Computes 0 T'.eval ∧
        expGenCost Q' (localCost (fun _ ↦ v'.2) (fun _ ↦ v'.1)) (T'.reluctantDist hT' p) ≤
          expGenCost Q (localCost costS₀ costS₁)
            ((layerTree T' S (m + 1) k).reluctantDist (valid_layerTree hT' S hk1 hkm) p) := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro Q hQ
    dsimp only
    have hEq : layerTree T' ∅ (m + 1) k = T' := by
      simpa [layerTree] using ThresholdTree.subst_leaf_id T'
    have hstep :
        ∀ (T : ThresholdTree) (hT : T.Valid) (he : T = T')
          (Q : RandomizedDecisionTree T.Leaf Bool) (_ : Q.Computes 0 T.eval)
          (g₀ g₁ : T.Leaf → ℝ) (_ : ∀ l, g₀ l = (gammaStep k (m + 1) α β (c₁, c₀)).2)
          (_ : ∀ l, g₁ l = (gammaStep k (m + 1) α β (c₁, c₀)).1),
          ∃ Q' : RandomizedDecisionTree T'.Leaf Bool, Q'.Computes 0 T'.eval ∧
            expGenCost Q'
              (localCost (fun _ ↦ (gammaStep k (m + 1) α β (c₁, c₀)).2)
                (fun _ ↦ (gammaStep k (m + 1) α β (c₁, c₀)).1))
              (T'.reluctantDist hT' p) ≤
            expGenCost Q (localCost g₀ g₁) (T.reluctantDist hT p) := by
      intro T₀ hT₀ he Q hQ g₀ g₁ hg₀ hg₁
      subst T₀
      refine ⟨Q, hQ, le_of_eq ?_⟩
      congr 1
      funext σ l
      simp [localCost_apply, hg₀, hg₁]
    exact hstep _ (valid_layerTree hT' ∅ hk1 hkm) hEq Q hQ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)
  | @insert u S hu ih =>
    intro Q hQ
    dsimp only
    set v' := gammaStep k (m + 1) α β (c₁, c₀)
    let fS : T'.Leaf → ThresholdTree :=
      fun w ↦ if w ∈ S then ThresholdTree.unitGate (m + 1) k else .leaf
    let fIns : T'.Leaf → ThresholdTree :=
      fun w ↦ if w ∈ insert u S then ThresholdTree.unitGate (m + 1) k else .leaf
    let uS : (T'.subst fS).Leaf :=
      (ThresholdTree.substLeafEquiv T' fS).symm
        ⟨u, cast (show Unit = (fS u).Leaf by simp [fS, hu, ThresholdTree.leaf_leaf]) ()⟩
    have hEq : T'.subst fIns = (T'.subst fS).expandAt uS (m + 1) k := layerTree_insert hu (m + 1) k
    let costS₀ : (T'.subst fS).Leaf → ℝ :=
      fun l ↦ if (ThresholdTree.substLeafEquiv T' fS l).1 ∈ S then c₀ else v'.2
    let costS₁ : (T'.subst fS).Leaf → ℝ :=
      fun l ↦ if (ThresholdTree.substLeafEquiv T' fS l).1 ∈ S then c₁ else v'.1
    let costIns₀ : (T'.subst fIns).Leaf → ℝ :=
      fun l ↦ if (ThresholdTree.substLeafEquiv T' fIns l).1 ∈ insert u S then c₀ else v'.2
    let costIns₁ : (T'.subst fIns).Leaf → ℝ :=
      fun l ↦ if (ThresholdTree.substLeafEquiv T' fIns l).1 ∈ insert u S then c₁ else v'.1
    have hlift_off (w : (T'.subst fS).Leaf) (hw : w ≠ uS) :
        (ThresholdTree.substLeafEquiv T' fIns
          (hEq.symm ▸ ThresholdTree.liftOff (T'.subst fS) uS (m + 1) k w hw)).1 =
        (ThresholdTree.substLeafEquiv T' fS w).1 := by
      rw [ThresholdTree.liftOff_eq_substLeafEquiv_symm]
      exact ThresholdTree.substLeafEquiv_comp_fst T' fS
        (fun w' ↦ if w' = uS then ThresholdTree.unitGate (m + 1) k else .leaf) fIns hEq w _
    have hlift_gate (j : Fin (m + 1)) :
        (ThresholdTree.substLeafEquiv T' fIns
          (hEq.symm ▸ ThresholdTree.liftGate (T'.subst fS) uS (m + 1) k j)).1 = u := by
      rw [ThresholdTree.liftGate_eq_substLeafEquiv_symm]
      have h1 := ThresholdTree.substLeafEquiv_comp_fst T' fS
        (fun w' ↦ if w' = uS then ThresholdTree.unitGate (m + 1) k else .leaf) fIns hEq uS
        (cast (show (ThresholdTree.unitGate (m + 1) k).Leaf =
            (if uS = uS then ThresholdTree.unitGate (m + 1) k else .leaf).Leaf by simp)
          (⟨j, ()⟩ : (ThresholdTree.unitGate (m + 1) k).Leaf))
      exact h1.trans (by simp [uS])
    have hne_u_of_ne (w : (T'.subst fS).Leaf) (hw : w ≠ uS) :
        (ThresholdTree.substLeafEquiv T' fS w).1 ≠ u := by
      intro heq
      apply hw
      apply (ThresholdTree.substLeafEquiv T' fS).injective
      rcases hpair : ThresholdTree.substLeafEquiv T' fS w with ⟨w0, r0⟩
      rw [hpair] at heq
      dsimp only at heq
      subst heq
      simp only [uS, Equiv.apply_symm_apply]
      congr 1
      have hsub : Subsingleton (fS w0).Leaf := by
        simp only [fS, hu, ↓reduceIte, ThresholdTree.leaf_leaf]
        infer_instance
      exact Subsingleton.elim _ _
    have hoff₀ : ∀ (w : (T'.subst fS).Leaf) (hw : w ≠ uS),
        costS₀ w = costIns₀ (hEq.symm ▸ ThresholdTree.liftOff (T'.subst fS) uS (m + 1) k w hw) := by
      intro w hw
      dsimp only [costS₀, costIns₀]
      rw [hlift_off w hw]
      simp [hne_u_of_ne w hw]
    have hoff₁ : ∀ (w : (T'.subst fS).Leaf) (hw : w ≠ uS),
        costS₁ w = costIns₁ (hEq.symm ▸ ThresholdTree.liftOff (T'.subst fS) uS (m + 1) k w hw) := by
      intro w hw
      dsimp only [costS₁, costIns₁]
      rw [hlift_off w hw]
      simp [hne_u_of_ne w hw]
    have hgate₀ : ∀ j : Fin (m + 1),
        costIns₀ (hEq.symm ▸ ThresholdTree.liftGate (T'.subst fS) uS (m + 1) k j) = c₀ := by
      intro j
      dsimp only [costIns₀]
      rw [hlift_gate j]
      simp
    have hgate₁ : ∀ j : Fin (m + 1),
        costIns₁ (hEq.symm ▸ ThresholdTree.liftGate (T'.subst fS) uS (m + 1) k j) = c₁ := by
      intro j
      dsimp only [costIns₁]
      rw [hlift_gate j]
      simp
    have hu₁ : costS₁ uS = (k : ℝ) * c₁ + α * (k : ℝ) * c₀ := by
      dsimp only [costS₁, uS, v', gammaStep]
      simp [hu]
    have hu₀ : costS₀ uS =
        ((m + 1 - k + 1 : ℕ) : ℝ) * c₀ + β * ((m + 1 - k + 1 : ℕ) : ℝ) * c₁ := by
      dsimp only [costS₀, uS, v', gammaStep]
      simp only [Equiv.apply_symm_apply, hu, ↓reduceIte]
      ring
    obtain ⟨QS, hQS_comp, hQS_le⟩ := shrink_local_of_eq (valid_layerTree hT' S hk1 hkm) uS
      hk1 hkm hEq p hc₀ hc₁ hα hβ hoff₀ hoff₁ hgate₀ hgate₁ hu₁ hu₀
      (hT := valid_layerTree hT' (insert u S) hk1 hkm) Q hQ
    obtain ⟨Q', hQ'_comp, hQ'_le⟩ := ih QS hQS_comp
    exact ⟨Q', hQ'_comp, hQ'_le.trans hQS_le⟩

private theorem layerTree_univ (T' : ThresholdTree) (n k : ℕ) :
    layerTree T' Finset.univ n k = T'.subst fun _ ↦ ThresholdTree.unitGate n k := by
  dsimp only [layerTree]
  congr 1
  funext w
  simp

private theorem layerTree_univ_uniformTree (k n : ℕ) :
    ∀ d : ℕ, layerTree (ThresholdTree.uniformTree k n d) Finset.univ n k =
      ThresholdTree.uniformTree k n (d + 1)
  | 0 => by
    rw [layerTree_univ]
    rfl
  | d + 1 => by
    rw [layerTree_univ]
    dsimp only [ThresholdTree.uniformTree, ThresholdTree.subst]
    congr 1
    funext _
    rw [← layerTree_univ]
    exact layerTree_univ_uniformTree k n d

private theorem layerTree_univ_andOrTree (n : ℕ) :
    ∀ (rootAnd : Bool) (d : ℕ),
      layerTree (ThresholdTree.andOrTree rootAnd n d) Finset.univ n
        (if (if Even d then rootAnd else !rootAnd) then n else 1) =
      ThresholdTree.andOrTree rootAnd n (d + 1)
  | rootAnd, 0 => by
    rw [layerTree_univ]
    simp [ThresholdTree.andOrTree, ThresholdTree.unitGate]
  | rootAnd, d + 1 => by
    rw [layerTree_univ]
    dsimp only [ThresholdTree.andOrTree, ThresholdTree.subst]
    congr 1
    funext _
    have hpar : (if Even (d + 1) then rootAnd else !rootAnd) =
        (if Even d then !rootAnd else !(!rootAnd)) := by
      by_cases h : Even d
      · have hnot : ¬ Even (d + 1) := by
          rcases h with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
        simp [h, hnot]
      · have hev : Even (d + 1) := by
          rcases Nat.even_or_odd d with h' | ⟨t, ht⟩
          · exact (h h').elim
          · exact ⟨t + 1, by omega⟩
        simp [h, hev]
    rw [hpar, ← layerTree_univ]
    exact layerTree_univ_andOrTree n (!rootAnd) d

/-- Base case `d = 0`: any zero-error randomized decision tree computing the single-leaf tree
`.leaf` must query `()` on both inputs, so its expected cost under local cost `(c₀, c₁)` and
point-mass reluctant distribution on bit `b` is `c₁` (if `b = true`) or `c₀` (if `b = false`). -/
theorem expGenCost_leaf_eq {c₀ c₁ : ℝ} {Q : RandomizedDecisionTree ThresholdTree.leaf.Leaf Bool}
    (hQ : Q.Computes 0 ThresholdTree.leaf.eval) (b : Bool) :
    expGenCost Q (localCost (fun _ ↦ c₀) (fun _ ↦ c₁))
      (ThresholdTree.leaf.reluctantDist valid_leaf (StdSimplex.single b)) = cond b c₁ c₀ := by
  let u0 : ThresholdTree.leaf.Leaf := ()
  rw [expGenCost_eq_sum_trees_fin]
  have hQ0 := RandomizedDecisionTree.computes_zero_iff.mp hQ
  have hterm : ∀ t ∈ Q.weights.support,
      Q.weights t * (∑ x : ThresholdTree.leaf.Leaf → Bool,
        (ThresholdTree.leaf.reluctantDist valid_leaf (StdSimplex.single b)).weights x *
          detGenCost t (localCost (fun _ ↦ c₀) (fun _ ↦ c₁)) x) =
      Q.weights t * cond b c₁ c₀ := by
    intro t ht
    congr 1
    have hcomp := hQ0 t ht
    have hq_mem : ∀ x : ThresholdTree.leaf.Leaf → Bool, u0 ∈ t.queries x := by
      intro x
      cases t with
      | leaf v =>
        have h0 := hcomp (fun _ ↦ false)
        have h1 := hcomp (fun _ ↦ true)
        simp only [DecisionTree.eval, ThresholdTree.eval_leaf] at h0 h1
        rw [h0] at h1
        exact Bool.noConfusion h1
      | node r t₀ t₁ =>
        have hr : r = u0 := by rcases r with ⟨⟩; rfl
        subst hr
        simp [DecisionTree.queries_node]
    have hq_eq : ∀ x : ThresholdTree.leaf.Leaf → Bool, t.queries x = {u0} := by
      intro x
      ext a
      have ha : a = u0 := by rcases a with ⟨⟩; rfl
      subst ha
      simp [hq_mem x]
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · rw [detGenCost_eq_sum, hq_eq, Finset.sum_singleton]
      cases b <;>
        simp [ThresholdTree.weights_reluctantDist, StdSimplex.weights_single, localCost_apply]
    · intro x _ hne
      have hxb : x u0 ≠ b := fun h ↦ hne (funext fun w ↦ by
        have hw : w = u0 := by rcases w with ⟨⟩; rfl
        rw [hw, h])
      have hw0 : (ThresholdTree.leaf.reluctantDist valid_leaf (StdSimplex.single b)).weights x =
          0 := by
        cases b <;>
          simp [ThresholdTree.weights_reluctantDist, StdSimplex.weights_single, u0, hxb]
      rw [hw0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finsupp.sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    show ∑ t ∈ Q.weights.support, Q.weights t = 1 from Q.total, one_mul]

private theorem expGenCost_leaf_reluctantDist {c₀ c₁ : ℝ} (p : StdSimplex ℝ Bool)
    {Q : RandomizedDecisionTree ThresholdTree.leaf.Leaf Bool}
    (hQ : Q.Computes 0 ThresholdTree.leaf.eval) :
    expGenCost Q (localCost (fun _ ↦ c₀) (fun _ ↦ c₁))
      (ThresholdTree.leaf.reluctantDist valid_leaf p) =
      p.weights true * c₁ + p.weights false * c₀ := by
  have hp := expGenCost_leaf_eq (c₀ := c₀) (c₁ := c₁) hQ
  have hsplit :
      expGenCost Q (localCost (fun _ ↦ c₀) (fun _ ↦ c₁))
          (ThresholdTree.leaf.reluctantDist valid_leaf p) =
        p.weights true * expGenCost Q (localCost (fun _ ↦ c₀) (fun _ ↦ c₁))
            (ThresholdTree.leaf.reluctantDist valid_leaf (StdSimplex.single true)) +
          p.weights false * expGenCost Q (localCost (fun _ ↦ c₀) (fun _ ↦ c₁))
            (ThresholdTree.leaf.reluctantDist valid_leaf (StdSimplex.single false)) := by
    simp only [expGenCost_eq_sum_trees_fin, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [ThresholdTree.weights_reluctantDist, StdSimplex.weights_single, Finsupp.single_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    ring
  rw [hsplit, hp true, hp false]
  simp

/-- Iterated generalized-cost lower bound for `uniformTree k n d` with general initial local cost
pair `v = (c₁, c₀) ≥ 0` and root law `p`. -/
theorem gammaIter_le_expGenCost_uniformTree {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαP : 0 ≤ minLayerCost α k n) (hβP : 0 ≤ minLayerCost β (n - k + 1) n)
    (p : StdSimplex ℝ Bool) :
    ∀ (d : ℕ) (v : ℝ × ℝ), 0 ≤ v.1 → 0 ≤ v.2 →
      ∀ (Q : RandomizedDecisionTree (ThresholdTree.uniformTree k n d).Leaf Bool),
        Q.Computes 0 (ThresholdTree.uniformTree k n d).eval →
        p.weights true * (gammaIter k n α β d v).1 + p.weights false * (gammaIter k n α β d v).2 ≤
          expGenCost Q (localCost (fun _ ↦ v.2) (fun _ ↦ v.1))
            ((ThresholdTree.uniformTree k n d).reluctantDist
              (ThresholdTree.valid_uniformTree hk1 hkn d) p)
  | 0, v, _, _, Q, hQ => by
    dsimp only [gammaIter]
    have h := expGenCost_leaf_reluctantDist (c₀ := v.2) (c₁ := v.1) p hQ
    exact le_of_eq h.symm
  | d + 1, v, hv1, hv2, Q, hQ => by
    cases n with
    | zero => omega
    | succ m =>
      have hEq := layerTree_univ_uniformTree k (m + 1) d
      have hshrink :
          ∀ (T : ThresholdTree) (hT : T.Valid)
            (he : T = layerTree (ThresholdTree.uniformTree k (m + 1) d) Finset.univ (m + 1) k)
            (Q : RandomizedDecisionTree T.Leaf Bool), Q.Computes 0 T.eval →
            ∃ Q' : RandomizedDecisionTree (ThresholdTree.uniformTree k (m + 1) d).Leaf Bool,
              Q'.Computes 0 (ThresholdTree.uniformTree k (m + 1) d).eval ∧
              expGenCost Q' (localCost (fun _ ↦ (gammaStep k (m + 1) α β v).2)
                (fun _ ↦ (gammaStep k (m + 1) α β v).1))
                ((ThresholdTree.uniformTree k (m + 1) d).reluctantDist
                  (ThresholdTree.valid_uniformTree hk1 hkn d) p) ≤
              expGenCost Q (localCost (fun _ ↦ v.2) (fun _ ↦ v.1)) (T.reluctantDist hT p) := by
        intro T hT he Q hQ
        subst he
        have hsub := shrink_layerTree_subset (ThresholdTree.valid_uniformTree hk1 hkn d)
          hk1 hkn p hv2 hv1 hαP hβP Finset.univ Q hQ
        dsimp only at hsub
        simpa [Finset.mem_univ, ↓reduceIte] using hsub
      obtain ⟨Q', hQ'_comp, hQ'_le⟩ :=
        hshrink _ (ThresholdTree.valid_uniformTree hk1 hkn (d + 1)) hEq.symm Q hQ
      obtain ⟨hv'1, hv'2⟩ := gammaStep_nonneg (k := k) (n := m + 1) hα hβ hv1 hv2
      have hih := gammaIter_le_expGenCost_uniformTree hk1 hkn hα hβ hαP hβP p d
        (gammaStep k (m + 1) α β v) hv'1 hv'2 Q' hQ'_comp
      rw [gammaIter_succ_right]
      exact hih.trans hQ'_le

/-- Generalized-cost lower bound on `zeroErrorComplexity` for `F^d_{k,n}`: for any `0 ≤ α ≤ P(k,n)`
and `0 ≤ β ≤ P(n - k + 1, n)`, `max (Γ^d (1, 1)).1 (Γ^d (1, 1)).2 ≤ R₀(F^d_{k,n})`. -/
theorem gammaIter_le_zeroErrorComplexity_uniformTree {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : α ≤ layerThreshold k n) (hβ : β ≤ layerThreshold (n - k + 1) n) (d : ℕ) :
    max (gammaIter k n α β d (1, 1)).1 (gammaIter k n α β d (1, 1)).2 ≤
      QueryComplexity.zeroErrorComplexity (ThresholdTree.uniformTree k n d).eval := by
  have hαP : 0 ≤ minLayerCost α k n := (zero_le_minLayerCost_iff hk1 hkn α).mpr hα
  have hβP : 0 ≤ minLayerCost β (n - k + 1) n :=
    (zero_le_minLayerCost_iff (by omega) (by omega) β).mpr hβ
  have hT := ThresholdTree.valid_uniformTree hk1 hkn d
  have hunit : localCost (fun _ : (ThresholdTree.uniformTree k n d).Leaf ↦ (1 : ℝ)) (fun _ ↦ 1) =
      unitCost := by
    funext σ z
    simp [localCost_apply, unitCost_apply]
  refine max_le ?_ ?_
  · refine le_zeroErrorComplexity_of_expGenCost_unit
      (μ := (ThresholdTree.uniformTree k n d).reluctantDist hT (StdSimplex.single true))
      fun Q hQ ↦ ?_
    have h := gammaIter_le_expGenCost_uniformTree hk1 hkn hα0 hβ0 hαP hβP
      (StdSimplex.single true) d (1, 1) zero_le_one zero_le_one Q hQ
    simpa [hunit] using h
  · refine le_zeroErrorComplexity_of_expGenCost_unit
      (μ := (ThresholdTree.uniformTree k n d).reluctantDist hT (StdSimplex.single false))
      fun Q hQ ↦ ?_
    have h := gammaIter_le_expGenCost_uniformTree hk1 hkn hα0 hβ0 hαP hβP
      (StdSimplex.single false) d (1, 1) zero_le_one zero_le_one Q hQ
    simpa [hunit] using h

/-- Iterated generalized-cost lower bound for alternating `n`-ary AND-OR trees `F^d_{∧,n}` and
`F^d_{∨,n}` matching the directional recurrence `andOrIter` with zero loss. -/
theorem andOrIter_le_expGenCost_andOrTree {n : ℕ} (hn : 1 ≤ n) (p : StdSimplex ℝ Bool) :
    ∀ (d : ℕ) (rootAnd : Bool) (v : ℝ × ℝ), 0 ≤ v.1 → 0 ≤ v.2 →
      ∀ (Q : RandomizedDecisionTree (ThresholdTree.andOrTree rootAnd n d).Leaf Bool),
        Q.Computes 0 (ThresholdTree.andOrTree rootAnd n d).eval →
        p.weights true * (andOrIter n rootAnd d v).1 +
          p.weights false * (andOrIter n rootAnd d v).2 ≤
        expGenCost Q (localCost (fun _ ↦ v.2) (fun _ ↦ v.1))
          ((ThresholdTree.andOrTree rootAnd n d).reluctantDist
            (ThresholdTree.valid_andOrTree hn rootAnd d) p)
  | 0, _, v, _, _, Q, hQ => by
    dsimp only [andOrIter]
    have h := expGenCost_leaf_reluctantDist (c₀ := v.2) (c₁ := v.1) p hQ
    exact le_of_eq h.symm
  | d + 1, rootAnd, v, hv1, hv2, Q, hQ => by
    cases n with
    | zero => omega
    | succ m =>
      let bottomAnd : Bool := if Even d then rootAnd else !rootAnd
      let kbot : ℕ := if bottomAnd then m + 1 else 1
      have hk1 : 1 ≤ kbot := by
        cases hba : bottomAnd <;> simp [kbot, hba]
      have hkn : kbot ≤ m + 1 := by
        cases hba : bottomAnd <;> simp [kbot, hba]
      let α : ℝ := if bottomAnd then 0 else ((m + 1 : ℝ) - 1) / 2
      let β : ℝ := if bottomAnd then ((m + 1 : ℝ) - 1) / 2 else 0
      have hαP : 0 ≤ minLayerCost α kbot (m + 1) := by
        rw [zero_le_minLayerCost_iff hk1 hkn α]
        cases hba : bottomAnd with
        | true =>
          simp only [α, kbot, hba, ↓reduceIte]
          rw [layerThreshold_self (Nat.succ_pos m)]
        | false =>
          simp only [α, kbot, hba, Bool.false_eq_true, ↓reduceIte]
          rw [layerThreshold_one (Nat.succ_pos m)]
          push_cast; exact le_rfl
      have hβP : 0 ≤ minLayerCost β (m + 1 - kbot + 1) (m + 1) := by
        rw [zero_le_minLayerCost_iff (by omega) (by omega) β]
        cases hba : bottomAnd with
        | true =>
          simp only [β, kbot, hba, ↓reduceIte, Nat.sub_self, zero_add]
          rw [layerThreshold_one (Nat.succ_pos m)]
          push_cast; exact le_rfl
        | false =>
          simp only [β, kbot, hba, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          rw [layerThreshold_self (Nat.succ_pos m)]
      have hstep_eq : gammaStep kbot (m + 1) α β v = andOrStep bottomAnd (m + 1) v := by
        cases hba : bottomAnd with
        | true =>
          simp only [gammaStep, andOrStep, kbot, α, β, hba, ↓reduceIte, Nat.sub_self, zero_add]
          ext <;> push_cast <;> ring
        | false =>
          simp only [gammaStep, andOrStep, kbot, α, β, hba, Bool.false_eq_true, ↓reduceIte,
            Nat.add_sub_cancel]
          ext <;> push_cast <;> ring
      have hEq : layerTree (ThresholdTree.andOrTree rootAnd (m + 1) d) Finset.univ (m + 1) kbot =
          ThresholdTree.andOrTree rootAnd (m + 1) (d + 1) :=
        layerTree_univ_andOrTree (m + 1) rootAnd d
      have hshrink :
          ∀ (T : ThresholdTree) (hT : T.Valid)
            (he : T = layerTree (ThresholdTree.andOrTree rootAnd (m + 1) d) Finset.univ
              (m + 1) kbot)
            (Q : RandomizedDecisionTree T.Leaf Bool), Q.Computes 0 T.eval →
            ∃ Q' : RandomizedDecisionTree (ThresholdTree.andOrTree rootAnd (m + 1) d).Leaf Bool,
              Q'.Computes 0 (ThresholdTree.andOrTree rootAnd (m + 1) d).eval ∧
              expGenCost Q'
                (localCost (fun _ ↦ (andOrStep bottomAnd (m + 1) v).2)
                  (fun _ ↦ (andOrStep bottomAnd (m + 1) v).1))
                ((ThresholdTree.andOrTree rootAnd (m + 1) d).reluctantDist
                  (ThresholdTree.valid_andOrTree hn rootAnd d) p) ≤
              expGenCost Q (localCost (fun _ ↦ v.2) (fun _ ↦ v.1)) (T.reluctantDist hT p) := by
        intro T hT he Q hQ
        subst he
        have hsub := shrink_layerTree_subset (ThresholdTree.valid_andOrTree hn rootAnd d)
          hk1 hkn p hv2 hv1 hαP hβP Finset.univ Q hQ
        dsimp only at hsub
        rw [hstep_eq] at hsub
        simpa [Finset.mem_univ, ↓reduceIte] using hsub
      obtain ⟨Q', hQ'_comp, hQ'_le⟩ :=
        hshrink _ (ThresholdTree.valid_andOrTree hn rootAnd (d + 1)) hEq.symm Q hQ
      obtain ⟨hv'1, hv'2⟩ := andOrStep_nonneg (n := m + 1) hn bottomAnd hv1 hv2
      have hih := andOrIter_le_expGenCost_andOrTree (n := m + 1) hn p d rootAnd
        (andOrStep bottomAnd (m + 1) v) hv'1 hv'2 Q' hQ'_comp
      rw [andOrIter_succ_right]
      exact hih.trans hQ'_le

/-- Exact matching lower bound for uniform alternating `n`-ary AND-OR trees `F^d_{∧,n}` and
`F^d_{∨,n}`: `max (andOrPhi rootAnd n d) (andOrPsi rootAnd n d) ≤ R₀(F^d)`. -/
theorem andOrPair_le_zeroErrorComplexity_andOrTree {n : ℕ} (hn : 1 ≤ n)
    (rootAnd : Bool) (d : ℕ) :
    max (andOrPhi rootAnd n d) (andOrPsi rootAnd n d) ≤
      QueryComplexity.zeroErrorComplexity (ThresholdTree.andOrTree rootAnd n d).eval := by
  have hT := ThresholdTree.valid_andOrTree hn rootAnd d
  have hunit : localCost (fun _ : (ThresholdTree.andOrTree rootAnd n d).Leaf ↦ (1 : ℝ))
      (fun _ ↦ 1) = unitCost := by
    funext σ z
    simp [localCost_apply, unitCost_apply]
  refine max_le ?_ ?_
  · refine le_zeroErrorComplexity_of_expGenCost_unit
      (μ := (ThresholdTree.andOrTree rootAnd n d).reluctantDist hT (StdSimplex.single true))
      fun Q hQ ↦ ?_
    have h := andOrIter_le_expGenCost_andOrTree hn (StdSimplex.single true) d rootAnd (1, 1)
      zero_le_one zero_le_one Q hQ
    rw [andOrIter_one_one, andOrPair_fst] at h
    simpa [hunit] using h
  · refine le_zeroErrorComplexity_of_expGenCost_unit
      (μ := (ThresholdTree.andOrTree rootAnd n d).reluctantDist hT (StdSimplex.single false))
      fun Q hQ ↦ ?_
    have h := andOrIter_le_expGenCost_andOrTree hn (StdSimplex.single false) d rootAnd (1, 1)
      zero_le_one zero_le_one Q hQ
    rw [andOrIter_one_one, andOrPair_snd] at h
    simpa [hunit] using h

end Papers.arxiv_2203_17168
