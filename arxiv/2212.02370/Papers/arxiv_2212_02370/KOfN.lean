module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naifeng Liu, "Two 6-approximation
   Algorithms for the Stochastic Score Classification Problem", arXiv:2212.02370,
   https://arxiv.org/abs/2212.02370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02370.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality of `c_i / p_i` Ordering for `k`-of-`m` Verification

Self-contained inductive proof that testing variables in non-decreasing order of `c_i / p_i`
(equivalently `c_i * p_j ≤ c_j * p_i`) minimizes the expected adaptive verification cost of
certifying at least `k` ones on a coordinate subset `S`, together with the dual result for
certifying at least `k` zeros in non-decreasing order of `c_i / (1 - p_i)`.

This supplies the phase-2 optimality engine invoked in Lemma 4 (`lemma:vi-optimal`) and
Theorem 2 (`thm:2`) of Naifeng Liu, "Two 6-approximation Algorithms for the Stochastic Score
Classification Problem" (`arXiv:2212.02370`).

## Main definitions

- `seqKOnesTree`, `seqKZerosTree`: sequential decision trees testing variables along a list
  until `k` ones or `k` zeros are observed.
- `assignsOn`, `weightOn`, `zeroWeightOn`, `probOn`, `kOfNProb`, `kOfNCost`, `kOfNZerosCost`.
- `VerifiesKOnesOn`, `VerifiesKZerosOn`.

## Main results

- `kOfNCost_seqKOnesTree_le`: optimality of `c_i * p_j ≤ c_j * p_i` ordering for `k`-of-`m`
  1-verification.
- `kOfNZerosCost_seqKZerosTree_le`: dual optimality of `c_i * (1 - p_j) ≤ c_j * (1 - p_i)`
  ordering for `k`-of-`m` 0-verification.
-/

public section

namespace Papers.arxiv_2212_02370

open Cslib Cslib.BitString Cslib.DecisionTree

section KOfNVerification

variable {n B : ℕ}

/-- Sequential decision tree verifying at least `k` ones (`true` entries) along list `l`. -/
def seqKOnesTree : List (Fin n) → ℕ → DecisionTree (Fin n) Bool
  | _, 0 => .leaf true
  | [], _ + 1 => .leaf false
  | i :: rest, k + 1 => .node i (seqKOnesTree rest (k + 1)) (seqKOnesTree rest k)

/-- Sequential decision tree verifying at least `k` zeros (`false` entries) along list `l`. -/
def seqKZerosTree : List (Fin n) → ℕ → DecisionTree (Fin n) Bool
  | _, 0 => .leaf true
  | [], _ + 1 => .leaf false
  | i :: rest, k + 1 => .node i (seqKZerosTree rest k) (seqKZerosTree rest (k + 1))

/-- Evaluation of `seqKOnesTree`: returns `true` iff `l` contains at least `k` ones of `a`. -/
theorem eval_seqKOnesTree (l : List (Fin n)) (k : ℕ) (a : BitString n) :
    (seqKOnesTree l k).eval a = decide (k ≤ countOnes l a) := by
  induction l generalizing k with
  | nil => cases k <;> simp [seqKOnesTree]
  | cons i rest ih =>
    cases k with
    | zero => simp [seqKOnesTree]
    | succ k' =>
      simp only [seqKOnesTree, DecisionTree.eval_node, countOnes_cons]
      cases hai : a i
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih (k' + 1)
      · simp only [Bool.cond_true, ↓reduceIte]
        rw [ih k']
        simp only [decide_eq_decide]
        omega

/-- Evaluation of `seqKZerosTree`: returns `true` iff `l` contains at least `k` zeros of `a`. -/
theorem eval_seqKZerosTree (l : List (Fin n)) (k : ℕ) (a : BitString n) :
    (seqKZerosTree l k).eval a = decide (k ≤ countZeros l a) := by
  induction l generalizing k with
  | nil => cases k <;> simp [seqKZerosTree]
  | cons i rest ih =>
    cases k with
    | zero => simp [seqKZerosTree]
    | succ k' =>
      simp only [seqKZerosTree, DecisionTree.eval_node, countZeros_cons]
      cases hai : a i
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih k']
        simp only [decide_eq_decide]
        omega
      · simp only [Bool.cond_true, ↓reduceIte, zero_add]
        exact ih (k' + 1)

/-- Exact prefix characterization of `treeCost` for `seqKOnesTree` when `k ≤ countOnes l a`. -/
theorem seqKOnesTree_prefix_stop (c : Fin n → ℝ) (l : List (Fin n)) (k : ℕ) {a : BitString n}
    (hk : k ≤ countOnes l a) :
    ∃ t ≤ l.length,
      treeCost c (seqKOnesTree l k) a = ((l.take t).map c).sum ∧
      k ≤ countOnes (l.take t) a ∧
      ∀ s < t, countOnes (l.take s) a < k := by
  induction l generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨0, le_rfl, by simp [seqKOnesTree], by simp, fun s hs ↦ by omega⟩
  | cons i rest ih =>
    cases k with
    | zero =>
      exact ⟨0, Nat.zero_le _, by simp [seqKOnesTree], by simp, fun s hs ↦ by omega⟩
    | succ k' =>
      rw [countOnes_cons] at hk
      cases hai : a i
      · simp only [hai, Bool.false_eq_true, ↓reduceIte, zero_add] at hk
        obtain ⟨t', ht'le, hcost', hcnt', hmin'⟩ := ih (k' + 1) hk
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_⟩
        · simp [seqKOnesTree, treeCost_node, hai, hcost']
        · simpa [List.take_succ_cons, countOnes_cons, hai] using hcnt'
        · intro s hs
          cases s with
          | zero => simp
          | succ s' =>
            have := hmin' s' (Nat.lt_of_succ_lt_succ hs)
            simpa [List.take_succ_cons, countOnes_cons, hai] using this
      · simp only [hai, ↓reduceIte] at hk
        obtain ⟨t', ht'le, hcost', hcnt', hmin'⟩ := ih k' (by omega)
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_⟩
        · simp [seqKOnesTree, treeCost_node, hai, hcost']
        · simp only [List.take_succ_cons, countOnes_cons, hai, ↓reduceIte]
          omega
        · intro s hs
          cases s with
          | zero => simp
          | succ s' =>
            have := hmin' s' (Nat.lt_of_succ_lt_succ hs)
            simp only [List.take_succ_cons, countOnes_cons, hai, ↓reduceIte]
            omega

/-- Exact prefix characterization of `treeCost` for `seqKZerosTree` when `k ≤ countZeros l a`. -/
theorem seqKZerosTree_prefix_stop (c : Fin n → ℝ) (l : List (Fin n)) (k : ℕ) {a : BitString n}
    (hk : k ≤ countZeros l a) :
    ∃ t ≤ l.length,
      treeCost c (seqKZerosTree l k) a = ((l.take t).map c).sum ∧
      k ≤ countZeros (l.take t) a ∧
      ∀ s < t, countZeros (l.take s) a < k := by
  induction l generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨0, le_rfl, by simp [seqKZerosTree], by simp, fun s hs ↦ by omega⟩
  | cons i rest ih =>
    cases k with
    | zero =>
      exact ⟨0, Nat.zero_le _, by simp [seqKZerosTree], by simp, fun s hs ↦ by omega⟩
    | succ k' =>
      rw [countZeros_cons] at hk
      cases hai : a i
      · simp only [hai, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨t', ht'le, hcost', hcnt', hmin'⟩ := ih k' (by omega)
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_⟩
        · simp [seqKZerosTree, treeCost_node, hai, hcost']
        · simp only [List.take_succ_cons, countZeros_cons, hai, Bool.false_eq_true, ↓reduceIte]
          omega
        · intro s hs
          cases s with
          | zero => simp
          | succ s' =>
            have := hmin' s' (Nat.lt_of_succ_lt_succ hs)
            simp only [List.take_succ_cons, countZeros_cons, hai, Bool.false_eq_true, ↓reduceIte]
            omega
      · simp only [hai, ↓reduceIte, zero_add] at hk
        obtain ⟨t', ht'le, hcost', hcnt', hmin'⟩ := ih (k' + 1) hk
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_⟩
        · simp [seqKZerosTree, treeCost_node, hai, hcost']
        · simpa [List.take_succ_cons, countZeros_cons, hai] using hcnt'
        · intro s hs
          cases s with
          | zero => simp
          | succ s' =>
            have := hmin' s' (Nat.lt_of_succ_lt_succ hs)
            simpa [List.take_succ_cons, countZeros_cons, hai] using this

/-- Queries made by `seqKOnesTree l k` are a subset of `l.toFinset`. -/
theorem queries_seqKOnesTree_subset (l : List (Fin n)) (k : ℕ) (a : BitString n) :
    (seqKOnesTree l k).queries a ⊆ l.toFinset := by
  induction l generalizing k with
  | nil => cases k <;> simp [seqKOnesTree]
  | cons i rest ih =>
    cases k with
    | zero => simp [seqKOnesTree]
    | succ k' =>
      simp only [seqKOnesTree, DecisionTree.queries_node, List.toFinset_cons]
      cases a i
      · simp only [Bool.cond_false]
        exact Finset.insert_subset_insert i (ih (k' + 1))
      · simp only [Bool.cond_true]
        exact Finset.insert_subset_insert i (ih k')

/-- Queries made by `seqKZerosTree l k` are a subset of `l.toFinset`. -/
theorem queries_seqKZerosTree_subset (l : List (Fin n)) (k : ℕ) (a : BitString n) :
    (seqKZerosTree l k).queries a ⊆ l.toFinset := by
  induction l generalizing k with
  | nil => cases k <;> simp [seqKZerosTree]
  | cons i rest ih =>
    cases k with
    | zero => simp [seqKZerosTree]
    | succ k' =>
      simp only [seqKZerosTree, DecisionTree.queries_node, List.toFinset_cons]
      cases a i
      · simp only [Bool.cond_false]
        exact Finset.insert_subset_insert i (ih k')
      · simp only [Bool.cond_true]
        exact Finset.insert_subset_insert i (ih (k' + 1))

/-- Every variable queried by `t.prune ρ` belongs to `ρ.free`. -/
theorem queries_prune_subset_free {β : Type*} (t : DecisionTree (Fin n) β)
    (ρ : PartialAssignment (Fin n)) (a : BitString n) :
    (t.prune ρ).queries a ⊆ ρ.free := by
  induction t generalizing ρ with
  | leaf _ => simp [DecisionTree.prune]
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold DecisionTree.prune
    cases hρ : ρ i with
    | none =>
      rw [DecisionTree.queries_node]
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact PartialAssignment.mem_free.mpr hρ
      · cases ha : a i
        · simp only [ha, Bool.cond_false] at hj
          have hsub := ih₀ (Function.update ρ i (some false)) hj
          rw [PartialAssignment.free_update] at hsub
          exact Finset.mem_of_mem_erase hsub
        · simp only [ha, Bool.cond_true] at hj
          have hsub := ih₁ (Function.update ρ i (some true)) hj
          rw [PartialAssignment.free_update] at hsub
          exact Finset.mem_of_mem_erase hsub
    | some b =>
      cases b
      · exact ih₀ ρ
      · exact ih₁ ρ

/-- When `ρ.Agrees a`, pruning `t` by `ρ` can only shrink the set of queried variables on `a`. -/
theorem queries_prune_subset_queries_of_agrees {β : Type*} (t : DecisionTree (Fin n) β)
    (ρ : PartialAssignment (Fin n)) {a : BitString n} (ha : ρ.Agrees a) :
    (t.prune ρ).queries a ⊆ t.queries a := by
  induction t generalizing ρ with
  | leaf _ => simp [DecisionTree.prune]
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold DecisionTree.prune
    cases hρ : ρ i with
    | none =>
      rw [DecisionTree.queries_node, DecisionTree.queries_node]
      cases hai : a i
      · simp only [Bool.cond_false]
        exact Finset.insert_subset_insert i (ih₀ _ (ha.update hai))
      · simp only [Bool.cond_true]
        exact Finset.insert_subset_insert i (ih₁ _ (ha.update hai))
    | some b =>
      have hab : a i = b := ha i b hρ
      rw [DecisionTree.queries_node, hab]
      cases b
      · simp only [Bool.cond_false]
        exact Finset.Subset.trans (ih₀ ρ ha) (Finset.subset_insert i _)
      · simp only [Bool.cond_true]
        exact Finset.Subset.trans (ih₁ ρ ha) (Finset.subset_insert i _)

/-- If `y` agrees with `a` on all variables queried by `t` on `a`, then `treeCost c t y =
treeCost c t a`. -/
theorem treeCost_eq_of_eq_on_queries {β : Type*} (c : Fin n → ℝ)
    (t : DecisionTree (Fin n) β) {a y : BitString n}
    (h : ∀ i ∈ t.queries a, y i = a i) :
    treeCost c t y = treeCost c t a := by
  induction t with
  | leaf _ => simp [treeCost_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [DecisionTree.queries_node] at h
    have hi : y i = a i := h i (Finset.mem_insert_self i _)
    simp only [treeCost_node, hi]
    cases hai : a i
    · simp only [Bool.cond_false]
      congr 1
      refine ih₀ fun j hj ↦ h j (Finset.mem_insert_of_mem ?_)
      simpa [hai] using hj
    · simp only [Bool.cond_true]
      congr 1
      refine ih₁ fun j hj ↦ h j (Finset.mem_insert_of_mem ?_)
      simpa [hai] using hj

/-- Realizations supported on a coordinate subset `S` (zero outside `S`). -/
def assignsOn (S : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter fun a ↦ ∀ i, i ∉ S → a i = false

/-- Number of `true` coordinates of `a` inside `S`. -/
def weightOn (S : Finset (Fin n)) (a : BitString n) : ℕ :=
  (S.filter fun i ↦ a i = true).card

/-- Number of `false` coordinates of `a` inside `S`. -/
def zeroWeightOn (S : Finset (Fin n)) (a : BitString n) : ℕ :=
  (S.filter fun i ↦ a i = false).card

/-- Product Bernoulli probability restricted to coordinates in `S`. -/
def probOn (p : Fin n → ℝ) (S : Finset (Fin n)) (a : BitString n) : ℝ :=
  ∏ i ∈ S, if a i then p i else 1 - p i

/-- Nonnegativity of `probOn`. -/
theorem probOn_nonneg {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (S : Finset (Fin n)) (a : BitString n) : 0 ≤ probOn p S a := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hp0 i
  · linarith [hp1 i]

/-- `weightOn A b + zeroWeightOn A b = A.card`. -/
theorem weightOn_add_zeroWeightOn (A : Finset (Fin n)) (b : BitString n) :
    weightOn A b + zeroWeightOn A b = A.card := by
  unfold weightOn zeroWeightOn
  have hdisj : Disjoint (A.filter fun i ↦ b i = true) (A.filter fun i ↦ b i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    rw [h1] at h0
    exact Bool.noConfusion h0
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  cases hb : b i <;> simp [hb]

/-- `countOnes lA (A.piecewise bA bR) = weightOn A bA` when `lA.Nodup` and `lA.toFinset = A`. -/
theorem countOnes_piecewise_eq_weightOn {lA : List (Fin n)} (hlA_nd : lA.Nodup)
    (bA bR : BitString n) :
    countOnes lA (lA.toFinset.piecewise bA bR) = weightOn lA.toFinset bA := by
  rw [countOnes_eq_card_filter_toFinset hlA_nd]
  unfold weightOn
  congr 1
  ext i
  by_cases hi : i ∈ lA.toFinset <;> simp [hi]

/-- `countZeros lA (A.piecewise bA bR) = zeroWeightOn A bA` when `lA.Nodup` and
`lA.toFinset = A`. -/
theorem countZeros_piecewise_eq_zeroWeightOn {lA : List (Fin n)} (hlA_nd : lA.Nodup)
    (bA bR : BitString n) :
    countZeros lA (lA.toFinset.piecewise bA bR) = zeroWeightOn lA.toFinset bA := by
  rw [countZeros_eq_card_filter_toFinset hlA_nd]
  unfold zeroWeightOn
  congr 1
  ext i
  by_cases hi : i ∈ lA.toFinset <;> simp [hi]

/-- Sum decomposition over `BitString n` by splitting along a subset `A` and its complement `Aᶜ`. -/
theorem sum_bitString_split (A : Finset (Fin n)) (g : BitString n → ℝ) :
    ∑ a : BitString n, g a =
      ∑ bA ∈ assignsOn A, ∑ bR ∈ assignsOn Aᶜ, g (A.piecewise bA bR) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun a _ ↦
      (fun i ↦ if i ∈ A then a i else false, fun i ↦ if i ∉ A then a i else false))
    ?_ ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_product]
    constructor
    · simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; simp [hi]
    · simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        not_not]
      intro i hi; simp [hi]
  · intro a₁ _ a₂ _ heq
    rw [Prod.mk.injEq] at heq
    funext i
    by_cases hi : i ∈ A
    · have := congrFun heq.1 i; simpa [hi] using this
    · have := congrFun heq.2 i; simpa [hi] using this
  · rintro ⟨bA, bR⟩ hmem
    rw [Finset.mem_product] at hmem
    simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨A.piecewise bA bR, Finset.mem_univ _, ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · funext i
      by_cases hi : i ∈ A
      · simp [Finset.piecewise, hi]
      · simp [hi, hmem.1 i hi]
    · funext i
      by_cases hi : i ∈ A
      · simp [hi, hmem.2 i (by simp [hi])]
      · simp [Finset.piecewise, hi]
  · intro a _
    congr 1
    funext i
    by_cases hi : i ∈ A <;> simp [Finset.piecewise, hi]

/-- Product factorization of `realizationProb` on `A.piecewise bA bR`. -/
theorem realizationProb_piecewise (inst : SSClassInstance n B) (A : Finset (Fin n))
    (bA bR : BitString n) :
    inst.realizationProb (A.piecewise bA bR) =
      probOn inst.prob A bA * probOn inst.prob Aᶜ bR := by
  rw [inst.realizationProb_eq_prod]
  unfold probOn
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.piecewise, hi]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hni : i ∉ A := Finset.mem_compl.mp hi
    simp [Finset.piecewise, hni]

/-- Additivity of Hamming weight on `A.piecewise bA bR`. -/
theorem weight_piecewise (A : Finset (Fin n)) (bA bR : BitString n) :
    weight (A.piecewise bA bR) = weightOn A bA + weightOn Aᶜ bR := by
  rw [← countOnes_finRange, countOnes_eq_card_filter_toFinset (List.nodup_finRange n)]
  unfold weightOn
  have hdisj : Disjoint (A.filter fun i ↦ bA i = true) (Aᶜ.filter fun i ↦ bR i = true) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  by_cases hi : i ∈ A <;> simp [Finset.piecewise, hi]

/-- Additivity of `zeroWeight` on `A.piecewise bA bR`. -/
theorem zeroWeight_piecewise (A : Finset (Fin n)) (bA bR : BitString n) :
    SSClassInstance.zeroWeight (A.piecewise bA bR) = zeroWeightOn A bA + zeroWeightOn Aᶜ bR := by
  rw [SSClassInstance.zeroWeight_eq_card_filter]
  unfold zeroWeightOn
  have hdisj : Disjoint (A.filter fun i ↦ bA i = false) (Aᶜ.filter fun i ↦ bR i = false) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  by_cases hi : i ∈ A <;> simp [Finset.piecewise, hi]

private theorem probOn_erase_update (p : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (b : BitString n) (v : Bool) :
    probOn p S (Function.update b i v) =
      (if v then p i else 1 - p i) * probOn p (S.erase i) b := by
  unfold probOn
  rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem weightOn_erase_update {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (b : BitString n) (v : Bool) :
    weightOn S (Function.update b i v) = (if v then 1 else 0) + weightOn (S.erase i) b := by
  unfold weightOn
  have hpart : (S.filter fun j ↦ Function.update b i v j = true) =
      (if v then {i} else ∅) ∪ ((S.erase i).filter fun j ↦ b j = true) := by
    ext j
    by_cases hji : j = i
    · subst hji
      cases v <;> simp [hi]
    · cases v <;> simp [hji, Function.update_of_ne]
  rw [hpart]
  cases v
  · simp
  · simp only [↓reduceIte]
    rw [Finset.card_union_of_disjoint]
    · simp
    · simp

private theorem sum_assignsOn_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (g : BitString n → ℝ) :
    ∑ a ∈ assignsOn S, g a =
      ∑ b ∈ assignsOn (S.erase i),
        (g (Function.update b i true) + g (Function.update b i false)) := by
  classical
  have hsplit : assignsOn S =
      ((assignsOn (S.erase i)).image (fun b ↦ Function.update b i true)) ∪
      ((assignsOn (S.erase i)).image (fun b ↦ Function.update b i false)) := by
    ext a
    simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro ha
      let b := Function.update a i false
      have hb : ∀ j, j ∉ S.erase i → b j = false := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp [b]
        · have hjS : j ∉ S := fun h ↦ hj (Finset.mem_erase.mpr ⟨hji, h⟩)
          simp [b, Function.update_of_ne hji, ha j hjS]
      cases hai : a i
      · right
        refine ⟨b, hb, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [hai]
        · simp [b, Function.update_of_ne hji]
      · left
        refine ⟨b, hb, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [hai]
        · simp [b, Function.update_of_ne hji]
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · intro j hjS
        have hji : j ≠ i := fun h ↦ hjS (h ▸ hi)
        rw [Function.update_of_ne hji]
        exact hb j (fun h ↦ hjS (Finset.mem_of_mem_erase h))
      · intro j hjS
        have hji : j ≠ i := fun h ↦ hjS (h ▸ hi)
        rw [Function.update_of_ne hji]
        exact hb j (fun h ↦ hjS (Finset.mem_of_mem_erase h))
  have hdisj : Disjoint ((assignsOn (S.erase i)).image (fun b ↦ Function.update b i true))
      ((assignsOn (S.erase i)).image (fun b ↦ Function.update b i false)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp h2
    have := congrFun heq i
    simp at this
  have hinj_t : Set.InjOn (fun b : BitString n ↦ Function.update b i true)
      (assignsOn (S.erase i)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    funext j
    by_cases hji : j = i
    · subst hji
      have h1 := (Finset.mem_filter.mp hb₁).2 j (Finset.notMem_erase j S)
      have h2 := (Finset.mem_filter.mp hb₂).2 j (Finset.notMem_erase j S)
      rw [h1, h2]
    · have := congrFun heq j
      simpa [Function.update_of_ne hji] using this
  have hinj_f : Set.InjOn (fun b : BitString n ↦ Function.update b i false)
      (assignsOn (S.erase i)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    funext j
    by_cases hji : j = i
    · subst hji
      have h1 := (Finset.mem_filter.mp hb₁).2 j (Finset.notMem_erase j S)
      have h2 := (Finset.mem_filter.mp hb₂).2 j (Finset.notMem_erase j S)
      rw [h1, h2]
    · have := congrFun heq j
      simpa [Function.update_of_ne hji] using this
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj_t, Finset.sum_image hinj_f,
    Finset.sum_add_distrib]

/-- Probability of having at least `k` ones on coordinate subset `S`. -/
def kOfNProb (p : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ a ∈ (assignsOn S).filter (fun a ↦ k ≤ weightOn S a), probOn p S a

/-- Expected verification cost of strategy `t` on `{a ∈ assignsOn S | k ≤ weightOn S a}`. -/
def kOfNCost (c p : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ) (t : DecisionTree (Fin n) Bool) : ℝ :=
  ∑ a ∈ (assignsOn S).filter (fun a ↦ k ≤ weightOn S a), treeCost c t a * probOn p S a

/-- Sum formula for `kOfNCost`. -/
theorem kOfNCost_eq_sum (c p : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ)
    (t : DecisionTree (Fin n) Bool) :
    kOfNCost c p S k t =
      ∑ a ∈ (assignsOn S).filter (fun a ↦ k ≤ weightOn S a),
        treeCost c t a * probOn p S a := by rfl

private theorem sum_probOn_assignsOn (p : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ a ∈ assignsOn S, probOn p S a = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have hempty : assignsOn (∅ : Finset (Fin n)) = {fun _ ↦ false} := by
      ext a
      simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, forall_const]
      constructor
      · intro h; funext i; exact h i
      · rintro rfl _; rfl
    rw [hempty, Finset.sum_singleton, probOn, Finset.prod_empty]
  | insert i S hi ih =>
    have hiS : i ∈ insert i S := Finset.mem_insert_self i S
    rw [sum_assignsOn_erase hiS, Finset.erase_insert hi]
    have hstep : ∀ b ∈ assignsOn S,
        probOn p (insert i S) (Function.update b i true) +
        probOn p (insert i S) (Function.update b i false) = probOn p S b := by
      intro b _
      rw [probOn_erase_update p hiS b true, probOn_erase_update p hiS b false,
        Finset.erase_insert hi]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    rw [Finset.sum_congr rfl hstep, ih]

private theorem kOfNProb_zero (p : Fin n → ℝ) (S : Finset (Fin n)) :
    kOfNProb p S 0 = 1 := by
  unfold kOfNProb
  have hfilt : (assignsOn S).filter (fun a ↦ 0 ≤ weightOn S a) = assignsOn S := by
    ext a; simp
  rw [hfilt, sum_probOn_assignsOn]

private theorem kOfNProb_erase (p : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (k : ℕ) :
    kOfNProb p S (k + 1) =
      p i * kOfNProb p (S.erase i) k + (1 - p i) * kOfNProb p (S.erase i) (k + 1) := by
  unfold kOfNProb
  rw [Finset.sum_filter, sum_assignsOn_erase hi]
  have hterm : ∀ b ∈ assignsOn (S.erase i),
      (if k + 1 ≤ weightOn S (Function.update b i true) then
        probOn p S (Function.update b i true) else 0) +
      (if k + 1 ≤ weightOn S (Function.update b i false) then
        probOn p S (Function.update b i false) else 0) =
      p i * (if k ≤ weightOn (S.erase i) b then probOn p (S.erase i) b else 0) +
      (1 - p i) * (if k + 1 ≤ weightOn (S.erase i) b then probOn p (S.erase i) b else 0) := by
    intro b _
    rw [weightOn_erase_update hi b true, weightOn_erase_update hi b false,
      probOn_erase_update p hi b true, probOn_erase_update p hi b false]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    have h1 : (k + 1 ≤ 1 + weightOn (S.erase i) b) ↔ (k ≤ weightOn (S.erase i) b) := by omega
    simp only [h1]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter]

/-- Predicate that decision tree `t` uses only queries in `S` and verifies `k ≤ weightOn S a`
on `assignsOn S`. -/
def VerifiesKOnesOn (S : Finset (Fin n)) (k : ℕ) (t : DecisionTree (Fin n) Bool) : Prop :=
  (∀ a, t.queries a ⊆ S) ∧
    ∀ a ∈ assignsOn S, t.eval a = decide (k ≤ weightOn S a)

/-- Constructor for `VerifiesKOnesOn`. -/
theorem verifiesKOnesOn_of_queries_eval {S : Finset (Fin n)} {k : ℕ}
    {t : DecisionTree (Fin n) Bool} (hq : ∀ a, t.queries a ⊆ S)
    (he : ∀ a ∈ assignsOn S, t.eval a = decide (k ≤ weightOn S a)) :
    VerifiesKOnesOn S k t :=
  ⟨hq, he⟩

private theorem kOfNCost_node (c p : Fin n → ℝ) {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (k : ℕ) {t₀ t₁ : DecisionTree (Fin n) Bool}
    (hq₀ : ∀ a, t₀.queries a ⊆ S.erase j) (hq₁ : ∀ a, t₁.queries a ⊆ S.erase j) :
    kOfNCost c p S (k + 1) (.node j t₀ t₁) =
      c j * kOfNProb p S (k + 1) +
      p j * kOfNCost c p (S.erase j) k t₁ +
      (1 - p j) * kOfNCost c p (S.erase j) (k + 1) t₀ := by
  unfold kOfNCost kOfNProb
  rw [Finset.sum_filter, sum_assignsOn_erase hj]
  have hterm : ∀ b ∈ assignsOn (S.erase j),
      (if k + 1 ≤ weightOn S (Function.update b j true) then
        treeCost c (.node j t₀ t₁) (Function.update b j true) *
          probOn p S (Function.update b j true) else 0) +
      (if k + 1 ≤ weightOn S (Function.update b j false) then
        treeCost c (.node j t₀ t₁) (Function.update b j false) *
          probOn p S (Function.update b j false) else 0) =
      c j * ((if k + 1 ≤ weightOn S (Function.update b j true) then
          probOn p S (Function.update b j true) else 0) +
        (if k + 1 ≤ weightOn S (Function.update b j false) then
          probOn p S (Function.update b j false) else 0)) +
      p j * (if k ≤ weightOn (S.erase j) b then
        treeCost c t₁ b * probOn p (S.erase j) b else 0) +
      (1 - p j) * (if k + 1 ≤ weightOn (S.erase j) b then
        treeCost c t₀ b * probOn p (S.erase j) b else 0) := by
    intro b _
    have ht₁_eq : treeCost c t₁ (Function.update b j true) = treeCost c t₁ b := by
      refine treeCost_eq_of_eq_on_queries c t₁ fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase (hq₁ b hi)) true b
    have ht₀_eq : treeCost c t₀ (Function.update b j false) = treeCost c t₀ b := by
      refine treeCost_eq_of_eq_on_queries c t₀ fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase (hq₀ b hi)) false b
    rw [treeCost_node, treeCost_node, Function.update_self, Function.update_self,
      Bool.cond_true, Bool.cond_false, ht₁_eq, ht₀_eq,
      weightOn_erase_update hj b true, weightOn_erase_update hj b false,
      probOn_erase_update p hj b true, probOn_erase_update p hj b false]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    have h1 : (k + 1 ≤ 1 + weightOn (S.erase j) b) ↔ (k ≤ weightOn (S.erase j) b) := by omega
    simp only [h1]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [← Finset.sum_filter (s := assignsOn (S.erase j)) (p := fun b ↦ k ≤ weightOn (S.erase j) b),
    ← Finset.sum_filter (s := assignsOn (S.erase j))
      (p := fun b ↦ k + 1 ≤ weightOn (S.erase j) b)]
  congr 3
  rw [Finset.sum_filter, sum_assignsOn_erase hj]

private theorem verifiesKOnesOn_seqKOnesTree {S : Finset (Fin n)} {l : List (Fin n)}
    (hl_nd : l.Nodup) (hl_eq : l.toFinset = S) (k : ℕ) :
    VerifiesKOnesOn S k (seqKOnesTree l k) := by
  refine ⟨fun a ↦ hl_eq ▸ queries_seqKOnesTree_subset l k a, fun a _ ↦ ?_⟩
  rw [eval_seqKOnesTree, countOnes_eq_card_filter_toFinset hl_nd, hl_eq]
  rfl

private theorem kOfNCost_swap_one {c p : Fin n → ℝ} {S : Finset (Fin n)} {j i : Fin n}
    (hj : j ∈ S) (hi : i ∈ S) (hji : j ≠ i) {π' : List (Fin n)}
    (hπ'_eq : π'.toFinset = (S.erase j).erase i)
    (hord : c i * p j ≤ c j * p i) :
    kOfNCost c p S 1 (seqKOnesTree (i :: j :: π') 1) ≤
      kOfNCost c p S 1 (seqKOnesTree (j :: i :: π') 1) := by
  have hi_er : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
  have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
  have her_comm : (S.erase j).erase i = (S.erase i).erase j := Finset.erase_right_comm
  have hsub_iπ : ∀ a, (seqKOnesTree (i :: π') 1).queries a ⊆ S.erase j := fun a ↦ by
    refine Finset.Subset.trans (queries_seqKOnesTree_subset _ 1 a) ?_
    rw [List.toFinset_cons, hπ'_eq, Finset.insert_erase hi_er]
  have hsub_jπ : ∀ a, (seqKOnesTree (j :: π') 1).queries a ⊆ S.erase i := fun a ↦ by
    refine Finset.Subset.trans (queries_seqKOnesTree_subset _ 1 a) ?_
    rw [List.toFinset_cons, hπ'_eq, her_comm, Finset.insert_erase hj_er]
  have hsub_π_ji : ∀ a, (seqKOnesTree π' 1).queries a ⊆ (S.erase j).erase i := fun a ↦
    hπ'_eq ▸ queries_seqKOnesTree_subset _ 1 a
  have hsub_π_ij : ∀ a, (seqKOnesTree π' 1).queries a ⊆ (S.erase i).erase j := fun a ↦
    her_comm ▸ hsub_π_ji a
  have hleaf_zero : ∀ T, kOfNCost c p T 0 (.leaf true) = 0 := fun T ↦ by
    simp [kOfNCost]
  have h_ji : kOfNCost c p S 1 (seqKOnesTree (j :: i :: π') 1) =
      c j * kOfNProb p S 1 +
      (1 - p j) * (c i * kOfNProb p (S.erase j) 1 +
        (1 - p i) * kOfNCost c p ((S.erase j).erase i) 1 (seqKOnesTree π' 1)) := by
    have h1 : seqKOnesTree (j :: i :: π') 1 =
        .node j (seqKOnesTree (i :: π') 1) (.leaf true) := rfl
    have h2 : seqKOnesTree (i :: π') 1 = .node i (seqKOnesTree π' 1) (.leaf true) := by
      cases π' <;> rfl
    rw [h1, kOfNCost_node c p hj 0 hsub_iπ (fun _ ↦ by simp), hleaf_zero, mul_zero, add_zero]
    rw [h2, kOfNCost_node c p hi_er 0 hsub_π_ji (fun _ ↦ by simp), hleaf_zero, mul_zero, add_zero]
  have h_ij : kOfNCost c p S 1 (seqKOnesTree (i :: j :: π') 1) =
      c i * kOfNProb p S 1 +
      (1 - p i) * (c j * kOfNProb p (S.erase i) 1 +
        (1 - p j) * kOfNCost c p ((S.erase i).erase j) 1 (seqKOnesTree π' 1)) := by
    have h1 : seqKOnesTree (i :: j :: π') 1 =
        .node i (seqKOnesTree (j :: π') 1) (.leaf true) := rfl
    have h2 : seqKOnesTree (j :: π') 1 = .node j (seqKOnesTree π' 1) (.leaf true) := by
      cases π' <;> rfl
    rw [h1, kOfNCost_node c p hi 0 hsub_jπ (fun _ ↦ by simp), hleaf_zero, mul_zero, add_zero]
    rw [h2, kOfNCost_node c p hj_er 0 hsub_π_ij (fun _ ↦ by simp), hleaf_zero, mul_zero, add_zero]
  have hpS_i : kOfNProb p S 1 = p i + (1 - p i) * kOfNProb p (S.erase i) 1 := by
    rw [kOfNProb_erase p hi 0, kOfNProb_zero, mul_one]
  have hp_ej : kOfNProb p (S.erase j) 1 =
      p i + (1 - p i) * kOfNProb p ((S.erase j).erase i) 1 := by
    rw [kOfNProb_erase p hi_er 0, kOfNProb_zero, mul_one]
  have hp_ei : kOfNProb p (S.erase i) 1 =
      p j + (1 - p j) * kOfNProb p ((S.erase i).erase j) 1 := by
    rw [kOfNProb_erase p hj_er 0, kOfNProb_zero, mul_one]
  rw [h_ij, h_ji, her_comm, hp_ej, her_comm, hp_ei]
  rw [hp_ei] at hpS_i
  have hdiff :
      (c j * kOfNProb p S 1 +
        (1 - p j) * (c i * (p i + (1 - p i) * kOfNProb p ((S.erase i).erase j) 1) +
          (1 - p i) * kOfNCost c p ((S.erase i).erase j) 1 (seqKOnesTree π' 1))) -
      (c i * kOfNProb p S 1 +
        (1 - p i) * (c j * (p j + (1 - p j) * kOfNProb p ((S.erase i).erase j) 1) +
          (1 - p j) * kOfNCost c p ((S.erase i).erase j) 1 (seqKOnesTree π' 1))) =
      c j * p i - c i * p j := by
    rw [hpS_i]
    ring
  linarith

private theorem treeCost_seqKOnesTree_swap_ge_two (c : Fin n → ℝ) (j i : Fin n)
    (π' : List (Fin n)) (k : ℕ) (a : BitString n) :
    treeCost c (seqKOnesTree (i :: j :: π') (k + 2)) a =
      treeCost c (seqKOnesTree (j :: i :: π') (k + 2)) a := by
  simp only [seqKOnesTree, treeCost_node]
  cases a i <;> cases a j <;> simp only [Bool.cond_false, Bool.cond_true] <;> ring

private theorem queries_prune_child_subset {S : Finset (Fin n)} {j : Fin n}
    {tChild tParent : DecisionTree (Fin n) Bool} (b : Bool)
    (hparent : ∀ a, tParent.queries a ⊆ S)
    (hbranch : ∀ a, tChild.queries (Function.update a j b) ⊆
      tParent.queries (Function.update a j b))
    (a : BitString n) :
    (tChild.prune (Function.update PartialAssignment.empty j (some b))).queries a ⊆ S.erase j := by
  set t' := tChild.prune (Function.update PartialAssignment.empty j (some b))
  intro x hx
  have hfree := queries_prune_subset_free tChild _ a hx
  rw [PartialAssignment.free_update, PartialAssignment.free_empty] at hfree
  have hxj : x ≠ j := Finset.ne_of_mem_erase hfree
  have hsub := queries_prune_subset_queries_of_agrees tChild
    (Function.update PartialAssignment.empty j (some b))
    ((PartialAssignment.agrees_empty (Function.update a j b)).update
      (Function.update_self j b a))
  have hqeq : t'.queries (Function.update a j b) = t'.queries a := by
    refine DecisionTree.queries_eq_of_forall_mem_queries t' fun y hy ↦ ?_
    have hfree_y := queries_prune_subset_free tChild _ a hy
    rw [PartialAssignment.free_update, PartialAssignment.free_empty] at hfree_y
    exact Function.update_of_ne (Finset.ne_of_mem_erase hfree_y) b a
  rw [← hqeq] at hx
  exact Finset.mem_erase.mpr ⟨hxj, hparent _ (hbranch a (hsub hx))⟩

/-- **Core optimality of `c_i / p_i` ordering for `k`-of-`m` 1-verification**:
on any coordinate subset `S`, any duplicate-free list `π` of `S` ordered by
`c i * p j ≤ c j * p i` minimizes `kOfNCost c p S k` among all adaptive decision trees
verifying `k` ones on `S`. -/
theorem kOfNCost_seqKOnesTree_le {c p : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∀ (π : List (Fin n)), π.Nodup → π.toFinset = S →
        π.Pairwise (fun i j ↦ c i * p j ≤ c j * p i) →
        ∀ (k : ℕ) (t : DecisionTree (Fin n) Bool), VerifiesKOnesOn S k t →
          kOfNCost c p S k (seqKOnesTree π k) ≤ kOfNCost c p S k t := by
  intro m
  induction m with
  | zero =>
    intro S hSc π _ _ _ k t _
    have hS : S = ∅ := Finset.card_eq_zero.mp hSc
    subst hS
    cases k with
    | zero =>
      simp only [seqKOnesTree, kOfNCost, treeCost_leaf, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun a _ ↦
        mul_nonneg (treeCost_nonneg hc t a) (probOn_nonneg hp0 hp1 ∅ a)
    | succ k' =>
      have hfilt : (assignsOn (∅ : Finset (Fin n))).filter
          (fun a ↦ k' + 1 ≤ weightOn ∅ a) = ∅ := by
        ext a; simp [weightOn]
      unfold kOfNCost
      rw [hfilt]
      simp
  | succ m ih =>
    intro S hSc π hπ_nd hπ_eq hπ_pw k t ht
    cases k with
    | zero =>
      simp only [seqKOnesTree, kOfNCost, treeCost_leaf, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun a _ ↦
        mul_nonneg (treeCost_nonneg hc t a) (probOn_nonneg hp0 hp1 S a)
    | succ k' =>
      by_cases hkl : S.card < k' + 1
      · have hfilt : (assignsOn S).filter (fun a ↦ k' + 1 ≤ weightOn S a) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          have hw : weightOn S a ≤ S.card := Finset.card_filter_le _ _
          omega
        unfold kOfNCost
        rw [hfilt]
        simp
      · push Not at hkl
        let tp := t.prune PartialAssignment.empty
        have htp_cost : kOfNCost c p S (k' + 1) tp ≤ kOfNCost c p S (k' + 1) t := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (treeCost_prune_empty_le hc t a)
            (probOn_nonneg hp0 hp1 S a)
        have htp_ver : VerifiesKOnesOn S (k' + 1) tp := by
          refine ⟨fun a ↦ Finset.Subset.trans
              (queries_prune_subset_queries_of_agrees t .empty (PartialAssignment.agrees_empty a))
              (ht.1 a),
            fun a ha ↦ ?_⟩
          rw [DecisionTree.eval_prune_empty]
          exact ht.2 a ha
        suffices hgoal : kOfNCost c p S (k' + 1) (seqKOnesTree π (k' + 1)) ≤
            kOfNCost c p S (k' + 1) tp from le_trans hgoal htp_cost
        cases htp_eq : tp with
        | leaf b =>
          exfalso
          let a1 : BitString n := fun i ↦ decide (i ∈ S)
          let a0 : BitString n := fun _ ↦ false
          have ha1 : a1 ∈ assignsOn S := by simp [assignsOn, a1]
          have ha0 : a0 ∈ assignsOn S := by simp [assignsOn, a0]
          have hw1 : weightOn S a1 = S.card := by
            unfold weightOn a1
            rw [Finset.filter_true_of_mem (fun i hi ↦ by simp [hi])]
          have hw0 : weightOn S a0 = 0 := by simp [weightOn, a0]
          have h1 := htp_ver.2 a1 ha1
          have h0 := htp_ver.2 a0 ha0
          rw [htp_eq, DecisionTree.eval_leaf, hw1] at h1
          rw [htp_eq, DecisionTree.eval_leaf, hw0] at h0
          have h1t : b = true := by simpa [hkl] using h1
          have h0f : b = false := by simpa using h0
          rw [h1t] at h0f
          exact Bool.noConfusion h0f
        | node j t₀ t₁ =>
          have hjS : j ∈ S := by
            have := htp_ver.1 (fun _ ↦ false)
            rw [htp_eq, DecisionTree.queries_node] at this
            exact this (Finset.mem_insert_self j _)
          let t₀' := t₀.prune (Function.update PartialAssignment.empty j (some false))
          let t₁' := t₁.prune (Function.update PartialAssignment.empty j (some true))
          have hq₀ : ∀ a, t₀'.queries a ⊆ S.erase j :=
            queries_prune_child_subset false htp_ver.1 fun a x hx ↦ by
              rw [htp_eq, DecisionTree.queries_node, Function.update_self, Bool.cond_false]
              exact Finset.mem_insert_of_mem hx
          have hq₁ : ∀ a, t₁'.queries a ⊆ S.erase j :=
            queries_prune_child_subset true htp_ver.1 fun a x hx ↦ by
              rw [htp_eq, DecisionTree.queries_node, Function.update_self, Bool.cond_true]
              exact Finset.mem_insert_of_mem hx
          have ht₀'_ver : VerifiesKOnesOn (S.erase j) (k' + 1) t₀' := by
            refine ⟨hq₀, fun b hb ↦ ?_⟩
            have hbj : b j = false := (Finset.mem_filter.mp hb).2 j (Finset.notMem_erase j S)
            have hag : PartialAssignment.Agrees
                (Function.update PartialAssignment.empty j (some false)) b :=
              (PartialAssignment.agrees_empty b).update hbj
            have hbS : b ∈ assignsOn S := by
              simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              intro x hxS
              exact hb x fun h ↦ hxS (Finset.mem_of_mem_erase h)
            have hev := htp_ver.2 b hbS
            rw [htp_eq, DecisionTree.eval_node, hbj, Bool.cond_false] at hev
            rw [DecisionTree.eval_prune_of_agrees t₀ _ hag, hev]
            have hw : weightOn S b = weightOn (S.erase j) b := by
              have hupd : Function.update b j false = b :=
                Function.update_eq_self_iff.mpr hbj.symm
              calc weightOn S b = weightOn S (Function.update b j false) := by rw [hupd]
                _ = weightOn (S.erase j) b := by rw [weightOn_erase_update hjS b false]; simp
            rw [hw]
          have ht₁'_ver : VerifiesKOnesOn (S.erase j) k' t₁' := by
            refine ⟨hq₁, fun b hb ↦ ?_⟩
            let b1 := Function.update b j true
            have hag : PartialAssignment.Agrees
                (Function.update PartialAssignment.empty j (some true)) b1 :=
              (PartialAssignment.agrees_empty b1).update (Function.update_self j true b)
            have hb1S : b1 ∈ assignsOn S := by
              simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              intro x hxS
              have hxj : x ≠ j := fun h ↦ hxS (h ▸ hjS)
              simp only [b1, Function.update_of_ne hxj]
              exact hb x fun h ↦ hxS (Finset.mem_of_mem_erase h)
            have hev := htp_ver.2 b1 hb1S
            simp only [htp_eq, DecisionTree.eval_node, b1, Function.update_self,
              Bool.cond_true] at hev
            have hev_eq : t₁'.eval b = t₁'.eval b1 := by
              refine (DecisionTree.eval_eq_of_forall_mem_queries t₁' fun x hx ↦ ?_).symm
              exact Function.update_of_ne (Finset.ne_of_mem_erase (hq₁ b hx)) true b
            rw [hev_eq, DecisionTree.eval_prune_of_agrees t₁ _ hag, hev]
            rw [weightOn_erase_update hjS b true]
            simp only [↓reduceIte, decide_eq_decide]
            omega
          have hnode_le : kOfNCost c p S (k' + 1) (.node j t₀' t₁') ≤
              kOfNCost c p S (k' + 1) (.node j t₀ t₁) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (probOn_nonneg hp0 hp1 S a)
            simp only [treeCost_node]
            cases haj : a j
            · simp only [Bool.cond_false]
              linarith [treeCost_prune_le_of_agrees hc t₀ _
                ((PartialAssignment.agrees_empty a).update haj)]
            · simp only [Bool.cond_true]
              linarith [treeCost_prune_le_of_agrees hc t₁ _
                ((PartialAssignment.agrees_empty a).update haj)]
          have her_card : (S.erase j).card = m := by
            have := Finset.card_erase_of_mem hjS
            omega
          let π_rem := π.filter (· ≠ j)
          have hπ_rem_nd : π_rem.Nodup := hπ_nd.filter _
          have hπ_rem_eq : π_rem.toFinset = S.erase j := by
            ext x; simp [π_rem, ← hπ_eq, and_comm]
          have hπ_rem_pw : π_rem.Pairwise (fun a b ↦ c a * p b ≤ c b * p a) :=
            hπ_pw.filter _
          have hih₀ := ih (S.erase j) her_card π_rem hπ_rem_nd hπ_rem_eq hπ_rem_pw (k' + 1)
            t₀' ht₀'_ver
          have hih₁ := ih (S.erase j) her_card π_rem hπ_rem_nd hπ_rem_eq hπ_rem_pw k'
            t₁' ht₁'_ver
          have hstep1 : kOfNCost c p S (k' + 1) (seqKOnesTree (j :: π_rem) (k' + 1)) ≤
              kOfNCost c p S (k' + 1) (.node j t₀' t₁') := by
            simp only [seqKOnesTree]
            rw [kOfNCost_node c p hjS k'
              (fun a ↦ hπ_rem_eq ▸ queries_seqKOnesTree_subset π_rem (k' + 1) a)
              (fun a ↦ hπ_rem_eq ▸ queries_seqKOnesTree_subset π_rem k' a)]
            rw [kOfNCost_node c p hjS k' hq₀ hq₁]
            have hpj0 : 0 ≤ p j := hp0 j
            have hpj1 : 0 ≤ 1 - p j := sub_nonneg.mpr (hp1 j)
            linarith [mul_le_mul_of_nonneg_left hih₁ hpj0, mul_le_mul_of_nonneg_left hih₀ hpj1]
          cases hπ_cons : π with
          | nil =>
            have hS0 : S = ∅ := by rw [← hπ_eq, hπ_cons]; rfl
            rw [hS0, Finset.card_empty] at hSc
            exact Nat.noConfusion hSc
          | cons iStar π_tail =>
            rw [hπ_cons] at hπ_nd hπ_eq hπ_pw
            rw [List.nodup_cons] at hπ_nd
            rw [List.pairwise_cons] at hπ_pw
            by_cases hjeq : j = iStar
            · subst hjeq
              have hrem_eq : π_rem = π_tail := by
                simp only [π_rem, hπ_cons, List.filter_cons, ne_eq, not_true_eq_false,
                  decide_false, Bool.false_eq_true, ↓reduceIte]
                exact List.filter_eq_self.mpr fun x hx ↦
                  decide_eq_true fun hxj ↦ hπ_nd.1 (hxj ▸ hx)
              rw [hrem_eq] at hstep1
              exact le_trans hstep1 hnode_le
            · have hiS : iStar ∈ S := by
                rw [← hπ_eq, List.toFinset_cons]
                exact Finset.mem_insert_self iStar _
              have hj_tail : j ∈ π_tail := by
                have hj_mem : j ∈ iStar :: π_tail := List.mem_toFinset.mp (hπ_eq ▸ hjS)
                exact (List.mem_cons.mp hj_mem).resolve_left hjeq
              have hord : c iStar * p j ≤ c j * p iStar := hπ_pw.1 j hj_tail
              let π' := π_tail.filter (· ≠ j)
              have hπ_rem_cons : π_rem = iStar :: π' := by
                simp only [π_rem, hπ_cons, List.filter_cons, ne_eq, Ne.symm hjeq,
                  not_false_eq_true, decide_true, ↓reduceIte, π']
              have hπ'_nd : π'.Nodup := hπ_nd.2.filter _
              have hπ'_eq : π'.toFinset = (S.erase j).erase iStar := by
                ext x
                simp only [π', List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
                  Finset.mem_erase, ne_eq, ← hπ_eq, List.toFinset_cons, Finset.mem_insert]
                constructor
                · rintro ⟨hx, hxj⟩
                  exact ⟨fun h ↦ hπ_nd.1 (h ▸ hx), hxj, Or.inr hx⟩
                · rintro ⟨hxi, hxj, rfl | hx⟩
                  · exact absurd rfl hxi
                  · exact ⟨hx, hxj⟩
              have hswap : kOfNCost c p S (k' + 1) (seqKOnesTree (iStar :: j :: π') (k' + 1)) ≤
                  kOfNCost c p S (k' + 1) (seqKOnesTree (j :: iStar :: π') (k' + 1)) := by
                cases k' with
                | zero => exact kOfNCost_swap_one hjS hiS hjeq hπ'_eq hord
                | succ k'' =>
                  apply le_of_eq
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [treeCost_seqKOnesTree_swap_ge_two]
              have heri_card : (S.erase iStar).card = m := by
                have := Finset.card_erase_of_mem hiS
                omega
              have htail_eq : π_tail.toFinset = S.erase iStar := by
                rw [← hπ_eq, List.toFinset_cons, Finset.erase_insert]
                simpa using hπ_nd.1
              have hjπ'_nd : (j :: π').Nodup := by
                rw [List.nodup_cons]
                refine ⟨fun h ↦ ?_, hπ'_nd⟩
                have := (List.mem_filter.mp h).2
                simp at this
              have hjπ'_eq : (j :: π').toFinset = S.erase iStar := by
                rw [List.toFinset_cons, hπ'_eq, Finset.erase_right_comm,
                  Finset.insert_erase (Finset.mem_erase.mpr ⟨hjeq, hjS⟩)]
              have hih_i₀ := ih (S.erase iStar) heri_card π_tail hπ_nd.2 htail_eq hπ_pw.2
                (k' + 1) (seqKOnesTree (j :: π') (k' + 1))
                (verifiesKOnesOn_seqKOnesTree hjπ'_nd hjπ'_eq (k' + 1))
              have hih_i₁ := ih (S.erase iStar) heri_card π_tail hπ_nd.2 htail_eq hπ_pw.2
                k' (seqKOnesTree (j :: π') k')
                (verifiesKOnesOn_seqKOnesTree hjπ'_nd hjπ'_eq k')
              have hstep2 : kOfNCost c p S (k' + 1) (seqKOnesTree (iStar :: π_tail) (k' + 1)) ≤
                  kOfNCost c p S (k' + 1) (seqKOnesTree (iStar :: j :: π') (k' + 1)) := by
                have hseq1 : seqKOnesTree (iStar :: π_tail) (k' + 1) =
                    .node iStar (seqKOnesTree π_tail (k' + 1)) (seqKOnesTree π_tail k') := rfl
                have hseq2 : seqKOnesTree (iStar :: j :: π') (k' + 1) =
                    .node iStar (seqKOnesTree (j :: π') (k' + 1))
                      (seqKOnesTree (j :: π') k') := rfl
                rw [hseq1, hseq2]
                rw [kOfNCost_node c p hiS k'
                  (fun a ↦ htail_eq ▸ queries_seqKOnesTree_subset π_tail (k' + 1) a)
                  (fun a ↦ htail_eq ▸ queries_seqKOnesTree_subset π_tail k' a)]
                rw [kOfNCost_node c p hiS k'
                  (fun a ↦ hjπ'_eq ▸ queries_seqKOnesTree_subset (j :: π') (k' + 1) a)
                  (fun a ↦ hjπ'_eq ▸ queries_seqKOnesTree_subset (j :: π') k' a)]
                have hpi0 : 0 ≤ p iStar := hp0 iStar
                have hpi1 : 0 ≤ 1 - p iStar := sub_nonneg.mpr (hp1 iStar)
                linarith [mul_le_mul_of_nonneg_left hih_i₁ hpi0,
                  mul_le_mul_of_nonneg_left hih_i₀ hpi1]
              rw [hπ_rem_cons] at hstep1
              exact le_trans hstep2 (le_trans hswap (le_trans hstep1 hnode_le))

/-- Flip the `false` and `true` branches at every internal node of a decision tree. -/
def flipTree {β : Type*} : DecisionTree (Fin n) β → DecisionTree (Fin n) β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node i (flipTree t₁) (flipTree t₀)

private theorem eval_flipTree {β : Type*} (t : DecisionTree (Fin n) β) (a : BitString n) :
    (flipTree t).eval a = t.eval (fun i ↦ !a i) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [flipTree, DecisionTree.eval_node]
    cases a i <;> simp [ih₀, ih₁]

private theorem treeCost_flipTree {β : Type*} (c : Fin n → ℝ) (t : DecisionTree (Fin n) β)
    (a : BitString n) :
    treeCost c (flipTree t) a = treeCost c t (fun i ↦ !a i) := by
  induction t with
  | leaf _ => simp [flipTree, treeCost_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [flipTree, treeCost_node]
    cases a i <;> simp [ih₀, ih₁]

private theorem queries_flipTree {β : Type*} (t : DecisionTree (Fin n) β) (a : BitString n) :
    (flipTree t).queries a = t.queries (fun i ↦ !a i) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [flipTree, DecisionTree.queries_node]
    cases a i <;> simp [ih₀, ih₁]

private theorem flipTree_seqKOnesTree (l : List (Fin n)) (k : ℕ) :
    flipTree (seqKOnesTree l k) = seqKZerosTree l k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons i rest ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [seqKOnesTree, seqKZerosTree, flipTree, ih]

/-- Expected verification cost of strategy `t` on `{a ∈ assignsOn S | k ≤ zeroWeightOn S a}`. -/
def kOfNZerosCost (c p : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ)
    (t : DecisionTree (Fin n) Bool) : ℝ :=
  ∑ a ∈ (assignsOn S).filter (fun a ↦ k ≤ zeroWeightOn S a), treeCost c t a * probOn p S a

/-- Sum formula for `kOfNZerosCost`. -/
theorem kOfNZerosCost_eq_sum (c p : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ)
    (t : DecisionTree (Fin n) Bool) :
    kOfNZerosCost c p S k t =
      ∑ a ∈ (assignsOn S).filter (fun a ↦ k ≤ zeroWeightOn S a),
        treeCost c t a * probOn p S a := by rfl

/-- Predicate that `t` queries only in `S` and verifies `k ≤ zeroWeightOn S a` on `assignsOn S`. -/
def VerifiesKZerosOn (S : Finset (Fin n)) (k : ℕ) (t : DecisionTree (Fin n) Bool) : Prop :=
  (∀ a, t.queries a ⊆ S) ∧
    ∀ a ∈ assignsOn S, t.eval a = decide (k ≤ zeroWeightOn S a)

/-- Constructor for `VerifiesKZerosOn`. -/
theorem verifiesKZerosOn_of_queries_eval {S : Finset (Fin n)} {k : ℕ}
    {t : DecisionTree (Fin n) Bool} (hq : ∀ a, t.queries a ⊆ S)
    (he : ∀ a ∈ assignsOn S, t.eval a = decide (k ≤ zeroWeightOn S a)) :
    VerifiesKZerosOn S k t :=
  ⟨hq, he⟩

/-- Dual optimality of `c_i / (1 - p_i)` ordering for `k`-of-`m` 0-verification on `S`. -/
theorem kOfNZerosCost_seqKZerosTree_le {c p : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {S : Finset (Fin n)} {π : List (Fin n)} (hπ_nd : π.Nodup) (hπ_eq : π.toFinset = S)
    (hπ_pw : π.Pairwise (fun i j ↦ c i * (1 - p j) ≤ c j * (1 - p i)))
    (k : ℕ) (t : DecisionTree (Fin n) Bool) (ht : VerifiesKZerosOn S k t) :
    kOfNZerosCost c p S k (seqKZerosTree π k) ≤ kOfNZerosCost c p S k t := by
  let q : Fin n → ℝ := fun i ↦ 1 - p i
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ sub_nonneg.mpr (hp1 i)
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by dsimp [q]; linarith [hp0 i]
  let φ : BitString n → BitString n := fun a i ↦ if i ∈ S then !a i else false
  have hφ_invol : ∀ a ∈ assignsOn S, φ (φ a) = a := by
    intro a ha
    funext i
    by_cases hi : i ∈ S
    · simp [φ, hi]
    · simp [φ, hi, (Finset.mem_filter.mp ha).2 i hi]
  have hφ_mem : ∀ a ∈ assignsOn S, φ a ∈ assignsOn S := by
    intro a _
    simp only [assignsOn, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp [φ, hi]
  have hφ_wt : ∀ a, weightOn S (φ a) = zeroWeightOn S a := by
    intro a
    unfold weightOn zeroWeightOn
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [φ, hi]
  have hφ_prob : ∀ a, probOn q S (φ a) = probOn p S a := by
    intro a
    unfold probOn q
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    cases hai : a i <;> simp [φ, hi, hai]
  have hφ_cost : ∀ (s : DecisionTree (Fin n) Bool), (∀ x, s.queries x ⊆ S) →
      ∀ a, treeCost c (flipTree s) (φ a) = treeCost c s a := by
    intro s hs a
    rw [treeCost_flipTree]
    refine treeCost_eq_of_eq_on_queries c s fun i hi ↦ ?_
    simp [φ, hs a hi]
  have hφ_eval : ∀ (s : DecisionTree (Fin n) Bool), (∀ x, s.queries x ⊆ S) →
      ∀ a, (flipTree s).eval (φ a) = s.eval a := by
    intro s hs a
    rw [eval_flipTree]
    refine DecisionTree.eval_eq_of_forall_mem_queries s fun i hi ↦ ?_
    simp [φ, hs a hi]
  have hft_ver : VerifiesKOnesOn S k (flipTree t) := by
    refine ⟨fun a ↦ by rw [queries_flipTree]; exact ht.1 _, fun a ha ↦ ?_⟩
    have h1 := hφ_eval t ht.1 (φ a)
    rw [hφ_invol a ha] at h1
    rw [h1, ht.2 (φ a) (hφ_mem a ha)]
    have hwt : zeroWeightOn S (φ a) = weightOn S a := by
      have := hφ_wt (φ a)
      rw [hφ_invol a ha] at this
      exact this.symm
    rw [hwt]
  have hsum_eq : ∀ (s : DecisionTree (Fin n) Bool), (∀ x, s.queries x ⊆ S) →
      kOfNZerosCost c p S k s = kOfNCost c q S k (flipTree s) := by
    intro s hs
    unfold kOfNZerosCost kOfNCost
    refine Finset.sum_bij (fun a _ ↦ φ a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨hφ_mem a ha.1, by rw [hφ_wt]; exact ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := congrArg φ heq
      rw [hφ_invol a₁ (Finset.mem_filter.mp ha₁).1,
        hφ_invol a₂ (Finset.mem_filter.mp ha₂).1] at h1
      exact h1
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨φ b, Finset.mem_filter.mpr ⟨hφ_mem b hb.1, ?_⟩, hφ_invol b hb.1⟩
      have hwt := hφ_wt (φ b)
      rw [hφ_invol b hb.1] at hwt
      omega
    · intro a _
      rw [hφ_cost s hs a, hφ_prob a]
  have hq_seq : ∀ a, (seqKZerosTree π k).queries a ⊆ S := fun a ↦
    hπ_eq ▸ queries_seqKZerosTree_subset π k a
  have hflip_invol : flipTree (seqKZerosTree π k) = seqKOnesTree π k := by
    rw [← flipTree_seqKOnesTree]
    have hff : ∀ (s : DecisionTree (Fin n) Bool), flipTree (flipTree s) = s := by
      intro s
      induction s with
      | leaf _ => rfl
      | node i s₀ s₁ ih₀ ih₁ => simp [flipTree, ih₀, ih₁]
    exact hff _
  rw [hsum_eq (seqKZerosTree π k) hq_seq, hflip_invol, hsum_eq t ht.1]
  exact kOfNCost_seqKOnesTree_le hc hq0 hq1 S.card S rfl π hπ_nd hπ_eq hπ_pw k (flipTree t) hft_ver

end KOfNVerification

end Papers.arxiv_2212_02370
