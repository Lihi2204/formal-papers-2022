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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Score Classification: Core Definitions

Core definitions, decision-tree strategy semantics, optimal strategy attainment, and sorted
variable orderings for the unweighted Stochastic Score Classification (SSClass) problem from
Naifeng Liu, "Two 6-approximation Algorithms for the Stochastic Score Classification Problem"
(`arXiv:2212.02370`, Section 2).

## Main definitions

- `SSClassInstance`: an unweighted SSClass instance with `n` variables, `B` scoring blocks,
  strictly increasing interval endpoints `0 = α₀ < α₁ < ⋯ < α_B = n + 1`, positive testing
  costs `c_i > 0`, and independent probabilities `p_i ∈ [0, 1]`.
- `SSClassInstance.scoreClass`: the symmetric Pseudo-Boolean function `f : BitString n → Fin B`.
- `SSClassInstance.blockSet`: the block `M_j = {a ∈ {0, 1}ⁿ | f(a) = j}`.
- `SSClassInstance.realizationProb`: product Bernoulli probability `p(a)` on realizations
  `a : BitString n`.
- `treeCost`, `verifyCost`, `evalCost`: path cost `C(S, a)`, block verification cost `E_j(S)`,
  and evaluation cost `E(S)` for adaptive strategies modeled as `Cslib.DecisionTree`.
- `IsVerifyingStrategy`, `IsEvaluationStrategy`, `IsNonAdaptive`, `TestsAllFirst`.
- `optVerifyCost`, `optEvalCost`, `IsOptimalVerifyStrategy`, `IsOptimalEvalStrategy`.
- `permP0`, `permP1`, `permPc`, `nonAdaptiveEvalTree`, `nonAdaptiveVerifyTree`.
-/

public section

namespace Papers.arxiv_2212_02370

open Cslib Cslib.BitString Cslib.DecisionTree

/-- An instance of the unweighted arbitrary-cost Stochastic Score Classification (SSClass)
problem with `n` Boolean variables and `B` scoring blocks (`arXiv:2212.02370`, Sections 1–2). -/
@[ext]
structure SSClassInstance (n B : ℕ) where
  /-- Scoring interval endpoints `0 = α₀ < α₁ < ⋯ < α_B = n + 1`. -/
  alpha : Fin (B + 1) → ℕ
  /-- The first scoring interval starts at `0`. -/
  alpha_zero : alpha 0 = 0
  /-- The final scoring endpoint equals `n + 1`. -/
  alpha_last : alpha (Fin.last B) = n + 1
  /-- The scoring interval endpoints are strictly increasing. -/
  alpha_strictMono : StrictMono alpha
  /-- Testing cost `c_i` for each variable `i`. -/
  cost : Fin n → ℝ
  /-- Every variable has strictly positive testing cost `c_i > 0`. -/
  cost_pos : ∀ i, 0 < cost i
  /-- Independent probability `p_i` that variable `x_i` takes value `1` (`true`). -/
  prob : Fin n → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- Probabilities are at most `1`. -/
  prob_le_one : ∀ i, prob i ≤ 1

namespace SSClassInstance

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Every SSClass instance has at least one block (`0 < B`), forced by `α₀ = 0 ≠ n + 1 = α_B`. -/
theorem blocks_pos {n B : ℕ} (inst : SSClassInstance n B) : 0 < B := by
  by_contra h
  have hB : B = 0 := Nat.eq_zero_of_not_pos h
  subst hB
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  have hz : inst.alpha 0 = 0 := inst.alpha_zero
  have hl : inst.alpha (Fin.last 0) = n + 1 := inst.alpha_last
  rw [← h0, hz] at hl
  exact Nat.zero_ne_add_one n hl

/-- Lower score endpoint `α_j` of block `j` (`0`-indexed). -/
def alphaLo (j : Fin B) : ℕ :=
  inst.alpha j.castSucc

/-- Upper exclusive score endpoint `α_{j+1}` of block `j` (`0`-indexed). -/
def alphaHi (j : Fin B) : ℕ :=
  inst.alpha j.succ

/-- Minimum number of `0`s `β_j = n + 1 - α_{j+1}` required to belong to block `j`
(written `b_j` in Section 2 and `β_j` in Section 3 of `arXiv:2212.02370`). -/
def beta (j : Fin B) : ℕ :=
  n + 1 - inst.alpha j.succ

/-- Lower endpoint is strictly less than upper endpoint: `α_j < α_{j+1}`. -/
theorem alphaLo_lt_alphaHi (j : Fin B) : inst.alphaLo j < inst.alphaHi j :=
  inst.alpha_strictMono Fin.castSucc_lt_succ

/-- Upper endpoint is at most `n + 1`. -/
theorem alphaHi_le (j : Fin B) : inst.alphaHi j ≤ n + 1 := by
  have hle : j.succ ≤ Fin.last B := Fin.le_last j.succ
  calc inst.alphaHi j = inst.alpha j.succ := rfl
    _ ≤ inst.alpha (Fin.last B) := inst.alpha_strictMono.monotone hle
    _ = n + 1 := inst.alpha_last

/-- Every block satisfies `α_j + β_j ≤ n`. -/
theorem alphaLo_add_beta_le (j : Fin B) : inst.alphaLo j + inst.beta j ≤ n := by
  have hlt := inst.alphaLo_lt_alphaHi j
  have hle := inst.alphaHi_le j
  unfold alphaLo alphaHi beta at *
  omega

/-- Number of `0`s (`false` entries) in a realization `a : BitString n`. -/
def zeroWeight {n : ℕ} (a : BitString n) : ℕ :=
  n - weight a

/-- `weight a + zeroWeight a = n`. -/
theorem weight_add_zeroWeight {n : ℕ} (a : BitString n) : weight a + zeroWeight a = n := by
  unfold zeroWeight
  have := weight_le_length a
  omega

/-- `zeroWeight a` equals the number of coordinates where `a i = false`. -/
theorem zeroWeight_eq_card_filter {n : ℕ} (a : BitString n) :
    zeroWeight a = (Finset.univ.filter fun i : Fin n ↦ a i = false).card := by
  rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
  rfl

/-- `zeroWeight a = weight (fun i ↦ !a i)`. -/
theorem zeroWeight_eq_weight_not {n : ℕ} (a : BitString n) :
    zeroWeight a = weight (fun i ↦ !a i) := by
  rw [weight_not, Fintype.card_fin]
  rfl

/-- Every score `w ≤ n` falls in a unique scoring interval `[α_j, α_{j+1} - 1]`. -/
theorem existsUnique_block (w : ℕ) (hw : w ≤ n) :
    ∃! j : Fin B, inst.alphaLo j ≤ w ∧ w < inst.alphaHi j := by
  have hne : (Finset.univ.filter fun j : Fin B ↦ inst.alphaLo j ≤ w).Nonempty := by
    refine ⟨⟨0, inst.blocks_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change inst.alpha 0 ≤ w
    rw [inst.alpha_zero]
    exact Nat.zero_le w
  let j := (Finset.univ.filter fun j : Fin B ↦ inst.alphaLo j ≤ w).max' hne
  have hj_mem : j ∈ Finset.univ.filter fun j : Fin B ↦ inst.alphaLo j ≤ w :=
    Finset.max'_mem _ hne
  have hj_lo : inst.alphaLo j ≤ w := (Finset.mem_filter.mp hj_mem).2
  have hj_hi : w < inst.alphaHi j := by
    by_contra hge
    push Not at hge
    by_cases hlast : j.val + 1 = B
    · have hsucc : j.succ = Fin.last B := Fin.ext hlast
      have : inst.alphaHi j = n + 1 := by
        unfold alphaHi
        rw [hsucc, inst.alpha_last]
      omega
    · have hj1_lt : j.val + 1 < B := by omega
      let j1 : Fin B := ⟨j.val + 1, hj1_lt⟩
      have hj1_mem : j1 ∈ Finset.univ.filter fun k : Fin B ↦ inst.alphaLo k ≤ w := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : j1.castSucc = j.succ := Fin.ext rfl
        unfold alphaLo alphaHi at *
        rwa [heq]
      have hle := Finset.le_max' _ j1 hj1_mem
      have : j.val + 1 ≤ j.val := hle
      omega
  refine ⟨j, ⟨hj_lo, hj_hi⟩, ?_⟩
  intro k ⟨hk_lo, hk_hi⟩
  by_contra hne_kj
  rcases lt_or_gt_of_ne hne_kj with hlt | hgt
  · have hstep : k.succ ≤ j.castSucc := by
      change k.val + 1 ≤ j.val
      exact hlt
    have : inst.alphaHi k ≤ inst.alphaLo j := inst.alpha_strictMono.monotone hstep
    omega
  · have hstep : j.succ ≤ k.castSucc := by
      change j.val + 1 ≤ k.val
      exact hgt
    have : inst.alphaHi j ≤ inst.alphaLo k := inst.alpha_strictMono.monotone hstep
    omega

/-- The symmetric score classification function `f : BitString n → Fin B`, returning the unique
block `j` such that `α_j ≤ weight a < α_{j+1}`. -/
noncomputable def scoreClass (a : BitString n) : Fin B :=
  (inst.existsUnique_block (weight a) (weight_le_length a)).choose

/-- Characterization of `scoreClass a = j` in terms of `α_j` and `α_{j+1}`. -/
theorem scoreClass_eq_iff_bounds (a : BitString n) (j : Fin B) :
    inst.scoreClass a = j ↔ inst.alphaLo j ≤ weight a ∧ weight a < inst.alphaHi j := by
  have hspec := (inst.existsUnique_block (weight a) (weight_le_length a)).choose_spec
  constructor
  · intro h
    rw [← h]
    exact hspec.1
  · intro h
    exact (hspec.2 j h).symm

/-- Block characterization in terms of `α_j` ones and `β_j` zeros:
`f(a) = j ↔ α_j ≤ N_1(a) ∧ β_j ≤ N_0(a)` (`arXiv:2212.02370`, Section 2). -/
theorem scoreClass_eq_iff (a : BitString n) (j : Fin B) :
    inst.scoreClass a = j ↔ inst.alphaLo j ≤ weight a ∧ inst.beta j ≤ zeroWeight a := by
  rw [inst.scoreClass_eq_iff_bounds]
  have hw := weight_le_length a
  have hhi := inst.alphaHi_le j
  unfold beta zeroWeight alphaHi
  omega

/-- `scoreClass` is symmetric: it depends only on the Hamming weight `N_1(a)`. -/
theorem scoreClass_eq_of_weight_eq {a b : BitString n} (h : weight a = weight b) :
    inst.scoreClass a = inst.scoreClass b := by
  rw [inst.scoreClass_eq_iff_bounds]
  have hb := (inst.scoreClass_eq_iff_bounds b (inst.scoreClass b)).mp rfl
  rwa [h]

/-- The set `M_j = {a ∈ {0, 1}ⁿ | f(a) = j}` of realizations in block `j`. -/
noncomputable def blockSet (j : Fin B) : Finset (BitString n) :=
  Finset.univ.filter fun a ↦ inst.scoreClass a = j

/-- Membership characterization for `M_j`. -/
theorem mem_blockSet_iff (j : Fin B) (a : BitString n) :
    a ∈ inst.blockSet j ↔ inst.scoreClass a = j := by
  classical
  simp [blockSet]

/-- Membership characterization for `M_j` in terms of `α_j` and `β_j`. -/
theorem mem_blockSet_iff_counts (j : Fin B) (a : BitString n) :
    a ∈ inst.blockSet j ↔ inst.alphaLo j ≤ weight a ∧ inst.beta j ≤ zeroWeight a := by
  rw [inst.mem_blockSet_iff, inst.scoreClass_eq_iff]

/-- Summing a function over all blocks `M_j` equals summing over all realizations `{0, 1}ⁿ`. -/
theorem sum_blocks_eq_univ {M : Type*} [AddCommMonoid M] (g : BitString n → M) :
    ∑ j : Fin B, ∑ a ∈ inst.blockSet j, g a = ∑ a : BitString n, g a := by
  classical
  unfold blockSet
  refine Finset.sum_fiberwise_of_maps_to (g := inst.scoreClass) ?_ g
  intro a _
  exact Finset.mem_univ _

/-- Product Bernoulli probability `p(a) = ∏ i, (if a i then p_i else 1 - p_i)` of realization
`a`. -/
def realizationProb (a : BitString n) : ℝ :=
  ∏ i : Fin n, if a i then inst.prob i else 1 - inst.prob i

/-- Product formula for `realizationProb`. -/
theorem realizationProb_eq_prod (a : BitString n) :
    inst.realizationProb a = ∏ i : Fin n, if a i then inst.prob i else 1 - inst.prob i := by
  rfl

/-- Realization probabilities are nonnegative. -/
theorem realizationProb_nonneg (a : BitString n) : 0 ≤ inst.realizationProb a := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact inst.prob_nonneg i
  · linarith [inst.prob_le_one i]

/-- Realization probabilities sum to `1` over `{0, 1}ⁿ`. -/
theorem sum_realizationProb : ∑ a : BitString n, inst.realizationProb a = 1 := by
  unfold realizationProb
  have hps : ∏ i : Fin n, ∑ b : Bool, (if b = true then inst.prob i else 1 - inst.prob i) =
      ∑ a : Fin n → Bool, ∏ i : Fin n, (if a i = true then inst.prob i else 1 - inst.prob i) :=
    Fintype.prod_sum (fun i b ↦ if b = true then inst.prob i else 1 - inst.prob i)
  rw [← hps]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp

/-- Every testing cost is nonnegative. -/
theorem cost_nonneg (i : Fin n) : 0 ≤ inst.cost i :=
  le_of_lt (inst.cost_pos i)

end SSClassInstance

section DecisionTreeCosts

variable {n B : ℕ} {β : Type*}

/-- Real-valued path cost `C(t, a)` incurred by adaptive strategy `t` on realization `a` under
cost vector `c : Fin n → ℝ`. -/
def treeCost (c : Fin n → ℝ) : DecisionTree (Fin n) β → BitString n → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, a => c i + cond (a i) (treeCost c t₁ a) (treeCost c t₀ a)

/-- Cost of a leaf node is `0`. -/
@[simp]
theorem treeCost_leaf (c : Fin n → ℝ) (b : β) (a : BitString n) :
    treeCost c (.leaf b) a = 0 := by rfl

/-- Cost recurrence at an internal decision node. -/
@[simp]
theorem treeCost_node (c : Fin n → ℝ) (i : Fin n) (t₀ t₁ : DecisionTree (Fin n) β)
    (a : BitString n) :
    treeCost c (.node i t₀ t₁) a = c i + cond (a i) (treeCost c t₁ a) (treeCost c t₀ a) := by rfl

/-- `treeCost` is invariant under relabeling leaves via `DecisionTree.map`. -/
theorem treeCost_map {γ : Type*} (c : Fin n → ℝ) (g : β → γ)
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    treeCost c (t.map g) a = treeCost c t a := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, treeCost_node, ih₀, ih₁]

/-- `treeCost` is nonnegative whenever all variable costs are nonnegative. -/
theorem treeCost_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    0 ≤ treeCost c t a := by
  induction t with
  | leaf _ => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeCost_node]
    cases a i <;> simp [add_nonneg, hc i, ih₀, ih₁]

/-- `treeCost` is monotone in the cost vector. -/
theorem treeCost_mono {c₁ c₂ : Fin n → ℝ} (h : ∀ i, c₁ i ≤ c₂ i)
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    treeCost c₁ t a ≤ treeCost c₂ t a := by
  induction t with
  | leaf _ => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeCost_node]
    cases a i <;> simp only [Bool.cond_false, Bool.cond_true] <;> linarith [h i]

/-- `treeCost` is additive in the cost vector. -/
theorem treeCost_add (c₁ c₂ : Fin n → ℝ) (t : DecisionTree (Fin n) β) (a : BitString n) :
    treeCost (fun i ↦ c₁ i + c₂ i) t a = treeCost c₁ t a + treeCost c₂ t a := by
  induction t with
  | leaf _ => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeCost_node]
    cases a i <;> simp only [Bool.cond_false, Bool.cond_true] <;> linarith

/-- The sum of costs of all distinct queried variables on realization `a` is bounded above by
`treeCost c t a` whenever `0 ≤ c`. -/
theorem sum_queries_le_treeCost {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    ∑ i ∈ t.queries a, c i ≤ treeCost c t a := by
  induction t with
  | leaf _ => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.queries_node, treeCost_node]
    cases ha : a i
    · simp only [Bool.cond_false]
      by_cases hi : i ∈ t₀.queries a
      · rw [Finset.insert_eq_of_mem hi]
        linarith [hc i]
      · rw [Finset.sum_insert hi]
        linarith
    · simp only [Bool.cond_true]
      by_cases hi : i ∈ t₁.queries a
      · rw [Finset.insert_eq_of_mem hi]
        linarith [hc i]
      · rw [Finset.sum_insert hi]
        linarith

/-- Pruning a decision tree along an agreeing partial assignment never increases `treeCost`. -/
theorem treeCost_prune_le_of_agrees {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (t : DecisionTree (Fin n) β) (ρ : PartialAssignment (Fin n)) {a : BitString n}
    (ha : ρ.Agrees a) :
    treeCost c (t.prune ρ) a ≤ treeCost c t a := by
  induction t generalizing ρ with
  | leaf _ => simp [DecisionTree.prune]
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold DecisionTree.prune
    cases hρ : ρ i with
    | none =>
      simp only [treeCost_node]
      cases hai : a i
      · simp only [Bool.cond_false]
        have hupd : PartialAssignment.Agrees (Function.update ρ i (some false)) a := ha.update hai
        linarith [ih₀ _ hupd]
      · simp only [Bool.cond_true]
        have hupd : PartialAssignment.Agrees (Function.update ρ i (some true)) a := ha.update hai
        linarith [ih₁ _ hupd]
    | some b =>
      have hab : a i = b := ha i b hρ
      cases b
      · simp only [Bool.cond_false, treeCost_node, hab]
        linarith [ih₀ ρ ha, hc i]
      · simp only [Bool.cond_true, treeCost_node, hab]
        linarith [ih₁ ρ ha, hc i]

/-- Pruning with the empty partial assignment never increases `treeCost`. -/
theorem treeCost_prune_empty_le {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    treeCost c (t.prune PartialAssignment.empty) a ≤ treeCost c t a :=
  treeCost_prune_le_of_agrees hc t PartialAssignment.empty (PartialAssignment.agrees_empty a)

/-- Verification cost `E_j(S) = ∑_{a ∈ M_j} C(S, a) p(a)` of block `j` using strategy `t` under
cost vector `c` (`arXiv:2212.02370`, Section 2). -/
noncomputable def verifyCost (inst : SSClassInstance n B) (c : Fin n → ℝ) (j : Fin B)
    (t : DecisionTree (Fin n) β) : ℝ :=
  ∑ a ∈ inst.blockSet j, treeCost c t a * inst.realizationProb a

/-- Evaluation cost `E(S) = ∑_{a ∈ {0,1}ⁿ} C(S, a) p(a)` of strategy `t`
(`arXiv:2212.02370`, Section 2). -/
noncomputable def evalCost (inst : SSClassInstance n B)
    (t : DecisionTree (Fin n) (Fin B)) : ℝ :=
  ∑ a : BitString n, treeCost inst.cost t a * inst.realizationProb a

/-- `E(S) = ∑_{j ∈ [B]} E_j(S)` (`arXiv:2212.02370`, Section 2). -/
theorem evalCost_eq_sum_verifyCost (inst : SSClassInstance n B)
    (t : DecisionTree (Fin n) (Fin B)) :
    evalCost inst t = ∑ j : Fin B, verifyCost inst inst.cost j t := by
  unfold evalCost verifyCost
  exact (inst.sum_blocks_eq_univ fun a ↦ treeCost inst.cost t a * inst.realizationProb a).symm

/-- `verifyCost` is invariant under leaf relabeling. -/
theorem verifyCost_map {γ : Type*} (inst : SSClassInstance n B) (c : Fin n → ℝ) (j : Fin B)
    (g : β → γ) (t : DecisionTree (Fin n) β) :
    verifyCost inst c j (t.map g) = verifyCost inst c j t := by
  unfold verifyCost
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [treeCost_map]

/-- `verifyCost` as a sum over `M_j`. -/
theorem verifyCost_eq_sum (inst : SSClassInstance n B) (c : Fin n → ℝ) (j : Fin B)
    (t : DecisionTree (Fin n) β) :
    verifyCost inst c j t =
      ∑ a ∈ inst.blockSet j, treeCost c t a * inst.realizationProb a := by rfl

/-- `verifyCost` is nonnegative when all variable costs are nonnegative. -/
theorem verifyCost_nonneg (inst : SSClassInstance n B) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (j : Fin B) (t : DecisionTree (Fin n) β) :
    0 ≤ verifyCost inst c j t := by
  refine Finset.sum_nonneg fun a _ ↦ ?_
  exact mul_nonneg (treeCost_nonneg hc t a) (inst.realizationProb_nonneg a)

/-- `verifyCost` is monotone in the cost vector. -/
theorem verifyCost_mono (inst : SSClassInstance n B) {c₁ c₂ : Fin n → ℝ} (h : ∀ i, c₁ i ≤ c₂ i)
    (j : Fin B) (t : DecisionTree (Fin n) β) :
    verifyCost inst c₁ j t ≤ verifyCost inst c₂ j t := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (treeCost_mono h t a) (inst.realizationProb_nonneg a)

/-- `verifyCost` does not increase under `DecisionTree.prune PartialAssignment.empty`. -/
theorem verifyCost_prune_empty_le (inst : SSClassInstance n B) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (j : Fin B) (t : DecisionTree (Fin n) β) :
    verifyCost inst c j (t.prune PartialAssignment.empty) ≤ verifyCost inst c j t := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (treeCost_prune_empty_le hc t a) (inst.realizationProb_nonneg a)

/-- `evalCost` does not increase under `DecisionTree.prune PartialAssignment.empty`. -/
theorem evalCost_prune_empty_le (inst : SSClassInstance n B) (t : DecisionTree (Fin n) (Fin B)) :
    evalCost inst (t.prune PartialAssignment.empty) ≤ evalCost inst t := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (treeCost_prune_empty_le inst.cost_nonneg t a)
    (inst.realizationProb_nonneg a)

/-- A valid adaptive verification strategy for block `j` is a binary decision tree computing the
block indicator `a ↦ decide (f(a) = j)`. -/
def IsVerifyingStrategy (inst : SSClassInstance n B) (j : Fin B)
    (t : DecisionTree (Fin n) Bool) : Prop :=
  t.Computes fun a ↦ decide (inst.scoreClass a = j)

/-- Pointwise evaluation characterization of `IsVerifyingStrategy`. -/
theorem isVerifyingStrategy_iff_eval (inst : SSClassInstance n B) (j : Fin B)
    (t : DecisionTree (Fin n) Bool) :
    IsVerifyingStrategy inst j t ↔
      ∀ a : BitString n, t.eval a = decide (inst.scoreClass a = j) := by
  rw [IsVerifyingStrategy, DecisionTree.computes_iff, funext_iff]

/-- A valid adaptive evaluation strategy for `f` is a binary decision tree computing `f`. -/
def IsEvaluationStrategy (inst : SSClassInstance n B)
    (t : DecisionTree (Fin n) (Fin B)) : Prop :=
  t.Computes inst.scoreClass

/-- Every evaluation strategy induces a verification strategy for each block `j` with identical
verification cost. -/
theorem IsEvaluationStrategy.isVerifyingStrategy_map {inst : SSClassInstance n B}
    {t : DecisionTree (Fin n) (Fin B)} (ht : IsEvaluationStrategy inst t) (j : Fin B) :
    IsVerifyingStrategy inst j (t.map fun b ↦ decide (b = j)) := by
  rw [IsVerifyingStrategy, DecisionTree.computes_iff]
  funext a
  rw [DecisionTree.eval_map]
  have hta : t.eval a = inst.scoreClass a := congrFun (DecisionTree.computes_iff.mp ht) a
  rw [hta]

/-- Pruning preserves verification strategies. -/
theorem IsVerifyingStrategy.prune_empty {inst : SSClassInstance n B} {j : Fin B}
    {t : DecisionTree (Fin n) Bool} (ht : IsVerifyingStrategy inst j t) :
    IsVerifyingStrategy inst j (t.prune PartialAssignment.empty) := by
  rw [IsVerifyingStrategy, DecisionTree.computes_iff] at ht ⊢
  funext a
  rw [DecisionTree.eval_prune_empty]
  exact congrFun ht a

/-- Pruning preserves evaluation strategies. -/
theorem IsEvaluationStrategy.prune_empty {inst : SSClassInstance n B}
    {t : DecisionTree (Fin n) (Fin B)} (ht : IsEvaluationStrategy inst t) :
    IsEvaluationStrategy inst (t.prune PartialAssignment.empty) := by
  rw [IsEvaluationStrategy, DecisionTree.computes_iff] at ht ⊢
  funext a
  rw [DecisionTree.eval_prune_empty]
  exact congrFun ht a

/-- Every verification strategy for block `j` must find at least `α_j` ones and `β_j` zeros
among its queries on every realization `a ∈ M_j`. -/
theorem IsVerifyingStrategy.counts_ge {inst : SSClassInstance n B} {j : Fin B}
    {t : DecisionTree (Fin n) Bool} (ht : IsVerifyingStrategy inst j t)
    {a : BitString n} (ha : a ∈ inst.blockSet j) :
    inst.alphaLo j ≤ ((t.queries a).filter fun i ↦ a i = true).card ∧
      inst.beta j ≤ ((t.queries a).filter fun i ↦ a i = false).card := by
  have hev : ∀ x, t.eval x = decide (inst.scoreClass x = j) :=
    congrFun (DecisionTree.computes_iff.mp ht)
  have haj : inst.scoreClass a = j := (inst.mem_blockSet_iff j a).mp ha
  constructor
  · let y : BitString n := fun i ↦ if i ∈ t.queries a then a i else false
    have hy_agree : ∀ i ∈ t.queries a, y i = a i := fun i hi ↦ by simp [y, hi]
    have hy_eval : t.eval y = t.eval a := DecisionTree.eval_eq_of_forall_mem_queries t hy_agree
    have hy_j : inst.scoreClass y = j := by
      have h1 : decide (inst.scoreClass y = j) = decide (inst.scoreClass a = j) := by
        rw [← hev y, ← hev a, hy_eval]
      simpa [haj] using h1
    have hy_lo : inst.alphaLo j ≤ weight y := ((inst.scoreClass_eq_iff y j).mp hy_j).1
    have hwy : weight y = ((t.queries a).filter fun i ↦ a i = true).card := by
      rw [weight_eq_sum_toNat]
      have hfilter : ((t.queries a).filter fun i ↦ a i = true).card =
          ∑ i ∈ t.queries a, (a i).toNat := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases a i <;> rfl
      rw [hfilter, ← Finset.sum_subset (Finset.subset_univ (t.queries a))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [y, hi]
      · intro i _ hi
        simp [y, hi]
    omega
  · let y : BitString n := fun i ↦ if i ∈ t.queries a then a i else true
    have hy_agree : ∀ i ∈ t.queries a, y i = a i := fun i hi ↦ by simp [y, hi]
    have hy_eval : t.eval y = t.eval a := DecisionTree.eval_eq_of_forall_mem_queries t hy_agree
    have hy_j : inst.scoreClass y = j := by
      have h1 : decide (inst.scoreClass y = j) = decide (inst.scoreClass a = j) := by
        rw [← hev y, ← hev a, hy_eval]
      simpa [haj] using h1
    have hy_beta : inst.beta j ≤ SSClassInstance.zeroWeight y :=
      ((inst.scoreClass_eq_iff y j).mp hy_j).2
    have hzy : SSClassInstance.zeroWeight y = ((t.queries a).filter fun i ↦ a i = false).card := by
      rw [SSClassInstance.zeroWeight_eq_card_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
      by_cases hi : i ∈ t.queries a <;> simp [hi]
    omega

/-- Every verification strategy for block `j` must query at least `α_j + β_j` distinct variables
on every realization `a ∈ M_j`. -/
theorem IsVerifyingStrategy.card_queries_ge {inst : SSClassInstance n B} {j : Fin B}
    {t : DecisionTree (Fin n) Bool} (ht : IsVerifyingStrategy inst j t)
    {a : BitString n} (ha : a ∈ inst.blockSet j) :
    inst.alphaLo j + inst.beta j ≤ (t.queries a).card := by
  have ⟨h1, h0⟩ := ht.counts_ge ha
  have hpart : ((t.queries a).filter fun i ↦ a i = true).card +
      ((t.queries a).filter fun i ↦ a i = false).card = (t.queries a).card := by
    have hdisj : Disjoint (t.queries a |>.filter fun i ↦ a i = true)
        (t.queries a |>.filter fun i ↦ a i = false) := by
      rw [Finset.disjoint_filter]
      intro i _ ht' hf'
      rw [ht'] at hf'
      exact Bool.noConfusion hf'
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    cases a i <;> simp
  omega

/-- Variable `i` is queried at depth `d` in decision tree `t`. -/
inductive QueryAtDepth : DecisionTree (Fin n) β → ℕ → Fin n → Prop
  | root (i : Fin n) (t₀ t₁ : DecisionTree (Fin n) β) :
      QueryAtDepth (.node i t₀ t₁) 0 i
  | left (i j : Fin n) (t₀ t₁ : DecisionTree (Fin n) β) (d : ℕ) :
      QueryAtDepth t₀ d j → QueryAtDepth (.node i t₀ t₁) (d + 1) j
  | right (i j : Fin n) (t₀ t₁ : DecisionTree (Fin n) β) (d : ℕ) :
      QueryAtDepth t₁ d j → QueryAtDepth (.node i t₀ t₁) (d + 1) j

/-- A strategy represented as a decision tree is *non-adaptive* iff all internal nodes at the
same depth query the same variable (`arXiv:2212.02370`, Section 2). -/
def IsNonAdaptive (t : DecisionTree (Fin n) β) : Prop :=
  ∀ d i₁ i₂, QueryAtDepth t d i₁ → QueryAtDepth t d i₂ → i₁ = i₂

/-- Predicate asserting that decision tree `t` tests every variable in `A` first (along every
root-to-leaf path, in some order) before testing any variable outside `A`
(`arXiv:2212.02370`, Lemma 3). -/
def TestsAllFirst (A : Finset (Fin n)) (t : DecisionTree (Fin n) β) : Prop :=
  if _ : A = ∅ then True
  else
    match t with
    | .leaf _ => False
    | .node i t₀ t₁ =>
        if _ : i ∈ A then
          TestsAllFirst (A.erase i) t₀ ∧ TestsAllFirst (A.erase i) t₁
        else False
termination_by A.card
decreasing_by
  all_goals exact Finset.card_erase_lt_of_mem (by assumption)

/-- Every tree trivially tests all variables of `∅` first. -/
@[simp]
theorem testsAllFirst_empty (t : DecisionTree (Fin n) β) : TestsAllFirst ∅ t := by
  unfold TestsAllFirst
  simp

/-- A leaf cannot satisfy `TestsAllFirst A` when `A` is nonempty. -/
theorem not_testsAllFirst_leaf {A : Finset (Fin n)} (hA : A.Nonempty) (b : β) :
    ¬TestsAllFirst A (.leaf b) := by
  unfold TestsAllFirst
  simp [hA.ne_empty]

/-- Characterization of `TestsAllFirst A` at a decision node when `A` is nonempty. -/
theorem testsAllFirst_node_iff {A : Finset (Fin n)} (hA : A.Nonempty)
    (i : Fin n) (t₀ t₁ : DecisionTree (Fin n) β) :
    TestsAllFirst A (.node i t₀ t₁) ↔
      i ∈ A ∧ TestsAllFirst (A.erase i) t₀ ∧ TestsAllFirst (A.erase i) t₁ := by
  conv_lhs => unfold TestsAllFirst
  simp only [hA.ne_empty, ↓reduceDIte]
  by_cases hi : i ∈ A <;> simp [hi]

/-- Grafting a duplicate-free list `l` on top of any continuation yields a tree satisfying
`TestsAllFirst l.toFinset`. -/
theorem testsAllFirst_graft (l : List (Fin n)) (hl : l.Nodup)
    (k : BitString n → DecisionTree (Fin n) β) (a : BitString n) :
    TestsAllFirst l.toFinset (DecisionTree.graft l k a) := by
  induction l generalizing a with
  | nil => simp
  | cons i rest ih =>
    rw [List.nodup_cons] at hl
    rw [DecisionTree.graft_cons, List.toFinset_cons]
    have hne : (insert i rest.toFinset).Nonempty := Finset.insert_nonempty i _
    rw [testsAllFirst_node_iff hne]
    have herase : (insert i rest.toFinset).erase i = rest.toFinset := by
      rw [Finset.erase_insert]
      simpa using hl.1
    rw [herase]
    exact ⟨Finset.mem_insert_self i _, ih hl.2 _, ih hl.2 _⟩

private lemma finite_decisionTree_depth_le [Finite β] :
    ∀ d : ℕ, Finite {t : DecisionTree (Fin n) β // t.depth ≤ d}
  | 0 => by
    let f : {t : DecisionTree (Fin n) β // t.depth ≤ 0} → β := fun ⟨t, ht⟩ ↦
      match t with
      | .leaf b => b
      | .node _ _ _ => absurd ht (by simp [DecisionTree.depth_node])
    refine Finite.of_injective f ?_
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    cases t₁ with
    | leaf b₁ =>
      cases t₂ with
      | leaf b₂ =>
        change b₁ = b₂ at heq
        subst heq
        rfl
      | node _ _ _ => exact absurd h₂ (by simp [DecisionTree.depth_node])
    | node _ _ _ => exact absurd h₁ (by simp [DecisionTree.depth_node])
  | d + 1 => by
    have : Finite {t : DecisionTree (Fin n) β // t.depth ≤ d} :=
      finite_decisionTree_depth_le d
    let f : {t : DecisionTree (Fin n) β // t.depth ≤ d + 1} →
        β ⊕ (Fin n × {t : DecisionTree (Fin n) β // t.depth ≤ d} ×
          {t : DecisionTree (Fin n) β // t.depth ≤ d}) :=
      fun ⟨t, ht⟩ ↦
        match t, ht with
        | .leaf b, _ => Sum.inl b
        | .node i t₀ t₁, h =>
          Sum.inr (i, ⟨t₀, by simp [DecisionTree.depth_node] at h; omega⟩,
            ⟨t₁, by simp [DecisionTree.depth_node] at h; omega⟩)
    refine Finite.of_injective f ?_
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    cases t₁ <;> cases t₂ <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Subtype.mk.injEq, reduceCtorEq] at heq
    · subst heq; rfl
    · obtain ⟨rfl, rfl, rfl⟩ := heq; rfl

/-- Optimal verification cost `E_j(OPT_j) = min_{S ∈ 𝒮} E_j(S)` for block `j` under cost vector
`c` (`arXiv:2212.02370`, Section 2). -/
noncomputable def optVerifyCost (inst : SSClassInstance n B) (c : Fin n → ℝ) (j : Fin B) : ℝ :=
  sInf {v : ℝ | ∃ t : DecisionTree (Fin n) Bool, IsVerifyingStrategy inst j t ∧
    v = verifyCost inst c j t}

/-- Optimal evaluation cost `E(OPT) = min_{S ∈ 𝒮} E(S)` for `f` (`arXiv:2212.02370`,
Section 2). -/
noncomputable def optEvalCost (inst : SSClassInstance n B) : ℝ :=
  sInf {v : ℝ | ∃ t : DecisionTree (Fin n) (Fin B), IsEvaluationStrategy inst t ∧
    v = evalCost inst t}

/-- A verification strategy `t` is optimal for block `j` under cost vector `c` iff it is valid
and achieves minimum verification cost among all valid verification strategies. -/
def IsOptimalVerifyStrategy (inst : SSClassInstance n B) (c : Fin n → ℝ) (j : Fin B)
    (t : DecisionTree (Fin n) Bool) : Prop :=
  IsVerifyingStrategy inst j t ∧
    ∀ t' : DecisionTree (Fin n) Bool, IsVerifyingStrategy inst j t' →
      verifyCost inst c j t ≤ verifyCost inst c j t'

/-- An evaluation strategy `t` is optimal for `f` iff it is valid and achieves minimum
evaluation cost among all valid evaluation strategies. -/
def IsOptimalEvalStrategy (inst : SSClassInstance n B)
    (t : DecisionTree (Fin n) (Fin B)) : Prop :=
  IsEvaluationStrategy inst t ∧
    ∀ t' : DecisionTree (Fin n) (Fin B), IsEvaluationStrategy inst t' →
      evalCost inst t ≤ evalCost inst t'

/-- Existence of a verifying strategy of depth at most `n`. -/
theorem exists_verifyingStrategy (inst : SSClassInstance n B) (j : Fin B) :
    ∃ t : DecisionTree (Fin n) Bool, IsVerifyingStrategy inst j t ∧ t.depth ≤ n := by
  refine ⟨DecisionTree.queryAll (fun a ↦ decide (inst.scoreClass a = j))
    (List.finRange n) (fun _ ↦ false), ?_, ?_⟩
  · rw [IsVerifyingStrategy, DecisionTree.computes_iff]
    funext a
    rw [DecisionTree.eval_queryAll]
    have hfn : (fun j ↦ if j ∈ List.finRange n then a j else false) = a := by
      funext i
      simp
    rw [hfn]
  · simpa [List.length_finRange] using
      DecisionTree.depth_queryAll_le (fun a ↦ decide (inst.scoreClass a = j))
        (List.finRange n) (fun _ ↦ false)

/-- Existence of an evaluation strategy of depth at most `n`. -/
theorem exists_evaluationStrategy (inst : SSClassInstance n B) :
    ∃ t : DecisionTree (Fin n) (Fin B), IsEvaluationStrategy inst t ∧ t.depth ≤ n := by
  refine ⟨DecisionTree.queryAll inst.scoreClass (List.finRange n) (fun _ ↦ false), ?_, ?_⟩
  · rw [IsEvaluationStrategy, DecisionTree.computes_iff]
    funext a
    rw [DecisionTree.eval_queryAll]
    have hfn : (fun j ↦ if j ∈ List.finRange n then a j else false) = a := by
      funext i
      simp
    rw [hfn]
  · simpa [List.length_finRange] using
      DecisionTree.depth_queryAll_le inst.scoreClass (List.finRange n) (fun _ ↦ false)

/-- `optVerifyCost` is a lower bound on the verification cost of every verifying strategy. -/
theorem optVerifyCost_le (inst : SSClassInstance n B) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (j : Fin B) {t : DecisionTree (Fin n) Bool} (ht : IsVerifyingStrategy inst j t) :
    optVerifyCost inst c j ≤ verifyCost inst c j t := by
  refine csInf_le ?_ ⟨t, ht, rfl⟩
  refine ⟨0, ?_⟩
  rintro v ⟨t', _, rfl⟩
  exact verifyCost_nonneg inst hc j t'

/-- `optEvalCost` is a lower bound on the evaluation cost of every evaluation strategy. -/
theorem optEvalCost_le (inst : SSClassInstance n B) {t : DecisionTree (Fin n) (Fin B)}
    (ht : IsEvaluationStrategy inst t) :
    optEvalCost inst ≤ evalCost inst t := by
  refine csInf_le ?_ ⟨t, ht, rfl⟩
  refine ⟨0, ?_⟩
  rintro v ⟨t', _, rfl⟩
  rw [evalCost_eq_sum_verifyCost]
  exact Finset.sum_nonneg fun j _ ↦ verifyCost_nonneg inst inst.cost_nonneg j t'

/-- Attainment of `OPT_j`: there exists an optimal adaptive verification strategy for block `j`
under any nonnegative cost vector `c`. -/
theorem exists_optVerifyStrategy (inst : SSClassInstance n B) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (j : Fin B) :
    ∃ t : DecisionTree (Fin n) Bool,
      IsOptimalVerifyStrategy inst c j t ∧ verifyCost inst c j t = optVerifyCost inst c j := by
  classical
  have : Finite {t : DecisionTree (Fin n) Bool // t.depth ≤ n} :=
    finite_decisionTree_depth_le n
  let _ : Fintype {t : DecisionTree (Fin n) Bool // t.depth ≤ n} := Fintype.ofFinite _
  let valid : Finset {t : DecisionTree (Fin n) Bool // t.depth ≤ n} :=
    Finset.univ.filter fun s ↦ IsVerifyingStrategy inst j s.1
  have hne : valid.Nonempty := by
    obtain ⟨t₀, ht₀, hd₀⟩ := exists_verifyingStrategy inst j
    exact ⟨⟨t₀, hd₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  obtain ⟨⟨tOpt, hdOpt⟩, hmem, hmin⟩ :=
    Finset.exists_min_image valid (fun s ↦ verifyCost inst c j s.1) hne
  have htOpt_valid : IsVerifyingStrategy inst j tOpt := (Finset.mem_filter.mp hmem).2
  have htOpt_opt : IsOptimalVerifyStrategy inst c j tOpt := by
    refine ⟨htOpt_valid, fun t' ht' ↦ ?_⟩
    let tp := t'.prune PartialAssignment.empty
    have htp_valid : IsVerifyingStrategy inst j tp := ht'.prune_empty
    have htp_depth : tp.depth ≤ n := by
      simpa [Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card t'
    have htp_mem : ⟨tp, htp_depth⟩ ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp_valid⟩
    calc verifyCost inst c j tOpt
        ≤ verifyCost inst c j tp := hmin ⟨tp, htp_depth⟩ htp_mem
      _ ≤ verifyCost inst c j t' := verifyCost_prune_empty_le inst hc j t'
  refine ⟨tOpt, htOpt_opt, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨verifyCost inst c j tOpt, tOpt, htOpt_valid, rfl⟩ ?_
    rintro v ⟨t', ht', rfl⟩
    exact htOpt_opt.2 t' ht'
  · exact optVerifyCost_le inst hc j htOpt_valid

/-- Attainment of `OPT`: there exists an optimal adaptive evaluation strategy for `f`. -/
theorem exists_optEvalStrategy (inst : SSClassInstance n B) :
    ∃ t : DecisionTree (Fin n) (Fin B),
      IsOptimalEvalStrategy inst t ∧ evalCost inst t = optEvalCost inst := by
  classical
  have : Finite {t : DecisionTree (Fin n) (Fin B) // t.depth ≤ n} :=
    finite_decisionTree_depth_le n
  let _ : Fintype {t : DecisionTree (Fin n) (Fin B) // t.depth ≤ n} := Fintype.ofFinite _
  let valid : Finset {t : DecisionTree (Fin n) (Fin B) // t.depth ≤ n} :=
    Finset.univ.filter fun s ↦ IsEvaluationStrategy inst s.1
  have hne : valid.Nonempty := by
    obtain ⟨t₀, ht₀, hd₀⟩ := exists_evaluationStrategy inst
    exact ⟨⟨t₀, hd₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  obtain ⟨⟨tOpt, hdOpt⟩, hmem, hmin⟩ :=
    Finset.exists_min_image valid (fun s ↦ evalCost inst s.1) hne
  have htOpt_valid : IsEvaluationStrategy inst tOpt := (Finset.mem_filter.mp hmem).2
  have htOpt_opt : IsOptimalEvalStrategy inst tOpt := by
    refine ⟨htOpt_valid, fun t' ht' ↦ ?_⟩
    let tp := t'.prune PartialAssignment.empty
    have htp_valid : IsEvaluationStrategy inst tp := ht'.prune_empty
    have htp_depth : tp.depth ≤ n := by
      simpa [Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card t'
    have htp_mem : ⟨tp, htp_depth⟩ ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp_valid⟩
    calc evalCost inst tOpt
        ≤ evalCost inst tp := hmin ⟨tp, htp_depth⟩ htp_mem
      _ ≤ evalCost inst t' := evalCost_prune_empty_le inst t'
  refine ⟨tOpt, htOpt_opt, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨evalCost inst tOpt, tOpt, htOpt_valid, rfl⟩ ?_
    rintro v ⟨t', ht', rfl⟩
    exact htOpt_opt.2 t' ht'
  · exact optEvalCost_le inst htOpt_valid

/-- Optimality of a verification strategy is equivalent to achieving `optVerifyCost`. -/
theorem isOptimalVerifyStrategy_iff (inst : SSClassInstance n B) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (j : Fin B) (t : DecisionTree (Fin n) Bool) :
    IsOptimalVerifyStrategy inst c j t ↔
      IsVerifyingStrategy inst j t ∧ verifyCost inst c j t = optVerifyCost inst c j := by
  constructor
  · intro ⟨ht, hmin⟩
    refine ⟨ht, le_antisymm ?_ (optVerifyCost_le inst hc j ht)⟩
    refine le_csInf ⟨verifyCost inst c j t, t, ht, rfl⟩ ?_
    rintro v ⟨t', ht', rfl⟩
    exact hmin t' ht'
  · intro ⟨ht, heq⟩
    refine ⟨ht, fun t' ht' ↦ ?_⟩
    rw [heq]
    exact optVerifyCost_le inst hc j ht'

/-- The sum of optimal block verification costs is at most the optimal evaluation cost:
`∑_{j ∈ [B]} E_j(OPT_j) ≤ E(OPT)`. -/
theorem sum_optVerifyCost_le_optEvalCost (inst : SSClassInstance n B) :
    ∑ j : Fin B, optVerifyCost inst inst.cost j ≤ optEvalCost inst := by
  obtain ⟨tOpt, htOpt, hEq⟩ := exists_optEvalStrategy inst
  rw [← hEq, evalCost_eq_sum_verifyCost]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hv := htOpt.1.isVerifyingStrategy_map j
  have hle := optVerifyCost_le inst inst.cost_nonneg j hv
  rwa [verifyCost_map] at hle

end DecisionTreeCosts

section SortedPermutations

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Comparator for `P₀`: non-increasing `(1 - p_i) / c_i` (equivalently non-decreasing
`c_i / (1 - p_i)` with `c_i / 0 = +∞`). -/
def relP0 (i j : Fin n) : Prop :=
  (1 - inst.prob j) / inst.cost j ≤ (1 - inst.prob i) / inst.cost i

/-- Comparator for `P₁`: non-increasing `p_i / c_i` (equivalently non-decreasing `c_i / p_i`
with `c_i / 0 = +∞`). -/
def relP1 (i j : Fin n) : Prop :=
  inst.prob j / inst.cost j ≤ inst.prob i / inst.cost i

/-- Comparator for `P_c`: non-decreasing testing cost `c_i`. -/
def relPc (i j : Fin n) : Prop :=
  inst.cost i ≤ inst.cost j

/-- Reflexivity of `relP0`. -/
theorem relP0_refl (i : Fin n) : relP0 inst i i := by
  exact le_rfl

/-- Reflexivity of `relP1`. -/
theorem relP1_refl (i : Fin n) : relP1 inst i i := by
  exact le_rfl

/-- Cross-multiplied form of `relP0`: `c_i (1 - p_j) ≤ c_j (1 - p_i)`. -/
theorem relP0_iff_mul (i j : Fin n) :
    relP0 inst i j ↔ inst.cost i * (1 - inst.prob j) ≤ inst.cost j * (1 - inst.prob i) := by
  unfold relP0
  have hci := inst.cost_pos i
  have hcj := inst.cost_pos j
  rw [div_le_div_iff₀ hcj hci]
  ring_nf

/-- Cross-multiplied form of `relP1`: `c_i p_j ≤ c_j p_i`. -/
theorem relP1_iff_mul (i j : Fin n) :
    relP1 inst i j ↔ inst.cost i * inst.prob j ≤ inst.cost j * inst.prob i := by
  unfold relP1
  have hci := inst.cost_pos i
  have hcj := inst.cost_pos j
  rw [div_le_div_iff₀ hcj hci]
  ring_nf

/-- When `p_i, p_j < 1`, `relP0 inst i j` is equivalent to `c_i / (1 - p_i) ≤ c_j / (1 - p_j)`. -/
theorem relP0_iff_div {i j : Fin n} (hi : inst.prob i < 1) (hj : inst.prob j < 1) :
    relP0 inst i j ↔ inst.cost i / (1 - inst.prob i) ≤ inst.cost j / (1 - inst.prob j) := by
  rw [relP0_iff_mul]
  have h1i : 0 < 1 - inst.prob i := sub_pos.mpr hi
  have h1j : 0 < 1 - inst.prob j := sub_pos.mpr hj
  rw [div_le_div_iff₀ h1i h1j]

/-- When `0 < p_i, p_j`, `relP1 inst i j` is equivalent to `c_i / p_i ≤ c_j / p_j`. -/
theorem relP1_iff_div {i j : Fin n} (hi : 0 < inst.prob i) (hj : 0 < inst.prob j) :
    relP1 inst i j ↔ inst.cost i / inst.prob i ≤ inst.cost j / inst.prob j := by
  rw [relP1_iff_mul, div_le_div_iff₀ hi hj]

/-- Canonical permutation `P₀` of all variables sorted in non-decreasing order of `c_i / (1 - p_i)`
(equivalently non-increasing `(1 - p_i) / c_i`). -/
noncomputable def permP0 : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort (fun i j ↦ decide (relP0 inst i j))

/-- Canonical permutation `P₁` of all variables sorted in non-decreasing order of `c_i / p_i`
(equivalently non-increasing `p_i / c_i`). -/
noncomputable def permP1 : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort (fun i j ↦ decide (relP1 inst i j))

/-- Canonical permutation `P_c` of all variables sorted in non-decreasing order of `c_i`. -/
noncomputable def permPc : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort (fun i j ↦ decide (relPc inst i j))

/-- `permP0 inst` is a permutation of `List.finRange n`. -/
theorem permP0_perm : (permP0 inst).Perm (List.finRange n) := by
  classical
  exact List.mergeSort_perm _ _

/-- `permP1 inst` is a permutation of `List.finRange n`. -/
theorem permP1_perm : (permP1 inst).Perm (List.finRange n) := by
  classical
  exact List.mergeSort_perm _ _

/-- `permPc inst` is a permutation of `List.finRange n`. -/
theorem permPc_perm : (permPc inst).Perm (List.finRange n) := by
  classical
  exact List.mergeSort_perm _ _

/-- `permP0 inst` has no duplicates. -/
theorem permP0_nodup : (permP0 inst).Nodup :=
  (permP0_perm inst).nodup_iff.mpr (List.nodup_finRange n)

/-- `permP1 inst` has no duplicates. -/
theorem permP1_nodup : (permP1 inst).Nodup :=
  (permP1_perm inst).nodup_iff.mpr (List.nodup_finRange n)

/-- `permPc inst` has no duplicates. -/
theorem permPc_nodup : (permPc inst).Nodup :=
  (permPc_perm inst).nodup_iff.mpr (List.nodup_finRange n)

/-- `permP0 inst` has length `n`. -/
theorem permP0_length : (permP0 inst).length = n := by
  rw [(permP0_perm inst).length_eq, List.length_finRange]

/-- `permP1 inst` has length `n`. -/
theorem permP1_length : (permP1 inst).length = n := by
  rw [(permP1_perm inst).length_eq, List.length_finRange]

/-- `permPc inst` has length `n`. -/
theorem permPc_length : (permPc inst).length = n := by
  rw [(permPc_perm inst).length_eq, List.length_finRange]

/-- Every variable belongs to `permP0 inst`. -/
theorem mem_permP0 (i : Fin n) : i ∈ permP0 inst :=
  (permP0_perm inst).mem_iff.mpr (List.mem_finRange i)

/-- Every variable belongs to `permP1 inst`. -/
theorem mem_permP1 (i : Fin n) : i ∈ permP1 inst :=
  (permP1_perm inst).mem_iff.mpr (List.mem_finRange i)

/-- Every variable belongs to `permPc inst`. -/
theorem mem_permPc (i : Fin n) : i ∈ permPc inst :=
  (permPc_perm inst).mem_iff.mpr (List.mem_finRange i)

/-- `permP0 inst` is sorted by `relP0 inst`. -/
theorem pairwise_permP0 : (permP0 inst).Pairwise (relP0 inst) := by
  classical
  have htrans : ∀ a b c : Fin n, decide (relP0 inst a b) = true →
      decide (relP0 inst b c) = true → decide (relP0 inst a c) = true := by
    intro a b c hab hbc
    rw [decide_eq_true_iff] at hab hbc ⊢
    exact le_trans hbc hab
  have htot : ∀ a b : Fin n,
      (decide (relP0 inst a b) || decide (relP0 inst b a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_iff]
    exact le_total _ _
  have hp := List.pairwise_mergeSort (le := fun i j ↦ decide (relP0 inst i j))
    htrans htot (List.finRange n)
  exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- `permP1 inst` is sorted by `relP1 inst`. -/
theorem pairwise_permP1 : (permP1 inst).Pairwise (relP1 inst) := by
  classical
  have htrans : ∀ a b c : Fin n, decide (relP1 inst a b) = true →
      decide (relP1 inst b c) = true → decide (relP1 inst a c) = true := by
    intro a b c hab hbc
    rw [decide_eq_true_iff] at hab hbc ⊢
    exact le_trans hbc hab
  have htot : ∀ a b : Fin n,
      (decide (relP1 inst a b) || decide (relP1 inst b a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_iff]
    exact le_total _ _
  have hp := List.pairwise_mergeSort (le := fun i j ↦ decide (relP1 inst i j))
    htrans htot (List.finRange n)
  exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- `permPc inst` is sorted in non-decreasing order of testing cost `c_i`. -/
theorem pairwise_permPc : (permPc inst).Pairwise (fun i j ↦ inst.cost i ≤ inst.cost j) := by
  classical
  have htrans : ∀ a b c : Fin n, decide (relPc inst a b) = true →
      decide (relPc inst b c) = true → decide (relPc inst a c) = true := by
    intro a b c hab hbc
    rw [decide_eq_true_iff] at hab hbc ⊢
    exact le_trans hab hbc
  have htot : ∀ a b : Fin n,
      (decide (relPc inst a b) || decide (relPc inst b a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_iff]
    exact le_total _ _
  have hp := List.pairwise_mergeSort (le := fun i j ↦ decide (relPc inst i j))
    htrans htot (List.finRange n)
  exact hp.imp (fun h ↦ of_decide_eq_true h)

end SortedPermutations

section NonAdaptiveTrees

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Auxiliary recursion building a non-adaptive evaluation decision tree along a remaining variable
list `σ`, tracking the counts `(ones, zeros)` already observed and halting as soon as some block
`j` has `α_j ≤ ones` and `β_j ≤ zeros`. -/
noncomputable def nonAdaptiveEvalTreeAux :
    List (Fin n) → ℕ → ℕ → DecisionTree (Fin n) (Fin B)
  | σ, ones, zeros => by
      classical
      exact
        if h : ∃ j : Fin B, inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros then
          .leaf h.choose
        else
          match σ with
          | [] => .leaf ⟨0, inst.blocks_pos⟩
          | i :: rest =>
              .node i (nonAdaptiveEvalTreeAux rest ones (zeros + 1))
                (nonAdaptiveEvalTreeAux rest (ones + 1) zeros)

/-- Non-adaptive evaluation strategy induced by a variable ordering `σ`: tests variables in the
order `σ` until the value of `f` becomes a foregone conclusion (`arXiv:2212.02370`, Section 2). -/
noncomputable def nonAdaptiveEvalTree (σ : List (Fin n)) : DecisionTree (Fin n) (Fin B) :=
  nonAdaptiveEvalTreeAux inst σ 0 0

private theorem queryAtDepth_nonAdaptiveEvalTreeAux (σ : List (Fin n)) (ones zeros d : ℕ)
    (i : Fin n) (hq : QueryAtDepth (nonAdaptiveEvalTreeAux inst σ ones zeros) d i) :
    σ[d]? = some i := by
  induction σ generalizing ones zeros d with
  | nil =>
    unfold nonAdaptiveEvalTreeAux at hq
    split_ifs at hq <;> cases hq
  | cons x rest ih =>
    unfold nonAdaptiveEvalTreeAux at hq
    split_ifs at hq
    · cases hq
    · cases hq with
      | root => simp
      | left _ _ _ _ d' h' => exact ih ones (zeros + 1) d' h'
      | right _ _ _ _ d' h' => exact ih (ones + 1) zeros d' h'

/-- Every `nonAdaptiveEvalTree inst σ` is a non-adaptive strategy. -/
theorem isNonAdaptive_nonAdaptiveEvalTree (σ : List (Fin n)) :
    IsNonAdaptive (nonAdaptiveEvalTree inst σ) := by
  intro d i₁ i₂ h₁ h₂
  have e₁ := queryAtDepth_nonAdaptiveEvalTreeAux inst σ 0 0 d i₁ h₁
  have e₂ := queryAtDepth_nonAdaptiveEvalTreeAux inst σ 0 0 d i₂ h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- Number of `true` values of `a` among a list of coordinates `l`. -/
def countOnes (l : List (Fin n)) (a : BitString n) : ℕ :=
  (l.filter fun i ↦ a i).length

/-- Number of `false` values of `a` among a list of coordinates `l`. -/
def countZeros (l : List (Fin n)) (a : BitString n) : ℕ :=
  (l.filter fun i ↦ !a i).length

/-- `countOnes` depends only on the values of `a` on elements of `l`. -/
theorem countOnes_congr_mem {l : List (Fin n)} {a b : BitString n}
    (h : ∀ i ∈ l, a i = b i) : countOnes l a = countOnes l b := by
  unfold countOnes
  congr 1
  exact List.filter_congr h

/-- `countZeros` depends only on the values of `a` on elements of `l`. -/
theorem countZeros_congr_mem {l : List (Fin n)} {a b : BitString n}
    (h : ∀ i ∈ l, a i = b i) : countZeros l a = countZeros l b := by
  unfold countZeros
  congr 1
  exact List.filter_congr fun i hi ↦ by rw [h i hi]

/-- `countOnes` on the empty list is `0`. -/
@[simp]
theorem countOnes_nil (a : BitString n) : countOnes ([] : List (Fin n)) a = 0 := by rfl

/-- `countZeros` on the empty list is `0`. -/
@[simp]
theorem countZeros_nil (a : BitString n) : countZeros ([] : List (Fin n)) a = 0 := by rfl

/-- Cons recurrence for `countOnes`. -/
theorem countOnes_cons (i : Fin n) (l : List (Fin n)) (a : BitString n) :
    countOnes (i :: l) a = (if a i then 1 else 0) + countOnes l a := by
  unfold countOnes
  cases hai : a i
  · simp [hai]
  · simp [hai, add_comm]

/-- Cons recurrence for `countZeros`. -/
theorem countZeros_cons (i : Fin n) (l : List (Fin n)) (a : BitString n) :
    countZeros (i :: l) a = (if a i then 0 else 1) + countZeros l a := by
  unfold countZeros
  cases hai : a i
  · simp [hai, add_comm]
  · simp [hai]

/-- `countOnes` is additive over list concatenation. -/
theorem countOnes_append (l₁ l₂ : List (Fin n)) (a : BitString n) :
    countOnes (l₁ ++ l₂) a = countOnes l₁ a + countOnes l₂ a := by
  simp [countOnes, List.filter_append]

/-- `countZeros` is additive over list concatenation. -/
theorem countZeros_append (l₁ l₂ : List (Fin n)) (a : BitString n) :
    countZeros (l₁ ++ l₂) a = countZeros l₁ a + countZeros l₂ a := by
  simp [countZeros, List.filter_append]

/-- `countOnes l a + countZeros l a = l.length`. -/
theorem countOnes_add_countZeros (l : List (Fin n)) (a : BitString n) :
    countOnes l a + countZeros l a = l.length := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    rw [countOnes_cons, countZeros_cons, List.length_cons]
    cases a i <;> simp <;> omega

/-- `countOnes` is invariant under list permutations. -/
theorem countOnes_perm {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) (a : BitString n) :
    countOnes l₁ a = countOnes l₂ a :=
  (h.filter (fun i ↦ a i)).length_eq

/-- `countZeros` is invariant under list permutations. -/
theorem countZeros_perm {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) (a : BitString n) :
    countZeros l₁ a = countZeros l₂ a :=
  (h.filter (fun i ↦ !a i)).length_eq

/-- `countOnes` over `List.finRange n` equals the Hamming weight `weight a`. -/
theorem countOnes_finRange (a : BitString n) : countOnes (List.finRange n) a = weight a := by
  unfold countOnes
  rw [weight_eq_sum_toNat]
  have hcard : (List.finRange n |>.filter fun i ↦ a i).length =
      (Finset.univ.filter fun i : Fin n ↦ a i = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext i
    simp
  rw [hcard, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases a i <;> rfl

/-- `countZeros` over `List.finRange n` equals `zeroWeight a`. -/
theorem countZeros_finRange (a : BitString n) :
    countZeros (List.finRange n) a = SSClassInstance.zeroWeight a := by
  have h1 := countOnes_add_countZeros (List.finRange n) a
  have h2 := countOnes_finRange a
  have h3 := SSClassInstance.weight_add_zeroWeight a
  rw [List.length_finRange] at h1
  omega

/-- For duplicate-free `l`, `countOnes l a` equals the filtered cardinality on `l.toFinset`. -/
theorem countOnes_eq_card_filter_toFinset {l : List (Fin n)} (hl : l.Nodup) (a : BitString n) :
    countOnes l a = (l.toFinset.filter fun i ↦ a i = true).card := by
  unfold countOnes
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext i
  simp

/-- For duplicate-free `l`, `countZeros l a` equals the filtered cardinality on `l.toFinset`. -/
theorem countZeros_eq_card_filter_toFinset {l : List (Fin n)} (hl : l.Nodup) (a : BitString n) :
    countZeros l a = (l.toFinset.filter fun i ↦ a i = false).card := by
  unfold countZeros
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext i
  simp

/-- `countOnes l a ≤ weight a` for any duplicate-free list `l`. -/
theorem countOnes_le_weight {l : List (Fin n)} (hl : l.Nodup) (a : BitString n) :
    countOnes l a ≤ weight a := by
  rw [countOnes_eq_card_filter_toFinset hl, ← countOnes_finRange a,
    countOnes_eq_card_filter_toFinset (List.nodup_finRange n)]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and] at hi ⊢
  exact hi.2

/-- `countZeros l a ≤ zeroWeight a` for any duplicate-free list `l`. -/
theorem countZeros_le_zeroWeight {l : List (Fin n)} (hl : l.Nodup) (a : BitString n) :
    countZeros l a ≤ SSClassInstance.zeroWeight a := by
  rw [countZeros_eq_card_filter_toFinset hl, SSClassInstance.zeroWeight_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

/-- If `a` has at least `α_j` ones and `β_j` zeros within a subset of coordinates, then
`f(a) = j`. -/
theorem scoreClass_eq_of_counts_le {a : BitString n} {j : Fin B} {ones zeros : ℕ}
    (ho : ones ≤ weight a) (hz : zeros ≤ SSClassInstance.zeroWeight a)
    (hα : inst.alphaLo j ≤ ones) (hβ : inst.beta j ≤ zeros) :
    inst.scoreClass a = j :=
  (inst.scoreClass_eq_iff a j).mpr ⟨le_trans hα ho, le_trans hβ hz⟩

private theorem eval_nonAdaptiveEvalTreeAux {σ : List (Fin n)} {a : BitString n}
    {ones zeros : ℕ} (ho : ones + countOnes σ a = weight a)
    (hz : zeros + countZeros σ a = SSClassInstance.zeroWeight a) :
    (nonAdaptiveEvalTreeAux inst σ ones zeros).eval a = inst.scoreClass a := by
  induction σ generalizing ones zeros with
  | nil =>
    unfold nonAdaptiveEvalTreeAux
    have h1 : ones = weight a := by simpa using ho
    have h0 : zeros = SSClassInstance.zeroWeight a := by simpa using hz
    have hex : ∃ j : Fin B, inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros := by
      refine ⟨inst.scoreClass a, ?_⟩
      rw [h1, h0]
      exact (inst.scoreClass_eq_iff a (inst.scoreClass a)).mp rfl
    simp only [hex, ↓reduceDIte, DecisionTree.eval_leaf]
    have hspec := hex.choose_spec
    exact (scoreClass_eq_of_counts_le inst (le_of_eq h1) (le_of_eq h0) hspec.1 hspec.2).symm
  | cons i rest ih =>
    unfold nonAdaptiveEvalTreeAux
    by_cases hex : ∃ j : Fin B, inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros
    · simp only [hex, ↓reduceDIte, DecisionTree.eval_leaf]
      have hspec := hex.choose_spec
      exact (scoreClass_eq_of_counts_le inst (by omega) (by omega) hspec.1 hspec.2).symm
    · simp only [hex, ↓reduceDIte, DecisionTree.eval_node]
      rw [countOnes_cons] at ho
      rw [countZeros_cons] at hz
      cases hai : a i
      · simp only [Bool.cond_false]
        exact ih (by simpa [hai] using ho) (by simp [hai] at hz; omega)
      · simp only [Bool.cond_true]
        exact ih (by simp [hai] at ho; omega) (by simpa [hai] using hz)

/-- For any full permutation `σ` of `Fin n`, `nonAdaptiveEvalTree inst σ` evaluates `f`. -/
theorem isEvaluationStrategy_nonAdaptiveEvalTree {σ : List (Fin n)}
    (hσ : σ.Perm (List.finRange n)) :
    IsEvaluationStrategy inst (nonAdaptiveEvalTree inst σ) := by
  rw [IsEvaluationStrategy, DecisionTree.computes_iff]
  funext a
  refine eval_nonAdaptiveEvalTreeAux inst ?_ ?_
  · rw [zero_add, countOnes_perm hσ, countOnes_finRange]
  · rw [zero_add, countZeros_perm hσ, countZeros_finRange]

/-- Exact prefix stopping characterization for `nonAdaptiveEvalTreeAux`: if `a ∈ M_j` and
`ones + countOnes σ a = weight a`, `zeros + countZeros σ a = zeroWeight a`, then there is a
prefix length `t ≤ σ.length` whose cost equals `treeCost c (nonAdaptiveEvalTreeAux ...) a`,
such that `t` steps suffice for block `j` while every shorter prefix `< t` does not. -/
theorem nonAdaptiveEvalTreeAux_prefix_stop (c : Fin n → ℝ) (j : Fin B) {a : BitString n}
    (ha : a ∈ inst.blockSet j) :
    ∀ (σ : List (Fin n)) (ones zeros : ℕ),
      ones + countOnes σ a = weight a →
      zeros + countZeros σ a = SSClassInstance.zeroWeight a →
      ∃ t ≤ σ.length,
        treeCost c (nonAdaptiveEvalTreeAux inst σ ones zeros) a = ((σ.take t).map c).sum ∧
        inst.alphaLo j ≤ ones + countOnes (σ.take t) a ∧
        inst.beta j ≤ zeros + countZeros (σ.take t) a ∧
        ∀ s < t, ¬(inst.alphaLo j ≤ ones + countOnes (σ.take s) a ∧
          inst.beta j ≤ zeros + countZeros (σ.take s) a) := by
  have haj : inst.scoreClass a = j := (inst.mem_blockSet_iff j a).mp ha
  intro σ
  induction σ with
  | nil =>
    intro ones zeros ho hz
    have h1 : ones = weight a := by simpa using ho
    have h0 : zeros = SSClassInstance.zeroWeight a := by simpa using hz
    have hj : inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros := by
      rw [h1, h0]
      exact (inst.scoreClass_eq_iff a j).mp haj
    have hex : ∃ j' : Fin B, inst.alphaLo j' ≤ ones ∧ inst.beta j' ≤ zeros := ⟨j, hj⟩
    refine ⟨0, le_rfl, ?_, by simpa using hj.1, by simpa using hj.2, fun s hs ↦ by omega⟩
    unfold nonAdaptiveEvalTreeAux
    simp [hex]
  | cons i rest ih =>
    intro ones zeros ho hz
    by_cases hj : inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros
    · have hex : ∃ j' : Fin B, inst.alphaLo j' ≤ ones ∧ inst.beta j' ≤ zeros := ⟨j, hj⟩
      refine ⟨0, Nat.zero_le _, ?_, by simpa using hj.1, by simpa using hj.2,
        fun s hs ↦ by omega⟩
      unfold nonAdaptiveEvalTreeAux
      simp [hex]
    · have hno : ¬∃ j' : Fin B, inst.alphaLo j' ≤ ones ∧ inst.beta j' ≤ zeros := by
        rintro ⟨j', h1', h0'⟩
        have heq : inst.scoreClass a = j' :=
          scoreClass_eq_of_counts_le inst (by omega) (by omega) h1' h0'
        rw [haj] at heq
        subst heq
        exact hj ⟨h1', h0'⟩
      rw [countOnes_cons] at ho
      rw [countZeros_cons] at hz
      cases hai : a i
      · obtain ⟨t', ht'le, hcost', h1', h0', hmin'⟩ :=
          ih ones (zeros + 1) (by simpa [hai] using ho) (by simp [hai] at hz; omega)
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_, ?_⟩
        · unfold nonAdaptiveEvalTreeAux
          simp [hno, hai, hcost']
        · simpa [List.take_succ_cons, countOnes_cons, hai] using h1'
        · simp only [List.take_succ_cons, countZeros_cons, hai, Bool.false_eq_true, ↓reduceIte]
          omega
        · intro s hs
          cases s with
          | zero => simpa using hj
          | succ s' =>
            have hs' : s' < t' := Nat.lt_of_succ_lt_succ hs
            have hns := hmin' s' hs'
            simp only [List.take_succ_cons, countOnes_cons, countZeros_cons, hai,
              Bool.false_eq_true, ↓reduceIte, zero_add]
            intro ⟨h1s, h0s⟩
            exact hns ⟨h1s, by omega⟩
      · obtain ⟨t', ht'le, hcost', h1', h0', hmin'⟩ :=
          ih (ones + 1) zeros (by simp [hai] at ho; omega) (by simpa [hai] using hz)
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, ?_, ?_, ?_, ?_⟩
        · unfold nonAdaptiveEvalTreeAux
          simp [hno, hai, hcost']
        · simp only [List.take_succ_cons, countOnes_cons, hai, ↓reduceIte]
          omega
        · simpa [List.take_succ_cons, countZeros_cons, hai] using h0'
        · intro s hs
          cases s with
          | zero => simpa using hj
          | succ s' =>
            have hs' : s' < t' := Nat.lt_of_succ_lt_succ hs
            have hns := hmin' s' hs'
            simp only [List.take_succ_cons, countOnes_cons, countZeros_cons, hai,
              ↓reduceIte, zero_add]
            intro ⟨h1s, h0s⟩
            exact hns ⟨by omega, h0s⟩

/-- Prefix stopping characterization for `nonAdaptiveEvalTree inst σ` on any full permutation `σ`
and any realization `a ∈ M_j`. -/
theorem nonAdaptiveEvalTree_prefix_stop (c : Fin n → ℝ) (j : Fin B)
    {σ : List (Fin n)} (hσ : σ.Perm (List.finRange n)) {a : BitString n}
    (ha : a ∈ inst.blockSet j) :
    ∃ t ≤ σ.length,
      treeCost c (nonAdaptiveEvalTree inst σ) a = ((σ.take t).map c).sum ∧
      inst.alphaLo j ≤ countOnes (σ.take t) a ∧
      inst.beta j ≤ countZeros (σ.take t) a ∧
      ∀ s < t, ¬(inst.alphaLo j ≤ countOnes (σ.take s) a ∧
        inst.beta j ≤ countZeros (σ.take s) a) := by
  have ⟨t, htle, hcost, h1, h0, hmin⟩ :=
    nonAdaptiveEvalTreeAux_prefix_stop inst c j ha σ 0 0
      (by rw [zero_add, countOnes_perm hσ, countOnes_finRange])
      (by rw [zero_add, countZeros_perm hσ, countZeros_finRange])
  exact ⟨t, htle, hcost, by simpa using h1, by simpa using h0, fun s hs ↦ by simpa using hmin s hs⟩

end NonAdaptiveTrees

end Papers.arxiv_2212_02370
