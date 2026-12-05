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

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.WithBot
import CslibFrontier.Computability.DecisionTree.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for uniform read-once threshold formulae and generalized costs

This module defines the foundational mathematical objects for the formalization of
`arXiv:2203.17168` ("Lower bounds for uniform read-once threshold formulae in the randomized
decision tree model" by Nikos Leonardos), built directly on the canonical `Cslib.DecisionTree`,
`Cslib.RandomizedDecisionTree`, `Cslib.QueryComplexity.zeroErrorComplexity`, `Cslib.threshold`,
and `Cslib.BitString.weightLayer` carriers.

## Main definitions

* `Papers.arxiv_2203_17168.CostFunction`, `localCost`, `detGenCost`, `randGenCost`, `expGenCost`:
  generalized and local cost functions for deterministic and randomized decision trees
  (Section 3.1 of `arXiv:2203.17168`).
* `Papers.arxiv_2203_17168.ThresholdTree`, `ThresholdTree.uniformTree`,
  `ThresholdTree.andOrTree`, `uniformThresholdFn`, `alternatingAndOrFn`: read-once threshold
  formulae, uniform threshold trees $F^d_{k,n}$, and alternating $n$-ary AND-OR trees
  $F^d_{\wedge,n}, F^d_{\vee,n}$ (Sections 1 and 2.2).
* `Papers.arxiv_2203_17168.ThresholdTree.IsReluctant`, `ThresholdTree.reluctantDistOfBit`,
  `ThresholdTree.reluctantDist`, `ThresholdTree.flatReluctantDist`: reluctant inputs, the
  recursive top-down (Saks–Wigderson) reluctant distribution, and the flat uniform distribution
  over all reluctant inputs.
* `Papers.arxiv_2203_17168.uniformWeightLayer`, `layerCostFn`, `minLayerCost`,
  `layerThreshold`, `layerThresholdExt`: the uniform distribution $\nu_{k,n}$ over
  $\mathcal{X}_{k,n} = \binom{[n]}{k}$ and the quantities $P_\eta(k,n)$ and $P(k,n)$
  (Definition 1, `problem`).

## Main results

* `Papers.arxiv_2203_17168.detGenCost_linear`, `detGenCost_mono`, `expGenCost_linear`,
  `expGenCost_mono`: Fact 1 (`obs`, `arxiv.tex:414-424`).
* `Papers.arxiv_2203_17168.le_zeroErrorComplexity_of_expGenCost_unit`: distributional lower bound
  bridge from generalized unit-cost expectations to `Cslib.QueryComplexity.zeroErrorComplexity`.
* `Papers.arxiv_2203_17168.zeroErrorComplexity_congr_equiv`: invariance of zero-error
  randomized query complexity under leaf-index equivalences.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Convexity Finset
open scoped BigOperators

/-! ### Generalized cost functions (Section 3.1) -/

/-- A generalized cost function relative to a variable set `ι`: assigns a real cost to querying
variable `z` when the input assignment is `σ`. -/
abbrev CostFunction (ι : Type*) : Type _ := (ι → Bool) → ι → ℝ

/-- A local cost function `c = (c₀, c₁)` whose charge on querying `z` depends only on `σ z`. -/
@[expose] def localCost {ι : Type*} (c₀ c₁ : ι → ℝ) : CostFunction ι :=
  fun σ z ↦ cond (σ z) (c₁ z) (c₀ z)

/-- The unit local cost function charging `1` for every queried variable regardless of its bit. -/
@[expose] def unitCost {ι : Type*} : CostFunction ι :=
  localCost (fun _ ↦ 1) (fun _ ↦ 1)

@[simp]
theorem localCost_apply {ι : Type*} (c₀ c₁ : ι → ℝ) (σ : ι → Bool) (z : ι) :
    localCost c₀ c₁ σ z = cond (σ z) (c₁ z) (c₀ z) := rfl

@[simp]
theorem unitCost_apply {ι : Type*} (σ : ι → Bool) (z : ι) : unitCost σ z = 1 := by
  simp only [unitCost, localCost, Bool.cond_self]

/-- The cost of a deterministic decision tree `Q` under cost function `φ` on input `σ`: the sum
of `φ σ z` over all variables `z` queried by `Q` on `σ`. -/
def detGenCost {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β) (φ : CostFunction ι)
    (σ : ι → Bool) : ℝ :=
  ∑ z ∈ Q.queries σ, φ σ z

/-- Expansion of `detGenCost` as a finite sum over `Q.queries σ`. -/
theorem detGenCost_eq_sum {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (φ : CostFunction ι) (σ : ι → Bool) :
    detGenCost Q φ σ = ∑ z ∈ Q.queries σ, φ σ z := by
  rfl

@[simp]
theorem detGenCost_leaf {ι β : Type*} [DecidableEq ι] (b : β) (φ : CostFunction ι)
    (σ : ι → Bool) : detGenCost (.leaf b) φ σ = 0 := by
  simp [detGenCost]

/-- **Fact 1 (`obs`, part 1 — linearity)**: deterministic generalized cost is linear in the cost
function. -/
theorem detGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (φ ψ : CostFunction ι) (σ : ι → Bool) (a b : ℝ) :
    a * detGenCost Q φ σ + b * detGenCost Q ψ σ =
      detGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) σ := by
  simp only [detGenCost, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Fact 1 (`obs`, part 2 — monotonicity)**: pointwise domination of cost functions implies
domination of deterministic generalized costs. -/
theorem detGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (σ : ι → Bool) :
    detGenCost Q ψ σ ≤ detGenCost Q φ σ :=
  Finset.sum_le_sum fun z _ ↦ h σ z

/-- Under the unit cost function, `detGenCost` equals the number of distinct variables queried. -/
theorem detGenCost_unit {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β) (σ : ι → Bool) :
    detGenCost Q unitCost σ = ((Q.queries σ).card : ℝ) := by
  simp [detGenCost]

/-- Under the unit cost function, `detGenCost` is at most the executed query count `Q.cost σ`. -/
theorem detGenCost_unit_le_cost {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (σ : ι → Bool) : detGenCost Q unitCost σ ≤ (Q.cost σ : ℝ) := by
  rw [detGenCost_unit]
  exact_mod_cast DecisionTree.card_queries_le_cost Q σ

/-- The cost of a randomized decision tree `Q` under cost function `φ` on input `σ`. -/
noncomputable def randGenCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι) (σ : ι → Bool) : ℝ :=
  Q.weights.sum fun t w ↦ w * detGenCost t φ σ

/-- The expected cost of a randomized decision tree `Q` under cost function `φ` and input
distribution `μ`. -/
noncomputable def expGenCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι)
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  μ.weights.sum fun σ w ↦ w * randGenCost Q φ σ

@[simp]
theorem randGenCost_single {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (φ : CostFunction ι) (σ : ι → Bool) :
    randGenCost (StdSimplex.single t) φ σ = detGenCost t φ σ := by
  simp [randGenCost]

/-- Linearity of `randGenCost` in the cost function. -/
theorem randGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (σ : ι → Bool) (a b : ℝ) :
    a * randGenCost Q φ σ + b * randGenCost Q ψ σ =
      randGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) σ := by
  simp only [randGenCost, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← detGenCost_linear]
  ring

/-- Monotonicity of `randGenCost` in the cost function. -/
theorem randGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (σ : ι → Bool) :
    randGenCost Q ψ σ ≤ randGenCost Q φ σ :=
  Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (detGenCost_mono t h σ) (Q.weights_nonneg t)

/-- Linearity of `expGenCost` in the cost function. -/
theorem expGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) (a b : ℝ) :
    a * expGenCost Q φ μ + b * expGenCost Q ψ μ =
      expGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) μ := by
  simp only [expGenCost, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← randGenCost_linear]
  ring

/-- Difference formula for `expGenCost` (used in Equation (2) of `arXiv:2203.17168`). -/
theorem expGenCost_sub {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ - expGenCost Q ψ μ =
      expGenCost Q (fun τ z ↦ φ τ z - ψ τ z) μ := by
  have h := expGenCost_linear Q φ ψ μ 1 (-1)
  simpa [sub_eq_add_neg] using h

/-- Monotonicity of `expGenCost` in the cost function. -/
theorem expGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q ψ μ ≤ expGenCost Q φ μ :=
  Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (randGenCost_mono Q h σ) (μ.weights_nonneg σ)

/-- Fubini swap: expected generalized cost averages deterministic distributional costs over `Q`. -/
theorem expGenCost_eq_sum_trees {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι)
    (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ =
      Q.weights.sum fun t wt ↦ wt * (μ.weights.sum fun σ wσ ↦ wσ * detGenCost t φ σ) := by
  simp only [expGenCost, randGenCost, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- `randGenCost` under `unitCost` is at most `RandomizedDecisionTree.expectedCost`. -/
theorem randGenCost_unit_le_expectedCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (σ : ι → Bool) :
    randGenCost Q unitCost σ ≤ Q.expectedCost σ := by
  rw [randGenCost, RandomizedDecisionTree.expectedCost_eq_sum]
  exact Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (detGenCost_unit_le_cost t σ) (Q.weights_nonneg t)

/-- `expGenCost` under `unitCost` is bounded by any uniform upper bound on `expectedCost`. -/
theorem expGenCost_unit_le_of_expectedCost_le {ι β : Type*} [DecidableEq ι]
    {Q : RandomizedDecisionTree ι β} {c : ℝ}
    (hc : ∀ σ, Q.expectedCost σ ≤ c) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q unitCost μ ≤ c :=
  StdSimplex.sum_mul_le_of_forall_le fun σ _ ↦
    (randGenCost_unit_le_expectedCost Q σ).trans (hc σ)

/-- Distributional lower bound principle for `zeroErrorComplexity`: if every zero-error randomized
decision tree computing `f` has `expGenCost Q unitCost μ ≥ c`, then `c ≤ zeroErrorComplexity f`. -/
theorem le_zeroErrorComplexity_of_expGenCost_unit {ι β : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → β} {μ : StdSimplex ℝ (ι → Bool)} {c : ℝ}
    (h : ∀ Q : RandomizedDecisionTree ι β, Q.Computes 0 f → c ≤ expGenCost Q unitCost μ) :
    c ≤ QueryComplexity.zeroErrorComplexity f :=
  QueryComplexity.le_zeroErrorComplexity fun Q _ hQ hd ↦
    (h Q hQ).trans (expGenCost_unit_le_of_expectedCost_le hd μ)

private theorem zeroErrorComplexity_le_of_equiv {α γ β : Type*} [Finite α] [Finite γ]
    (e' : α ≃ γ) {f₁ : (α → Bool) → β} {f₂ : (γ → Bool) → β}
    (h12 : ∀ x, f₂ x = f₁ (x ∘ e')) :
    QueryComplexity.zeroErrorComplexity f₂ ≤ QueryComplexity.zeroErrorComplexity f₁ := by
  refine QueryComplexity.le_zeroErrorComplexity fun μ c hμ hc ↦ ?_
  let μ' : RandomizedDecisionTree γ β := StdSimplex.map (DecisionTree.mapQueries e') μ
  have hμ' : μ'.Computes 0 f₂ := by
    rw [RandomizedDecisionTree.computes_zero_iff] at hμ ⊢
    intro u hu x
    obtain ⟨t, ht, rfl⟩ := StdSimplex.exists_of_mem_support_map hu
    rw [DecisionTree.eval_mapQueries, hμ t ht, h12]
  have hc' : ∀ x, μ'.expectedCost x ≤ c := by
    intro x
    rw [show μ'.expectedCost x =
        μ.weights.sum (fun t w ↦ w * ((t.mapQueries e').cost x : ℝ)) from
      RandomizedDecisionTree.expectedCost_map μ (DecisionTree.mapQueries e') x]
    have heq : (μ.weights.sum fun t w ↦ w * ((t.mapQueries e').cost x : ℝ)) =
        μ.expectedCost (x ∘ e') := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by dsimp only; rw [DecisionTree.cost_mapQueries]
    rw [heq]
    exact hc (x ∘ e')
  exact QueryComplexity.zeroErrorComplexity_le hμ' hc'

/-- Transporting a randomized decision tree along a coordinate equivalence preserves zero-error
computation and expected query cost. -/
theorem zeroErrorComplexity_congr_equiv {ι κ β : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) {f : (ι → Bool) → β} {g : (κ → Bool) → β}
    (hfg : ∀ x, g x = f (x ∘ e)) :
    QueryComplexity.zeroErrorComplexity g = QueryComplexity.zeroErrorComplexity f := by
  refine le_antisymm (zeroErrorComplexity_le_of_equiv e hfg)
    (zeroErrorComplexity_le_of_equiv e.symm fun y ↦ ?_)
  have h := hfg (y ∘ e.symm)
  have hcomp : (y ∘ e.symm) ∘ e = y := by funext i; simp
  rw [hcomp] at h
  exact h.symm

/-! ### Read-once threshold trees and uniform threshold formulae (Sections 1 & 2.2) -/

/-- A read-once threshold formula represented as a rooted tree whose internal nodes are labeled
with threshold gates `T^n_k` (outputting `true` iff at least `k` of the `n` children evaluate to
`true`) and whose leaves correspond to distinct Boolean variables. -/
inductive ThresholdTree : Type
  | leaf : ThresholdTree
  | gate (n k : ℕ) (children : Fin n → ThresholdTree) : ThresholdTree

namespace ThresholdTree

/-- The finite index type of leaves of a `ThresholdTree`. -/
@[expose] def Leaf : ThresholdTree → Type
  | .leaf => Unit
  | .gate n _ children => (j : Fin n) × (children j).Leaf

theorem leaf_leaf : Leaf .leaf = Unit := rfl

theorem leaf_gate (n k : ℕ) (children : Fin n → ThresholdTree) :
    Leaf (.gate n k children) = ((j : Fin n) × (children j).Leaf) := rfl

instance instDecidableEqLeaf : (T : ThresholdTree) → DecidableEq T.Leaf
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .gate n _ children =>
    let _ := fun j ↦ instDecidableEqLeaf (children j)
    inferInstanceAs (DecidableEq ((j : Fin n) × (children j).Leaf))

instance instFintypeLeaf : (T : ThresholdTree) → Fintype T.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .gate n _ children =>
    let _ := fun j ↦ instFintypeLeaf (children j)
    inferInstanceAs (Fintype ((j : Fin n) × (children j).Leaf))

/-- Validity predicate for a threshold tree: every internal gate `T^n_k` satisfies `1 ≤ k ≤ n`. -/
@[expose] def Valid : ThresholdTree → Prop
  | .leaf => True
  | .gate n k children => 1 ≤ k ∧ k ≤ n ∧ ∀ j, (children j).Valid

/-- A valid threshold tree has at least one leaf. -/
theorem nonempty_leaf : {T : ThresholdTree} → T.Valid → Nonempty T.Leaf
  | .leaf, _ => ⟨()⟩
  | .gate n k children, ⟨hk1, hkn, hch⟩ =>
    let j0 : Fin n := ⟨0, by omega⟩
    let ⟨l⟩ := nonempty_leaf (hch j0)
    ⟨⟨j0, l⟩⟩

/-- Evaluate a read-once threshold tree on an assignment to its leaves. -/
def eval : (T : ThresholdTree) → (T.Leaf → Bool) → Bool
  | .leaf, x => x ()
  | .gate n k children, x =>
    Cslib.threshold n k fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩

@[simp]
theorem eval_leaf (x : Leaf .leaf → Bool) : eval .leaf x = x () := by
  rfl

@[simp]
theorem eval_gate (n k : ℕ) (children : Fin n → ThresholdTree)
    (x : Leaf (.gate n k children) → Bool) :
    eval (.gate n k children) x =
      Cslib.threshold n k fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩ := by
  rfl

/-- The uniform depth-`d` tree in which every internal node has `n` children and is labeled by
the threshold gate `T^n_k` (denoted $F^d_{k,n}$ in `arXiv:2203.17168`). -/
@[expose] def uniformTree (k n : ℕ) : ℕ → ThresholdTree
  | 0 => .leaf
  | d + 1 => .gate n k fun _ ↦ uniformTree k n d

/-- The uniform depth-`d` tree with alternating `n`-ary AND (`T^n_n`) and OR (`T^n_1`) gates,
with AND at the root when `rootAnd = true` ($F^d_{\wedge,n}$) and OR at the root when
`rootAnd = false` ($F^d_{\vee,n}$). -/
@[expose] def andOrTree (rootAnd : Bool) (n : ℕ) : ℕ → ThresholdTree
  | 0 => .leaf
  | d + 1 => .gate n (if rootAnd then n else 1) fun _ ↦ andOrTree (!rootAnd) n d

theorem valid_uniformTree {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ d, (uniformTree k n d).Valid
  | 0 => trivial
  | d + 1 => ⟨hk1, hkn, fun _ ↦ valid_uniformTree hk1 hkn d⟩

theorem valid_andOrTree {n : ℕ} (hn : 1 ≤ n) :
    ∀ (rootAnd : Bool) (d : ℕ), (andOrTree rootAnd n d).Valid
  | _, 0 => trivial
  | true, d + 1 => ⟨hn, le_rfl, fun _ ↦ valid_andOrTree hn false d⟩
  | false, d + 1 => ⟨le_rfl, hn, fun _ ↦ valid_andOrTree hn true d⟩

/-- Canonical equivalence between the leaves of `uniformTree k n d` and `Fin d → Fin n`. -/
def uniformTreeLeafEquiv (k n : ℕ) : ∀ d, (uniformTree k n d).Leaf ≃ (Fin d → Fin n)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ i.elim0 }
  | d + 1 =>
    { toFun := fun ⟨j, l⟩ ↦ Fin.cons j (uniformTreeLeafEquiv k n d l)
      invFun := fun f ↦ ⟨f 0, (uniformTreeLeafEquiv k n d).symm (Fin.tail f)⟩
      left_inv := fun ⟨j, l⟩ ↦ by
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        rfl
      right_inv := fun f ↦ by
        funext i
        refine Fin.cases (by simp) (fun j ↦ ?_) i
        simp [Fin.tail] }

/-- Canonical equivalence between the leaves of `andOrTree rootAnd n d` and `Fin d → Fin n`. -/
def andOrTreeLeafEquiv (n : ℕ) :
    ∀ (rootAnd : Bool) (d : ℕ), (andOrTree rootAnd n d).Leaf ≃ (Fin d → Fin n)
  | _, 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ i.elim0 }
  | rootAnd, d + 1 =>
    { toFun := fun ⟨j, l⟩ ↦ Fin.cons j (andOrTreeLeafEquiv n (!rootAnd) d l)
      invFun := fun f ↦ ⟨f 0, (andOrTreeLeafEquiv n (!rootAnd) d).symm (Fin.tail f)⟩
      left_inv := fun ⟨j, l⟩ ↦ by
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        rfl
      right_inv := fun f ↦ by
        funext i
        refine Fin.cases (by simp) (fun j ↦ ?_) i
        simp [Fin.tail] }

end ThresholdTree

/-- The uniform read-once threshold function $F^d_{k,n}$ directly on leaf-path inputs
`(Fin d → Fin n) → Bool`. -/
def uniformThresholdFn (k n : ℕ) : (d : ℕ) → ((Fin d → Fin n) → Bool) → Bool
  | 0, x => x Fin.elim0
  | d + 1, x => Cslib.threshold n k fun j ↦ uniformThresholdFn k n d fun p ↦ x (Fin.cons j p)

/-- The uniform alternating `n`-ary AND-OR function $F^d_{\wedge,n}$ (`rootAnd = true`) or
$F^d_{\vee,n}$ (`rootAnd = false`) directly on leaf-path inputs `(Fin d → Fin n) → Bool`. -/
def alternatingAndOrFn (rootAnd : Bool) (n : ℕ) : (d : ℕ) → ((Fin d → Fin n) → Bool) → Bool
  | 0, x => x Fin.elim0
  | d + 1, x =>
    Cslib.threshold n (if rootAnd then n else 1) fun j ↦
      alternatingAndOrFn (!rootAnd) n d fun p ↦ x (Fin.cons j p)

/-- `uniformThresholdFn` agrees with `ThresholdTree.uniformTree` along `uniformTreeLeafEquiv`. -/
theorem uniformThresholdFn_eq_eval (k n : ℕ) :
    ∀ (d : ℕ) (x : (Fin d → Fin n) → Bool),
      uniformThresholdFn k n d x =
        (ThresholdTree.uniformTree k n d).eval (x ∘ ThresholdTree.uniformTreeLeafEquiv k n d)
  | 0, _ => rfl
  | d + 1, x => by
    simp only [uniformThresholdFn, ThresholdTree.uniformTree, ThresholdTree.eval_gate]
    congr 1
    funext j
    exact uniformThresholdFn_eq_eval k n d (fun p ↦ x (Fin.cons j p))

/-- `alternatingAndOrFn` agrees with `ThresholdTree.andOrTree` along `andOrTreeLeafEquiv`. -/
theorem alternatingAndOrFn_eq_eval (n : ℕ) :
    ∀ (rootAnd : Bool) (d : ℕ) (x : (Fin d → Fin n) → Bool),
      alternatingAndOrFn rootAnd n d x =
        (ThresholdTree.andOrTree rootAnd n d).eval
          (x ∘ ThresholdTree.andOrTreeLeafEquiv n rootAnd d)
  | _, 0, _ => rfl
  | rootAnd, d + 1, x => by
    simp only [alternatingAndOrFn, ThresholdTree.andOrTree, ThresholdTree.eval_gate]
    congr 1
    funext j
    exact alternatingAndOrFn_eq_eval n (!rootAnd) d (fun p ↦ x (Fin.cons j p))

theorem zeroErrorComplexity_uniformThresholdFn (k n d : ℕ) :
    QueryComplexity.zeroErrorComplexity (uniformThresholdFn k n d) =
      QueryComplexity.zeroErrorComplexity (ThresholdTree.uniformTree k n d).eval :=
  zeroErrorComplexity_congr_equiv (ThresholdTree.uniformTreeLeafEquiv k n d)
    (uniformThresholdFn_eq_eval k n d)

theorem zeroErrorComplexity_alternatingAndOrFn (rootAnd : Bool) (n d : ℕ) :
    QueryComplexity.zeroErrorComplexity (alternatingAndOrFn rootAnd n d) =
      QueryComplexity.zeroErrorComplexity (ThresholdTree.andOrTree rootAnd n d).eval :=
  zeroErrorComplexity_congr_equiv (ThresholdTree.andOrTreeLeafEquiv n rootAnd d)
    (alternatingAndOrFn_eq_eval n rootAnd d)

/-! ### Reluctant inputs and distributions (Section 2.2) -/

namespace ThresholdTree

/-- An input to a `ThresholdTree` is *reluctant* if at every internal gate `T^n_k`, the number of
children evaluating to `true` is either `k` (when the gate outputs `true`) or `k - 1` (when it
outputs `false`). -/
@[expose] def IsReluctant : (T : ThresholdTree) → (T.Leaf → Bool) → Prop
  | .leaf, _ => True
  | .gate n k children, x =>
    let v : Fin n → Bool := fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩
    (BitString.weight v = k ∨ BitString.weight v = k - 1) ∧
      ∀ j, (children j).IsReluctant fun l ↦ x ⟨j, l⟩

instance instDecidablePredIsReluctant :
    (T : ThresholdTree) → DecidablePred T.IsReluctant
  | .leaf => fun _ ↦ isTrue trivial
  | .gate _ _ children => fun x ↦
    let _ := fun j ↦ instDecidablePredIsReluctant (children j)
    inferInstanceAs (Decidable
      ((BitString.weight (fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩) = _ ∨
        BitString.weight (fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩) = _ - 1) ∧
        ∀ j, (children j).IsReluctant fun l ↦ x ⟨j, l⟩))

/-- Pointwise probability mass of the recursive top-down (Saks–Wigderson) reluctant distribution
conditioned on root value `b`. -/
noncomputable def reluctantWeight : (T : ThresholdTree) → Bool → (T.Leaf → Bool) → ℝ
  | .leaf, b, x => if x () = b then 1 else 0
  | .gate n k children, b, x =>
    let v : Fin n → Bool := fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩
    let r : ℕ := if b then k else k - 1
    if BitString.weight v = r then
      ((n.choose r : ℝ))⁻¹ * ∏ j : Fin n, (children j).reluctantWeight (v j) (fun l ↦ x ⟨j, l⟩)
    else 0

@[simp]
theorem reluctantWeight_leaf (b : Bool) (x : Leaf .leaf → Bool) :
    reluctantWeight .leaf b x = if x () = b then 1 else 0 := by
  rfl

theorem reluctantWeight_gate (n k : ℕ) (children : Fin n → ThresholdTree) (b : Bool)
    (x : (gate n k children).Leaf → Bool) :
    reluctantWeight (.gate n k children) b x =
      let v : Fin n → Bool := fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩
      let r : ℕ := if b then k else k - 1
      if BitString.weight v = r then
        ((n.choose r : ℝ))⁻¹ * ∏ j : Fin n, (children j).reluctantWeight (v j) (fun l ↦ x ⟨j, l⟩)
      else 0 := by
  rfl

theorem reluctantWeight_nonneg :
    ∀ (T : ThresholdTree) (b : Bool) (x : T.Leaf → Bool), 0 ≤ T.reluctantWeight b x
  | .leaf, b, x => by
    simp only [reluctantWeight]
    split_ifs <;> norm_num
  | .gate n k children, b, x => by
    cases b <;> simp only [reluctantWeight, Bool.false_eq_true, ↓reduceIte] <;>
    · split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun j _ ↦ reluctantWeight_nonneg (children j) _ _)
      · exact le_rfl

theorem reluctantWeight_eq_zero_of_eval_ne :
    ∀ {T : ThresholdTree}, T.Valid → {b : Bool} → {x : T.Leaf → Bool} →
      T.eval x ≠ b → T.reluctantWeight b x = 0
  | .leaf, _, b, x, hne => by
    simp only [eval_leaf] at hne
    simp [reluctantWeight, hne]
  | .gate n k children, ⟨hk1, _, _⟩, b, x, hne => by
    cases b with
    | true =>
      simp only [reluctantWeight, ↓reduceIte]
      split_ifs with hw
      · exfalso
        apply hne
        rw [eval_gate, Cslib.threshold_eq_true_iff]
        omega
      · rfl
    | false =>
      simp only [reluctantWeight, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hw
      · exfalso
        apply hne
        rw [eval_gate, Bool.eq_false_iff]
        intro htrue
        rw [Cslib.threshold_eq_true_iff] at htrue
        omega
      · rfl

theorem isReluctant_of_reluctantWeight_ne_zero :
    ∀ {T : ThresholdTree} {b : Bool} {x : T.Leaf → Bool},
      T.reluctantWeight b x ≠ 0 → T.IsReluctant x
  | .leaf, _, _, _ => trivial
  | .gate n k children, b, x, hne => by
    cases b with
    | true =>
      simp only [reluctantWeight, ↓reduceIte] at hne
      split_ifs at hne with hw
      · refine ⟨Or.inl hw, fun j ↦ ?_⟩
        refine isReluctant_of_reluctantWeight_ne_zero
          (b := (children j).eval fun l ↦ x ⟨j, l⟩) ?_
        intro h0
        apply hne
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      · exact (hne rfl).elim
    | false =>
      simp only [reluctantWeight, Bool.false_eq_true, ↓reduceIte] at hne
      split_ifs at hne with hw
      · refine ⟨Or.inr hw, fun j ↦ ?_⟩
        refine isReluctant_of_reluctantWeight_ne_zero
          (b := (children j).eval fun l ↦ x ⟨j, l⟩) ?_
        intro h0
        apply hne
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      · exact (hne rfl).elim

/-- Equivalence splitting an assignment on `(gate n k children).Leaf` into the tuple of child
assignments. -/
private def gateInputEquiv (n k : ℕ) (children : Fin n → ThresholdTree) :
    ((gate n k children).Leaf → Bool) ≃ ((j : Fin n) → (children j).Leaf → Bool) where
  toFun x j l := x ⟨j, l⟩
  invFun f p := f p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total mass of `reluctantWeight T b` over all leaf assignments is `1` for every valid tree. -/
theorem sum_reluctantWeight_eq_one :
    ∀ {T : ThresholdTree}, T.Valid → (b : Bool) →
      ∑ x : T.Leaf → Bool, T.reluctantWeight b x = 1
  | .leaf, _, b => by
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · simp [reluctantWeight]
    · intro x _ hne
      have hxb : x () ≠ b := fun h ↦ hne (funext fun () ↦ h)
      simp [reluctantWeight, hxb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | .gate n k children, ⟨hk1, hkn, hch⟩, b => by
    classical
    let r : ℕ := if b then k else k - 1
    have hr : r ≤ n := by cases b <;> dsimp [r] <;> omega
    have hchoose : (n.choose r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr).ne'
    rw [← Equiv.sum_comp (gateInputEquiv n k children).symm]
    let evalVec (f : (j : Fin n) → (children j).Leaf → Bool) : Fin n → Bool :=
      fun j ↦ (children j).eval (f j)
    have hfiber :
        ∑ f : (j : Fin n) → (children j).Leaf → Bool,
          (gate n k children).reluctantWeight b ((gateInputEquiv n k children).symm f) =
        ∑ v : Fin n → Bool,
          ∑ f ∈ Finset.univ.filter (fun f ↦ evalVec f = v),
            (gate n k children).reluctantWeight b ((gateInputEquiv n k children).symm f) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := evalVec) (fun _ _ ↦ Finset.mem_univ _)]
    rw [hfiber]
    have hinner (v : Fin n → Bool) :
        ∑ f ∈ Finset.univ.filter (fun f ↦ evalVec f = v),
          (gate n k children).reluctantWeight b ((gateInputEquiv n k children).symm f) =
        if BitString.weight v = r then ((n.choose r : ℝ))⁻¹ else 0 := by
      by_cases hw : BitString.weight v = r
      · simp only [hw, ↓reduceIte]
        have hterm (f : (j : Fin n) → (children j).Leaf → Bool)
            (hf : f ∈ Finset.univ.filter (fun f ↦ evalVec f = v)) :
            (gate n k children).reluctantWeight b ((gateInputEquiv n k children).symm f) =
              ((n.choose r : ℝ))⁻¹ * ∏ j : Fin n, (children j).reluctantWeight (v j) (f j) := by
          have hv : evalVec f = v := (Finset.mem_filter.mp hf).2
          have hveq : (fun j ↦ (children j).eval (f j)) = v := hv
          have hsymm : ∀ j l, (gateInputEquiv n k children).symm f ⟨j, l⟩ = f j l := fun _ _ ↦ rfl
          have hprod_eq :
              (∏ x : Fin n, (children x).reluctantWeight ((children x).eval (f x)) (f x)) =
                ∏ j : Fin n, (children j).reluctantWeight (v j) (f j) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [← congrFun hveq j]
          simp only [reluctantWeight, hsymm, hveq, hprod_eq]
          change (if BitString.weight v = r then
            ((n.choose r : ℝ))⁻¹ * ∏ j : Fin n, (children j).reluctantWeight (v j) (f j)
            else 0) = _
          simp only [hw, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hfull :
            ∑ f ∈ Finset.univ.filter (fun f ↦ evalVec f = v),
              ∏ j : Fin n, (children j).reluctantWeight (v j) (f j) =
            ∑ f : (j : Fin n) → (children j).Leaf → Bool,
              ∏ j : Fin n, (children j).reluctantWeight (v j) (f j) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot ↦ ?_
          have hne : evalVec f ≠ v :=
            fun heq ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          have hex : ∃ j, (children j).eval (f j) ≠ v j := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j)
            (reluctantWeight_eq_zero_of_eval_ne (hch j) hj)
        rw [hfull, ← Fintype.prod_sum]
        have hprod : ∏ j : Fin n, ∑ x : (children j).Leaf → Bool,
            (children j).reluctantWeight (v j) x = 1 :=
          Finset.prod_eq_one fun j _ ↦ sum_reluctantWeight_eq_one (hch j) (v j)
        rw [hprod, mul_one]
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        have hv : evalVec f = v := (Finset.mem_filter.mp hf).2
        have hveq : (fun j ↦ (children j).eval (f j)) = v := hv
        have hsymm : ∀ j l, (gateInputEquiv n k children).symm f ⟨j, l⟩ = f j l := fun _ _ ↦ rfl
        simp only [reluctantWeight, hsymm, hveq]
        change (if BitString.weight v = r then _ else 0) = 0
        simp only [hw, ↓reduceIte]
    simp only [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun v : Fin n → Bool ↦ BitString.weight v = r).card =
        n.choose r := by
      simpa [BitString.weightLayer] using BitString.card_weightLayer n r
    rw [hcard, mul_inv_cancel₀ hchoose]

/-- The recursive top-down (Saks–Wigderson) reluctant distribution conditioned on root value `b`. -/
noncomputable def reluctantDistOfBit (T : ThresholdTree) (hT : T.Valid) (b : Bool) :
    StdSimplex ℝ (T.Leaf → Bool) where
  weights := Finsupp.equivFunOnFinite.symm (T.reluctantWeight b)
  nonneg x := by
    change 0 ≤ T.reluctantWeight b x
    exact reluctantWeight_nonneg T b x
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact sum_reluctantWeight_eq_one hT b

@[simp]
theorem weights_reluctantDistOfBit (T : ThresholdTree) (hT : T.Valid) (b : Bool)
    (x : T.Leaf → Bool) :
    (T.reluctantDistOfBit hT b).weights x = T.reluctantWeight b x := by
  rfl

/-- The recursive top-down reluctant distribution with arbitrary root-output law
`p : StdSimplex ℝ Bool` (e.g., point mass on `true`, point mass on `false`, or fair coin). -/
noncomputable def reluctantDist (T : ThresholdTree) (hT : T.Valid) (p : StdSimplex ℝ Bool) :
    StdSimplex ℝ (T.Leaf → Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦
    p.weights false * T.reluctantWeight false x + p.weights true * T.reluctantWeight true x
  nonneg x := by
    change 0 ≤ p.weights false * T.reluctantWeight false x +
      p.weights true * T.reluctantWeight true x
    exact add_nonneg (mul_nonneg (p.weights_nonneg false) (reluctantWeight_nonneg T false x))
      (mul_nonneg (p.weights_nonneg true) (reluctantWeight_nonneg T true x))
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    change ∑ x : T.Leaf → Bool,
      (p.weights false * T.reluctantWeight false x +
        p.weights true * T.reluctantWeight true x) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_reluctantWeight_eq_one hT false, sum_reluctantWeight_eq_one hT true, mul_one, mul_one]
    have hp := p.total_of_fintype
    rw [Fintype.sum_bool, add_comm] at hp
    exact hp

@[simp]
theorem weights_reluctantDist (T : ThresholdTree) (hT : T.Valid) (p : StdSimplex ℝ Bool)
    (x : T.Leaf → Bool) :
    (T.reluctantDist hT p).weights x =
      p.weights false * T.reluctantWeight false x + p.weights true * T.reluctantWeight true x := by
  rfl

/-- Every valid threshold tree admits at least one reluctant input of any desired output bit. -/
theorem exists_isReluctant_eval_eq (T : ThresholdTree) (hT : T.Valid) (b : Bool) :
    ∃ x : T.Leaf → Bool, T.IsReluctant x ∧ T.eval x = b := by
  have hsum : ∑ x : T.Leaf → Bool, T.reluctantWeight b x = 1 :=
    sum_reluctantWeight_eq_one hT b
  have hex : ∃ x : T.Leaf → Bool, T.reluctantWeight b x ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, isReluctant_of_reluctantWeight_ne_zero hx, ?_⟩
  by_contra hne
  exact hx (reluctantWeight_eq_zero_of_eval_ne hT hne)

/-- The flat uniform distribution over all reluctant inputs of `T` (used to exhibit the
Section 2.2 / Proposition `prop:costdiff` counterexample when `n.choose k ≠ n.choose (k - 1)`). -/
noncomputable def flatReluctantDist (T : ThresholdTree) (hT : T.Valid) :
    StdSimplex ℝ (T.Leaf → Bool) := by
  let S : Finset (T.Leaf → Bool) := Finset.univ.filter T.IsReluctant
  have hS : S.Nonempty := by
    obtain ⟨x, hx, _⟩ := exists_isReluctant_eval_eq T hT true
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  exact
    { weights := Finsupp.equivFunOnFinite.symm fun x ↦ if x ∈ S then (S.card : ℝ)⁻¹ else 0
      nonneg := fun x ↦ by
        change 0 ≤ if x ∈ S then (S.card : ℝ)⁻¹ else 0
        split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
        change ∑ x : T.Leaf → Bool, (if x ∈ S then (S.card : ℝ)⁻¹ else 0) = 1
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
        exact_mod_cast hS.card_pos.ne' }

theorem weights_flatReluctantDist (T : ThresholdTree) (hT : T.Valid) (x : T.Leaf → Bool) :
    (T.flatReluctantDist hT).weights x =
      if T.IsReluctant x then
        (((Finset.univ.filter T.IsReluctant).card : ℝ))⁻¹
      else 0 := by
  simp [flatReluctantDist]

end ThresholdTree

/-! ### Decision trees over the weight layer `X_{k,n}` and the quantity `P(k, n)` (Definition 1) -/

/-- A decision tree is *non-empty* when it makes at least one query (i.e., is not a leaf). -/
@[expose] def IsNonEmptyTree {ι β : Type*} : DecisionTree ι β → Prop
  | .leaf _ => False
  | .node _ _ _ => True

@[simp]
theorem isNonEmptyTree_leaf {ι β : Type*} (b : β) :
    IsNonEmptyTree (DecisionTree.leaf b : DecisionTree ι β) ↔ False := Iff.rfl

@[simp]
theorem isNonEmptyTree_node {ι β : Type*} (r : ι) (t₀ t₁ : DecisionTree ι β) :
    IsNonEmptyTree (DecisionTree.node r t₀ t₁) ↔ True := Iff.rfl

/-- The uniform distribution `ν_{k,n}` over the weight-`k` layer `X_{k,n} = {[n] choose k}`. -/
noncomputable def uniformWeightLayer (k n : ℕ) (hk : k ≤ n) : StdSimplex ℝ (Fin n → Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦
    if x ∈ BitString.weightLayer n k then ((n.choose k : ℝ))⁻¹ else 0
  nonneg x := by
    change 0 ≤ if x ∈ BitString.weightLayer n k then ((n.choose k : ℝ))⁻¹ else 0
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    change ∑ x : Fin n → Bool,
      (if x ∈ BitString.weightLayer n k then ((n.choose k : ℝ))⁻¹ else 0) = 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (Nat.choose_pos hk).ne'

@[simp]
theorem weights_uniformWeightLayer (k n : ℕ) (hk : k ≤ n) (x : Fin n → Bool) :
    (uniformWeightLayer k n hk).weights x =
      if x ∈ BitString.weightLayer n k then ((n.choose k : ℝ))⁻¹ else 0 := by
  rfl

/-- The local cost function `c_η = (1, -η)` charging `1` on a `false` bit and `-η` on a `true`
bit. -/
@[expose] def layerCostFn (η : ℝ) (n : ℕ) : CostFunction (Fin n) :=
  localCost (fun _ ↦ 1) (fun _ ↦ -η)

@[simp]
theorem layerCostFn_apply_true (η : ℝ) {n : ℕ} {σ : Fin n → Bool} {i : Fin n}
    (h : σ i = true) : layerCostFn η n σ i = -η := by
  simp [layerCostFn, h]

@[simp]
theorem layerCostFn_apply_false (η : ℝ) {n : ℕ} {σ : Fin n → Bool} {i : Fin n}
    (h : σ i = false) : layerCostFn η n σ i = 1 := by
  simp [layerCostFn, h]

theorem layerCostFn_apply (η : ℝ) {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    layerCostFn η n σ i = cond (σ i) (-η) 1 := rfl

/-- Expected cost of a deterministic decision tree `Q` over `X_{k,n}` under `c_η = (1, -η)`. -/
noncomputable def layerTreeCost (k n : ℕ) (hk : k ≤ n) (η : ℝ)
    (Q : DecisionTree (Fin n) Bool) : ℝ :=
  expGenCost (StdSimplex.single Q) (layerCostFn η n) (uniformWeightLayer k n hk)

/-- Explicit finite-sum formula for `layerTreeCost`. -/
theorem layerTreeCost_eq_sum (k n : ℕ) (hk : k ≤ n) (η : ℝ)
    (Q : DecisionTree (Fin n) Bool) :
    layerTreeCost k n hk η Q =
      ((n.choose k : ℝ))⁻¹ *
        ∑ x ∈ BitString.weightLayer n k, detGenCost Q (layerCostFn η n) x := by
  rw [layerTreeCost, expGenCost, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp only [weights_uniformWeightLayer, randGenCost_single, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

/-- **Definition 1 (`problem`, part 1)**: `P_η(k, n)` is the minimum expected cost over all
non-empty decision trees over `X_{k,n}` under `c_η = (1, -η)` (for `k ≤ n` and `n > 0`; set to
`0` when `n = 0` or `n < k`). -/
noncomputable def minLayerCost (η : ℝ) (k n : ℕ) : ℝ :=
  if h : k ≤ n ∧ 0 < n then
    sInf { c : ℝ | ∃ Q : DecisionTree (Fin n) Bool, IsNonEmptyTree Q ∧
      layerTreeCost k n h.1 η Q = c }
  else 0

/-- Expansion of `minLayerCost` as an infimum on the valid domain `k ≤ n` and `0 < n`. -/
theorem minLayerCost_eq_sInf (η : ℝ) {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    minLayerCost η k n =
      sInf { c : ℝ | ∃ Q : DecisionTree (Fin n) Bool, IsNonEmptyTree Q ∧
        layerTreeCost k n hk η Q = c } := by
  unfold minLayerCost
  simp [hk, hn]

@[simp]
theorem minLayerCost_zero_right (η : ℝ) (k : ℕ) : minLayerCost η k 0 = 0 := by
  unfold minLayerCost
  simp

/-- **Definition 1 (`problem`, part 2)**: for `0 < k ≤ n`, `P(k, n)` is the maximum `η ≥ 0`
such that `P_η(k, n) ≥ 0`. -/
noncomputable def layerThreshold (k n : ℕ) : ℝ :=
  sSup { η : ℝ | 0 ≤ η ∧ 0 ≤ minLayerCost η k n }

/-- Expansion of `layerThreshold` as a supremum. -/
theorem layerThreshold_eq_sSup (k n : ℕ) :
    layerThreshold k n = sSup { η : ℝ | 0 ≤ η ∧ 0 ≤ minLayerCost η k n } := by
  rfl

/-- Extended `P(k, n) ∈ WithTop ℝ` with `P(0, n) = ∞` as in Definition 1 (`problem`). -/
@[expose] noncomputable def layerThresholdExt (k n : ℕ) : WithTop ℝ :=
  if k = 0 then ⊤ else ↑(layerThreshold k n)

@[simp]
theorem layerThresholdExt_zero (n : ℕ) : layerThresholdExt 0 n = ⊤ := by
  simp [layerThresholdExt]

theorem layerThresholdExt_of_ne_zero {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    layerThresholdExt k n = ↑(layerThreshold k n) := by
  simp [layerThresholdExt, hk]

end Papers.arxiv_2203_17168
