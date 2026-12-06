module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Broadcasting on Trees, Likelihood Vectors, and Memory-Vector Expansions

Formalizes the finite-state broadcasting model on `d`-ary trees, leaf patterns, Felsenstein's
pruning algorithm (`eq:pruning`), normalized likelihood vectors, posterior distributions, memory
vectors (`\tilde{\rho}_\partial - \mathbf{1}`), independence probabilities, dependence factors,
and their multilinear expansions (`eq:likelihood_expansion`, `eq:dependence_expansion`).

## Main declarations

* `ChannelTree`, `Pattern`, `NodeAssignment`: rooted trees with edge-indexed Markov channels,
  observed leaf state patterns, and full internal-state labelings.
* `ChannelTree.IsDaryDepth`, `ChannelTree.AllStochastic`, `ChannelTree.AllStationary`: uniform-depth
  `d`-ary tree predicates and channel stochasticity/stationarity conditions.
* `likelihood`, `condPatternProb`, `patternProb`: conditional likelihood vector at the root,
  probabilistic sum over assignments, Felsenstein pruning (`likelihood_node`,
  `condPatternProb_eq_likelihood`), and total-probability normalization (`sum_likelihood_eq_one`,
  `patternProb_eq_dotProduct`, `sum_patternProb_eq_one`).
* `normLikelihood`, `posteriorDist`, `memoryVec`, `IsNormalizedLikelihood`: normalized likelihood
  vectors, Bayes posterior distributions, memory vectors, and canonical normalization predicates.
* `indepProb`, `dependenceFactor`: subpattern independence probability, dependence factor
  `D(\partial)`, and expansions `mulVec_prod_div_indepProb_eq_expansion`,
  `dependenceFactor_eq_expansion`.

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`):
  * Section 1 (`sec:intro`): `ChannelTree`, `ChannelTree.IsDaryDepth`, `Pattern`.
  * Section 3 (`aap-template.tex:154-191`): `NodeAssignment`,
    `condPatternProb`, `likelihood`, `condPatternProb_eq_likelihood`, `likelihood_node`,
    `patternProb_eq_dotProduct`.
  * Section 4.3 (`aap-template.tex:260-294`): `normLikelihood`, `posteriorDist`, `memoryVec`,
    `IsNormalizedLikelihood`.
  * Section 5 (`aap-template.tex:359-394`): `indepProb`, `dependenceFactor`,
    `patternProb_node_eq_dependenceFactor_mul_indepProb`,
    `mulVec_prod_div_indepProb_eq_expansion`, `dependenceFactor_eq_expansion`.

## Formalization notes

None in this module; observable-pattern (`0 < ρ ⬝ᵥ π`) and `0 < μ ⬝ᵥ ρ` guards avoid totalized
zero-division in `normLikelihood` and `posteriorDist`.
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix
open Finset

/-! ### 1. Channel Trees, Patterns, and Joint Broadcasting Assignments -/

/-- A finite rooted tree whose internal edges carry real transition matrices over alphabet `S`.
Leaves represent observed endpoints; each internal node has `deg` child subtrees with outgoing
channels `channel c` for `c : Fin deg`. -/
inductive ChannelTree (S : Type*) : Type _
  | leaf : ChannelTree S
  | node (deg : ℕ) (channel : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
      ChannelTree S

/-- Observed state pattern at the leaves of a `ChannelTree S`. -/
inductive Pattern (S : Type*) : ChannelTree S → Type _
  | leaf (s : S) : Pattern S .leaf
  | node {deg : ℕ} {ch : Fin deg → Matrix S S ℝ} {child : Fin deg → ChannelTree S}
      (sub : ∀ c : Fin deg, Pattern S (child c)) : Pattern S (.node deg ch child)

/-- Complete assignment of states in `S` to every node (root, internal nodes, and leaves) of `T`.
-/
inductive NodeAssignment (S : Type*) : ChannelTree S → Type _
  | leaf (s : S) : NodeAssignment S .leaf
  | node {deg : ℕ} {ch : Fin deg → Matrix S S ℝ} {child : Fin deg → ChannelTree S}
      (root : S) (sub : ∀ c : Fin deg, NodeAssignment S (child c)) :
      NodeAssignment S (.node deg ch child)

section TreePredicates

variable {S : Type*}

/-- Every edge channel matrix in `T` satisfies property `Q`. -/
@[expose] def ChannelTree.AllChannels (Q : Matrix S S ℝ → Prop) : ChannelTree S → Prop
  | .leaf => True
  | .node _ ch child => (∀ c, Q (ch c)) ∧ ∀ c, ChannelTree.AllChannels Q (child c)

@[simp, grind =]
lemma ChannelTree.allChannels_leaf (Q : Matrix S S ℝ → Prop) :
    ChannelTree.AllChannels Q .leaf ↔ True := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.allChannels_node (Q : Matrix S S ℝ → Prop) (deg : ℕ)
    (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
    ChannelTree.AllChannels Q (.node deg ch child) ↔
      (∀ c, Q (ch c)) ∧ ∀ c, ChannelTree.AllChannels Q (child c) := by exact Iff.rfl

/-- `T` is a `d`-ary tree of uniform leaf depth `g`: every internal node has `1 ≤ deg ≤ d`
children and every root-to-leaf path has length `g`. -/
@[expose] def ChannelTree.IsDaryDepth (d : ℕ) : ℕ → ChannelTree S → Prop
  | 0, .leaf => True
  | 0, .node _ _ _ => False
  | _ + 1, .leaf => False
  | g + 1, .node deg _ child => 1 ≤ deg ∧ deg ≤ d ∧ ∀ c, ChannelTree.IsDaryDepth d g (child c)

@[simp, grind =]
lemma ChannelTree.isDaryDepth_zero_leaf (d : ℕ) :
    ChannelTree.IsDaryDepth (S := S) d 0 .leaf ↔ True := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.isDaryDepth_zero_node (d deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) :
    ChannelTree.IsDaryDepth d 0 (.node deg ch child) ↔ False := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.isDaryDepth_succ_leaf (d g : ℕ) :
    ChannelTree.IsDaryDepth (S := S) d (g + 1) .leaf ↔ False := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.isDaryDepth_succ_node (d g deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) :
    ChannelTree.IsDaryDepth d (g + 1) (.node deg ch child) ↔
      1 ≤ deg ∧ deg ≤ d ∧ ∀ c, ChannelTree.IsDaryDepth d g (child c) := by exact Iff.rfl

/-- Every channel matrix in `T` is row-stochastic. -/
@[expose] def ChannelTree.AllStochastic [Fintype S] (T : ChannelTree S) : Prop :=
  T.AllChannels ProbabilityTheory.IsStochasticMatrix

lemma ChannelTree.allStochastic_def [Fintype S] (T : ChannelTree S) :
    T.AllStochastic = T.AllChannels ProbabilityTheory.IsStochasticMatrix := by rfl

@[simp, grind =]
lemma ChannelTree.allStochastic_leaf [Fintype S] :
    (ChannelTree.leaf : ChannelTree S).AllStochastic ↔ True := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.allStochastic_node [Fintype S] (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) :
    (ChannelTree.node deg ch child).AllStochastic ↔
      (∀ c, ProbabilityTheory.IsStochasticMatrix (ch c)) ∧
        ∀ c, (child c).AllStochastic := by
  exact Iff.rfl

/-- Every channel matrix in `T` admits `π` as a stationary distribution. -/
@[expose] def ChannelTree.AllStationary [Fintype S] (π : S → ℝ) (T : ChannelTree S) : Prop :=
  T.AllChannels (fun P ↦ ProbabilityTheory.IsStationaryMeasure P π)

lemma ChannelTree.allStationary_def [Fintype S] (π : S → ℝ) (T : ChannelTree S) :
    T.AllStationary π = T.AllChannels (fun P ↦ ProbabilityTheory.IsStationaryMeasure P π) := by rfl

@[simp, grind =]
lemma ChannelTree.allStationary_leaf [Fintype S] (π : S → ℝ) :
    (ChannelTree.leaf : ChannelTree S).AllStationary π ↔ True := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.allStationary_node [Fintype S] (π : S → ℝ) (deg : ℕ)
    (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
    (ChannelTree.node deg ch child).AllStationary π ↔
      (∀ c, ProbabilityTheory.IsStationaryMeasure (ch c) π) ∧
        ∀ c, (child c).AllStationary π := by exact Iff.rfl

/-- Every channel matrix in `T` equals the single matrix `P`. -/
@[expose] def ChannelTree.AllEqual (P : Matrix S S ℝ) : ChannelTree S → Prop :=
  ChannelTree.AllChannels (fun Q ↦ Q = P)

lemma ChannelTree.allEqual_def (P : Matrix S S ℝ) (T : ChannelTree S) :
    T.AllEqual P = T.AllChannels (fun Q ↦ Q = P) := by rfl

@[simp, grind =]
lemma ChannelTree.allEqual_leaf (P : Matrix S S ℝ) :
    (ChannelTree.leaf : ChannelTree S).AllEqual P ↔ True := by exact Iff.rfl

@[simp, grind =]
lemma ChannelTree.allEqual_node (P : Matrix S S ℝ) (deg : ℕ)
    (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
    (ChannelTree.node deg ch child).AllEqual P ↔
      (∀ c, ch c = P) ∧ ∀ c, (child c).AllEqual P := by exact Iff.rfl

lemma ChannelTree.AllEqual.allChannels {P : Matrix S S ℝ} {Q : Matrix S S ℝ → Prop}
    {T : ChannelTree S} (hEq : T.AllEqual P) (hQ : Q P) : T.AllChannels Q := by
  induction T with
  | leaf => trivial
  | node deg ch child ih =>
    rw [allEqual_node] at hEq
    exact ⟨fun c ↦ (hEq.1 c) ▸ hQ, fun c ↦ ih c (hEq.2 c)⟩

/-- Total number of leaves in `T`. -/
def ChannelTree.leafCount : ChannelTree S → ℕ
  | .leaf => 1
  | .node deg _ child => ∑ c : Fin deg, (child c).leafCount

@[simp, grind =]
lemma ChannelTree.leafCount_leaf : (ChannelTree.leaf : ChannelTree S).leafCount = 1 := by rfl

@[simp, grind =]
lemma ChannelTree.leafCount_node (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) :
    (ChannelTree.node deg ch child).leafCount = ∑ c : Fin deg, (child c).leafCount := by rfl

/-- Any `d`-ary tree of uniform depth `g` has at most `d ^ g` leaves. -/
theorem ChannelTree.leafCount_le_pow {d g : ℕ} {T : ChannelTree S}
    (hT : T.IsDaryDepth d g) : T.leafCount ≤ d ^ g := by
  induction g generalizing T with
  | zero =>
    cases T with
    | leaf => simp
    | node _ _ _ => simp at hT
  | succ g ih =>
    cases T with
    | leaf => simp at hT
    | node deg ch child =>
      rw [isDaryDepth_succ_node] at hT
      rw [leafCount_node]
      calc ∑ c : Fin deg, (child c).leafCount
          ≤ ∑ _c : Fin deg, d ^ g := sum_le_sum fun c _ ↦ ih (hT.2.2 c)
        _ = deg * d ^ g := by simp
        _ ≤ d * d ^ g := Nat.mul_le_mul_right _ hT.2.1
        _ = d ^ (g + 1) := by rw [pow_succ']

/-- The complete `d`-ary channel tree of uniform depth `g` with constant edge channel `P`. -/
def completeDaryTree (d : ℕ) (P : Matrix S S ℝ) : ℕ → ChannelTree S
  | 0 => .leaf
  | g + 1 => .node d (fun _ ↦ P) (fun _ ↦ completeDaryTree d P g)

/-- A depth-`0` complete `d`-ary channel tree is a single leaf. -/
@[simp, grind =]
lemma completeDaryTree_zero (d : ℕ) (P : Matrix S S ℝ) :
    completeDaryTree d P 0 = .leaf := by rfl

/-- Unfolding of a depth-`g + 1` complete `d`-ary channel tree at its root. -/
@[simp, grind =]
lemma completeDaryTree_succ (d : ℕ) (P : Matrix S S ℝ) (g : ℕ) :
    completeDaryTree d P (g + 1) = .node d (fun _ ↦ P) (fun _ ↦ completeDaryTree d P g) := by rfl

/-- For `1 ≤ d`, `completeDaryTree d P g` is a `d`-ary tree of uniform depth `g`. -/
theorem isDaryDepth_completeDaryTree {d : ℕ} (hd : 1 ≤ d) (P : Matrix S S ℝ) (g : ℕ) :
    (completeDaryTree d P g).IsDaryDepth d g := by
  induction g with
  | zero => simp
  | succ g ih => exact ⟨hd, le_rfl, fun _ ↦ ih⟩

/-- Every edge channel in `completeDaryTree d P g` equals `P`. -/
theorem allEqual_completeDaryTree (d : ℕ) (P : Matrix S S ℝ) (g : ℕ) :
    (completeDaryTree d P g).AllEqual P := by
  induction g with
  | zero => simp
  | succ g ih => exact ⟨fun _ ↦ rfl, fun _ ↦ ih⟩

/-- If `P` is row-stochastic, then every edge channel in `completeDaryTree d P g` is
row-stochastic. -/
theorem allStochastic_completeDaryTree [Fintype S] (d : ℕ) {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (g : ℕ) :
    (completeDaryTree d P g).AllStochastic :=
  (allEqual_completeDaryTree d P g).allChannels hP

/-- If `π` is stationary for `P`, then `π` is stationary for every edge channel in
`completeDaryTree d P g`. -/
theorem allStationary_completeDaryTree [Fintype S] (d : ℕ) {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P π) (g : ℕ) :
    (completeDaryTree d P g).AllStationary π :=
  (allEqual_completeDaryTree d P g).allChannels hstat

/-- The complete `d`-ary channel tree of depth `g` has exactly `d ^ g` leaves. -/
@[simp, grind =]
theorem leafCount_completeDaryTree (d : ℕ) (P : Matrix S S ℝ) (g : ℕ) :
    (completeDaryTree d P g).leafCount = d ^ g := by
  induction g with
  | zero => simp
  | succ g ih => simp [ih, pow_succ']

end TreePredicates

/-! ### 2. Finite Type Instances for Patterns and Node Assignments -/

section FintypeInstances

/-- Equivalence between leaf patterns on `ChannelTree.leaf` and states in `S`. -/
noncomputable def patternLeafEquiv (S : Type*) : Pattern S .leaf ≃ S where
  toFun p := match p with | .leaf s => s
  invFun s := .leaf s
  left_inv p := by cases p; rfl
  right_inv _ := by rfl

@[simp, grind =]
lemma patternLeafEquiv_apply {S : Type*} (s : S) : patternLeafEquiv S (.leaf s) = s := by rfl

@[simp, grind =]
lemma patternLeafEquiv_symm_apply {S : Type*} (s : S) :
    (patternLeafEquiv S).symm s = .leaf s := by rfl

/-- Equivalence between patterns on `ChannelTree.node` and tuples of child subpatterns. -/
noncomputable def patternNodeEquiv {S : Type*} (deg : ℕ)
    (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
    Pattern S (.node deg ch child) ≃ (∀ c : Fin deg, Pattern S (child c)) where
  toFun p := match p with | .node sub => sub
  invFun sub := .node sub
  left_inv p := by cases p; rfl
  right_inv _ := by rfl

@[simp, grind =]
lemma patternNodeEquiv_apply {S : Type*} (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) (sub : ∀ c : Fin deg, Pattern S (child c)) :
    patternNodeEquiv deg ch child (.node sub) = sub := by rfl

@[simp, grind =]
lemma patternNodeEquiv_symm_apply {S : Type*} (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) (sub : ∀ c : Fin deg, Pattern S (child c)) :
    (patternNodeEquiv deg ch child).symm sub = .node sub := by rfl

/-- Finite leaf-pattern type over a finite state alphabet `S`. -/
noncomputable instance instFintypePattern {S : Type*} [Fintype S] (T : ChannelTree S) :
    Fintype (Pattern S T) := by
  induction T with
  | leaf => exact Fintype.ofEquiv S (patternLeafEquiv S).symm
  | node deg ch child ih =>
    let := ih
    exact Fintype.ofEquiv (∀ c : Fin deg, Pattern S (child c)) (patternNodeEquiv deg ch child).symm

/-- Structural decision procedure for equality of leaf patterns on `T`. -/
def patternDecEq {S : Type*} [DecidableEq S] :
    (T : ChannelTree S) → (p₁ p₂ : Pattern S T) → Decidable (p₁ = p₂)
  | .leaf, .leaf s, .leaf t =>
    if h : s = t then isTrue (h ▸ rfl)
    else isFalse fun heq ↦ h (by cases heq; rfl)
  | .node deg ch child, .node sub₁, .node sub₂ =>
    let : ∀ c : Fin deg, DecidableEq (Pattern S (child c)) := fun c ↦ patternDecEq (child c)
    if h : sub₁ = sub₂ then isTrue (h ▸ rfl)
    else isFalse fun heq ↦ h (by cases heq; rfl)

/-- Decidable equality on leaf patterns over a decidable state alphabet `S`. -/
instance instDecidableEqPattern {S : Type*} [DecidableEq S] (T : ChannelTree S) :
    DecidableEq (Pattern S T) :=
  patternDecEq T

/-- Nonemptiness of leaf patterns over a nonempty state alphabet `S`. -/
instance instNonemptyPattern {S : Type*} [Nonempty S] (T : ChannelTree S) :
    Nonempty (Pattern S T) := by
  induction T with
  | leaf => exact ⟨.leaf (Classical.choice ‹Nonempty S›)⟩
  | node deg ch child ih => exact ⟨.node fun c ↦ Classical.choice (ih c)⟩

/-- Equivalence between node assignments on `ChannelTree.leaf` and states in `S`. -/
noncomputable def assignmentLeafEquiv (S : Type*) : NodeAssignment S .leaf ≃ S where
  toFun a := match a with | .leaf s => s
  invFun s := .leaf s
  left_inv a := by cases a; rfl
  right_inv _ := by rfl

/-- Equivalence between node assignments on `ChannelTree.node` and root-state plus child tuples. -/
noncomputable def assignmentNodeEquiv {S : Type*} (deg : ℕ)
    (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S) :
    NodeAssignment S (.node deg ch child) ≃
      S × (∀ c : Fin deg, NodeAssignment S (child c)) where
  toFun a := match a with | .node r sub => ⟨r, sub⟩
  invFun p := .node p.1 p.2
  left_inv a := by cases a; rfl
  right_inv _ := by rfl

/-- Finite node-assignment type over a finite state alphabet `S`. -/
noncomputable instance instFintypeNodeAssignment {S : Type*} [Fintype S] (T : ChannelTree S) :
    Fintype (NodeAssignment S T) := by
  induction T with
  | leaf => exact Fintype.ofEquiv S (assignmentLeafEquiv S).symm
  | node deg ch child ih =>
    let := ih
    exact Fintype.ofEquiv (S × (∀ c : Fin deg, NodeAssignment S (child c)))
      (assignmentNodeEquiv deg ch child).symm

@[simp]
lemma sum_pattern_leaf {S : Type*} [Fintype S] {M : Type*} [AddCommMonoid M]
    (f : Pattern S .leaf → M) :
    ∑ p : Pattern S .leaf, f p = ∑ s : S, f (.leaf s) :=
  Fintype.sum_equiv (patternLeafEquiv S) f (fun s ↦ f (.leaf s)) fun p ↦ by
    cases p; rfl

@[simp]
lemma sum_pattern_node {S : Type*} [Fintype S] {deg : ℕ} {ch : Fin deg → Matrix S S ℝ}
    {child : Fin deg → ChannelTree S} {M : Type*} [AddCommMonoid M]
    (f : Pattern S (.node deg ch child) → M) :
    ∑ p : Pattern S (.node deg ch child), f p =
      ∑ sub : (∀ c : Fin deg, Pattern S (child c)), f (.node sub) :=
  Fintype.sum_equiv (patternNodeEquiv deg ch child) f (fun sub ↦ f (.node sub)) fun p ↦ by
    cases p; rfl

@[simp]
lemma sum_nodeAssignment_leaf {S : Type*} [Fintype S] {M : Type*} [AddCommMonoid M]
    (f : NodeAssignment S .leaf → M) :
    ∑ a : NodeAssignment S .leaf, f a = ∑ s : S, f (.leaf s) :=
  Fintype.sum_equiv (assignmentLeafEquiv S) f (fun s ↦ f (.leaf s)) fun a ↦ by
    cases a; rfl

@[simp]
lemma sum_nodeAssignment_node {S : Type*} [Fintype S] {deg : ℕ} {ch : Fin deg → Matrix S S ℝ}
    {child : Fin deg → ChannelTree S} {M : Type*} [AddCommMonoid M]
    (f : NodeAssignment S (.node deg ch child) → M) :
    ∑ a : NodeAssignment S (.node deg ch child), f a =
      ∑ r : S, ∑ sub : (∀ c : Fin deg, NodeAssignment S (child c)), f (.node r sub) := by
  rw [Fintype.sum_equiv (assignmentNodeEquiv deg ch child) f
    (fun p ↦ f (.node p.1 p.2)) (fun a ↦ by cases a; rfl), Fintype.sum_prod_type]

end FintypeInstances

/-! ### 3. Joint Broadcasting Distribution, Likelihood Vectors, and Felsenstein Pruning -/

section LikelihoodAndProb

variable {S : Type*}

/-- State assigned to the root of a `NodeAssignment`. -/
def NodeAssignment.rootState : {T : ChannelTree S} → NodeAssignment S T → S
  | .leaf, .leaf s => s
  | .node _ _ _, .node r _ => r

@[simp, grind =]
lemma NodeAssignment.rootState_leaf (s : S) :
    (NodeAssignment.leaf s).rootState = s := by rfl

@[simp, grind =]
lemma NodeAssignment.rootState_node {deg : ℕ} {ch : Fin deg → Matrix S S ℝ}
    {child : Fin deg → ChannelTree S} (r : S) (sub : ∀ c : Fin deg, NodeAssignment S (child c)) :
    (NodeAssignment.node r sub : NodeAssignment S (.node deg ch child)).rootState = r := by rfl

/-- Leaf pattern extracted from a full `NodeAssignment`. -/
def NodeAssignment.leafPattern : {T : ChannelTree S} → NodeAssignment S T → Pattern S T
  | .leaf, .leaf s => .leaf s
  | .node _ _ _, .node _ sub => .node fun c ↦ (sub c).leafPattern

@[simp, grind =]
lemma NodeAssignment.leafPattern_leaf (s : S) :
    (NodeAssignment.leaf s).leafPattern = .leaf s := by rfl

@[simp, grind =]
lemma NodeAssignment.leafPattern_node {deg : ℕ} {ch : Fin deg → Matrix S S ℝ}
    {child : Fin deg → ChannelTree S} (r : S) (sub : ∀ c : Fin deg, NodeAssignment S (child c)) :
    (NodeAssignment.node r sub : NodeAssignment S (.node deg ch child)).leafPattern =
      .node fun c ↦ (sub c).leafPattern := by rfl

/-- Product of all edge transition probabilities along a `NodeAssignment`. -/
def edgeWeight : (T : ChannelTree S) → NodeAssignment S T → ℝ
  | .leaf, .leaf _ => 1
  | .node _ ch child, .node r sub =>
    ∏ c : Fin _, ch c r (sub c).rootState * edgeWeight (child c) (sub c)

@[simp, grind =]
lemma edgeWeight_leaf (s : S) : edgeWeight (.leaf : ChannelTree S) (.leaf s) = 1 := by rfl

@[simp, grind =]
lemma edgeWeight_node (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) (r : S) (sub : ∀ c : Fin deg, NodeAssignment S (child c)) :
    edgeWeight (.node deg ch child) (.node r sub) =
      ∏ c : Fin deg, ch c r (sub c).rootState * edgeWeight (child c) (sub c) := by rfl

/-- Joint probability of a full node assignment `a` under root prior `μ`. -/
def assignmentProb (μ : S → ℝ) (T : ChannelTree S) (a : NodeAssignment S T) : ℝ :=
  μ a.rootState * edgeWeight T a

lemma assignmentProb_def (μ : S → ℝ) (T : ChannelTree S) (a : NodeAssignment S T) :
    assignmentProb μ T a = μ a.rootState * edgeWeight T a := by rfl

@[simp, grind =]
lemma assignmentProb_leaf (μ : S → ℝ) (s : S) :
    assignmentProb μ .leaf (.leaf s) = μ s := by
  simp [assignmentProb]

lemma assignmentProb_nonneg {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) {T : ChannelTree S}
    (hT : T.AllChannels (fun P ↦ ∀ x y, 0 ≤ P x y)) (a : NodeAssignment S T) :
    0 ≤ assignmentProb μ T a := by
  have he : ∀ (T' : ChannelTree S), T'.AllChannels (fun P ↦ ∀ x y, 0 ≤ P x y) →
      ∀ a' : NodeAssignment S T', 0 ≤ edgeWeight T' a' := by
    intro T' hT' a'
    induction T' with
    | leaf => cases a'; simp
    | node deg ch child ih =>
      cases a' with
      | node r sub =>
        rw [edgeWeight_node]
        exact prod_nonneg fun c _ ↦ mul_nonneg (hT'.1 c r (sub c).rootState) (ih c (hT'.2 c) _)
  exact mul_nonneg (hμ a.rootState) (he T hT a)

variable [Fintype S]

/-- Total conditional transition weight of observing leaf pattern `pat` given root state `i`. -/
noncomputable def condPatternProb [DecidableEq S] (T : ChannelTree S) (i : S)
    (pat : Pattern S T) : ℝ :=
  ∑ a : NodeAssignment S T, if a.rootState = i ∧ a.leafPattern = pat then edgeWeight T a else 0

/-- Total probability `Pr(∂)` of observing pattern `pat` under root prior `μ`. -/
noncomputable def patternProb [DecidableEq S] (μ : S → ℝ) (T : ChannelTree S)
    (pat : Pattern S T) : ℝ :=
  ∑ a : NodeAssignment S T, if a.leafPattern = pat then assignmentProb μ T a else 0

/-- Recursively computed likelihood vector `ρ_∂` at the root via Felsenstein's pruning
algorithm. -/
noncomputable def likelihood [DecidableEq S] : (T : ChannelTree S) → Pattern S T → (S → ℝ)
  | .leaf, .leaf s => fun i ↦ if i = s then 1 else 0
  | .node deg ch child, .node sub =>
    fun i ↦ ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i

lemma likelihood_def [DecidableEq S] (T : ChannelTree S) (pat : Pattern S T) :
    likelihood T pat = match T, pat with
      | .leaf, .leaf s => fun i ↦ if i = s then 1 else 0
      | .node deg ch child, .node sub =>
        fun i ↦ ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i := by
  cases T <;> cases pat <;> rfl

@[simp, grind =]
lemma likelihood_leaf [DecidableEq S] (s i : S) :
    likelihood (.leaf : ChannelTree S) (.leaf s) i = if i = s then 1 else 0 := by rfl

@[simp, grind =]
lemma likelihood_node [DecidableEq S] (deg : ℕ) (ch : Fin deg → Matrix S S ℝ)
    (child : Fin deg → ChannelTree S) (sub : ∀ c : Fin deg, Pattern S (child c)) (i : S) :
    likelihood (.node deg ch child) (.node sub) i =
      ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i := by rfl

/-- Felsenstein pruning equivalence: the recursive `likelihood` vector equals the probabilistic
conditional distribution `Pr(∂ | R = i)` summed over full tree assignments. -/
theorem condPatternProb_eq_likelihood [DecidableEq S] (T : ChannelTree S) (i : S)
    (pat : Pattern S T) : condPatternProb T i pat = likelihood T pat i := by
  classical
  induction T generalizing i with
  | leaf =>
    cases pat with
    | leaf s =>
      simp only [condPatternProb, sum_nodeAssignment_leaf, NodeAssignment.rootState_leaf,
        NodeAssignment.leafPattern_leaf, edgeWeight_leaf, likelihood_leaf]
      by_cases h : i = s
      · subst h; simp
      · simp only [h, ↓reduceIte]
        refine sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hx ↦ False.elim ?_
        have hx2 : x = s := by cases hx.2; rfl
        exact h (hx.1.symm.trans hx2)
  | node deg ch child ih =>
    cases pat with
    | node sub_pat =>
      simp only [condPatternProb, sum_nodeAssignment_node, NodeAssignment.rootState_node,
        NodeAssignment.leafPattern_node, edgeWeight_node, likelihood_node]
      have hroot :
          (∑ r : S, ∑ sub : (∀ c : Fin deg, NodeAssignment S (child c)),
            if r = i ∧
              (@Pattern.node S deg ch child fun c ↦ (sub c).leafPattern) = Pattern.node sub_pat
            then ∏ c : Fin deg, ch c r (sub c).rootState * edgeWeight (child c) (sub c)
            else 0) =
            ∑ sub : (∀ c : Fin deg, NodeAssignment S (child c)),
              if (fun c ↦ (sub c).leafPattern) = sub_pat then
                ∏ c : Fin deg, ch c i (sub c).rootState * edgeWeight (child c) (sub c)
              else 0 := by
        rw [sum_eq_single i]
        · refine sum_congr rfl fun sub _ ↦ ?_
          simp only [true_and]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; injection h1
          · exfalso; apply h1; exact congrArg Pattern.node h2
          · rfl
        · intro r _ hr
          exact sum_eq_zero fun sub _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr
        · simp
      refine (sum_congr rfl fun r _ ↦ sum_congr rfl fun sub _ ↦
        ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (hroot.trans ?_)
      have hite : ∀ sub : (∀ c : Fin deg, NodeAssignment S (child c)),
          (if (fun c ↦ (sub c).leafPattern) = sub_pat then
            ∏ c : Fin deg, ch c i (sub c).rootState * edgeWeight (child c) (sub c) else 0) =
            ∏ c : Fin deg,
              if (sub c).leafPattern = sub_pat c then
                ch c i (sub c).rootState * edgeWeight (child c) (sub c) else 0 := by
        intro sub
        by_cases h : (fun c ↦ (sub c).leafPattern) = sub_pat
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
          exact prod_congr rfl fun c _ ↦
            (ite_eq_left_iff.mpr (fun hn ↦ absurd (congrFun h c) hn)).symm
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
          have hex : ∃ c, (sub c).leafPattern ≠ sub_pat c := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨c₀, hc₀⟩ := hex
          symm
          exact prod_eq_zero (mem_univ c₀) (ite_eq_right_iff.mpr fun hp ↦ absurd hp hc₀)
      simp_rw [hite]
      rw [← Fintype.prod_sum fun c (a : NodeAssignment S (child c)) ↦
        if a.leafPattern = sub_pat c then ch c i a.rootState * edgeWeight (child c) a else 0]
      refine prod_congr rfl fun c _ ↦ ?_
      rw [Matrix.mulVec, dotProduct]
      have hpart : (∑ a : NodeAssignment S (child c),
          if a.leafPattern = sub_pat c then ch c i a.rootState * edgeWeight (child c) a else 0) =
          ∑ x : S, ∑ a : NodeAssignment S (child c),
            if a.rootState = x ∧ a.leafPattern = sub_pat c then
              ch c i x * edgeWeight (child c) a else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        by_cases h : a.leafPattern = sub_pat c
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), sum_eq_single a.rootState]
          · simp [h]
          · intro x _ hx
            exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.1.symm hx
          · simp
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
          exact (sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.2 h).symm
      rw [hpart]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← ih c x (sub_pat c), condPatternProb, mul_sum]
      refine sum_congr rfl fun a _ ↦ by split_ifs <;> ring

/-- Pattern probability equals the dot product `μ ⬝ᵥ likelihood T pat` of the prior and root
likelihood vector. -/
theorem patternProb_eq_dotProduct [DecidableEq S] (μ : S → ℝ) (T : ChannelTree S)
    (pat : Pattern S T) : patternProb μ T pat = μ ⬝ᵥ likelihood T pat := by
  classical
  have hsum : patternProb μ T pat = ∑ i : S, μ i * condPatternProb T i pat := by
    rw [patternProb]
    simp only [assignmentProb, condPatternProb, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hp : a.leafPattern = pat
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn), sum_eq_single a.rootState]
      · simp [hp]
      · intro i _ hi
        split_ifs with h'
        · exact absurd h'.1.symm hi
        · exact mul_zero _
      · simp
    · rw [ite_eq_right_iff.mpr (fun hp' ↦ absurd hp' hp)]
      refine (sum_eq_zero fun i _ ↦ ?_).symm
      split_ifs with h'
      · exact absurd h'.2 hp
      · exact mul_zero _
  rw [hsum, dotProduct]
  exact sum_congr rfl fun i _ ↦ by rw [condPatternProb_eq_likelihood]

/-- Every entry of `likelihood T pat` is nonnegative when all channels are row-stochastic. -/
lemma likelihood_nonneg [DecidableEq S] {T : ChannelTree S} (hT : T.AllStochastic)
    (pat : Pattern S T) (i : S) : 0 ≤ likelihood T pat i := by
  induction T generalizing i with
  | leaf =>
    cases pat with
    | leaf s => simp only [likelihood_leaf]; split_ifs <;> norm_num
  | node deg ch child ih =>
    cases pat with
    | node sub =>
      rw [likelihood_node]
      exact prod_nonneg fun c _ ↦ sum_nonneg fun j _ ↦
        mul_nonneg ((hT.1 c).nonneg i j) (ih c (hT.2 c) (sub c) j)

/-- Pattern probability is nonnegative when `μ ≥ 0` and all channels are row-stochastic. -/
lemma patternProb_nonneg [DecidableEq S] {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) {T : ChannelTree S}
    (hT : T.AllStochastic) (pat : Pattern S T) : 0 ≤ patternProb μ T pat := by
  rw [patternProb_eq_dotProduct]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (likelihood_nonneg hT pat i)

/-- Sum of `likelihood T pat i` over all patterns equals `1` at every root state `i`. -/
theorem sum_likelihood_eq_one [DecidableEq S] {T : ChannelTree S} (hT : T.AllStochastic) (i : S) :
    ∑ pat : Pattern S T, likelihood T pat i = 1 := by
  induction T generalizing i with
  | leaf =>
    rw [sum_pattern_leaf]
    simp [likelihood_leaf]
  | node deg ch child ih =>
    rw [sum_pattern_node]
    simp_rw [likelihood_node]
    rw [← Fintype.prod_sum fun c (p : Pattern S (child c)) ↦
      (ch c *ᵥ likelihood (child c) p) i]
    refine prod_eq_one fun c _ ↦ ?_
    simp_rw [Matrix.mulVec, dotProduct]
    rw [sum_comm]
    calc ∑ j : S, ∑ p : Pattern S (child c), ch c i j * likelihood (child c) p j
        = ∑ j : S, ch c i j * ∑ p : Pattern S (child c), likelihood (child c) p j :=
          sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      _ = ∑ j : S, ch c i j := sum_congr rfl fun j _ ↦ by rw [ih c (hT.2 c) j, mul_one]
      _ = 1 := (hT.1 c).row_sum i

/-- Pattern probabilities over all leaf patterns sum to `1`. -/
theorem sum_patternProb_eq_one [DecidableEq S] {μ : S → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    {T : ChannelTree S} (hT : T.AllStochastic) : ∑ pat : Pattern S T, patternProb μ T pat = 1 := by
  simp_rw [patternProb_eq_dotProduct, dotProduct]
  rw [sum_comm]
  calc ∑ i : S, ∑ pat : Pattern S T, μ i * likelihood T pat i
      = ∑ i : S, μ i * ∑ pat : Pattern S T, likelihood T pat i :=
        sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    _ = ∑ i : S, μ i := sum_congr rfl fun i _ ↦ by rw [sum_likelihood_eq_one hT i, mul_one]
    _ = 1 := hμ.sum_eq_one

end LikelihoodAndProb

/-! ### 4. Normalized Likelihoods, Posterior Distributions, and Memory Vectors -/

section NormalizedAndMemory

variable {S : Type*} [Fintype S]

/-- Predicate characterizing normalized likelihood vectors `v : S → ℝ` with respect to positive
distribution `π`: coordinatewise nonnegative and `v ⬝ᵥ π = 1`. -/
@[expose] def IsNormalizedLikelihood (π v : S → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ π = 1

lemma isNormalizedLikelihood_def (π v : S → ℝ) :
    IsNormalizedLikelihood π v = ((∀ i, 0 ≤ v i) ∧ v ⬝ᵥ π = 1) := by rfl

@[simp, grind =]
lemma isNormalizedLikelihood_iff (π v : S → ℝ) :
    IsNormalizedLikelihood π v ↔ (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ π = 1 := by exact Iff.rfl

/-- Normalized likelihood vector `\tilde{\rho} = \rho / (\rho \cdot \pi)`. -/
noncomputable def normLikelihood (π ρ : S → ℝ) : S → ℝ :=
  (ρ ⬝ᵥ π)⁻¹ • ρ

lemma normLikelihood_def (π ρ : S → ℝ) : normLikelihood π ρ = (ρ ⬝ᵥ π)⁻¹ • ρ := by rfl

@[simp, grind =]
lemma normLikelihood_apply (π ρ : S → ℝ) (i : S) :
    normLikelihood π ρ i = (ρ ⬝ᵥ π)⁻¹ * ρ i := by rfl

/-- Normalized likelihood is indeed normalized whenever `0 ≤ ρ` and `0 < ρ ⬝ᵥ π`. -/
lemma isNormalizedLikelihood_normLikelihood {π ρ : S → ℝ} (hρ_nonneg : ∀ i, 0 ≤ ρ i)
    (hρ_pos : 0 < ρ ⬝ᵥ π) : IsNormalizedLikelihood π (normLikelihood π ρ) := by
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hρ_pos.le) (hρ_nonneg i), ?_⟩
  rw [normLikelihood_def, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hρ_pos.ne']

/-- Pushing forward a vector by a channel matrix `P` with stationary distribution `π` preserves
the `π`-inner product: `(P *ᵥ v) ⬝ᵥ π = v ⬝ᵥ π`. -/
lemma mulVec_dotProduct_stationary {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P π) (v : S → ℝ) :
    (P *ᵥ v) ⬝ᵥ π = v ⬝ᵥ π := by
  have hpi : π ᵥ* P = π := hstat
  calc (P *ᵥ v) ⬝ᵥ π = π ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
    _ = (π ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec π P v
    _ = π ⬝ᵥ v := by rw [hpi]
    _ = v ⬝ᵥ π := dotProduct_comm _ _

/-- Applying a channel matrix `P` with stationary `π` preserves `IsNormalizedLikelihood π` and
commutes with normalization (`P *ᵥ normLikelihood π α = normLikelihood π (P *ᵥ α)`). -/
lemma normLikelihood_mulVec {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P π) (α : S → ℝ) :
    P *ᵥ normLikelihood π α = normLikelihood π (P *ᵥ α) := by
  rw [normLikelihood_def, Matrix.mulVec_smul, normLikelihood_def,
    mulVec_dotProduct_stationary hstat]

lemma isNormalizedLikelihood_mulVec {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hstat : ProbabilityTheory.IsStationaryMeasure P π)
    (hα : IsNormalizedLikelihood π α) : IsNormalizedLikelihood π (P *ᵥ α) := by
  refine ⟨fun i ↦ sum_nonneg fun j _ ↦ mul_nonneg (hP i j) (hα.1 j), ?_⟩
  rw [mulVec_dotProduct_stationary hstat, hα.2]

/-- Posterior root distribution under prior `μ` and likelihood vector `ρ`:
`r_∂ = (ρ ∘ μ) / (ρ · μ)`. -/
noncomputable def posteriorDist (μ ρ : S → ℝ) : S → ℝ :=
  (ρ ⬝ᵥ μ)⁻¹ • (fun i ↦ ρ i * μ i)

lemma posteriorDist_def (μ ρ : S → ℝ) :
    posteriorDist μ ρ = (ρ ⬝ᵥ μ)⁻¹ • (fun i ↦ ρ i * μ i) := by rfl

@[simp, grind =]
lemma posteriorDist_apply (μ ρ : S → ℝ) (i : S) :
    posteriorDist μ ρ i = (ρ ⬝ᵥ μ)⁻¹ * (ρ i * μ i) := by rfl

/-- When `μ ≥ 0`, `ρ ≥ 0`, and `0 < ρ ⬝ᵥ μ`, `posteriorDist μ ρ` is a probability distribution. -/
theorem isProbDist_posteriorDist {μ ρ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hρ : ∀ i, 0 ≤ ρ i)
    (hpos : 0 < ρ ⬝ᵥ μ) : ProbabilityTheory.IsProbDist (posteriorDist μ ρ) := by
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (mul_nonneg (hρ i) (hμ i)), ?_⟩
  simp only [posteriorDist_apply, ← mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

/-- Under stationary prior `π`, `posteriorDist π ρ = normLikelihood π ρ * π`. -/
lemma posteriorDist_eq_normLikelihood_mul (π ρ : S → ℝ) (i : S) :
    posteriorDist π ρ i = normLikelihood π ρ i * π i := by
  rw [posteriorDist_apply, normLikelihood_apply, mul_assoc]

/-- The memory vector `\tilde{\rho} - \mathbf{1}` at a node given `ρ` and equilibrium `π`. -/
noncomputable def memoryVec (π ρ : S → ℝ) : S → ℝ :=
  normLikelihood π ρ - 1

lemma memoryVec_def (π ρ : S → ℝ) : memoryVec π ρ = normLikelihood π ρ - 1 := by rfl

@[simp, grind =]
lemma memoryVec_apply (π ρ : S → ℝ) (i : S) :
    memoryVec π ρ i = normLikelihood π ρ i - 1 := by rfl

lemma normLikelihood_eq_one_add_memoryVec (π ρ : S → ℝ) :
    normLikelihood π ρ = 1 + memoryVec π ρ := by
  rw [memoryVec_def, add_sub_cancel]

/-- Memory vectors have `π`-mean zero: `⟨m, 1⟩_π = 0` when `0 < ρ ⬝ᵥ π` and `∑ π = 1`. -/
lemma l2Inner_memoryVec_one {π ρ : S → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hpos : 0 < ρ ⬝ᵥ π) : ProbabilityTheory.l2Inner π (memoryVec π ρ) 1 = 0 := by
  simp only [ProbabilityTheory.l2Inner_def, memoryVec_apply, Pi.one_apply, mul_one,
    normLikelihood_apply]
  have h1 : ∑ i : S, π i * ((ρ ⬝ᵥ π)⁻¹ * ρ i - 1) =
      (ρ ⬝ᵥ π)⁻¹ * (ρ ⬝ᵥ π) - ∑ i : S, π i := by
    simp only [mul_sub, mul_one, sum_sub_distrib, dotProduct, mul_sum]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, inv_mul_cancel₀ hpos.ne', hπ.sum_eq_one, sub_self]

/-- More generally, `l2Inner π (v - 1) 1 = 0` for any vector `v` with `v ⬝ᵥ π = 1`. -/
lemma l2Inner_sub_one_one {π v : S → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hv : v ⬝ᵥ π = 1) : ProbabilityTheory.l2Inner π (v - 1) 1 = 0 := by
  simp only [ProbabilityTheory.l2Inner_def, Pi.sub_apply, Pi.one_apply, mul_one, mul_sub,
    sum_sub_distrib, hπ.sum_eq_one]
  rw [show ∑ i : S, π i * v i = v ⬝ᵥ π from sum_congr rfl fun _ _ ↦ mul_comm _ _, hv, sub_self]

end NormalizedAndMemory

/-! ### 5. Subpattern Independence Probability, Dependence Factor, and Multilinear Expansions -/

section DependenceAndExpansions

variable {S : Type*} [Fintype S]

/-- Subpattern independence probability `Pr_IND(∂) = ∏_{c ∈ [d]} (α_c · π)`. -/
noncomputable def indepProb {d : ℕ} (π : S → ℝ) (α : Fin d → S → ℝ) : ℝ :=
  ∏ c : Fin d, α c ⬝ᵥ π

lemma indepProb_def {d : ℕ} (π : S → ℝ) (α : Fin d → S → ℝ) :
    indepProb π α = ∏ c : Fin d, α c ⬝ᵥ π := by rfl

@[simp, grind =]
lemma indepProb_apply {d : ℕ} (π : S → ℝ) (α : Fin d → S → ℝ) :
    indepProb π α = ∏ c : Fin d, α c ⬝ᵥ π := by rfl

lemma indepProb_pos {d : ℕ} {π : S → ℝ} {α : Fin d → S → ℝ}
    (hα : ∀ c, 0 < α c ⬝ᵥ π) : 0 < indepProb π α :=
  prod_pos fun c _ ↦ hα c

/-- Dependence factor `D(∂) = π · ⊙_{c ∈ [d]} P_c \tilde{α}_c` measuring how child subpatterns
interact through the common root state. -/
noncomputable def dependenceFactor {d : ℕ} (π : S → ℝ) (P : Fin d → Matrix S S ℝ)
    (α : Fin d → S → ℝ) : ℝ :=
  ∑ i : S, π i * ∏ c : Fin d, (P c *ᵥ normLikelihood π (α c)) i

lemma dependenceFactor_def {d : ℕ} (π : S → ℝ) (P : Fin d → Matrix S S ℝ)
    (α : Fin d → S → ℝ) :
    dependenceFactor π P α = ∑ i : S, π i * ∏ c : Fin d, (P c *ᵥ normLikelihood π (α c)) i := by
  rfl

@[simp, grind =]
lemma dependenceFactor_apply {d : ℕ} (π : S → ℝ) (P : Fin d → Matrix S S ℝ)
    (α : Fin d → S → ℝ) :
    dependenceFactor π P α = ∑ i : S, π i * ∏ c : Fin d, (P c *ᵥ normLikelihood π (α c)) i := by
  rfl

lemma dependenceFactor_nonneg {d : ℕ} {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {P : Fin d → Matrix S S ℝ} (hP : ∀ c x y, 0 ≤ P c x y)
    {α : Fin d → S → ℝ} (hα : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 ≤ α c ⬝ᵥ π) :
    0 ≤ dependenceFactor π P α :=
  sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (prod_nonneg fun c _ ↦
    sum_nonneg fun j _ ↦ mul_nonneg (hP c i j)
      (mul_nonneg (inv_nonneg.mpr (hα_pos c)) (hα c j)))

/-- Root probability decomposition `Pr_π(∂) = D(∂) · Pr_IND(∂)` whenever every child pattern
has strictly positive probability `0 < α_c ⬝ᵥ π`. -/
theorem dotProduct_prod_mulVec_eq_dependenceFactor_mul_indepProb {d : ℕ} (π : S → ℝ)
    (P : Fin d → Matrix S S ℝ) (α : Fin d → S → ℝ) (hα : ∀ c, 0 < α c ⬝ᵥ π) :
    (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) ⬝ᵥ π =
      dependenceFactor π P α * indepProb π α := by
  simp only [dotProduct, dependenceFactor_apply, indepProb_apply, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ c : Fin d, (P c *ᵥ α c) i =
      (∏ c : Fin d, α c ⬝ᵥ π) * ∏ c : Fin d, (P c *ᵥ normLikelihood π (α c)) i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c _ ↦ ?_
    rw [normLikelihood_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (hα c).ne']
  rw [hprod]
  simp only [dotProduct]
  ring

/-- Specialization of `Pr_π(∂) = D(∂) · Pr_IND(∂)` directly on a `ChannelTree.node`. -/
theorem patternProb_node_eq_dependenceFactor_mul_indepProb [DecidableEq S] {deg : ℕ}
    (π : S → ℝ) (ch : Fin deg → Matrix S S ℝ) (child : Fin deg → ChannelTree S)
    (sub : ∀ c : Fin deg, Pattern S (child c))
    (hα : ∀ c, 0 < likelihood (child c) (sub c) ⬝ᵥ π) :
    patternProb π (.node deg ch child) (.node sub) =
      dependenceFactor π ch (fun c ↦ likelihood (child c) (sub c)) *
        indepProb π (fun c ↦ likelihood (child c) (sub c)) := by
  rw [patternProb_eq_dotProduct, dotProduct_comm]
  have heq : (fun i ↦ ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i) =
      likelihood (.node deg ch child) (.node sub) := by
    ext i; simp [likelihood_node]
  rw [← heq]
  exact dotProduct_prod_mulVec_eq_dependenceFactor_mul_indepProb π ch
    (fun c ↦ likelihood (child c) (sub c)) hα

/-- Multilinear subset expansion: `∏ c : Fin d, (1 + m c) = 1 + ∑_{C ≠ ∅} ∏_{c ∈ C} m c`. -/
lemma prod_one_add_eq_one_add_sum_powerset {d : ℕ} (m : Fin d → ℝ) :
    ∏ c : Fin d, (1 + m c) =
      1 + ∑ C ∈ (univ : Finset (Fin d)).powerset.erase ∅, ∏ c ∈ C, m c := by
  have hexp : ∏ c ∈ (univ : Finset (Fin d)), ((1 : ℝ) + m c) =
      ∑ C ∈ (univ : Finset (Fin d)).powerset, ∏ c ∈ C, m c :=
    Finset.prod_one_add (f := m) (univ : Finset (Fin d))
  rw [← insert_erase (mem_powerset.mpr (empty_subset (univ : Finset (Fin d)))),
    sum_insert (notMem_erase ∅ _), prod_empty] at hexp
  linarith [hexp]

/-- Likelihood ratio expansion in terms of memory vectors: for `0 < α_c ⬝ᵥ π`,
`ρ_∂ / Pr_IND(∂) = 1 + ∑_{p=1}^d ∑_{|C|=p} ⊙_{c ∈ C} m_c` where
`m_c = P_c \tilde{α}_c - 1`. -/
theorem mulVec_prod_div_indepProb_eq_expansion {d : ℕ} (π : S → ℝ)
    (P : Fin d → Matrix S S ℝ) (α : Fin d → S → ℝ) (i : S) :
    (indepProb π α)⁻¹ * (∏ c : Fin d, (P c *ᵥ α c) i) =
      1 + ∑ C ∈ (univ : Finset (Fin d)).powerset.erase ∅,
        ∏ c ∈ C, (P c *ᵥ normLikelihood π (α c) - 1) i := by
  have hprod : (indepProb π α)⁻¹ * (∏ c : Fin d, (P c *ᵥ α c) i) =
      ∏ c : Fin d, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i) := by
    rw [indepProb_apply, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ ↦ ?_
    rw [Pi.sub_apply, Pi.one_apply, add_sub_cancel, normLikelihood_def, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  simpa using prod_one_add_eq_one_add_sum_powerset (fun c ↦ (P c *ᵥ normLikelihood π (α c) - 1) i)

/-- Dependence factor product identity in terms of centered child vectors
`m_c = P_c \tilde{α}_c - 1`: `D(∂) = ∑_i π_i ∏_{c ∈ [d]} (1 + m_c^i)`. -/
lemma dependenceFactor_eq_sum_prod_one_add {d : ℕ} (π : S → ℝ) (P : Fin d → Matrix S S ℝ)
    (α : Fin d → S → ℝ) :
    dependenceFactor π P α =
      ∑ i : S, π i * ∏ c : Fin d, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i) := by
  rw [dependenceFactor_apply]
  refine sum_congr rfl fun i _ ↦ congrArg (π i * ·) (prod_congr rfl fun c _ ↦ by simp)

/-- Multilinear subset expansion of `D(∂)`: the `p = 1` terms vanish since `π · m_c = 0`, leaving
subsets `C` of cardinality `≥ 2`. -/
theorem dependenceFactor_eq_expansion {d : ℕ} {π : S → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (P : Fin d → Matrix S S ℝ)
    (hstat : ∀ c, ProbabilityTheory.IsStationaryMeasure (P c) π) (α : Fin d → S → ℝ)
    (hα : ∀ c, 0 < α c ⬝ᵥ π) :
    dependenceFactor π P α =
      1 + ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card),
        ∑ i : S, π i * ∏ c ∈ C, (P c *ᵥ normLikelihood π (α c) - 1) i := by
  have hm_mean : ∀ c : Fin d, ∑ i : S, π i * (P c *ᵥ normLikelihood π (α c) - 1) i = 0 := by
    intro c
    simp only [Pi.sub_apply, Pi.one_apply, mul_sub, mul_one, sum_sub_distrib, hπ.sum_eq_one]
    have hdot : (P c *ᵥ normLikelihood π (α c)) ⬝ᵥ π = 1 := by
      rw [mulVec_dotProduct_stationary (hstat c), normLikelihood_def, smul_dotProduct, smul_eq_mul,
        inv_mul_cancel₀ (hα c).ne']
    rw [show ∑ i : S, π i * (P c *ᵥ normLikelihood π (α c)) i =
        (P c *ᵥ normLikelihood π (α c)) ⬝ᵥ π from sum_congr rfl fun _ _ ↦ mul_comm _ _,
      hdot, sub_self]
  rw [dependenceFactor_eq_sum_prod_one_add]
  simp_rw [prod_one_add_eq_one_add_sum_powerset, mul_add, mul_one, sum_add_distrib, hπ.sum_eq_one]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  have hsplit : (univ : Finset (Fin d)).powerset.erase ∅ =
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1)) ∪
        ((univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card)) := by
    ext C
    simp only [mem_erase, mem_powerset, subset_univ, and_true, mem_union, mem_filter, true_and]
    constructor
    · intro hne
      have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    · rintro (h1 | h2)
      · exact (Finset.card_ne_zero.mp (by rw [h1]; decide)).ne_empty
      · exact (Finset.card_pos.mp (by omega)).ne_empty
  have hdisj : Disjoint
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1))
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card)) := by
    rw [Finset.disjoint_filter]
    intro C _ h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hcard1 : ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1),
      ∑ i : S, π i * ∏ c ∈ C, (P c *ᵥ normLikelihood π (α c) - 1) i = 0 := by
    refine sum_eq_zero fun C hC ↦ ?_
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (mem_filter.mp hC).2
    simpa [prod_singleton] using hm_mean c
  rw [hcard1, zero_add]

end DependenceAndExpansions

end Papers.arxiv_2204_10618
