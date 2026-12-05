module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Gerco van Heerdt, Alexandra
   Silva, "Tree-Based Adaptive Model Learning", arXiv:2209.00122,
   https://arxiv.org/abs/2209.00122, DOI: https://doi.org/10.1007/978-3-031-15629-8_10. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Basic

/-!
# Core Definitions for Tree-Based Adaptive Model Learning

This module formalizes the foundational objects and subroutines of Ferreira, van Heerdt, and Silva,
*Tree-Based Adaptive Model Learning* (`arXiv:2209.00122`, Sections 2, 3, and Appendix A):

## Main definitions

* `Papers.arxiv_2209_00122.dfaTop`, `Papers.arxiv_2209_00122.dfaBot`:
  the minimal one-state DFAs $A_\top$ and $A_\bot$ accepting $A^*$ and $\emptyset$
  (Section 2, `main.tex:157`).
* `Papers.arxiv_2209_00122.EquivalenceOracle`:
  equivalence oracle $\mathsf{eq}$ for a target language `L` (Section 2, `main.tex:159-160`).
* `Papers.arxiv_2209_00122.ClassificationTree`:
  binary classification trees $\mathsf{CT} ::= \mathsf{Node}\;A^*\;\mathsf{CT}\;\mathsf{CT} \mid
  \mathsf{Leaf}\;A^*$ (Section 2.1, `main.tex:195-197`).
* Appendix A tree subroutines (`child`, `children`, `setChild`, `nodes`, `leaves`, `label`,
  `setLabel`, `parent`, `parentBFS`, `outcome`, `removeLeafPaper`, `removeLeaf`, `lca`, `split`)
  and Section 2.1 / Section 3 learning subroutines (`sift`, `buildHyp`, `buildHypDA`,
  `updateTreePaper`, `updateTree`, `minimizeTreePaper`, `minimizeTree`, `pruneSide`,
  `pruneWithRoot`).
* `ClassificationTree.IsSeparating`, `ClassificationTree.RootIsNil`,
  `ClassificationTree.IsValidTree`, `ClassificationTree.NodupLeaves`:
  the separating invariant of Section 3.1 (`main.tex:370`) and root-$\varepsilon$ invariant of
  Section 2.1 (`main.tex:219`).
-/

public section

namespace Papers.arxiv_2209_00122

universe u

section DFAAndOracles

/-- The minimal one-state DFA $A_\top$ accepting all words over `α`
(Section 2, `main.tex:157`). -/
@[expose]
def dfaTop (α : Type u) : DFA α PUnit.{u + 1} where
  step _ _ := PUnit.unit
  start := PUnit.unit
  accept := Set.univ

/-- The minimal one-state DFA $A_\bot$ accepting the empty language over `α`
(Section 2, `main.tex:157`). -/
@[expose]
def dfaBot (α : Type u) : DFA α PUnit.{u + 1} where
  step _ _ := PUnit.unit
  start := PUnit.unit
  accept := ∅

/-- `dfaTop α` accepts every word in `List α`. -/
@[simp]
theorem accepts_dfaTop (α : Type u) : (dfaTop α).accepts = ⊤ := by
  ext w
  exact ⟨fun _ => trivial, fun _ => Set.mem_univ _⟩

/-- `dfaBot α` accepts no words in `List α`. -/
@[simp]
theorem accepts_dfaBot (α : Type u) : (dfaBot α).accepts = ⊥ := by
  ext w
  exact ⟨fun h => h, fun h => h⟩

/-- An equivalence oracle $\mathsf{eq}$ for a target language `L` over alphabet `α`
(Section 2, `main.tex:159-160`). Given any finite-state DFA `M`, `query M` returns `none` iff
`M.accepts = L`, and otherwise returns `some w` for a counterexample word `w` on which `M` and `L`
disagree. -/
@[ext]
structure EquivalenceOracle {α : Type u} (L : Language α) where
  /-- Query the equivalence oracle on a finite-state DFA. -/
  query : ∀ {σ : Type u} [Fintype σ], DFA α σ → Option (List α)
  /-- Returning `none` certifies that `M` accepts `L`. -/
  accepts_eq_of_none : ∀ {σ : Type u} [Fintype σ] {M : DFA α σ},
    query M = none → M.accepts = L
  /-- Returning `some w` yields a word witnessing `M.accepts ≠ L`. -/
  counterexample_of_some : ∀ {σ : Type u} [Fintype σ] {M : DFA α σ} {w : List α},
    query M = some w → (w ∈ M.accepts ↔ w ∉ L)

/-- The equivalence oracle returns `none` on `M` if and only if `M.accepts = L`. -/
theorem EquivalenceOracle.query_eq_none_iff {α : Type u} {L : Language α}
    (eq : EquivalenceOracle L) {σ : Type u} [Fintype σ] (M : DFA α σ) :
    eq.query M = none ↔ M.accepts = L := by
  constructor
  · exact eq.accepts_eq_of_none
  · intro h
    cases hq : eq.query M with
    | none => rfl
    | some w =>
      have hcex := eq.counterexample_of_some hq
      rw [h] at hcex
      exact False.elim (iff_not_self hcex)

/-- Every language admits an equivalence oracle (by classical choice). -/
theorem EquivalenceOracle.nonempty {α : Type u} (L : Language α) :
    Nonempty (EquivalenceOracle L) := by
  classical
  refine ⟨⟨fun M =>
    if h : M.accepts = L then none
    else some (Classical.choose (show ∃ w, (w ∈ M.accepts ↔ w ∉ L) by
      by_contra hne
      push Not at hne
      apply h
      ext w
      have hw := hne w
      tauto)), ?_, ?_⟩⟩
  · intro σ _ M hq
    by_cases h : M.accepts = L
    · exact h
    · simp [h] at hq
  · intro σ _ M w hq
    by_cases h : M.accepts = L
    · simp [h] at hq
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hq
      subst hq
      exact Classical.choose_spec (show ∃ w, (w ∈ M.accepts ↔ w ∉ L) by
        by_contra hne
        push Not at hne
        apply h
        ext u
        have hu := hne u
        tauto)

end DFAAndOracles

/-- Binary classification trees $\mathsf{CT} ::= \mathsf{Node}\;A^*\;\mathsf{CT}\;\mathsf{CT}
\mid \mathsf{Leaf}\;A^*$ (Section 2.1, `main.tex:195-197`). -/
inductive ClassificationTree (α : Type u) : Type u
  /-- A leaf storing an access sequence $s \in A^*$. -/
  | leaf (access : List α) : ClassificationTree α
  /-- An internal node storing a classifier $e \in A^*$ with $\bot$-child `left` and
  $\top$-child `right`. -/
  | node (classifier : List α) (left right : ClassificationTree α) : ClassificationTree α
  deriving DecidableEq

namespace ClassificationTree

variable {α : Type u}

/-- Total number of nodes (internal nodes plus leaves) in a classification tree. -/
@[expose]
def size : ClassificationTree α → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + l.size + r.size

/-- Number of leaf occurrences in a classification tree. -/
@[expose]
def numLeaves : ClassificationTree α → ℕ
  | .leaf _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves

/-- Every classification tree has at least one leaf. -/
theorem numLeaves_pos (t : ClassificationTree α) : 0 < t.numLeaves := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ _ ihl _ => exact Nat.lt_of_lt_of_le ihl (Nat.le_add_right _ _)

/-- Ordered in-order list of leaf subtrees in `tree`. -/
@[expose]
def leafList : ClassificationTree α → List (ClassificationTree α)
  | .leaf s => [.leaf s]
  | .node _ l r => l.leafList ++ r.leafList

/-- Ordered in-order list of access sequences stored at the leaves of `tree`. -/
@[expose]
def leafLabels : ClassificationTree α → List (List α)
  | .leaf s => [s]
  | .node _ l r => l.leafLabels ++ r.leafLabels

/-- Label of a node or leaf: the access sequence for a leaf, or the classifier for an internal node
(Subroutine A.6, `main.tex:604-614`). -/
@[expose]
def label : ClassificationTree α → List α
  | .leaf s => s
  | .node e _ _ => e

/-- Returns the `b`-child (`false` = $\bot$-child `left`, `true` = $\top$-child `right`) of an
internal node, or `none` for a leaf (Subroutine A.1, `alg:child`, `main.tex:539-548`). -/
@[expose]
def child : ClassificationTree α → Bool → Option (ClassificationTree α)
  | .leaf _, _ => none
  | .node _ l r, b => some (if b then r else l)

/-- Returns the finite set of immediate children of a node (Subroutine A.2, `main.tex:550-562`). -/
@[expose]
def children [DecidableEq α] : ClassificationTree α → Finset (ClassificationTree α)
  | .leaf _ => ∅
  | .node _ l r => {l, r}

/-- Replaces the `b`-child of every occurrence of internal node `p` inside `tree` with `n`
(Subroutine A.3, `alg:setchild`, `main.tex:564-581`). -/
@[expose]
def setChild [DecidableEq α] (tree p : ClassificationTree α) (b : Bool)
    (n : ClassificationTree α) : ClassificationTree α :=
  match tree with
  | .leaf s => .leaf s
  | .node e l r =>
    if .node e l r = p then
      if b then .node e l n else .node e n r
    else
      .node e (l.setChild p b n) (r.setChild p b n)

/-- Returns the finite set of all subtrees (nodes and leaves) of `tree`
(Subroutine A.4, `main.tex:583-591`). -/
@[expose]
def nodes [DecidableEq α] : ClassificationTree α → Finset (ClassificationTree α)
  | .leaf s => {.leaf s}
  | .node e l r => insert (.node e l r) (l.nodes ∪ r.nodes)

/-- Returns the finite set of all leaves in `tree` (Subroutine A.5, `main.tex:594-602`). -/
@[expose]
def leaves [DecidableEq α] : ClassificationTree α → Finset (ClassificationTree α)
  | .leaf s => {.leaf s}
  | .node _ l r => l.leaves ∪ r.leaves

/-- Replaces leaf `l` inside `tree` with `.leaf w` (Subroutine A.7, `main.tex:616-628`). -/
@[expose]
def setLabel [DecidableEq α] (tree l : ClassificationTree α) (w : List α) :
    ClassificationTree α :=
  if tree = l then .leaf w
  else match tree with
    | .leaf s => .leaf s
    | .node e left right => .node e (left.setLabel l w) (right.setLabel l w)

/-- Finds a parent node of `target` in `tree`, returning `none` if `target` has no parent in `tree`
(structural formulation of Subroutine A.9, `alg:parent`, `main.tex:642-658`). -/
@[expose]
def parent [DecidableEq α] (tree target : ClassificationTree α) : Option (ClassificationTree α) :=
  match tree with
  | .leaf _ => none
  | .node e l r =>
    if target = l ∨ target = r then some (.node e l r)
    else (l.parent target).or (r.parent target)

/-- Breadth-first queue loop helper implementing Subroutine A.9 (`alg:parent`, `main.tex:642-658`).
-/
@[expose]
def parentBFSLoop [DecidableEq α] (target : ClassificationTree α) :
    ℕ → List (ClassificationTree α) → Option (ClassificationTree α)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, p :: q =>
    match p with
    | .leaf _ => parentBFSLoop target fuel q
    | .node e l r =>
      if target = l ∨ target = r then some (.node e l r)
      else parentBFSLoop target fuel (q ++ [l, r])

/-- Queue-based BFS parent search literally following Subroutine A.9
(`alg:parent`, `main.tex:642-658`). -/
@[expose]
def parentBFS [DecidableEq α] (tree target : ClassificationTree α) :
    Option (ClassificationTree α) :=
  parentBFSLoop target tree.size [tree]

/-- Returns whether `n` is the $\top$-child (`some true`) or $\bot$-child (`some false`) of its
parent in `tree`, or `none` if `n` has no parent in `tree`
(Subroutine A.8, `alg:outcome`, `main.tex:630-640`). -/
@[expose]
def outcome [DecidableEq α] (tree n : ClassificationTree α) : Option Bool :=
  if n = tree then none
  else match tree.parent n with
    | none => none
    | some p =>
      match p.child true with
      | some rc => some (decide (rc = n))
      | none => none

/-- Literal Appendix A implementation of `removeLeaf` (Subroutine A.10, `alg:removeleaf`,
`main.tex:660-668`). When `l` is a direct child of the root `tree`, `parent tree node = none`, so
this returns `tree` unchanged rather than promoting the sibling to the root. -/
@[expose]
def removeLeafPaper [DecidableEq α] (tree l : ClassificationTree α) : ClassificationTree α :=
  match tree.parent l, tree.outcome l with
  | some nd, some b =>
    match nd.child (!b), tree.parent nd, tree.outcome nd with
    | some sib, some gp, some ob => tree.setChild gp ob sib
    | _, _, _ => tree
  | _, _ => tree

/-- Repaired `removeLeaf` (Subroutine A.10, `alg:removeleaf`, `main.tex:660-668`): removes leaf `l`
by replacing its parent node with its sibling, including when the parent is the root of `tree`. -/
@[expose]
def removeLeaf [DecidableEq α] (tree l : ClassificationTree α) : ClassificationTree α :=
  match tree with
  | .leaf s => .leaf s
  | .node e left right =>
    if left = l then right
    else if right = l then left
    else .node e (left.removeLeaf l) (right.removeLeaf l)

/-- Lowest common ancestor of two leaves `l₁` and `l₂` in `tree`
(Subroutine A.11, `main.tex:670-679`). -/
@[expose]
def lca [DecidableEq α] (tree l₁ l₂ : ClassificationTree α) : Option (ClassificationTree α) :=
  match tree with
  | .leaf s => if .leaf s = l₁ ∧ .leaf s = l₂ then some (.leaf s) else none
  | .node e l r =>
    if l₁ ∈ l.leaves ∧ l₂ ∈ l.leaves then l.lca l₁ l₂
    else if l₁ ∈ r.leaves ∧ l₂ ∈ r.leaves then r.lca l₁ l₂
    else if (l₁ ∈ l.leaves ∧ l₂ ∈ r.leaves) ∨ (l₁ ∈ r.leaves ∧ l₂ ∈ l.leaves) then
      some (.node e l r)
    else none

/-- Replaces leaf `l` inside `tree` with `replacement` structurally. -/
@[expose]
def replaceLeaf [DecidableEq α] (tree l replacement : ClassificationTree α) :
    ClassificationTree α :=
  match tree with
  | .leaf s => if .leaf s = l then replacement else .leaf s
  | .node e left right =>
    .node e (left.replaceLeaf l replacement) (right.replaceLeaf l replacement)

/-- Splits leaf `l` in `tree` into an internal node with classifier `e` and children `l` and
`Leaf w`, placing `Leaf w` on the `b`-branch (Subroutine A.12, `main.tex:681-689`). -/
@[expose]
def split [DecidableEq α] (tree l : ClassificationTree α) (w e : List α) (b : Bool) :
    ClassificationTree α :=
  let newNode := if b then .node e l (.leaf w) else .node e (.leaf w) l
  if tree = l then newNode
  else match tree.parent l, tree.outcome l with
    | some p, some ob => tree.setChild p ob newNode
    | _, _ => tree

/-- Sifts word `w` down `tree` using membership oracle `mq`, returning the leaf reached
(Subroutine 1, `alg:sift`, `main.tex:205-215`). -/
@[expose]
def sift (tree : ClassificationTree α) (mq : List α → Bool) (w : List α) :
    ClassificationTree α :=
  match tree with
  | .leaf s => .leaf s
  | .node e left right =>
    if mq (w ++ e) then right.sift mq w else left.sift mq w

/-- `sift` always returns a leaf belonging to `tree.leaves`. -/
theorem sift_mem_leaves [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (w : List α) : tree.sift mq w ∈ tree.leaves := by
  induction tree with
  | leaf s => simp [sift, leaves]
  | node e l r ihl ihr =>
    simp only [sift, leaves, Finset.mem_union]
    split_ifs
    · exact Or.inr ihr
    · exact Or.inl ihl

/-- `sift` always returns a `.leaf` constructor. -/
theorem sift_is_leaf (tree : ClassificationTree α) (mq : List α → Bool) (w : List α) :
    ∃ s, tree.sift mq w = .leaf s := by
  induction tree with
  | leaf s => exact ⟨s, rfl⟩
  | node e l r ihl ihr =>
    simp only [sift]
    split_ifs
    · exact ihr
    · exact ihl

/-- Bundled leaf returned by `sift`, valued in the state subtype `{ l // l ∈ tree.leaves }`. -/
@[expose]
def siftState [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) (w : List α) :
    { l // l ∈ tree.leaves } :=
  ⟨tree.sift mq w, tree.sift_mem_leaves mq w⟩

/-- Extracts the hypothesis DFA from a classification tree `tree` and membership oracle `mq`
(Subroutine 2, `alg:buildhyp`, `main.tex:222-242`). States are `tree.leaves`, initial state is
`sift tree mq []`, transitions are `δ(l, a) = sift tree mq (label l ++ [a])`, and accepting states
are the leaves in the $\top$-child subtree of the root. -/
@[expose]
def buildHyp [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) :
    DFA α { l // l ∈ tree.leaves } where
  step q a := tree.siftState mq (q.val.label ++ [a])
  start := tree.siftState mq []
  accept := { q | match tree.child true with
    | some r => q.val ∈ r.leaves
    | none => False }

/-- The same hypothesis automaton packaged as a `Cslib.Automata.DA.FinAcc` for direct compatibility
with `Cslib`'s Myhill–Nerode minimization library. -/
@[expose]
def buildHypDA [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) :
    Cslib.Automata.DA.FinAcc { l // l ∈ tree.leaves } α where
  tr q a := tree.siftState mq (q.val.label ++ [a])
  start := tree.siftState mq []
  accept := { q | match tree.child true with
    | some r => q.val ∈ r.leaves
    | none => False }

/-- `buildHypDA` and `buildHyp` accept the exact same language. -/
theorem language_buildHypDA [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) :
    Cslib.Automata.Acceptor.language (tree.buildHypDA mq) = (tree.buildHyp mq).accepts := by
  ext w
  rfl

/-- Finds the least prefix index `i` with `start ≤ i < bound` where sifting `c.take i` diverges
from the hypothesis state reached by `c.take i`. -/
@[expose]
def findDivergence [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) (start bound : ℕ) : Option ℕ :=
  if h : start < bound then
    let s := tree.sift mq (c.take start)
    let shat := ((tree.buildHyp mq).eval (c.take start)).val
    if s ≠ shat then some start
    else findDivergence tree mq c (start + 1) bound
  else none
termination_by bound - start

/-- Updates `tree` using counterexample `c` by scanning prefix indices `0 ≤ i < bound`. -/
@[expose]
def updateTreeBounded [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) (bound : ℕ) : ClassificationTree α :=
  match tree.findDivergence mq c 0 bound with
  | none => tree
  | some i =>
    match c[i - 1]? with
    | none => tree
    | some a =>
      let si := tree.sift mq (c.take i)
      let shati := ((tree.buildHyp mq).eval (c.take i)).val
      let sprev := tree.sift mq (c.take (i - 1))
      let d := match tree.lca si shati with
        | some anc => anc.label
        | none => []
      let e := a :: d
      tree.split sprev (c.take (i - 1)) e (mq (c.take (i - 1) ++ e))

/-- Literal paper `updateTree` scanning `i ∈ [0, |c| - 1]`
(Subroutine 3, `alg:updatetree`, `main.tex:246-260`). -/
@[expose]
def updateTreePaper [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) : ClassificationTree α :=
  tree.updateTreeBounded mq c c.length

/-- Repaired `updateTree` scanning all prefix lengths `i ∈ [0, |c|]` (inclusive of `i = |c|`),
fixing the off-by-one loop upper bound in Subroutine 3 (`alg:updatetree`, `main.tex:252`). -/
@[expose]
def updateTree [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) : ClassificationTree α :=
  tree.updateTreeBounded mq c (c.length + 1)

/-- Literal paper `minimizeTree` using `removeLeafPaper`
(Subroutine 4, `alg:minimizetree`, `main.tex:327-339`). -/
@[expose]
def minimizeTreePaper [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) :
    ClassificationTree α :=
  tree.leafList.foldl
    (fun t l => if t.sift mq l.label = l then t else t.removeLeafPaper l) tree

/-- Repaired `minimizeTree` using root-safe `removeLeaf`
(Subroutine 4, `alg:minimizetree`, `main.tex:327-339`). -/
@[expose]
def minimizeTree [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool) :
    ClassificationTree α :=
  tree.leafList.foldl
    (fun t l => if t.sift mq l.label = l then t else t.removeLeaf l) tree

/-- Single step of side pruning for root-preserving incremental initialization: keeps leaf `l` iff
its root classification equals `expectedRoot` and it sifts to itself in the current subtree. -/
@[expose]
def pruneSideStep [DecidableEq α] (mq : List α → Bool) (expectedRoot : Bool)
    (cur : Option (ClassificationTree α)) (l : ClassificationTree α) :
    Option (ClassificationTree α) :=
  match cur with
  | none => none
  | some t =>
    if mq l.label = expectedRoot ∧ t.sift mq l.label = l then some t
    else if t = l then none
    else some (t.removeLeaf l)

/-- Prunes one child subtree of a root `Node []` while verifying that every retained leaf agrees
with `expectedRoot` on `mq` and sifts to itself; returns `none` if all leaves are pruned. -/
@[expose]
def pruneSide [DecidableEq α] (sub : ClassificationTree α) (mq : List α → Bool)
    (expectedRoot : Bool) : Option (ClassificationTree α) :=
  sub.leafList.foldl (pruneSideStep mq expectedRoot) (some sub)

/-- Root-preserving incremental tree initializer: given a previous tree `tree` and witnesses
`wBot` (with `mq wBot = false`) and `wTop` (with `mq wTop = true`), prunes both sides of a
`Node []` root with distinct leaves and substitutes `.leaf wBot` or `.leaf wTop` only if a side
empties out, preserving the root classifier `[]` in all cases. -/
@[expose]
def pruneWithRoot [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (wBot wTop : List α) : ClassificationTree α :=
  match tree with
  | .node [] left right =>
    if tree.leafLabels.Nodup then
      let left' := (pruneSide left mq false).getD (.leaf wBot)
      let right' := (pruneSide right mq true).getD (.leaf wTop)
      .node [] left' right'
    else
      .node [] (.leaf wBot) (.leaf wTop)
  | _ => .node [] (.leaf wBot) (.leaf wTop)

/-- Key separating invariant of a classification tree with respect to a language `L`
(Section 3.1, `main.tex:370`): for every subtree `Node e left right`, every leaf access sequence
`s` in `left` satisfies `s ++ e ∉ L` and every leaf access sequence `s` in `right` satisfies
`s ++ e ∈ L`. -/
@[expose]
def IsSeparating : ClassificationTree α → Language α → Prop
  | .leaf _, _ => True
  | .node e left right, L =>
    (∀ s ∈ left.leafLabels, s ++ e ∉ L) ∧
    (∀ s ∈ right.leafLabels, s ++ e ∈ L) ∧
    left.IsSeparating L ∧ right.IsSeparating L

/-- Predicate asserting that the root of `tree` is an internal node with classifier `[]`
(Section 2.1, `main.tex:219`). -/
@[expose]
def RootIsNil (tree : ClassificationTree α) : Prop :=
  ∃ left right, tree = .node [] left right

/-- Full classification-tree validity invariant combining the separating property (Section 3.1,
`main.tex:370`) and the root-$\varepsilon$ classifier invariant (Section 2.1, `main.tex:219`). -/
@[expose]
def IsValidTree (tree : ClassificationTree α) (L : Language α) : Prop :=
  tree.IsSeparating L ∧ tree.RootIsNil

/-- Predicate asserting that all leaf occurrences in `tree` carry pairwise distinct access
sequences. -/
@[expose]
def NodupLeaves (tree : ClassificationTree α) : Prop :=
  tree.leafLabels.Nodup

section BasicLemmas

@[simp]
theorem numLeaves_leaf (s : List α) : (leaf s).numLeaves = 1 := rfl

@[simp]
theorem numLeaves_node (e : List α) (l r : ClassificationTree α) :
    (node e l r).numLeaves = l.numLeaves + r.numLeaves := rfl

@[simp]
theorem leafList_leaf (s : List α) : (leaf s).leafList = [leaf s] := rfl

@[simp]
theorem leafList_node (e : List α) (l r : ClassificationTree α) :
    (node e l r).leafList = l.leafList ++ r.leafList := rfl

@[simp]
theorem leafLabels_leaf (s : List α) : (leaf s).leafLabels = [s] := rfl

@[simp]
theorem leafLabels_node (e : List α) (l r : ClassificationTree α) :
    (node e l r).leafLabels = l.leafLabels ++ r.leafLabels := rfl

@[simp]
theorem label_leaf (s : List α) : (leaf s).label = s := rfl

@[simp]
theorem label_node (e : List α) (l r : ClassificationTree α) : (node e l r).label = e := rfl

@[simp]
theorem child_leaf (s : List α) (b : Bool) : (leaf s).child b = none := rfl

@[simp]
theorem child_node_false (e : List α) (l r : ClassificationTree α) :
    (node e l r).child false = some l := rfl

@[simp]
theorem child_node_true (e : List α) (l r : ClassificationTree α) :
    (node e l r).child true = some r := rfl

@[simp]
theorem leaves_leaf [DecidableEq α] (s : List α) : (leaf s).leaves = {leaf s} := rfl

@[simp]
theorem leaves_node [DecidableEq α] (e : List α) (l r : ClassificationTree α) :
    (node e l r).leaves = l.leaves ∪ r.leaves := rfl

@[simp]
theorem sift_leaf (s : List α) (mq : List α → Bool) (w : List α) :
    (leaf s).sift mq w = leaf s := rfl

@[simp]
theorem sift_node (e : List α) (l r : ClassificationTree α) (mq : List α → Bool) (w : List α) :
    (node e l r).sift mq w = if mq (w ++ e) then r.sift mq w else l.sift mq w := rfl

@[simp]
theorem nodes_leaf [DecidableEq α] (s : List α) : (leaf s).nodes = {leaf s} := rfl

@[simp]
theorem nodes_node [DecidableEq α] (e : List α) (l r : ClassificationTree α) :
    (node e l r).nodes = insert (node e l r) (l.nodes ∪ r.nodes) := rfl

@[simp]
theorem children_leaf [DecidableEq α] (s : List α) : (leaf s).children = ∅ := rfl

@[simp]
theorem children_node [DecidableEq α] (e : List α) (l r : ClassificationTree α) :
    (node e l r).children = {l, r} := rfl

@[simp]
theorem setChild_leaf [DecidableEq α] (s : List α) (p : ClassificationTree α) (b : Bool)
    (n : ClassificationTree α) : (leaf s).setChild p b n = leaf s := rfl

@[simp]
theorem setChild_node [DecidableEq α] (e : List α) (l r p : ClassificationTree α) (b : Bool)
    (n : ClassificationTree α) :
    (node e l r).setChild p b n =
      if node e l r = p then (if b then node e l n else node e n r)
      else node e (l.setChild p b n) (r.setChild p b n) := rfl

@[simp]
theorem replaceLeaf_leaf [DecidableEq α] (s : List α) (l rep : ClassificationTree α) :
    (leaf s).replaceLeaf l rep = if leaf s = l then rep else leaf s := rfl

@[simp]
theorem replaceLeaf_node [DecidableEq α] (e : List α) (l r target rep : ClassificationTree α) :
    (node e l r).replaceLeaf target rep =
      node e (l.replaceLeaf target rep) (r.replaceLeaf target rep) := rfl

@[simp]
theorem parent_leaf [DecidableEq α] (s : List α) (target : ClassificationTree α) :
    (leaf s).parent target = none := rfl

@[simp]
theorem parent_node [DecidableEq α] (e : List α) (l r target : ClassificationTree α) :
    (node e l r).parent target =
      if target = l ∨ target = r then some (node e l r)
      else (l.parent target).or (r.parent target) := rfl

/-- `outcome` returns `none` at the root itself. -/
@[simp]
theorem outcome_self [DecidableEq α] (t : ClassificationTree α) : t.outcome t = none := by
  simp [outcome]

/-- Characterization of `outcome` on a proper subtree `n ≠ t`. -/
theorem outcome_of_ne [DecidableEq α] {t n : ClassificationTree α} (hne : n ≠ t) :
    t.outcome n =
      match t.parent n with
      | none => none
      | some p =>
        match p.child true with
        | some rc => some (decide (rc = n))
        | none => none := by
  simp [outcome, hne]

@[simp]
theorem removeLeaf_leaf [DecidableEq α] (s : List α) (l : ClassificationTree α) :
    (leaf s).removeLeaf l = leaf s := rfl

@[simp]
theorem removeLeaf_node [DecidableEq α] (e : List α) (l r target : ClassificationTree α) :
    (node e l r).removeLeaf target =
      if l = target then r
      else if r = target then l
      else node e (l.removeLeaf target) (r.removeLeaf target) := rfl

/-- Expansion of `removeLeafPaper` in terms of `parent`, `outcome`, `child`, and `setChild`. -/
theorem removeLeafPaper_eq_match [DecidableEq α] (t l : ClassificationTree α) :
    t.removeLeafPaper l =
      match t.parent l, t.outcome l with
      | some nd, some b =>
        match nd.child (!b), t.parent nd, t.outcome nd with
        | some sib, some gp, some ob => t.setChild gp ob sib
        | _, _, _ => t
      | _, _ => t := rfl

@[simp]
theorem lca_leaf [DecidableEq α] (s : List α) (l₁ l₂ : ClassificationTree α) :
    (leaf s).lca l₁ l₂ = if leaf s = l₁ ∧ leaf s = l₂ then some (leaf s) else none := rfl

@[simp]
theorem lca_node [DecidableEq α] (e : List α) (l r l₁ l₂ : ClassificationTree α) :
    (node e l r).lca l₁ l₂ =
      if l₁ ∈ l.leaves ∧ l₂ ∈ l.leaves then l.lca l₁ l₂
      else if l₁ ∈ r.leaves ∧ l₂ ∈ r.leaves then r.lca l₁ l₂
      else if (l₁ ∈ l.leaves ∧ l₂ ∈ r.leaves) ∨ (l₁ ∈ r.leaves ∧ l₂ ∈ l.leaves) then
        some (node e l r)
      else none := rfl

/-- `split` at the root leaf replaces it directly with the new node. -/
@[simp]
theorem split_self [DecidableEq α] (t : ClassificationTree α) (w e : List α) (b : Bool) :
    t.split t w e b = if b then node e t (leaf w) else node e (leaf w) t := by
  simp [split]

/-- `split` at a proper leaf `l ≠ t` updates `l` via `parent`, `outcome`, and `setChild`. -/
theorem split_of_ne [DecidableEq α] {t l : ClassificationTree α} (hne : t ≠ l) (w e : List α)
    (b : Bool) :
    t.split l w e b =
      let newNode := if b then node e l (leaf w) else node e (leaf w) l
      match t.parent l, t.outcome l with
      | some p, some ob => t.setChild p ob newNode
      | _, _ => t := by
  simp [split, hne]

@[simp]
theorem siftState_val [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (w : List α) : (t.siftState mq w).val = t.sift mq w := rfl

@[simp]
theorem buildHyp_start [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool) :
    (t.buildHyp mq).start = t.siftState mq [] := rfl

@[simp]
theorem buildHyp_step [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (q : { l // l ∈ t.leaves }) (a : α) :
    (t.buildHyp mq).step q a = t.siftState mq (q.val.label ++ [a]) := rfl

/-- Membership in the accepting state set of `buildHyp`. -/
theorem mem_buildHyp_accept_iff [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (q : { l // l ∈ t.leaves }) :
    q ∈ (t.buildHyp mq).accept ↔
      match t.child true with
      | some r => q.val ∈ r.leaves
      | none => False :=
  Iff.rfl

/-- Unfolding `findDivergence` when `start < bound`. -/
theorem findDivergence_of_lt [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (c : List α) {start bound : ℕ} (hlt : start < bound) :
    t.findDivergence mq c start bound =
      if t.sift mq (c.take start) ≠ ((t.buildHyp mq).eval (c.take start)).val then some start
      else t.findDivergence mq c (start + 1) bound := by
  rw [findDivergence]
  simp only [hlt, ↓reduceDIte]

/-- `findDivergence` returns `none` when `bound ≤ start`. -/
theorem findDivergence_of_ge [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (c : List α) {start bound : ℕ} (hge : bound ≤ start) :
    t.findDivergence mq c start bound = none := by
  rw [findDivergence]
  have hnot : ¬ start < bound := by omega
  simp only [hnot, ↓reduceDIte]

/-- `updateTreeBounded` returns `t` unchanged when `findDivergence` returns `none`. -/
theorem updateTreeBounded_of_none [DecidableEq α] {t : ClassificationTree α} {mq : List α → Bool}
    {c : List α} {bound : ℕ} (h : t.findDivergence mq c 0 bound = none) :
    t.updateTreeBounded mq c bound = t := by
  simp [updateTreeBounded, h]

/-- `updateTreeBounded` when `findDivergence` finds index `i`, symbol `a`, and LCA `anc`. -/
theorem updateTreeBounded_of_some [DecidableEq α] {t : ClassificationTree α} {mq : List α → Bool}
    {c : List α} {bound i : ℕ} {a : α} {anc : ClassificationTree α}
    (hi : t.findDivergence mq c 0 bound = some i) (hget : c[i - 1]? = some a)
    (hlca : t.lca (t.sift mq (c.take i)) ((t.buildHyp mq).eval (c.take i)).val = some anc) :
    t.updateTreeBounded mq c bound =
      t.split (t.sift mq (c.take (i - 1))) (c.take (i - 1)) (a :: anc.label)
        (mq (c.take (i - 1) ++ (a :: anc.label))) := by
  simp [updateTreeBounded, hi, hget, hlca]

/-- `updateTreePaper` is `updateTreeBounded` with bound `c.length`. -/
theorem updateTreePaper_eq_bounded [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (c : List α) : t.updateTreePaper mq c = t.updateTreeBounded mq c c.length := rfl

/-- `updateTree` is `updateTreeBounded` with bound `c.length + 1`. -/
theorem updateTree_eq_bounded [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool)
    (c : List α) : t.updateTree mq c = t.updateTreeBounded mq c (c.length + 1) := rfl

/-- `minimizeTree` expressed as a fold over `t.leafList`. -/
theorem minimizeTree_eq_foldl [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool) :
    t.minimizeTree mq =
      t.leafList.foldl (fun u l => if u.sift mq l.label = l then u else u.removeLeaf l) t := rfl

/-- `minimizeTreePaper` expressed as a fold over `t.leafList`. -/
theorem minimizeTreePaper_eq_foldl [DecidableEq α] (t : ClassificationTree α) (mq : List α → Bool) :
    t.minimizeTreePaper mq =
      t.leafList.foldl
        (fun u l => if u.sift mq l.label = l then u else u.removeLeafPaper l) t := rfl

@[simp]
theorem pruneSideStep_none [DecidableEq α] (mq : List α → Bool) (expectedRoot : Bool)
    (l : ClassificationTree α) :
    pruneSideStep mq expectedRoot none l = none := rfl

@[simp]
theorem pruneSideStep_some [DecidableEq α] (mq : List α → Bool) (expectedRoot : Bool)
    (t l : ClassificationTree α) :
    pruneSideStep mq expectedRoot (some t) l =
      if mq l.label = expectedRoot ∧ t.sift mq l.label = l then some t
      else if t = l then none
      else some (t.removeLeaf l) := rfl

/-- `pruneSide` expressed as a fold over `sub.leafList`. -/
theorem pruneSide_eq_foldl [DecidableEq α] (sub : ClassificationTree α) (mq : List α → Bool)
    (expectedRoot : Bool) :
    sub.pruneSide mq expectedRoot = sub.leafList.foldl (pruneSideStep mq expectedRoot) (some sub) :=
  rfl

@[simp]
theorem pruneWithRoot_leaf [DecidableEq α] (s : List α) (mq : List α → Bool)
    (wBot wTop : List α) :
    (leaf s).pruneWithRoot mq wBot wTop = node [] (leaf wBot) (leaf wTop) := rfl

@[simp]
theorem pruneWithRoot_node_cons [DecidableEq α] (a : α) (e : List α)
    (l r : ClassificationTree α) (mq : List α → Bool) (wBot wTop : List α) :
    (node (a :: e) l r).pruneWithRoot mq wBot wTop = node [] (leaf wBot) (leaf wTop) := rfl

@[simp]
theorem pruneWithRoot_node_nil [DecidableEq α] (l r : ClassificationTree α) (mq : List α → Bool)
    (wBot wTop : List α) :
    (node [] l r).pruneWithRoot mq wBot wTop =
      if (node [] l r).leafLabels.Nodup then
        node [] ((pruneSide l mq false).getD (leaf wBot)) ((pruneSide r mq true).getD (leaf wTop))
      else node [] (leaf wBot) (leaf wTop) := rfl

/-- Characterization of `NodupLeaves`. -/
theorem nodupLeaves_iff (t : ClassificationTree α) : t.NodupLeaves ↔ t.leafLabels.Nodup :=
  Iff.rfl

@[simp]
theorem nodupLeaves_leaf (s : List α) : (leaf s).NodupLeaves :=
  List.nodup_singleton s

@[simp]
theorem isSeparating_leaf (s : List α) (L : Language α) : (leaf s).IsSeparating L ↔ True :=
  Iff.rfl

/-- Characterization of `IsSeparating` on an internal node. -/
theorem isSeparating_node_iff (e : List α) (l r : ClassificationTree α) (L : Language α) :
    (node e l r).IsSeparating L ↔
      (∀ s ∈ l.leafLabels, s ++ e ∉ L) ∧
      (∀ s ∈ r.leafLabels, s ++ e ∈ L) ∧
      l.IsSeparating L ∧ r.IsSeparating L :=
  Iff.rfl

/-- `leafList` is obtained by mapping `leaf` over `leafLabels`. -/
theorem leafList_eq_map_leafLabels (t : ClassificationTree α) :
    t.leafList = t.leafLabels.map leaf := by
  induction t with
  | leaf s => rfl
  | node _ l r ihl ihr => simp [leafList, leafLabels, ihl, ihr]

/-- `leafLabels` is obtained by mapping `label` over `leafList`. -/
theorem leafLabels_eq_map_leafList (t : ClassificationTree α) :
    t.leafLabels = t.leafList.map label := by
  rw [leafList_eq_map_leafLabels, List.map_map]
  simp [Function.comp_def]

/-- `leafList` has length `numLeaves`. -/
@[simp]
theorem length_leafList (t : ClassificationTree α) : t.leafList.length = t.numLeaves := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [ihl, ihr]

/-- `leafLabels` has length `numLeaves`. -/
@[simp]
theorem length_leafLabels (t : ClassificationTree α) : t.leafLabels.length = t.numLeaves := by
  rw [leafLabels_eq_map_leafList, List.length_map, length_leafList]

/-- Membership in `leaves` coincides with membership in `leafList`. -/
theorem mem_leaves_iff_mem_leafList [DecidableEq α] (t x : ClassificationTree α) :
    x ∈ t.leaves ↔ x ∈ t.leafList := by
  induction t with
  | leaf s => simp [leaves, leafList]
  | node _ l r ihl ihr => simp [leaves, leafList, ihl, ihr]

/-- Every member of `leaves` is of the form `leaf s` with `s ∈ leafLabels`. -/
theorem mem_leaves_iff_exists_leaf [DecidableEq α] (t x : ClassificationTree α) :
    x ∈ t.leaves ↔ ∃ s ∈ t.leafLabels, x = leaf s := by
  rw [mem_leaves_iff_mem_leafList, leafList_eq_map_leafLabels, List.mem_map]
  exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, hx.symm⟩, fun ⟨s, hs, hx⟩ => ⟨s, hs, hx.symm⟩⟩

/-- `leaf s ∈ t.leaves` iff `s ∈ t.leafLabels`. -/
theorem leaf_mem_leaves_iff [DecidableEq α] (t : ClassificationTree α) (s : List α) :
    leaf s ∈ t.leaves ↔ s ∈ t.leafLabels := by
  rw [mem_leaves_iff_exists_leaf]
  constructor
  · rintro ⟨s', hs', h⟩
    cases h
    exact hs'
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- `t.leaves` equals `t.leafList.toFinset`. -/
theorem leaves_eq_toFinset [DecidableEq α] (t : ClassificationTree α) :
    t.leaves = t.leafList.toFinset := by
  ext x
  simp [mem_leaves_iff_mem_leafList]

/-- Every tree with `NodupLeaves` has `leaves.card = numLeaves`. -/
theorem NodupLeaves.card_leaves [DecidableEq α] {t : ClassificationTree α} (h : t.NodupLeaves) :
    t.leaves.card = t.numLeaves := by
  rw [leaves_eq_toFinset]
  have hnd : t.leafList.Nodup := by
    rw [leafList_eq_map_leafLabels]
    exact h.map (fun _ _ hEq => by cases hEq; rfl)
  rw [List.toFinset_card_of_nodup hnd, length_leafList]

/-- Every member of `t.leaves` is a `leaf` node. -/
theorem exists_leaf_of_mem_leaves [DecidableEq α] {t x : ClassificationTree α} (hx : x ∈ t.leaves) :
    ∃ s, x = leaf s := by
  obtain ⟨s, _, rfl⟩ := (mem_leaves_iff_exists_leaf t x).mp hx
  exact ⟨s, rfl⟩

/-- Every tree has at least one element in `t.leaves`. -/
theorem leaves_nonempty [DecidableEq α] (t : ClassificationTree α) : t.leaves.Nonempty := by
  induction t with
  | leaf s => exact ⟨leaf s, by simp⟩
  | node _ l _ ihl _ =>
    obtain ⟨x, hx⟩ := ihl
    exact ⟨x, Finset.mem_union_left _ hx⟩

/-- `t` is always in `t.nodes`. -/
theorem self_mem_nodes [DecidableEq α] (t : ClassificationTree α) : t ∈ t.nodes := by
  cases t <;> simp [nodes]

/-- Every leaf of `t` is in `t.nodes`. -/
theorem leaves_subset_nodes [DecidableEq α] (t : ClassificationTree α) : t.leaves ⊆ t.nodes := by
  induction t with
  | leaf s => simp [leaves, nodes]
  | node e l r ihl ihr =>
    intro x hx
    simp only [leaves, Finset.mem_union] at hx
    simp only [nodes, Finset.mem_insert, Finset.mem_union]
    rcases hx with hl | hr
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- Every subtree of `t` has size at most `t.size`, strictly smaller if proper. -/
theorem size_le_of_mem_nodes [DecidableEq α] {t x : ClassificationTree α} (hx : x ∈ t.nodes) :
    x.size ≤ t.size := by
  induction t with
  | leaf s =>
    simp only [nodes, Finset.mem_singleton] at hx
    subst hx
    exact le_rfl
  | node e l r ihl ihr =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hl | hr
    · exact le_rfl
    · have := ihl hl
      simp only [size]
      omega
    · have := ihr hr
      simp only [size]
      omega

/-- A node cannot appear inside one of its own proper subtrees. -/
theorem not_mem_nodes_left [DecidableEq α] (e : List α) (l r : ClassificationTree α) :
    node e l r ∉ l.nodes := by
  intro h
  have hs := size_le_of_mem_nodes h
  simp only [size] at hs
  omega

/-- A node cannot appear inside its right subtree. -/
theorem not_mem_nodes_right [DecidableEq α] (e : List α) (l r : ClassificationTree α) :
    node e l r ∉ r.nodes := by
  intro h
  have hs := size_le_of_mem_nodes h
  simp only [size] at hs
  omega

/-- Every node in `t.nodes` has `x.leaves ⊆ t.leaves`. -/
theorem leaves_subset_of_mem_nodes [DecidableEq α] {t x : ClassificationTree α}
    (hx : x ∈ t.nodes) : x.leaves ⊆ t.leaves := by
  induction t with
  | leaf s =>
    simp only [nodes, Finset.mem_singleton] at hx
    subst hx
    exact Finset.Subset.refl _
  | node e l r ihl ihr =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hl | hr
    · exact Finset.Subset.refl _
    · exact (ihl hl).trans Finset.subset_union_left
    · exact (ihr hr).trans Finset.subset_union_right

end BasicLemmas

end ClassificationTree

end Papers.arxiv_2209_00122

end
