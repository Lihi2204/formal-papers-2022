module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.DecisionTree.BreadthFirstIndexing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Binary Decision Tree Topology and Flow Telescoping

This module defines the $1$-indexed complete binary tree topology $G_h = (V, E)$ of height
$h \ge 1$ used throughout Alston, Validi, and Hicks (`arXiv:2206.04857v2`), bridges its vertex
partitions to `BinaryDecisionTree` in `PaperLib`, and proves subtree telescoping identities
for directed tree flows.

## Main declarations

- `Papers.arxiv_2206_04857.vertexSet`, `Papers.arxiv_2206_04857.branchSet`,
  `Papers.arxiv_2206_04857.leafSet`, `Papers.arxiv_2206_04857.nonRootSet`:
  $1$-indexed vertex sets $V$, $B$, $L$, and $V \setminus \{1\}$ of $G_h$.
- `Papers.arxiv_2206_04857.leftChild`, `Papers.arxiv_2206_04857.rightChild`,
  `Papers.arxiv_2206_04857.parent`, `Papers.arxiv_2206_04857.isTreeArc`:
  parent/child arithmetic and directed tree arcs.
- `Papers.arxiv_2206_04857.pathToRoot`, `Papers.arxiv_2206_04857.nonRootPath`,
  `Papers.arxiv_2206_04857.descendants`, `Papers.arxiv_2206_04857.subtree`:
  unique $1,v$-paths $V(P_{1,v})$, non-root paths $P_v$, strict descendants $\mathrm{CHILD}(v)$,
  and rooted subtrees $\{v\} \cup \mathrm{CHILD}(v)$.
- `Papers.arxiv_2206_04857.sum_subtree_net_flow`,
  `Papers.arxiv_2206_04857.sum_nonRoot_net_flow`:
  telescoping net-flow identities over subtrees of $G_h$.

## Source correspondence

- `main.tex:227-260`, `main.tex:292`, `main.tex:487`, `main.tex:510-513` (`arXiv:2206.04857v2`):
  input tree $G_h = (V, E)$, vertex sets $B$ and $L$, children $\ell(v), r(v)$, parent $a(v)$,
  paths $V(P_{1,v})$ and $P_v$, and descendant set $\mathrm{CHILD}(v)$.
- `main.tex:1086-1136`:
  net-flow conservation identities over vertices and subtrees of $G_h$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_04857

section TreeTopology

/-- The $1$-indexed vertex set $V = \{1, \dots, 2^{h+1} - 1\}$ of $G_h$. -/
def vertexSet (h : ℕ) : Finset ℕ := Finset.Ico 1 (2 ^ (h + 1))

/-- The branching vertex set $B = \{1, \dots, 2^h - 1\}$ of $G_h$. -/
def branchSet (h : ℕ) : Finset ℕ := Finset.Ico 1 (2 ^ h)

/-- The leaf vertex set $L = \{2^h, \dots, 2^{h+1} - 1\}$ of $G_h$. -/
def leafSet (h : ℕ) : Finset ℕ := Finset.Ico (2 ^ h) (2 ^ (h + 1))

/-- The non-root vertex set $V \setminus \{1\} = \{2, \dots, 2^{h+1} - 1\}$ of $G_h$. -/
def nonRootSet (h : ℕ) : Finset ℕ := Finset.Ico 2 (2 ^ (h + 1))

/-- Left child index $\ell(v) = 2v$ in $1$-indexed heap numbering. -/
def leftChild (v : ℕ) : ℕ := 2 * v

/-- Right child index $r(v) = 2v + 1$ in $1$-indexed heap numbering. -/
def rightChild (v : ℕ) : ℕ := 2 * v + 1

/-- Parent index $a(v) = \lfloor v / 2 \rfloor$ in $1$-indexed heap numbering. -/
def parent (v : ℕ) : ℕ := v / 2

/-- Directed tree arc predicate $(u, v) \in A(G_h)$ (`u ∈ B` and `v` is a child of `u`). -/
def isTreeArc (h u v : ℕ) : Prop :=
  u ∈ branchSet h ∧ (v = leftChild u ∨ v = rightChild u)

/-- Unique $1,v$-path vertex set $V(P_{1,v})$ (empty for $v = 0$). -/
def pathToRoot (v : ℕ) : Finset ℕ :=
  if v = 0 then ∅
  else if v = 1 then {1}
  else insert v (pathToRoot (v / 2))
termination_by v

/-- Non-root vertices $P_v = V(P_{1,v}) \setminus \{1\}$ on the $1,v$-path. -/
def nonRootPath (v : ℕ) : Finset ℕ := (pathToRoot v).erase 1

/-- Strict descendant set $\mathrm{CHILD}(v) = \{u \in V : v < u \land v \in V(P_{1,u})\}$. -/
def descendants (h v : ℕ) : Finset ℕ :=
  (vertexSet h).filter fun u ↦ v < u ∧ v ∈ pathToRoot u

/-- Rooted subtree $\{v\} \cup \mathrm{CHILD}(v)$ inside $V$ when $v \in V$. -/
def subtree (h v : ℕ) : Finset ℕ :=
  (vertexSet h).filter fun u ↦ v ∈ pathToRoot u

lemma vertexSet_def (h : ℕ) : vertexSet h = Finset.Ico 1 (2 ^ (h + 1)) := by rfl
lemma branchSet_def (h : ℕ) : branchSet h = Finset.Ico 1 (2 ^ h) := by rfl
lemma leafSet_def (h : ℕ) : leafSet h = Finset.Ico (2 ^ h) (2 ^ (h + 1)) := by rfl
lemma nonRootSet_def (h : ℕ) : nonRootSet h = Finset.Ico 2 (2 ^ (h + 1)) := by rfl
lemma leftChild_def : leftChild = fun v ↦ 2 * v := by rfl
lemma rightChild_def : rightChild = fun v ↦ 2 * v + 1 := by rfl
lemma parent_def : parent = fun v ↦ v / 2 := by rfl
lemma isTreeArc_def (h u v : ℕ) :
    isTreeArc h u v = (u ∈ branchSet h ∧ (v = leftChild u ∨ v = rightChild u)) := by rfl
lemma nonRootPath_def (v : ℕ) : nonRootPath v = (pathToRoot v).erase 1 := by rfl
lemma descendants_def (h v : ℕ) :
    descendants h v = (vertexSet h).filter fun u ↦ v < u ∧ v ∈ pathToRoot u := by rfl
lemma subtree_def (h v : ℕ) :
    subtree h v = (vertexSet h).filter fun u ↦ v ∈ pathToRoot u := by rfl

@[simp, grind =]
lemma mem_vertexSet {h v : ℕ} : v ∈ vertexSet h ↔ 1 ≤ v ∧ v < 2 ^ (h + 1) := by
  rw [vertexSet_def, Finset.mem_Ico]

@[simp, grind =]
lemma mem_branchSet {h v : ℕ} : v ∈ branchSet h ↔ 1 ≤ v ∧ v < 2 ^ h := by
  rw [branchSet_def, Finset.mem_Ico]

@[simp, grind =]
lemma mem_leafSet {h v : ℕ} : v ∈ leafSet h ↔ 2 ^ h ≤ v ∧ v < 2 ^ (h + 1) := by
  rw [leafSet_def, Finset.mem_Ico]

@[simp, grind =]
lemma mem_nonRootSet {h v : ℕ} : v ∈ nonRootSet h ↔ 2 ≤ v ∧ v < 2 ^ (h + 1) := by
  rw [nonRootSet_def, Finset.mem_Ico]

@[simp, grind =]
lemma leftChild_apply (v : ℕ) : leftChild v = 2 * v := by rfl

@[simp, grind =]
lemma rightChild_apply (v : ℕ) : rightChild v = 2 * v + 1 := by rfl

@[simp, grind =]
lemma parent_apply (v : ℕ) : parent v = v / 2 := by rfl

@[simp, grind =]
lemma isTreeArc_iff {h u v : ℕ} :
    isTreeArc h u v ↔ u ∈ branchSet h ∧ (v = leftChild u ∨ v = rightChild u) := by
  rw [isTreeArc_def]

@[simp, grind =]
lemma mem_nonRootPath {v c : ℕ} : c ∈ nonRootPath v ↔ c ∈ pathToRoot v ∧ c ≠ 1 := by
  rw [nonRootPath_def, Finset.mem_erase, and_comm]

@[simp, grind =]
lemma mem_descendants {h v u : ℕ} :
    u ∈ descendants h v ↔ u ∈ vertexSet h ∧ v < u ∧ v ∈ pathToRoot u := by
  simp [descendants_def, and_assoc]

@[simp, grind =]
lemma mem_subtree {h v u : ℕ} :
    u ∈ subtree h v ↔ u ∈ vertexSet h ∧ v ∈ pathToRoot u := by
  rw [subtree_def, Finset.mem_filter]

lemma vertexSet_eq_map_allTreeNodes (h : ℕ) :
    vertexSet h = (BinaryDecisionTree.allTreeNodes h).map (addLeftEmbedding 1) := by
  ext v
  simp only [mem_vertexSet, Finset.mem_map, BinaryDecisionTree.mem_allTreeNodes,
    addLeftEmbedding_apply]
  constructor
  · intro ⟨hv1, hv2⟩
    refine ⟨v - 1, ?_, by omega⟩
    have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨t, ht, rfl⟩
    have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega

lemma branchSet_eq_map_branchNodes (h : ℕ) :
    branchSet h = (BinaryDecisionTree.branchNodes h).map (addLeftEmbedding 1) := by
  ext v
  simp only [mem_branchSet, Finset.mem_map, BinaryDecisionTree.mem_branchNodes,
    addLeftEmbedding_apply]
  constructor
  · intro ⟨hv1, hv2⟩
    refine ⟨v - 1, ?_, by omega⟩
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  · rintro ⟨t, ht, rfl⟩
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega

lemma leafSet_eq_map_leafNodes (h : ℕ) :
    leafSet h = (BinaryDecisionTree.leafNodes h).map (addLeftEmbedding 1) := by
  ext v
  simp only [mem_leafSet, Finset.mem_map, BinaryDecisionTree.mem_leafNodes,
    addLeftEmbedding_apply]
  constructor
  · intro ⟨hv1, hv2⟩
    refine ⟨v - 1, ?_, by omega⟩
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega

@[simp]
lemma card_vertexSet (h : ℕ) : (vertexSet h).card = 2 ^ (h + 1) - 1 := by
  rw [vertexSet_eq_map_allTreeNodes, Finset.card_map, BinaryDecisionTree.card_allTreeNodes]

@[simp]
lemma card_branchSet (h : ℕ) : (branchSet h).card = 2 ^ h - 1 := by
  rw [branchSet_eq_map_branchNodes, Finset.card_map, BinaryDecisionTree.card_branchNodes]

@[simp]
lemma card_leafSet (h : ℕ) : (leafSet h).card = 2 ^ h := by
  rw [leafSet_eq_map_leafNodes, Finset.card_map, BinaryDecisionTree.card_leafNodes]

@[simp]
lemma card_nonRootSet (h : ℕ) : (nonRootSet h).card = 2 ^ (h + 1) - 2 := by
  rw [nonRootSet_def, Nat.card_Ico]

lemma one_mem_vertexSet (h : ℕ) : 1 ∈ vertexSet h := by
  rw [mem_vertexSet]
  have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rw [pow_succ]
  omega

lemma one_mem_branchSet {h : ℕ} (hh : 1 ≤ h) : 1 ∈ branchSet h := by
  rw [mem_branchSet]
  have : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  omega

lemma disjoint_branchSet_leafSet (h : ℕ) : Disjoint (branchSet h) (leafSet h) := by
  rw [Finset.disjoint_left]
  intro v hvB hvL
  rw [mem_branchSet] at hvB
  rw [mem_leafSet] at hvL
  omega

lemma branchSet_union_leafSet (h : ℕ) : branchSet h ∪ leafSet h = vertexSet h := by
  ext v
  simp only [Finset.mem_union, mem_branchSet, mem_leafSet, mem_vertexSet, pow_succ]
  omega

lemma branchSet_subset_vertexSet (h : ℕ) : branchSet h ⊆ vertexSet h := by
  rw [← branchSet_union_leafSet h]
  exact Finset.subset_union_left

lemma leafSet_subset_vertexSet (h : ℕ) : leafSet h ⊆ vertexSet h := by
  rw [← branchSet_union_leafSet h]
  exact Finset.subset_union_right

lemma nonRootSet_subset_vertexSet (h : ℕ) : nonRootSet h ⊆ vertexSet h := by
  intro v hv
  rw [mem_nonRootSet] at hv
  rw [mem_vertexSet]
  omega

lemma insert_one_nonRootSet (h : ℕ) : insert 1 (nonRootSet h) = vertexSet h := by
  ext v
  simp only [Finset.mem_insert, mem_nonRootSet, mem_vertexSet]
  have : 2 ≤ 2 ^ (h + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  omega

lemma one_notMem_nonRootSet (h : ℕ) : 1 ∉ nonRootSet h := by
  rw [mem_nonRootSet]
  omega

@[grind =]
lemma parent_leftChild (v : ℕ) : parent (leftChild v) = v := by
  simp only [parent_apply, leftChild_apply]
  omega

@[grind =]
lemma parent_rightChild (v : ℕ) : parent (rightChild v) = v := by
  simp only [parent_apply, rightChild_apply]
  omega

lemma leftChild_ne_rightChild (u v : ℕ) : leftChild u ≠ rightChild v := by
  simp only [leftChild_apply, rightChild_apply]
  omega

lemma leftChild_mem_nonRootSet {h v : ℕ} (hv : v ∈ branchSet h) :
    leftChild v ∈ nonRootSet h := by
  rw [mem_branchSet] at hv
  rw [mem_nonRootSet, leftChild_apply, pow_succ]
  omega

lemma rightChild_mem_nonRootSet {h v : ℕ} (hv : v ∈ branchSet h) :
    rightChild v ∈ nonRootSet h := by
  rw [mem_branchSet] at hv
  rw [mem_nonRootSet, rightChild_apply, pow_succ]
  omega

lemma leftChild_mem_vertexSet {h v : ℕ} (hv : v ∈ branchSet h) :
    leftChild v ∈ vertexSet h :=
  nonRootSet_subset_vertexSet h (leftChild_mem_nonRootSet hv)

lemma rightChild_mem_vertexSet {h v : ℕ} (hv : v ∈ branchSet h) :
    rightChild v ∈ vertexSet h :=
  nonRootSet_subset_vertexSet h (rightChild_mem_nonRootSet hv)

lemma parent_mem_branchSet {h v : ℕ} (hv : v ∈ nonRootSet h) :
    parent v ∈ branchSet h := by
  rw [mem_nonRootSet] at hv
  rw [mem_branchSet, parent_apply]
  have := hv.2
  rw [pow_succ] at this
  omega

lemma eq_leftChild_or_rightChild_parent (v : ℕ) :
    v = leftChild (parent v) ∨ v = rightChild (parent v) := by
  simp only [leftChild_apply, rightChild_apply, parent_apply]
  omega

lemma isTreeArc_parent_self {h v : ℕ} (hv : v ∈ nonRootSet h) :
    isTreeArc h (parent v) v :=
  ⟨parent_mem_branchSet hv, eq_leftChild_or_rightChild_parent v⟩

lemma isTreeArc_iff_parent {h u v : ℕ} :
    isTreeArc h u v ↔ v ∈ nonRootSet h ∧ u = parent v := by
  constructor
  · rintro ⟨hu, rfl | rfl⟩
    · exact ⟨leftChild_mem_nonRootSet hu, (parent_leftChild u).symm⟩
    · exact ⟨rightChild_mem_nonRootSet hu, (parent_rightChild u).symm⟩
  · rintro ⟨hv, rfl⟩
    exact isTreeArc_parent_self hv

lemma isTreeArc_leftChild {h u : ℕ} (hu : u ∈ branchSet h) :
    isTreeArc h u (leftChild u) :=
  ⟨hu, Or.inl rfl⟩

lemma isTreeArc_rightChild {h u : ℕ} (hu : u ∈ branchSet h) :
    isTreeArc h u (rightChild u) :=
  ⟨hu, Or.inr rfl⟩

lemma not_isTreeArc_of_leaf {h u w : ℕ} (hu : u ∈ leafSet h) :
    ¬ isTreeArc h u w := by
  intro hArc
  exact Finset.disjoint_left.mp (disjoint_branchSet_leafSet h) hArc.1 hu

@[simp]
lemma pathToRoot_zero : pathToRoot 0 = ∅ := by
  rw [pathToRoot]
  simp

@[simp]
lemma pathToRoot_one : pathToRoot 1 = {1} := by
  rw [pathToRoot]
  simp

lemma pathToRoot_of_one_lt {v : ℕ} (hv : 1 < v) :
    pathToRoot v = insert v (pathToRoot (v / 2)) := by
  conv_lhs => rw [pathToRoot]
  have hv0 : v ≠ 0 := by omega
  have hv1 : v ≠ 1 := by omega
  simp [hv0, hv1]

lemma pathToRoot_leftChild {v : ℕ} (hv : 1 ≤ v) :
    pathToRoot (leftChild v) = insert (leftChild v) (pathToRoot v) := by
  rw [leftChild_apply, pathToRoot_of_one_lt (by omega)]
  have hdiv : (2 * v) / 2 = v := by omega
  rw [hdiv]

lemma pathToRoot_rightChild {v : ℕ} (hv : 1 ≤ v) :
    pathToRoot (rightChild v) = insert (rightChild v) (pathToRoot v) := by
  rw [rightChild_apply, pathToRoot_of_one_lt (by omega)]
  have hdiv : (2 * v + 1) / 2 = v := by omega
  rw [hdiv]

lemma mem_pathToRoot_le {v c : ℕ} (hc : c ∈ pathToRoot v) : 1 ≤ c ∧ c ≤ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases le_or_gt v 1 with hv | hv
    · have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · simp at hc
      · simp only [pathToRoot_one, Finset.mem_singleton] at hc
        subst hc
        omega
    · rw [pathToRoot_of_one_lt hv, Finset.mem_insert] at hc
      rcases hc with rfl | hc'
      · omega
      · have := ih (v / 2) (by omega) hc'
        omega

lemma self_mem_pathToRoot {v : ℕ} (hv : 1 ≤ v) : v ∈ pathToRoot v := by
  rcases eq_or_lt_of_le hv with rfl | hv1
  · simp
  · rw [pathToRoot_of_one_lt hv1]
    exact Finset.mem_insert_self v _

lemma one_mem_pathToRoot {v : ℕ} (hv : 1 ≤ v) : 1 ∈ pathToRoot v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases eq_or_lt_of_le hv with rfl | hv1
    · simp
    · rw [pathToRoot_of_one_lt hv1, Finset.mem_insert]
      exact Or.inr (ih (v / 2) (by omega) (by omega))

lemma pathToRoot_trans {c v u : ℕ} (hcv : c ∈ pathToRoot v) (hvu : v ∈ pathToRoot u) :
    c ∈ pathToRoot u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases le_or_gt u 1 with hu | hu
    · have : u = 0 ∨ u = 1 := by omega
      rcases this with rfl | rfl
      · simp at hvu
      · simp only [pathToRoot_one, Finset.mem_singleton] at hvu
        subst hvu
        exact hcv
    · rw [pathToRoot_of_one_lt hu, Finset.mem_insert] at hvu
      rcases hvu with rfl | hvu'
      · exact hcv
      · rw [pathToRoot_of_one_lt hu, Finset.mem_insert]
        exact Or.inr (ih (u / 2) (by omega) hvu')

lemma pathToRoot_subset_vertexSet {h v : ℕ} (hv : v ∈ vertexSet h) :
    pathToRoot v ⊆ vertexSet h := by
  intro c hc
  have h1 := mem_pathToRoot_le hc
  rw [mem_vertexSet] at hv ⊢
  omega

lemma mem_pathToRoot_of_child {v u : ℕ} (hv : 1 ≤ v) (hvu : v ∈ pathToRoot u) :
    v = u ∨ leftChild v ∈ pathToRoot u ∨ rightChild v ∈ pathToRoot u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases eq_or_lt_of_le (mem_pathToRoot_le hvu).2 with rfl | hlt
    · exact Or.inl rfl
    · have hu1 : 1 < u := by omega
      rw [pathToRoot_of_one_lt hu1, Finset.mem_insert] at hvu
      have hsub := hvu.resolve_left (by omega)
      rcases ih (u / 2) (by omega) hsub with hEq | hL | hR
      · rcases Nat.mod_two_eq_zero_or_one u with heven | hodd
        · have hL' : leftChild v = u := by
            rw [leftChild_apply, hEq]
            omega
          refine Or.inr (Or.inl ?_)
          rw [hL']
          exact self_mem_pathToRoot (by omega)
        · have hR' : rightChild v = u := by
            rw [rightChild_apply, hEq]
            omega
          refine Or.inr (Or.inr ?_)
          rw [hR']
          exact self_mem_pathToRoot (by omega)
      · exact Or.inr (Or.inl (pathToRoot_trans hL (by
          rw [pathToRoot_of_one_lt hu1]
          exact Finset.mem_insert_of_mem (self_mem_pathToRoot (by omega)))))
      · exact Or.inr (Or.inr (pathToRoot_trans hR (by
          rw [pathToRoot_of_one_lt hu1]
          exact Finset.mem_insert_of_mem (self_mem_pathToRoot (by omega)))))

@[simp]
lemma nonRootPath_one : nonRootPath 1 = ∅ := by
  simp [nonRootPath_def]

lemma nonRootPath_of_one_lt {v : ℕ} (hv : 1 < v) :
    nonRootPath v = insert v (nonRootPath (v / 2)) := by
  rw [nonRootPath_def, pathToRoot_of_one_lt hv, Finset.erase_insert_of_ne (by omega),
    nonRootPath_def]

lemma self_mem_nonRootPath {v : ℕ} (hv : 1 < v) : v ∈ nonRootPath v := by
  rw [mem_nonRootPath]
  exact ⟨self_mem_pathToRoot (by omega), by omega⟩

lemma nonRootPath_subset_nonRootSet {h v : ℕ} (hv : v ∈ nonRootSet h) :
    nonRootPath v ⊆ nonRootSet h := by
  intro c hc
  rw [mem_nonRootPath] at hc
  have hcV := pathToRoot_subset_vertexSet (nonRootSet_subset_vertexSet h hv) hc.1
  rw [mem_vertexSet] at hcV
  rw [mem_nonRootSet]
  omega

lemma mem_subtree_self {h v : ℕ} (hv : v ∈ vertexSet h) : v ∈ subtree h v := by
  rw [mem_subtree]
  exact ⟨hv, self_mem_pathToRoot (mem_vertexSet.mp hv).1⟩

lemma subtree_eq_insert_descendants {h v : ℕ} (hv : v ∈ vertexSet h) :
    subtree h v = insert v (descendants h v) := by
  ext u
  simp only [Finset.mem_insert, mem_subtree, mem_descendants]
  constructor
  · rintro ⟨hu, hvu⟩
    rcases eq_or_lt_of_le (mem_pathToRoot_le hvu).2 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hu, hlt, hvu⟩
  · rintro (rfl | ⟨hu, _, hvu⟩)
    · exact ⟨hv, self_mem_pathToRoot (mem_vertexSet.mp hv).1⟩
    · exact ⟨hu, hvu⟩

lemma self_notMem_descendants (h v : ℕ) : v ∉ descendants h v := by
  simp [mem_descendants]

lemma descendants_subset_subtree (h v : ℕ) : descendants h v ⊆ subtree h v := by
  intro u hu
  rw [mem_descendants] at hu
  rw [mem_subtree]
  exact ⟨hu.1, hu.2.2⟩

lemma subtree_subset_of_mem_path {h c v : ℕ} (hc : c ∈ pathToRoot v) :
    subtree h v ⊆ subtree h c := by
  intro u hu
  rw [mem_subtree] at hu ⊢
  exact ⟨hu.1, pathToRoot_trans hc hu.2⟩

lemma subtree_subset_descendants_of_lt {h c v : ℕ} (hlt : c < v) (hc : c ∈ pathToRoot v) :
    subtree h v ⊆ descendants h c := by
  intro u hu
  rw [mem_subtree] at hu
  rw [mem_descendants]
  have hvu := (mem_pathToRoot_le hu.2).2
  exact ⟨hu.1, lt_of_lt_of_le hlt hvu, pathToRoot_trans hc hu.2⟩

lemma disjoint_subtree_left_right (h v : ℕ) :
    Disjoint (subtree h (leftChild v)) (subtree h (rightChild v)) := by
  rw [Finset.disjoint_left]
  intro u huL huR
  have hL := (mem_subtree.mp huL).2
  have hR := (mem_subtree.mp huR).2
  clear huL huR
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases le_or_gt u 1 with hu | hu
    · have : u = 0 ∨ u = 1 := by omega
      rcases this with rfl | rfl
      · simp at hL
      · simp only [pathToRoot_one, Finset.mem_singleton, leftChild_apply] at hL
        omega
    · rw [pathToRoot_of_one_lt hu, Finset.mem_insert] at hL hR
      rcases hL with hEqL | hSubL <;> rcases hR with hEqR | hSubR
      · exact leftChild_ne_rightChild v v (hEqL.trans hEqR.symm)
      · have := (mem_pathToRoot_le hSubR).2
        simp only [leftChild_apply, rightChild_apply] at hEqL this
        omega
      · have := (mem_pathToRoot_le hSubL).2
        simp only [leftChild_apply, rightChild_apply] at hEqR this
        omega
      · exact ih (u / 2) (by omega) hSubL hSubR

lemma descendants_branch {h v : ℕ} (hv : v ∈ branchSet h) :
    descendants h v = subtree h (leftChild v) ∪ subtree h (rightChild v) := by
  have hv1 : 1 ≤ v := (mem_branchSet.mp hv).1
  ext u
  simp only [mem_descendants, Finset.mem_union, mem_subtree]
  constructor
  · rintro ⟨hu, hlt, hvu⟩
    rcases mem_pathToRoot_of_child hv1 hvu with rfl | hL | hR
    · omega
    · exact Or.inl ⟨hu, hL⟩
    · exact Or.inr ⟨hu, hR⟩
  · rintro (⟨hu, hL⟩ | ⟨hu, hR⟩)
    · have hvu : v ∈ pathToRoot u :=
        pathToRoot_trans (by rw [pathToRoot_leftChild hv1]; simp [self_mem_pathToRoot hv1]) hL
      have := (mem_pathToRoot_le hL).2
      simp only [leftChild_apply] at this
      exact ⟨hu, by omega, hvu⟩
    · have hvu : v ∈ pathToRoot u :=
        pathToRoot_trans (by rw [pathToRoot_rightChild hv1]; simp [self_mem_pathToRoot hv1]) hR
      have := (mem_pathToRoot_le hR).2
      simp only [rightChild_apply] at this
      exact ⟨hu, by omega, hvu⟩

lemma descendants_leaf {h v : ℕ} (hv : v ∈ leafSet h) : descendants h v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_descendants] at hu
  have hv1 : 1 ≤ v := by
    rw [mem_leafSet] at hv
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  rcases mem_pathToRoot_of_child hv1 hu.2.2 with rfl | hL | hR
  · omega
  · have h1 := (mem_pathToRoot_le hL).2
    have h2 := (mem_vertexSet.mp hu.1).2
    rw [mem_leafSet] at hv
    rw [pow_succ] at h2
    simp only [leftChild_apply] at h1
    omega
  · have h1 := (mem_pathToRoot_le hR).2
    have h2 := (mem_vertexSet.mp hu.1).2
    rw [mem_leafSet] at hv
    rw [pow_succ] at h2
    simp only [rightChild_apply] at h1
    omega

lemma subtree_branch {h v : ℕ} (hv : v ∈ branchSet h) :
    subtree h v = insert v (subtree h (leftChild v) ∪ subtree h (rightChild v)) := by
  rw [subtree_eq_insert_descendants (branchSet_subset_vertexSet h hv), descendants_branch hv]

lemma subtree_leaf {h v : ℕ} (hv : v ∈ leafSet h) : subtree h v = {v} := by
  rw [subtree_eq_insert_descendants (leafSet_subset_vertexSet h hv), descendants_leaf hv]
  simp

lemma subtree_one (h : ℕ) : subtree h 1 = vertexSet h := by
  ext u
  simp only [mem_subtree, mem_vertexSet, and_iff_left_iff_imp]
  intro hu
  exact one_mem_pathToRoot hu.1

lemma subtree_root_decomp (h : ℕ) :
    vertexSet h = insert 1 (subtree h (leftChild 1) ∪ subtree h (rightChild 1)) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · ext u
    simp only [mem_vertexSet, Finset.mem_insert, Finset.mem_union, mem_subtree]
    constructor
    · intro ⟨hu1, hu2⟩
      exact Or.inl (by omega)
    · rintro (rfl | ⟨⟨_, hu⟩, hpath⟩ | ⟨⟨_, hu⟩, hpath⟩)
      · omega
      · have := (mem_pathToRoot_le hpath).2
        simp only [leftChild_apply] at this
        omega
      · have := (mem_pathToRoot_le hpath).2
        simp only [rightChild_apply] at this
        omega
  · rw [← subtree_one h, subtree_branch (one_mem_branchSet hh)]

/-- Telescoping flow identity on any subtree rooted at `v ∈ vertexSet h`. -/
theorem sum_subtree_net_flow (h : ℕ) (g : ℕ → ℕ → ℝ) {v : ℕ} (hv : v ∈ vertexSet h) :
    ∑ u ∈ subtree h v,
      (g (parent u) u - if u ∈ branchSet h then g u (leftChild u) + g u (rightChild u) else 0) =
      g (parent v) v := by
  have hpow : ∃ k, 2 ^ (h + 1) - v = k := ⟨_, rfl⟩
  rcases hpow with ⟨k, hk⟩
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [← branchSet_union_leafSet h, Finset.mem_union] at hv
    rcases hv with hvB | hvL
    · have hvV := branchSet_subset_vertexSet h hvB
      have hvL := leftChild_mem_vertexSet hvB
      have hvR := rightChild_mem_vertexSet hvB
      have hkL : 2 ^ (h + 1) - leftChild v < k := by
        rw [← hk, leftChild_apply]
        have := (mem_branchSet.mp hvB).1
        have := (mem_vertexSet.mp hvV).2
        omega
      have hkR : 2 ^ (h + 1) - rightChild v < k := by
        rw [← hk, rightChild_apply]
        have := (mem_branchSet.mp hvB).1
        have := (mem_vertexSet.mp hvV).2
        omega
      have ihL := ih _ hkL hvL rfl
      have ihR := ih _ hkR hvR rfl
      have hvNotLR : v ∉ subtree h (leftChild v) ∪ subtree h (rightChild v) := by
        rw [← descendants_branch hvB]
        exact self_notMem_descendants h v
      rw [subtree_branch hvB, Finset.sum_insert hvNotLR,
        Finset.sum_union (disjoint_subtree_left_right h v), ihL, ihR,
        ite_eq_left_iff.mpr (fun hneg ↦ (hneg hvB).elim)]
      simp only [parent_leftChild, parent_rightChild]
      ring
    · have hvNotB : v ∉ branchSet h :=
        Finset.disjoint_right.mp (disjoint_branchSet_leafSet h) hvL
      rw [subtree_leaf hvL, Finset.sum_singleton,
        ite_eq_right_iff.mpr (fun hpos ↦ (hvNotB hpos).elim), sub_zero]

/-- Telescoping net-flow identity over non-root vertices of `G_h`. -/
theorem sum_nonRoot_net_flow {h : ℕ} (hh : 1 ≤ h) (g : ℕ → ℕ → ℝ) :
    ∑ u ∈ nonRootSet h,
      (g (parent u) u - if u ∈ branchSet h then g u (leftChild u) + g u (rightChild u) else 0) =
      g 1 (leftChild 1) + g 1 (rightChild 1) := by
  have h1B : 1 ∈ branchSet h := one_mem_branchSet hh
  have hL : leftChild 1 ∈ vertexSet h := leftChild_mem_vertexSet h1B
  have hR : rightChild 1 ∈ vertexSet h := rightChild_mem_vertexSet h1B
  have hPart : nonRootSet h = subtree h (leftChild 1) ∪ subtree h (rightChild 1) := by
    rw [← descendants_branch h1B]
    ext u
    simp only [mem_nonRootSet, mem_descendants, mem_vertexSet]
    constructor
    · intro ⟨hu2, huMax⟩
      exact ⟨⟨by omega, huMax⟩, by omega, one_mem_pathToRoot (by omega)⟩
    · rintro ⟨⟨_, huMax⟩, hu1, _⟩
      exact ⟨by omega, huMax⟩
  rw [hPart, Finset.sum_union (disjoint_subtree_left_right h 1),
    sum_subtree_net_flow h g hL, sum_subtree_net_flow h g hR]
  simp only [parent_leftChild, parent_rightChild]

end TreeTopology

end Papers.arxiv_2206_04857
