module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Kyrillidis, Moshe Y. Vardi,
   Zhiwei Zhang, "DPMS: An ADD-Based Symbolic Approach for Generalized MaxSAT Solving",
   arXiv:2205.03747 (v1), https://arxiv.org/abs/2205.03747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03747.Preliminaries
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Pairwise

/-!
# Project-Join Trees and Valuation Correctness for DPMS

Formalization of early optimization, project-join trees, graded project-join trees, subtree
clause and variable partitions, node valuations, and correctness for MaxSAT, Min-MaxSAT, and
Max-MinSAT from Kyrillidis, Vardi, and Zhang (`arXiv:2205.03747v1`), together with canonical
star and two-level tree constructions.

## Main declarations
- `early_maximization`, `early_minimization`, `early_maximization_set`, `early_minimization_set`,
  `pbElimMaxSet_sum`, `pbElimMinMaxSet_sum`, `pbElimMaxMinSet_sum`
- `nodeChildren`, `treeLeaves`, `treeInternalNodes`, `treeInduction`, `ProjectJoinTree`,
  `IsProjectJoinTree`, `subtreeClauses`, `subtreeElimVars`
- `nodeValuation`, `nodeValuation_eq_elimMaxSet`, `root_nodeValuation_eval_false_eq_maxSATVal`
- `IsGradedProjectJoinTree`, `gradedNodeValuation`, `gradedNodeValuation_eq_elimMinMaxSet`,
  `root_gradedNodeValuation_eq_minMaxSATVal`, `gradedMaxMinNodeValuation`,
  `root_gradedMaxMinNodeValuation_eq_maxMinSATVal`
- `starProjectJoinTree`, `isProjectJoinTree_starProjectJoinTree`, `twoLevelGradedTree`,
  `isGradedProjectJoinTree_twoLevelGradedTree`

## Source correspondence
- Section 4.1 (`prop:earlyMaximization`, `defn:valuation`, `theo:correctness`): early
  optimization for `max` and `min`, project-join trees, subtree variable/clause partitions, node
  valuations, and MaxSAT correctness.
- Section 4.3: graded project-join trees and correctness for Min-MaxSAT and Max-MinSAT.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

/-! ### Early Optimization -/

section EarlyOptimization

variable {V : Type*} [DecidableEq V]

/-- Early maximization: `pbElimMax x (F + G) = pbElimMax x F + G` when `x` is irrelevant. -/
theorem early_maximization {x : V} {F G : PbFun V} (h : IsIrrelevant x G) :
    pbElimMax x (F + G) = pbElimMax x F + G := by
  ext b; simp [pbElimMax_apply, h.update_eq, max_add_add_right]

/-- Early minimization: `pbElimMin x (F + G) = pbElimMin x F + G` when `x` is irrelevant. -/
theorem early_minimization {x : V} {F G : PbFun V} (h : IsIrrelevant x G) :
    pbElimMin x (F + G) = pbElimMin x F + G := by
  ext b; simp [pbElimMin_apply, h.update_eq, min_add_add_right]

/-- Set-based early maximization: `pbElimMaxSet S (F + G) = pbElimMaxSet S F + G` if `S` is
irrelevant to `G`. -/
theorem early_maximization_set {S : Finset V} {F G : PbFun V} (h : ∀ x ∈ S, IsIrrelevant x G) :
    pbElimMaxSet S (F + G) = pbElimMaxSet S F + G := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    rw [pbElimMaxSet_insert, pbElimMaxSet_insert, ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy),
      early_maximization (h x (Finset.mem_insert_self x S))]

/-- Set-based early minimization: `pbElimMinSet S (F + G) = pbElimMinSet S F + G` if `S` is
irrelevant to `G`. -/
theorem early_minimization_set {S : Finset V} {F G : PbFun V} (h : ∀ x ∈ S, IsIrrelevant x G) :
    pbElimMinSet S (F + G) = pbElimMinSet S F + G := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    rw [pbElimMinSet_insert, pbElimMinSet_insert, ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy),
      early_minimization (h x (Finset.mem_insert_self x S))]

private lemma isIrrelevant_finset_sum {ι : Type*} (s : Finset ι) (F : ι → PbFun V) {x : V}
    (h : ∀ i ∈ s, IsIrrelevant x (F i)) : IsIrrelevant x (∑ i ∈ s, F i) := by
  rw [show (∑ i ∈ s, F i) = fun b ↦ ∑ i ∈ s, F i b from funext fun b ↦ Finset.sum_apply b s F]
  exact IsIrrelevant.sum s F h

private lemma pbElimOpSet_sum {ι : Type*} (opX opY : Finset V → PbFun V → PbFun V)
    (hopX0 : ∀ F, opX ∅ F = F) (hopY0 : ∀ F, opY ∅ F = F)
    (hopXu : ∀ S₁ S₂ F, opX (S₁ ∪ S₂) F = opX S₁ (opX S₂ F))
    (hopYu : ∀ S₁ S₂ F, opY (S₁ ∪ S₂) F = opY S₁ (opY S₂ F))
    (hopXe : ∀ S F G, (∀ x ∈ S, IsIrrelevant x G) → opX S (F + G) = opX S F + G)
    (hopYe : ∀ S F G, (∀ x ∈ S, IsIrrelevant x G) → opY S (F + G) = opY S F + G)
    (hopXi : ∀ S x F, IsIrrelevant x F → IsIrrelevant x (opX S F))
    (hopYi : ∀ S x F, IsIrrelevant x F → IsIrrelevant x (opY S F))
    (s : Finset ι) (PX PY : ι → Finset V) (F : ι → PbFun V)
    (hirr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ PX i ∪ PY i, IsIrrelevant x (F j)) :
    ∑ i ∈ s, opX (PX i) (opY (PY i) (F i)) =
      opX (s.biUnion PX) (opY (s.biUnion PY) (∑ i ∈ s, F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hopX0, hopY0]
  | @insert i s hi ih =>
    have hij : ∀ j ∈ s, i ≠ j := fun j hj ↦ (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sum_insert hi, ih fun a ha b hb hab x hx ↦ hirr a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) hab x hx, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.sum_insert hi, hopXu, hopYu]
    have h1 : opY (s.biUnion PY) (F i + ∑ j ∈ s, F j) =
        F i + opY (s.biUnion PY) (∑ j ∈ s, F j) := by
      rw [add_comm, hopYe _ _ _ fun y hy ↦ ?_, add_comm]
      rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
      exact hirr j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s) (hij j hj).symm
        y (Finset.mem_union_right _ hyj)
    have h2 : opY (PY i) (F i + opY (s.biUnion PY) (∑ j ∈ s, F j)) =
        opY (PY i) (F i) + opY (s.biUnion PY) (∑ j ∈ s, F j) :=
      hopYe _ _ _ fun y hy ↦ hopYi (s.biUnion PY) y _ (isIrrelevant_finset_sum s F fun j hj ↦
        hirr i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (hij j hj) y
          (Finset.mem_union_right _ hy))
    have h3 : opX (s.biUnion PX) (opY (PY i) (F i) + opY (s.biUnion PY) (∑ j ∈ s, F j)) =
        opY (PY i) (F i) + opX (s.biUnion PX) (opY (s.biUnion PY) (∑ j ∈ s, F j)) := by
      rw [add_comm, hopXe _ _ _ fun x hx ↦ ?_, add_comm]
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      exact hopYi (PY i) x _ (hirr j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s)
        (hij j hj).symm x (Finset.mem_union_left _ hxj))
    rw [h1, h2, h3, hopXe _ _ _ fun x hx ↦ hopXi (s.biUnion PX) x _ (hopYi (s.biUnion PY) x _
      (isIrrelevant_finset_sum s F fun j hj ↦ hirr i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) (hij j hj) x (Finset.mem_union_left _ hx))), add_comm]

/-- Maximization over finite sums when `P i` is irrelevant to all `F j` (`i ≠ j`). -/
theorem pbElimMaxSet_sum {ι : Type*} (s : Finset ι) (P : ι → Finset V) (F : ι → PbFun V)
    (hirr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ P i, IsIrrelevant x (F j)) :
    ∑ i ∈ s, pbElimMaxSet (P i) (F i) = pbElimMaxSet (s.biUnion P) (∑ i ∈ s, F i) := by
  simpa using pbElimOpSet_sum pbElimMaxSet (fun _ F ↦ F) pbElimMaxSet_empty (fun _ ↦ rfl)
    pbElimMaxSet_union (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ early_maximization_set)
    (fun _ _ _ _ ↦ rfl) (fun S _ _ h ↦ h.elimMaxSet S) (fun _ _ _ h ↦ h) s P (fun _ ↦ ∅) F
    (fun i hi j hj hij x hx ↦ hirr i hi j hj hij x (by simpa using hx))

/-- Graded Min-Max over finite sums when `PX i ∪ PY i` is irrelevant to `F j` (`i ≠ j`). -/
theorem pbElimMinMaxSet_sum {ι : Type*} (s : Finset ι) (PX PY : ι → Finset V) (F : ι → PbFun V)
    (hirr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ PX i ∪ PY i, IsIrrelevant x (F j)) :
    ∑ i ∈ s, pbElimMinSet (PX i) (pbElimMaxSet (PY i) (F i)) =
      pbElimMinSet (s.biUnion PX) (pbElimMaxSet (s.biUnion PY) (∑ i ∈ s, F i)) :=
  pbElimOpSet_sum pbElimMinSet pbElimMaxSet pbElimMinSet_empty pbElimMaxSet_empty
    pbElimMinSet_union pbElimMaxSet_union (fun _ _ _ ↦ early_minimization_set)
    (fun _ _ _ ↦ early_maximization_set) (fun S _ _ h ↦ h.elimMinSet S)
    (fun S _ _ h ↦ h.elimMaxSet S) s PX PY F hirr

/-- Graded Max-Min over finite sums when `PX i ∪ PY i` is irrelevant to `F j` (`i ≠ j`). -/
theorem pbElimMaxMinSet_sum {ι : Type*} (s : Finset ι) (PX PY : ι → Finset V) (F : ι → PbFun V)
    (hirr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ PX i ∪ PY i, IsIrrelevant x (F j)) :
    ∑ i ∈ s, pbElimMaxSet (PX i) (pbElimMinSet (PY i) (F i)) =
      pbElimMaxSet (s.biUnion PX) (pbElimMinSet (s.biUnion PY) (∑ i ∈ s, F i)) :=
  pbElimOpSet_sum pbElimMaxSet pbElimMinSet pbElimMaxSet_empty pbElimMinSet_empty
    pbElimMaxSet_union pbElimMinSet_union (fun _ _ _ ↦ early_maximization_set)
    (fun _ _ _ ↦ early_minimization_set) (fun S _ _ h ↦ h.elimMaxSet S)
    (fun S _ _ h ↦ h.elimMinSet S) s PX PY F hirr

end EarlyOptimization

/-! ### Rooted Tree Leaf and Internal Node Partition and Induction -/

section RootedTreePartition

variable {Node : Type*}

/-- Finite set of children of `v` in a finite rooted tree `(T, root)`. -/
noncomputable def nodeChildren (T : SimpleGraph Node) (hT : T.IsTree) (root v : Node)
    [Fintype Node] : Finset Node := by classical exact hT.childrenFinset root v

@[simp, grind =]
theorem mem_nodeChildren_iff (T : SimpleGraph Node) (hT : T.IsTree) (root v u : Node)
    [Fintype Node] : u ∈ nodeChildren T hT root v ↔ hT.IsChild root v u := by
  classical simp [nodeChildren]

theorem nodeChildren_eq_childrenFinset (T : SimpleGraph Node) (hT : T.IsTree) [T.LocallyFinite]
    (root v : Node) [Fintype Node] : nodeChildren T hT root v = hT.childrenFinset root v := by
  ext u; simp

/-- The finite set of leaf vertices of a finite rooted tree `(T, root)`. -/
noncomputable def treeLeaves (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    [Fintype Node] [DecidableEq Node] : Finset Node := by
  classical exact Finset.univ.filter fun v ↦ hT.childrenFinset root v = ∅

/-- The finite set of internal vertices of a finite rooted tree `(T, root)`. -/
noncomputable def treeInternalNodes (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    [Fintype Node] : Finset Node := by
  classical exact Finset.univ.filter fun v ↦ (hT.childrenFinset root v).Nonempty

/-- A vertex belongs to `treeLeaves T hT root` iff it has no children in `(T, root)`. -/
theorem mem_treeLeaves_iff (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    [Fintype Node] [DecidableEq Node] (v : Node) :
    v ∈ treeLeaves T hT root ↔ ∀ u, ¬hT.IsChild root v u := by
  classical simp [treeLeaves, Finset.eq_empty_iff_forall_notMem]

/-- When `[T.LocallyFinite]` is available, a vertex belongs to `treeLeaves T hT root` iff
`hT.childrenFinset root v = ∅`. -/
theorem mem_treeLeaves_iff_childrenFinset (T : SimpleGraph Node) (hT : T.IsTree)
    [T.LocallyFinite] (root : Node) [Fintype Node] [DecidableEq Node] (v : Node) :
    v ∈ treeLeaves T hT root ↔ hT.childrenFinset root v = ∅ := by
  rw [mem_treeLeaves_iff, Finset.eq_empty_iff_forall_notMem]; simp

/-- A vertex belongs to `treeInternalNodes T hT root` iff it has at least one child in
`(T, root)`. -/
theorem mem_treeInternalNodes_iff (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    [Fintype Node] (v : Node) :
    v ∈ treeInternalNodes T hT root ↔ ∃ u, hT.IsChild root v u := by
  classical simp [treeInternalNodes, Finset.Nonempty]

/-- When `[T.LocallyFinite]` is available, a vertex belongs to `treeInternalNodes T hT root` iff
`(hT.childrenFinset root v).Nonempty`. -/
theorem mem_treeInternalNodes_iff_childrenFinset (T : SimpleGraph Node) (hT : T.IsTree)
    [T.LocallyFinite] (root : Node) [Fintype Node] (v : Node) :
    v ∈ treeInternalNodes T hT root ↔ (hT.childrenFinset root v).Nonempty := by
  rw [mem_treeInternalNodes_iff]; simp [Finset.Nonempty]

/-- Leaves and internal nodes of a finite rooted tree are disjoint. -/
theorem disjoint_treeLeaves_treeInternalNodes (T : SimpleGraph Node) (hT : T.IsTree)
    (root : Node) [Fintype Node] [DecidableEq Node] :
    Disjoint (treeLeaves T hT root) (treeInternalNodes T hT root) := by
  rw [Finset.disjoint_left]; intro v hvL hvI
  obtain ⟨u, hu⟩ := (mem_treeInternalNodes_iff T hT root v).mp hvI
  exact (mem_treeLeaves_iff T hT root v).mp hvL u hu

/-- Leaves and internal nodes cover all vertices of a finite rooted tree. -/
theorem treeLeaves_union_treeInternalNodes (T : SimpleGraph Node) (hT : T.IsTree)
    (root : Node) [Fintype Node] [DecidableEq Node] :
    treeLeaves T hT root ∪ treeInternalNodes T hT root = Finset.univ := by
  ext v; simp [mem_treeLeaves_iff, mem_treeInternalNodes_iff, or_iff_not_imp_right]

private lemma mem_treeInternalNodes_of_notMem_treeLeaves {T : SimpleGraph Node} {hT : T.IsTree}
    {root v : Node} [Fintype Node] [DecidableEq Node] (hv : v ∉ treeLeaves T hT root) :
    v ∈ treeInternalNodes T hT root :=
  (Finset.mem_union.mp (treeLeaves_union_treeInternalNodes T hT root ▸
    Finset.mem_univ v)).resolve_left hv

private lemma eq_of_mem_sector_of_mem_treeLeaves {T : SimpleGraph Node} {hT : T.IsTree}
    {root v w : Node} [Fintype Node] [DecidableEq Node]
    (hv : v ∈ treeLeaves T hT root) (hwS : w ∈ hT.sector root v) : w = v := by
  by_contra hne
  obtain ⟨u, hu, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hwS, hne⟩
  exact (mem_treeLeaves_iff T hT root v).mp hv u hu.1

/-- Maximum graph distance from `root` across all vertices of a finite graph `T`. -/
noncomputable def maxRootDist (T : SimpleGraph Node) (root : Node) [Fintype Node] : ℕ :=
  Finset.univ.sup fun w ↦ T.dist root w

/-- Strict decrease of `maxRootDist T root - T.dist root _` along child edges in a rooted tree. -/
theorem maxRootDist_sub_lt_of_isChild {T : SimpleGraph Node} {hT : T.IsTree} {root v u : Node}
    [Fintype Node] (h : hT.IsChild root v u) :
    maxRootDist T root - T.dist root u < maxRootDist T root - T.dist root v := by
  have hlen : T.dist root u = T.dist root v + 1 := by
    simpa [SimpleGraph.vertexLength_def] using h.vertexLength_eq
  have hle : T.dist root u ≤ maxRootDist T root := Finset.le_sup (Finset.mem_univ u)
  omega

/-- Bottom-up structural induction on a finite rooted tree `(T, root)`: if `P v` holds whenever
`P u` holds for all children `u` of `v`, then `P v` holds for every node `v`. -/
theorem treeInduction (T : SimpleGraph Node) (hT : T.IsTree) (root : Node) [Finite Node]
    {P : Node → Prop} (hstep : ∀ v, (∀ u, hT.IsChild root v u → P u) → P v) (v : Node) : P v := by
  let _ := Fintype.ofFinite Node
  exact (measure (fun w ↦ maxRootDist T root - T.dist root w)).wf.induction v
    fun w ih ↦ hstep w fun u hu ↦ ih u (maxRootDist_sub_lt_of_isChild hu)

end RootedTreePartition

/-! ### Project-Join Trees and Subtree Partitions -/

section ProjectJoinTreeDef

/-- A project-join tree over variable type `V`, constraint label type `C`, and vertex type
`Node`, consisting of an undirected graph `T`, a root `root`, a leaf-labeling map `gamma`, and an
internal-node variable-elimination map `pi`. -/
@[ext]
structure ProjectJoinTree (V C Node : Type*) where
  /-- Underlying graph of the project-join tree. -/
  T : SimpleGraph Node
  /-- Designated root vertex of `T`. -/
  root : Node
  /-- Map assigning a constraint to each leaf node. -/
  gamma : Node → C
  /-- Map assigning a set of eliminated variables to each internal node. -/
  pi : Node → Finset V

/-- Predicate asserting that `P` is a valid project-join tree for conjunctive formula `f`:
`P.T` is a tree, `P.gamma` maps leaves bijectively onto `f.clauses`, `P.pi` partitions `f.vars`
across internal nodes, and every constraint containing a variable eliminated at `v` sits at a
leaf descendant of `v`. -/
def IsProjectJoinTree {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
    (f : ConjunctiveFormula V) (P : ProjectJoinTree V (ConstraintOn f.vars) Node) : Prop :=
  ∃ hT : P.T.IsTree,
    Set.BijOn P.gamma (treeLeaves P.T hT P.root) f.clauses ∧
    (treeInternalNodes P.T hT P.root : Set Node).PairwiseDisjoint P.pi ∧
    (treeInternalNodes P.T hT P.root).biUnion P.pi = f.vars ∧
    (∀ v ∈ treeInternalNodes P.T hT P.root, ∀ x ∈ P.pi v,
      ∀ l ∈ treeLeaves P.T hT P.root, x ∈ (P.gamma l).vars → l ∈ hT.sector P.root v)

namespace IsProjectJoinTree

variable {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
  {f : ConjunctiveFormula V} {P : ProjectJoinTree V (ConstraintOn f.vars) Node}

/-- Extract the proof that `P.T` is a tree from `IsProjectJoinTree f P`. -/
theorem isTree (hP : IsProjectJoinTree f P) : P.T.IsTree := hP.choose

/-- `P.gamma` maps `treeLeaves P.T hP.isTree P.root` bijectively onto `f.clauses`. -/
theorem bijOn_gamma (hP : IsProjectJoinTree f P) :
    Set.BijOn P.gamma (treeLeaves P.T hP.isTree P.root) f.clauses := hP.choose_spec.1

/-- The variable sets `P.pi v` across internal nodes `v` are pairwise disjoint. -/
theorem pairwiseDisjoint_pi (hP : IsProjectJoinTree f P) :
    (treeInternalNodes P.T hP.isTree P.root : Set Node).PairwiseDisjoint P.pi := hP.choose_spec.2.1

/-- The union of `P.pi v` over all internal nodes `v` equals `f.vars`. -/
theorem biUnion_pi (hP : IsProjectJoinTree f P) :
    (treeInternalNodes P.T hP.isTree P.root).biUnion P.pi = f.vars := hP.choose_spec.2.2.1

/-- Every leaf `l` whose constraint contains `x ∈ P.pi v` lies in the sector below `v`. -/
theorem descendant_of_mem_pi (hP : IsProjectJoinTree f P) :
    ∀ v ∈ treeInternalNodes P.T hP.isTree P.root, ∀ x ∈ P.pi v,
      ∀ l ∈ treeLeaves P.T hP.isTree P.root, x ∈ (P.gamma l).vars →
        l ∈ hP.isTree.sector P.root v := hP.choose_spec.2.2.2

end IsProjectJoinTree

end ProjectJoinTreeDef

/-! ### Subtree Constraint and Variable Sets -/

section SubtreePartitions

variable {V C Node : Type*} [Fintype Node] [DecidableEq Node]

/-- The finite set `Φ(v)` of constraints at leaves in the subtree rooted at `v`. -/
noncomputable def subtreeClauses (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (v : Node) :
    Finset C :=
  let _ := Classical.decEq C
  if v ∈ treeLeaves P.T hT P.root then {P.gamma v}
  else (nodeChildren P.T hT P.root v).attach.biUnion fun u ↦ subtreeClauses P hT u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

/-- On a leaf `v`, `subtreeClauses P hT v` is the singleton `{P.gamma v}`. -/
theorem subtreeClauses_leaf (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) {v : Node}
    (hv : v ∈ treeLeaves P.T hT P.root) : subtreeClauses P hT v = {P.gamma v} := by
  rw [subtreeClauses.eq_def]; split_ifs; rfl

/-- On an internal node `v`, `subtreeClauses P hT v` unites `subtreeClauses` over children. -/
theorem subtreeClauses_internal [DecidableEq C] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    subtreeClauses P hT v = (nodeChildren P.T hT P.root v).biUnion (subtreeClauses P hT) := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [subtreeClauses.eq_def]; split_ifs; ext c; simp

/-- Membership in `subtreeClauses P hT v` via leaves in the sector below `v`. -/
theorem mem_subtreeClauses_iff (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (v : Node) (c : C) :
    c ∈ subtreeClauses P hT v ↔
      ∃ l ∈ treeLeaves P.T hT P.root, l ∈ hT.sector P.root v ∧ P.gamma l = c := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [subtreeClauses_leaf P hT hv, Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ ⟨v, hv, hT.self_mem_sector P.root v, rfl⟩,
        fun ⟨l, _, hlS, hg⟩ ↦ hg ▸ congrArg P.gamma (eq_of_mem_sector_of_mem_treeLeaves hv hlS)⟩
    · have hvI := mem_treeInternalNodes_of_notMem_treeLeaves hv
      classical
      rw [subtreeClauses_internal P hT hvI, Finset.mem_biUnion]; constructor
      · rintro ⟨u, hu, hc⟩
        have hchild := (mem_nodeChildren_iff P.T hT P.root v u).mp hu
        obtain ⟨l, hlL, hlS, hg⟩ := (ih u hchild).mp hc
        exact ⟨l, hlL, hT.isAncestor_trans hchild.isAncestor hlS, hg⟩
      · rintro ⟨l, hlL, hlS, hg⟩
        obtain ⟨u, ⟨hchild, hlU⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hlS, fun h ↦ hv (h ▸ hlL)⟩
        exact ⟨u, (mem_nodeChildren_iff P.T hT P.root v u).mpr hchild,
          (ih u hchild).mpr ⟨l, hlL, hlU, hg⟩⟩

/-- The finite set `P(v)` of variables eliminated in the subtree rooted at `v`. -/
noncomputable def subtreeElimVars [DecidableEq V] (P : ProjectJoinTree V C Node)
    (hT : P.T.IsTree) (v : Node) : Finset V :=
  if v ∈ treeLeaves P.T hT P.root then ∅
  else P.pi v ∪ (nodeChildren P.T hT P.root v).attach.biUnion fun u ↦ subtreeElimVars P hT u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

/-- On a leaf `v`, `subtreeElimVars P hT v` is empty. -/
theorem subtreeElimVars_leaf [DecidableEq V] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) : subtreeElimVars P hT v = ∅ := by
  rw [subtreeElimVars.eq_def]; split_ifs; rfl

/-- On an internal node `v`, `subtreeElimVars P hT v` unites `P.pi v` with child subtrees. -/
theorem subtreeElimVars_internal [DecidableEq V] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    subtreeElimVars P hT v =
      P.pi v ∪ (nodeChildren P.T hT P.root v).biUnion (subtreeElimVars P hT) := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [subtreeElimVars.eq_def]; split_ifs; ext x; simp

/-- Membership in `subtreeElimVars P hT v` via internal nodes in the sector below `v`. -/
theorem mem_subtreeElimVars_iff [DecidableEq V] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree)
    (v : Node) (x : V) :
    x ∈ subtreeElimVars P hT v ↔
      ∃ w ∈ treeInternalNodes P.T hT P.root, w ∈ hT.sector P.root v ∧ x ∈ P.pi w := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [subtreeElimVars_leaf P hT hv]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro w hwI hwS _
      exact Finset.disjoint_left.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root)
        hv ((eq_of_mem_sector_of_mem_treeLeaves hv hwS) ▸ hwI)
    · have hvI := mem_treeInternalNodes_of_notMem_treeLeaves hv
      rw [subtreeElimVars_internal P hT hvI, Finset.mem_union, Finset.mem_biUnion]; constructor
      · rintro (hxv | ⟨u, hu, hxu⟩)
        · exact ⟨v, hvI, hT.self_mem_sector P.root v, hxv⟩
        · have hchild := (mem_nodeChildren_iff P.T hT P.root v u).mp hu
          obtain ⟨w, hwI, hwS, hxw⟩ := (ih u hchild).mp hxu
          exact ⟨w, hwI, hT.isAncestor_trans hchild.isAncestor hwS, hxw⟩
      · rintro ⟨w, hwI, hwS, hxw⟩
        by_cases hwv : w = v
        · exact Or.inl (hwv ▸ hxw)
        · obtain ⟨u, ⟨hchild, hwU⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hwS, hwv⟩
          exact Or.inr ⟨u, (mem_nodeChildren_iff P.T hT P.root v u).mpr hchild,
            (ih u hchild).mpr ⟨w, hwI, hwU, hxw⟩⟩

section ProjectJoinProperties

variable [DecidableEq V] {f : ConjunctiveFormula V}
  {P : ProjectJoinTree V (ConstraintOn f.vars) Node}

/-- Distinct children `u₁ ≠ u₂` of `v` have disjoint eliminated-variable sets `subtreeElimVars`. -/
theorem disjoint_subtreeElimVars_of_isChild_ne (hP : IsProjectJoinTree f P) (hT : P.T.IsTree)
    {v u₁ u₂ : Node} (h₁ : hT.IsChild P.root v u₁) (h₂ : hT.IsChild P.root v u₂)
    (hne : u₁ ≠ u₂) : Disjoint (subtreeElimVars P hT u₁) (subtreeElimVars P hT u₂) := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨w₁, hw₁I, hw₁S, hx₁pi⟩ := (mem_subtreeElimVars_iff P hP.isTree u₁ x).mp hx₁
  obtain ⟨w₂, hw₂I, hw₂S, hx₂pi⟩ := (mem_subtreeElimVars_iff P hP.isTree u₂ x).mp hx₂
  exact Finset.disjoint_left.mp (hP.pairwiseDisjoint_pi hw₁I hw₂I fun h ↦ Set.disjoint_left.mp
    (hP.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne) hw₁S (h ▸ hw₂S)) hx₁pi hx₂pi

/-- Distinct children `u₁ ≠ u₂` of `v` have disjoint subtree clause sets `subtreeClauses`. -/
theorem disjoint_subtreeClauses_of_isChild_ne (hP : IsProjectJoinTree f P) (hT : P.T.IsTree)
    {v u₁ u₂ : Node} (h₁ : hT.IsChild P.root v u₁) (h₂ : hT.IsChild P.root v u₂)
    (hne : u₁ ≠ u₂) : Disjoint (subtreeClauses P hT u₁) (subtreeClauses P hT u₂) := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  rw [Finset.disjoint_left]; intro c hc₁ hc₂
  obtain ⟨l₁, hl₁L, hl₁S, hc₁eq⟩ := (mem_subtreeClauses_iff P hP.isTree u₁ c).mp hc₁
  obtain ⟨l₂, hl₂L, hl₂S, hc₂eq⟩ := (mem_subtreeClauses_iff P hP.isTree u₂ c).mp hc₂
  exact Set.disjoint_left.mp (hP.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne)
    hl₁S ((hP.bijOn_gamma.injOn hl₁L hl₂L (hc₁eq.trans hc₂eq.symm)) ▸ hl₂S)

/-- On an internal node `v`, summing over `subtreeClauses P hT v` splits over children of `v`. -/
theorem sum_subtreeClauses_internal (hP : IsProjectJoinTree f P) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) (g : ConstraintOn f.vars → ℝ) :
    ∑ c ∈ subtreeClauses P hT v, g c =
      ∑ u ∈ nodeChildren P.T hT P.root v, ∑ c ∈ subtreeClauses P hT u, g c := by
  classical
  rw [subtreeClauses_internal P hT hv]
  exact Finset.sum_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ disjoint_subtreeClauses_of_isChild_ne hP hT
    ((mem_nodeChildren_iff P.T hT P.root v u₁).mp hu₁)
    ((mem_nodeChildren_iff P.T hT P.root v u₂).mp hu₂) hne

/-- The subtree clause set at the root of a project-join tree equals `f.clauses`. -/
theorem subtreeClauses_root (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) :
    subtreeClauses P hT P.root = f.clauses := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  ext c; rw [mem_subtreeClauses_iff]
  simp only [SimpleGraph.IsTree.sector_root, Set.mem_univ, true_and, ← Finset.mem_coe,
    ← hP.bijOn_gamma.image_eq, Set.mem_image]

/-- The subtree eliminated-variable set at the root of a project-join tree equals `f.vars`. -/
theorem subtreeElimVars_root (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) :
    subtreeElimVars P hT P.root = f.vars := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  ext x; rw [mem_subtreeElimVars_iff]
  simp only [SimpleGraph.IsTree.sector_root, Set.mem_univ, true_and, ← Finset.mem_biUnion,
    hP.biUnion_pi]

/-- Variables eliminated under child `u₁` do not occur in clauses under `u₂` (`u₁ ≠ u₂`). -/
theorem notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) {v u₁ u₂ : Node}
    (h₁ : hT.IsChild P.root v u₁) (h₂ : hT.IsChild P.root v u₂) (hne : u₁ ≠ u₂)
    {c : ConstraintOn f.vars} (hc : c ∈ subtreeClauses P hT u₂)
    {x : V} (hx : x ∈ subtreeElimVars P hT u₁) : x ∉ c.vars := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  obtain ⟨l, hlL, hlS, rfl⟩ := (mem_subtreeClauses_iff P hP.isTree u₂ c).mp hc
  obtain ⟨w, hwI, hwS, hxpi⟩ := (mem_subtreeElimVars_iff P hP.isTree u₁ x).mp hx
  exact fun hxvars ↦ Set.disjoint_left.mp (hP.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne)
    (hP.isTree.isAncestor_trans hwS (hP.descendant_of_mem_pi w hwI x hxpi l hlL hxvars)) hlS

end ProjectJoinProperties

end SubtreePartitions

/-! ### Node Valuations and MaxSAT Correctness -/

section NodeValuation

variable {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
  {f : ConjunctiveFormula V}

/-- Bottom-up pseudo-Boolean valuation `F_v^T` of node `v` in a project-join tree `P`:
at a leaf `v`, `F_v^T = (P.gamma v).eval`; at an internal node `v`, `F_v^T` sums the valuations
of all children of `v` and eliminates `P.pi v` by maximization. -/
noncomputable def nodeValuation (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (v : Node) : PbFun V :=
  if v ∈ treeLeaves P.T hT P.root then (P.gamma v).eval
  else pbElimMaxSet (P.pi v)
    (∑ u ∈ (nodeChildren P.T hT P.root v).attach, nodeValuation P hT u.1)
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

/-- At a leaf `v`, `nodeValuation P hT v` equals `(P.gamma v).eval`. -/
theorem nodeValuation_leaf (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) : nodeValuation P hT v = (P.gamma v).eval := by
  rw [nodeValuation.eq_def]; split_ifs; rfl

/-- At an internal node `v`, `nodeValuation P hT v` maximizes `P.pi v` over child sums. -/
theorem nodeValuation_internal (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    nodeValuation P hT v =
      pbElimMaxSet (P.pi v) (∑ u ∈ nodeChildren P.T hT P.root v, nodeValuation P hT u) := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [nodeValuation.eq_def]; split_ifs
  rw [Finset.sum_attach (nodeChildren P.T hT P.root v) (nodeValuation P hT)]

/-- Bottom-up valuation invariant: for every node `v` of a project-join tree `P`,
`nodeValuation P hT v` equals the maximization over `subtreeElimVars P hT v` of the sum of
constraints in `subtreeClauses P hT v`. -/
theorem nodeValuation_eq_elimMaxSet {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) (v : Node) :
    nodeValuation P hT v =
      pbElimMaxSet (subtreeElimVars P hT v) (fun b ↦ ∑ c ∈ subtreeClauses P hT v, c.eval b) := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [nodeValuation_leaf P hT hv, subtreeElimVars_leaf P hT hv, subtreeClauses_leaf P hT hv,
        pbElimMaxSet_empty]; ext b; simp
    · have hvI := mem_treeInternalNodes_of_notMem_treeLeaves hv
      let ch := nodeChildren P.T hT P.root v
      have hsum_eq : (∑ u ∈ ch, nodeValuation P hT u) = ∑ u ∈ ch,
          pbElimMaxSet (subtreeElimVars P hT u) (fun b ↦ ∑ c ∈ subtreeClauses P hT u, c.eval b) :=
        Finset.sum_congr rfl fun u hu ↦ ih u ((mem_nodeChildren_iff P.T hT P.root v u).mp hu)
      have hirr : ∀ u₁ ∈ ch, ∀ u₂ ∈ ch, u₁ ≠ u₂ → ∀ x ∈ subtreeElimVars P hT u₁,
          IsIrrelevant x (fun b ↦ ∑ c ∈ subtreeClauses P hT u₂, c.eval b) :=
        fun u₁ hu₁ u₂ hu₂ hne x hx ↦
          IsIrrelevant.sum (subtreeClauses P hT u₂) (fun c ↦ c.eval) fun c hc ↦
            c.isIrrelevant_eval_of_notMem_vars
              (notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne hP hT
                ((mem_nodeChildren_iff P.T hT P.root v u₁).mp hu₁)
                ((mem_nodeChildren_iff P.T hT P.root v u₂).mp hu₂) hne hc hx)
      rw [nodeValuation_internal P hT hvI, hsum_eq, pbElimMaxSet_sum ch (subtreeElimVars P hT)
        (fun u b ↦ ∑ c ∈ subtreeClauses P hT u, c.eval b) hirr, ← pbElimMaxSet_union,
        ← subtreeElimVars_internal P hT hvI]
      congr 1; ext b; simp only [Finset.sum_apply]
      exact (sum_subtreeClauses_internal hP hT hvI (fun c ↦ c.eval b)).symm

/-- At `P.root`, `nodeValuation P hT P.root` equals `pbElimMaxSet f.vars (objectiveFun f)`. -/
theorem root_nodeValuation_eq_elimMaxSet {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) :
    nodeValuation P hT P.root = pbElimMaxSet f.vars (objectiveFun f) := by
  rw [nodeValuation_eq_elimMaxSet hP hT P.root, subtreeElimVars_root hP hT,
    subtreeClauses_root hP hT]; rfl

/-- MaxSAT correctness: evaluating the root valuation `nodeValuation P hT P.root` at the
all-`false` assignment yields `maxSATVal f`. -/
theorem root_nodeValuation_eval_false_eq_maxSATVal
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) :
    nodeValuation P hT P.root (fun _ ↦ false) = maxSATVal f :=
  congrArg (· (fun _ ↦ false)) (root_nodeValuation_eq_elimMaxSet hP hT)

end NodeValuation

/-! ### Graded Project-Join Trees and Min-MaxSAT / Max-MinSAT Correctness -/

section GradedProjectJoinTree

variable {V Node : Type*} [Fintype Node] [DecidableEq Node]

/-- Predicate asserting that `P` is an `(X, Y)`-graded project-join tree for `f` with internal
node partition `(IX, IY)`: `{X, Y}` partitions `f.vars`, `{IX, IY}` partitions the internal
nodes of `P`, `P.pi v ⊆ X` on `IX`, `P.pi v ⊆ Y` on `IY`, and no node in `IX` is a descendant of
any node in `IY`. -/
def IsGradedProjectJoinTree [DecidableEq V] (f : ConjunctiveFormula V)
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (X Y : Finset V) (IX IY : Finset Node) : Prop :=
  Disjoint X Y ∧ X ∪ Y = f.vars ∧
    ∃ hP : IsProjectJoinTree f P,
      Disjoint IX IY ∧ IX ∪ IY = treeInternalNodes P.T hP.isTree P.root ∧
        (∀ v ∈ IX, P.pi v ⊆ X) ∧ (∀ v ∈ IY, P.pi v ⊆ Y) ∧
        (∀ u ∈ IX, ∀ v ∈ IY, u ∉ hP.isTree.sector P.root v)

/-- Parameterized bottom-up valuation on a graded project-join tree applying `opX` on `IX` and
`opY` on `IY`. -/
noncomputable def gradedOpNodeValuation {f : ConjunctiveFormula V}
    (opX opY : Finset V → PbFun V → PbFun V)
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (v : Node) : PbFun V :=
  if v ∈ treeLeaves P.T hT P.root then (P.gamma v).eval
  else (if v ∈ IX then opX else opY) (P.pi v)
    (∑ u ∈ (nodeChildren P.T hT P.root v).attach, gradedOpNodeValuation opX opY P hT IX u.1)
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

private lemma gradedOpNodeValuation_leaf {f : ConjunctiveFormula V}
    (opX opY : Finset V → PbFun V → PbFun V) (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (IX : Finset Node) {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) :
    gradedOpNodeValuation opX opY P hT IX v = (P.gamma v).eval := by
  rw [gradedOpNodeValuation.eq_def]; split_ifs; rfl

private lemma gradedOpNodeValuation_internal {f : ConjunctiveFormula V}
    (opX opY : Finset V → PbFun V → PbFun V) (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (IX : Finset Node) {v : Node}
    (hv : v ∈ treeInternalNodes P.T hT P.root) :
    gradedOpNodeValuation opX opY P hT IX v = (if v ∈ IX then opX else opY) (P.pi v)
      (∑ u ∈ nodeChildren P.T hT P.root v, gradedOpNodeValuation opX opY P hT IX u) := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [gradedOpNodeValuation.eq_def]; split_ifs <;>
    rw [Finset.sum_attach (nodeChildren P.T hT P.root v) (gradedOpNodeValuation opX opY P hT IX)]

/-- Bottom-up Min-MaxSAT valuation on a graded project-join tree: internal nodes in `IX`
eliminate `P.pi v` by minimization, while internal nodes in `IY` eliminate `P.pi v` by
maximization. -/
noncomputable def gradedNodeValuation [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX _IY : Finset Node) (v : Node) : PbFun V :=
  gradedOpNodeValuation pbElimMinSet pbElimMaxSet P hT IX v

/-- At a leaf `v`, `gradedNodeValuation P hT IX IY v` equals `(P.gamma v).eval`. -/
theorem gradedNodeValuation_leaf [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) :
    gradedNodeValuation P hT IX IY v = (P.gamma v).eval :=
  gradedOpNodeValuation_leaf pbElimMinSet pbElimMaxSet P hT IX hv

/-- At an internal node `v ∈ IX`, `gradedNodeValuation P hT IX IY v` minimizes out `P.pi v`. -/
theorem gradedNodeValuation_internal_left [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) (hvX : v ∈ IX) :
    gradedNodeValuation P hT IX IY v = pbElimMinSet (P.pi v)
      (∑ u ∈ nodeChildren P.T hT P.root v, gradedNodeValuation P hT IX IY u) := by
  simpa [gradedNodeValuation, hvX] using
    gradedOpNodeValuation_internal pbElimMinSet pbElimMaxSet P hT IX hv

/-- At an internal node `v ∈ IY` (`Disjoint IX IY`), `gradedNodeValuation` maximizes `P.pi v`. -/
theorem gradedNodeValuation_internal_right [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) (hvY : v ∈ IY) (hdisj : Disjoint IX IY) :
    gradedNodeValuation P hT IX IY v = pbElimMaxSet (P.pi v)
      (∑ u ∈ nodeChildren P.T hT P.root v, gradedNodeValuation P hT IX IY u) := by
  simpa [gradedNodeValuation, Finset.disjoint_right.mp hdisj hvY] using
    gradedOpNodeValuation_internal pbElimMinSet pbElimMaxSet P hT IX hv

/-- Optimal Max-MinSAT objective value `max_X min_Y F_f` for variable sets `X` and `Y`. -/
def maxMinSATVal [DecidableEq V] (f : ConjunctiveFormula V) (X Y : Finset V) : ℝ :=
  pbElimMaxSet X (pbElimMinSet Y (objectiveFun f)) (fun _ ↦ false)

/-- Bottom-up Max-MinSAT valuation on a graded project-join tree: internal nodes in `IX`
eliminate `P.pi v` by maximization, while internal nodes in `IY` eliminate `P.pi v` by
minimization. -/
noncomputable def gradedMaxMinNodeValuation [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX _IY : Finset Node) (v : Node) : PbFun V :=
  gradedOpNodeValuation pbElimMaxSet pbElimMinSet P hT IX v

/-- At a leaf `v`, `gradedMaxMinNodeValuation P hT IX IY v` equals `(P.gamma v).eval`. -/
theorem gradedMaxMinNodeValuation_leaf [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) :
    gradedMaxMinNodeValuation P hT IX IY v = (P.gamma v).eval :=
  gradedOpNodeValuation_leaf pbElimMaxSet pbElimMinSet P hT IX hv

/-- At an internal node `v ∈ IX`, `gradedMaxMinNodeValuation` maximizes out `P.pi v`. -/
theorem gradedMaxMinNodeValuation_internal_left [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) (hvX : v ∈ IX) :
    gradedMaxMinNodeValuation P hT IX IY v = pbElimMaxSet (P.pi v)
      (∑ u ∈ nodeChildren P.T hT P.root v, gradedMaxMinNodeValuation P hT IX IY u) := by
  simpa [gradedMaxMinNodeValuation, hvX] using
    gradedOpNodeValuation_internal pbElimMaxSet pbElimMinSet P hT IX hv

/-- At an internal node `v ∈ IY` (`Disjoint IX IY`), `gradedMaxMinNodeValuation` minimizes
`P.pi v`. -/
theorem gradedMaxMinNodeValuation_internal_right [DecidableEq V] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (IX IY : Finset Node)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) (hvY : v ∈ IY) (hdisj : Disjoint IX IY) :
    gradedMaxMinNodeValuation P hT IX IY v = pbElimMinSet (P.pi v)
      (∑ u ∈ nodeChildren P.T hT P.root v, gradedMaxMinNodeValuation P hT IX IY u) := by
  simpa [gradedMaxMinNodeValuation, Finset.disjoint_right.mp hdisj hvY] using
    gradedOpNodeValuation_internal pbElimMaxSet pbElimMinSet P hT IX hv

private lemma subtreeElimVars_inter_X_eq_empty_of_sector_IY [DecidableEq V]
    {f : ConjunctiveFormula V} {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    {X Y : Finset V} {IX IY : Finset Node} (hXY_disj : Disjoint X Y) (hP : IsProjectJoinTree f P)
    (hI_union : IX ∪ IY = treeInternalNodes P.T hP.isTree P.root)
    (hpiY : ∀ v ∈ IY, P.pi v ⊆ Y) (hno_desc : ∀ u ∈ IX, ∀ v ∈ IY, u ∉ hP.isTree.sector P.root v)
    {v w : Node} (hvY : v ∈ IY) (hwS : w ∈ hP.isTree.sector P.root v) :
    subtreeElimVars P hP.isTree w ∩ X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  rw [Finset.mem_inter, mem_subtreeElimVars_iff] at hx
  rcases hx with ⟨⟨z, hzI, hzS, hxpi⟩, hxX⟩
  have hznotX : z ∉ IX := fun hzX ↦ hno_desc z hzX v hvY (hP.isTree.isAncestor_trans hwS hzS)
  exact Finset.disjoint_left.mp hXY_disj hxX
    (hpiY z ((Finset.mem_union.mp (hI_union ▸ hzI)).resolve_left hznotX) hxpi)

private lemma gradedOpNodeValuation_eq [DecidableEq V] {f : ConjunctiveFormula V}
    (opX opY : Finset V → PbFun V → PbFun V)
    (hopX0 : ∀ F, opX ∅ F = F) (hopY0 : ∀ F, opY ∅ F = F)
    (hopXu : ∀ S₁ S₂ F, opX (S₁ ∪ S₂) F = opX S₁ (opX S₂ F))
    (hopYu : ∀ S₁ S₂ F, opY (S₁ ∪ S₂) F = opY S₁ (opY S₂ F))
    (hopXe : ∀ S F G, (∀ x ∈ S, IsIrrelevant x G) → opX S (F + G) = opX S F + G)
    (hopYe : ∀ S F G, (∀ x ∈ S, IsIrrelevant x G) → opY S (F + G) = opY S F + G)
    (hopXi : ∀ S x F, IsIrrelevant x F → IsIrrelevant x (opX S F))
    (hopYi : ∀ S x F, IsIrrelevant x F → IsIrrelevant x (opY S F))
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) (v : Node) :
    gradedOpNodeValuation opX opY P hT IX v =
      opX (subtreeElimVars P hT v ∩ X) (opY (subtreeElimVars P hT v ∩ Y)
        (fun b ↦ ∑ c ∈ subtreeClauses P hT v, c.eval b)) := by
  rcases hG with ⟨hXY_disj, _, hP, _, hI_union, hpiX, hpiY, hno_desc⟩
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  induction v using treeInduction P.T hP.isTree P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hP.isTree P.root
    · rw [gradedOpNodeValuation_leaf opX opY P hP.isTree IX hv,
        subtreeElimVars_leaf P hP.isTree hv, Finset.empty_inter, Finset.empty_inter,
        hopX0, hopY0, subtreeClauses_leaf P hP.isTree hv]; ext b; simp
    · have hvI := mem_treeInternalNodes_of_notMem_treeLeaves hv
      let ch := nodeChildren P.T hP.isTree P.root v
      let PX : Node → Finset V := fun u ↦ subtreeElimVars P hP.isTree u ∩ X
      let PY : Node → Finset V := fun u ↦ subtreeElimVars P hP.isTree u ∩ Y
      have hsum_ch : (∑ u ∈ ch, gradedOpNodeValuation opX opY P hP.isTree IX u) =
          opX (ch.biUnion PX) (opY (ch.biUnion PY)
            (fun b ↦ ∑ c ∈ subtreeClauses P hP.isTree v, c.eval b)) := by
        have hcongr : (∑ u ∈ ch, gradedOpNodeValuation opX opY P hP.isTree IX u) = ∑ u ∈ ch,
            opX (PX u) (opY (PY u) (fun b ↦ ∑ c ∈ subtreeClauses P hP.isTree u, c.eval b)) :=
          Finset.sum_congr rfl fun u hu ↦
            ih u ((mem_nodeChildren_iff P.T hP.isTree P.root v u).mp hu)
        have hirr : ∀ u₁ ∈ ch, ∀ u₂ ∈ ch, u₁ ≠ u₂ → ∀ x ∈ PX u₁ ∪ PY u₁,
            IsIrrelevant x (fun b ↦ ∑ c ∈ subtreeClauses P hP.isTree u₂, c.eval b) :=
          fun u₁ hu₁ u₂ hu₂ hne x hx ↦
            IsIrrelevant.sum (subtreeClauses P hP.isTree u₂) (fun c ↦ c.eval) fun c hc ↦
              c.isIrrelevant_eval_of_notMem_vars
                (notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne hP hP.isTree
                  ((mem_nodeChildren_iff P.T hP.isTree P.root v u₁).mp hu₁)
                  ((mem_nodeChildren_iff P.T hP.isTree P.root v u₂).mp hu₂) hne hc
                  (by rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).1))
        rw [hcongr, pbElimOpSet_sum opX opY hopX0 hopY0 hopXu hopYu hopXe hopYe hopXi hopYi
          ch PX PY (fun u b ↦ ∑ c ∈ subtreeClauses P hP.isTree u, c.eval b) hirr]
        congr 2; ext b; simp only [Finset.sum_apply]
        exact (sum_subtreeClauses_internal hP hP.isTree hvI (fun c ↦ c.eval b)).symm
      rw [gradedOpNodeValuation.eq_def]
      split_ifs with hvX
      · rw [Finset.sum_attach ch (gradedOpNodeValuation opX opY P hP.isTree IX),
          hsum_ch, ← hopXu, subtreeElimVars_internal P hP.isTree hvI]
        have hpiX_disjY := Finset.disjoint_iff_inter_eq_empty.mp
          (Finset.disjoint_of_subset_left (hpiX v hvX) hXY_disj)
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hpiX v hvX),
          Finset.biUnion_inter, Finset.union_inter_distrib_right, hpiX_disjY, Finset.empty_union,
          Finset.biUnion_inter]
      · have hvY : v ∈ IY := (Finset.mem_union.mp (hI_union ▸ hvI)).resolve_left hvX
        have hPX_v := subtreeElimVars_inter_X_eq_empty_of_sector_IY hXY_disj hP hI_union hpiY
          hno_desc hvY (hP.isTree.self_mem_sector P.root v)
        have hPX_ch : ch.biUnion PX = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
          change x ∈ subtreeElimVars P hP.isTree u ∩ X at hxu
          rw [subtreeElimVars_inter_X_eq_empty_of_sector_IY hXY_disj hP hI_union hpiY hno_desc
            hvY ((mem_nodeChildren_iff P.T hP.isTree P.root v u).mp hu).isAncestor] at hxu
          exact Finset.notMem_empty x hxu
        have hPY_eq : P.pi v ∪ ch.biUnion PY = subtreeElimVars P hP.isTree v ∩ Y := by
          rw [subtreeElimVars_internal P hP.isTree hvI, Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr (hpiY v hvY), Finset.biUnion_inter]
        rw [Finset.sum_attach ch (gradedOpNodeValuation opX opY P hP.isTree IX),
          hsum_ch, hPX_ch, hopX0, ← hopYu, hPY_eq, hPX_v, hopX0]

private lemma root_gradedOpNodeValuation_eq [DecidableEq V] {f : ConjunctiveFormula V}
    (opX opY : Finset V → PbFun V → PbFun V) {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    {X Y : Finset V} {IX IY : Finset Node} (hG : IsGradedProjectJoinTree f P X Y IX IY)
    (hT : P.T.IsTree) (hval : gradedOpNodeValuation opX opY P hT IX P.root =
      opX (subtreeElimVars P hT P.root ∩ X) (opY (subtreeElimVars P hT P.root ∩ Y)
        (fun b ↦ ∑ c ∈ subtreeClauses P hT P.root, c.eval b))) :
    gradedOpNodeValuation opX opY P hT IX P.root (fun _ ↦ false) =
      opX X (opY Y (objectiveFun f)) (fun _ ↦ false) := by
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  rw [hval, subtreeElimVars_root hP hT, subtreeClauses_root hP hT,
    Finset.inter_eq_right.mpr (hG.2.1 ▸ Finset.subset_union_left),
    Finset.inter_eq_right.mpr (hG.2.1 ▸ Finset.subset_union_right)]; rfl

/-- Bottom-up Min-MaxSAT valuation invariant on an `(X, Y)`-graded project-join tree `P`. -/
theorem gradedNodeValuation_eq_elimMinMaxSet [DecidableEq V] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) (v : Node) :
    gradedNodeValuation P hT IX IY v =
      pbElimMinSet (subtreeElimVars P hT v ∩ X) (pbElimMaxSet (subtreeElimVars P hT v ∩ Y)
        (fun b ↦ ∑ c ∈ subtreeClauses P hT v, c.eval b)) :=
  gradedOpNodeValuation_eq pbElimMinSet pbElimMaxSet pbElimMinSet_empty pbElimMaxSet_empty
    pbElimMinSet_union pbElimMaxSet_union (fun _ _ _ ↦ early_minimization_set)
    (fun _ _ _ ↦ early_maximization_set) (fun S _ _ h ↦ h.elimMinSet S)
    (fun S _ _ h ↦ h.elimMaxSet S) hG hT v

/-- Min-MaxSAT correctness: evaluating `gradedNodeValuation P hT IX IY P.root` at the
all-`false` assignment yields `minMaxSATVal f X Y`. -/
theorem root_gradedNodeValuation_eq_minMaxSATVal [DecidableEq V] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) :
    gradedNodeValuation P hT IX IY P.root (fun _ ↦ false) = minMaxSATVal f X Y :=
  root_gradedOpNodeValuation_eq pbElimMinSet pbElimMaxSet hG hT
    (gradedNodeValuation_eq_elimMinMaxSet hG hT P.root)

/-- Bottom-up Max-MinSAT valuation invariant on an `(X, Y)`-graded project-join tree `P`. -/
theorem gradedMaxMinNodeValuation_eq_elimMaxMinSet [DecidableEq V] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) (v : Node) :
    gradedMaxMinNodeValuation P hT IX IY v =
      pbElimMaxSet (subtreeElimVars P hT v ∩ X) (pbElimMinSet (subtreeElimVars P hT v ∩ Y)
        (fun b ↦ ∑ c ∈ subtreeClauses P hT v, c.eval b)) :=
  gradedOpNodeValuation_eq pbElimMaxSet pbElimMinSet pbElimMaxSet_empty pbElimMinSet_empty
    pbElimMaxSet_union pbElimMinSet_union (fun _ _ _ ↦ early_maximization_set)
    (fun _ _ _ ↦ early_minimization_set) (fun S _ _ h ↦ h.elimMaxSet S)
    (fun S _ _ h ↦ h.elimMinSet S) hG hT v

/-- Max-MinSAT correctness: evaluating `gradedMaxMinNodeValuation P hT IX IY P.root` at the
all-`false` assignment yields `maxMinSATVal f X Y`. -/
theorem root_gradedMaxMinNodeValuation_eq_maxMinSATVal [DecidableEq V] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) :
    gradedMaxMinNodeValuation P hT IX IY P.root (fun _ ↦ false) = maxMinSATVal f X Y :=
  root_gradedOpNodeValuation_eq pbElimMaxSet pbElimMinSet hG hT
    (gradedMaxMinNodeValuation_eq_elimMaxMinSet hG hT P.root)

end GradedProjectJoinTree

/-! ### Canonical Project-Join and Graded Tree Constructions -/

section CanonicalTrees

/-- Canonical equivalence indexing the finite constraint set `f.clauses` by `Fin f.clauses.card`. -/
noncomputable def clauseEquivFin {V : Type*} (f : ConjunctiveFormula V) :
    {c // c ∈ f.clauses} ≃ Fin f.clauses.card :=
  let _ := Classical.decEq (ConstraintOn f.vars)
  f.clauses.equivFin

private lemma bijOn_clauseEquivFin {V Node : Type*} (f : ConjunctiveFormula V)
    (leaves : Finset Node) (gamma : Node → ConstraintOn f.vars)
    (wrap : Fin f.clauses.card → Node) (hleaves : ∀ v, v ∈ leaves ↔ ∃ i, v = wrap i)
    (hgamma : ∀ i, gamma (wrap i) = ((clauseEquivFin f).symm i).1) :
    Set.BijOn gamma leaves f.clauses := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; obtain ⟨i, rfl⟩ := (hleaves v).mp hv; exact hgamma i ▸ ((clauseEquivFin f).symm i).2
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨i₁, rfl⟩ := (hleaves v₁).mp hv₁; obtain ⟨i₂, rfl⟩ := (hleaves v₂).mp hv₂
    rw [hgamma, hgamma] at heq
    exact congrArg wrap ((clauseEquivFin f).symm.injective (Subtype.ext heq))
  · intro c hc
    refine ⟨wrap (clauseEquivFin f ⟨c, hc⟩), (hleaves _).mpr ⟨_, rfl⟩, ?_⟩
    rw [hgamma, (clauseEquivFin f).symm_apply_apply]

/-- Canonical single-internal-node (star) project-join tree for a nonempty formula `f`:
root `none` eliminates `f.vars`, and each leaf `some i` carries the `i`-th constraint. -/
noncomputable def starProjectJoinTree {V : Type*}
    (f : ConjunctiveFormula V) (hf : f.clauses.Nonempty) :
    ProjectJoinTree V (ConstraintOn f.vars) (Option (Fin f.clauses.card)) :=
  { T := SimpleGraph.starGraph none, root := none
    gamma := fun v ↦ Option.elim v hf.choose (fun i ↦ ((clauseEquivFin f).symm i).1)
    pi := fun v ↦ if v = none then f.vars else ∅ }

/-- `starProjectJoinTree f hf` is a valid project-join tree for `f`. -/
theorem isProjectJoinTree_starProjectJoinTree {V : Type*} [DecidableEq V]
    (f : ConjunctiveFormula V) (hf : f.clauses.Nonempty) :
    IsProjectJoinTree f (starProjectJoinTree f hf) := by
  let P := starProjectJoinTree f hf
  let hT : P.T.IsTree := SimpleGraph.isTree_starGraph none
  have hchild_iff : ∀ u v : Option (Fin f.clauses.card),
      hT.IsChild none u v ↔ u = none ∧ ∃ i, v = some i := by
    intro u v; rw [hT.isChild_def]; constructor
    · rintro ⟨hadj, hanc⟩
      change (SimpleGraph.starGraph none).Adj u v at hadj; rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · rcases v with _ | i; exacts [(hne rfl).elim, ⟨rfl, i, rfl⟩]
      · rcases u with _ | j
        · exact (hne rfl).elim
        · exact (hne (hT.isAncestor_antisymm hanc (hT.isAncestor_root none _))).elim
    · rintro ⟨rfl, i, rfl⟩; exact ⟨by simp [P, starProjectJoinTree], hT.isAncestor_root none _⟩
  have h0 : Fin f.clauses.card := ⟨0, Finset.card_pos.mpr hf⟩
  have hleaf_iff : ∀ v, v ∈ treeLeaves P.T hT P.root ↔ ∃ i, v = some i := by
    intro v; rw [mem_treeLeaves_iff]; rcases v with _ | i
    · simpa using ⟨some h0, (hchild_iff none _).mpr ⟨rfl, h0, rfl⟩⟩
    · simp only [Option.some.injEq, exists_eq', iff_true]
      intro u hu; cases ((hchild_iff (some i) u).mp hu).1
  have hint_iff : ∀ v, v ∈ treeInternalNodes P.T hT P.root ↔ v = none := by
    intro v; rw [mem_treeInternalNodes_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ((hchild_iff v u).mp hu).1,
      by rintro rfl; exact ⟨some h0, (hchild_iff none _).mpr ⟨rfl, h0, rfl⟩⟩⟩
  refine ⟨hT, bijOn_clauseEquivFin f _ _ some hleaf_iff (fun _ ↦ rfl), ?_, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.mem_coe, hint_iff] at hv₁ hv₂
    exact (hne (hv₁.trans hv₂.symm)).elim
  · dsimp only [P] at hint_iff
    ext x; simp only [Finset.mem_biUnion, hint_iff]; simp [starProjectJoinTree]
  · intro v hv _ _ l _ _; rw [(hint_iff v).mp hv]; exact hT.isAncestor_root none l

/-- Canonical two-level `(X, Y)`-graded project-join tree for `f`: root `none` eliminates `X`,
its child `some none` eliminates `Y`, and leaf `some (some i)` carries the `i`-th clause. -/
noncomputable def twoLevelGradedTree {V : Type*}
    (f : ConjunctiveFormula V) (X Y : Finset V) (hf : f.clauses.Nonempty) :
    ProjectJoinTree V (ConstraintOn f.vars) (Option (Option (Fin f.clauses.card))) :=
  { T := SimpleGraph.starGraph (some none), root := none
    gamma := fun v ↦ match v with | some (some i) => ((clauseEquivFin f).symm i).1 | _ => hf.choose
    pi := fun v ↦ match v with | none => X | some none => Y | some (some _) => ∅ }

private lemma starGraph_someNone_isChild_iff {α : Type*} :
    let T : SimpleGraph (Option (Option α)) := SimpleGraph.starGraph (some none)
    let hT : T.IsTree := SimpleGraph.isTree_starGraph (some none)
    ∀ u v : Option (Option α), hT.IsChild none u v ↔
      (u = none ∧ v = some none) ∨ (u = some none ∧ ∃ i, v = some (some i)) := by
  intro T hT
  have hadj_rm : T.Adj none (some none) := by simp [T]
  have hchild_rm : hT.IsChild none none (some none) := ⟨hadj_rm, hT.isAncestor_root none _⟩
  have hchild_ml : ∀ i : α, hT.IsChild none (some none) (some (some i)) := fun i ↦ by
    have hadj_ml : T.Adj (some none) (some (some i)) := by simp [T]
    refine ⟨hadj_ml, hT.isAncestor_iff_dist_add_dist_eq.mpr ?_⟩
    have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_rm
    have hd2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ml
    have hd_le : T.dist none (some (some i)) ≤ 2 := by
      simpa using SimpleGraph.dist_le
        (SimpleGraph.Walk.cons hadj_rm (SimpleGraph.Walk.cons hadj_ml .nil))
    have hd0 : T.dist none (some (some i)) ≠ 0 :=
      fun h ↦ by cases hT.connected.dist_eq_zero_iff.mp h
    have hd1' : T.dist none (some (some i)) ≠ 1 :=
      fun h ↦ by have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h; simp [T] at hadj
    omega
  intro u v; constructor
  · intro h; have hadj := h.adj; rw [SimpleGraph.starGraph_adj] at hadj
    rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
      first | exact (hadj.1 rfl).elim | exact (h.ne_root rfl).elim |
        exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, j, rfl⟩ |
        cases hT.isAncestor_antisymm h.isAncestor (hchild_ml i).isAncestor |
        (rcases hadj.2 with h' | h' <;> cases h')
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, i, rfl⟩); exacts [hchild_rm, hchild_ml i]

/-- `twoLevelGradedTree f X Y hf` is an `(X, Y)`-graded project-join tree with internal-node
partition `({none}, {some none})`. -/
theorem isGradedProjectJoinTree_twoLevelGradedTree {V : Type*} [DecidableEq V]
    (f : ConjunctiveFormula V) (X Y : Finset V) (hf : f.clauses.Nonempty)
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = f.vars) :
    IsGradedProjectJoinTree f (twoLevelGradedTree f X Y hf) X Y {none} {some none} := by
  let P := twoLevelGradedTree f X Y hf
  let hT : P.T.IsTree := SimpleGraph.isTree_starGraph (some none)
  have hchild_iff := @starGraph_someNone_isChild_iff (Fin f.clauses.card)
  have hchild_rm : hT.IsChild none none (some none) := (hchild_iff none _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hchild_ml : ∀ i : Fin f.clauses.card, hT.IsChild none (some none) (some (some i)) :=
    fun i ↦ (hchild_iff (some none) _).mpr (Or.inr ⟨rfl, i, rfl⟩)
  have h0 : Fin f.clauses.card := ⟨0, Finset.card_pos.mpr hf⟩
  have hleaf_iff : ∀ v, v ∈ treeLeaves P.T hT P.root ↔ ∃ i, v = some (some i) := by
    intro v; rw [mem_treeLeaves_iff]; rcases v with _ | (_ | i)
    · simpa using ⟨some none, hchild_rm⟩
    · simpa using ⟨some (some h0), hchild_ml h0⟩
    · simp only [Option.some.injEq, exists_eq', iff_true]
      intro u hu; rcases (hchild_iff (some (some i)) u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hint_iff : ∀ v, v ∈ treeInternalNodes P.T hT P.root ↔ v = none ∨ v = some none := by
    intro v; rw [mem_treeInternalNodes_iff]; constructor
    · rintro ⟨u, hu⟩; rcases (hchild_iff v u).mp hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · rintro (rfl | rfl); exacts [⟨some none, hchild_rm⟩, ⟨some (some h0), hchild_ml h0⟩]
  have hP : IsProjectJoinTree f P := by
    refine ⟨hT, bijOn_clauseEquivFin f _ _ (fun i ↦ some (some i)) hleaf_iff (fun _ ↦ rfl),
      ?_, ?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.mem_coe, hint_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      exacts [(hne rfl).elim, hdisj, hdisj.symm, (hne rfl).elim]
    · ext x; simp only [Finset.mem_biUnion, hint_iff]; constructor
      · rintro ⟨v, rfl | rfl, hx⟩
        exacts [hunion ▸ Finset.mem_union_left Y hx, hunion ▸ Finset.mem_union_right X hx]
      · intro hx; rcases Finset.mem_union.mp (hunion ▸ hx) with hxX | hxY
        exacts [⟨none, Or.inl rfl, hxX⟩, ⟨some none, Or.inr rfl, hxY⟩]
    · intro v hv _ _ l hl _; obtain ⟨i, rfl⟩ := (hleaf_iff l).mp hl
      rcases (hint_iff v).mp hv with rfl | rfl
      exacts [hT.isAncestor_root none _, (hchild_ml i).isAncestor]
  refine ⟨hdisj, hunion, hP, by simp,
    by ext v; simp only [Finset.mem_union, Finset.mem_singleton]; exact (hint_iff v).symm,
    fun v hv ↦ (Finset.mem_singleton.mp hv) ▸ Finset.Subset.rfl,
    fun v hv ↦ (Finset.mem_singleton.mp hv) ▸ Finset.Subset.rfl, fun u hu v hv ↦ ?_⟩
  obtain rfl := Finset.mem_singleton.mp hu; obtain rfl := Finset.mem_singleton.mp hv
  exact hT.notMem_sector_of_isChild hchild_rm

end CanonicalTrees

end Papers.arxiv_2205_03747
