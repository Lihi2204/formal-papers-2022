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

public import Papers.arxiv_2205_03747.ProjectJoinTree
public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Ring

/-!
# Tree Width, Incidence-Graph Treewidth, and Complexity Bounds for DPMS

Formalization of Section 4.5 (`theo:treewidth`) from Kyrillidis, Vardi, and Zhang
(`arXiv:2205.03747v1`, `DPMS.tex`):

1. **Node Variable Support, Node Size, and Tree Width**: `nodeVars`,
   `nodeVars_eq_subtreeClauses_sdiff_subtreeElimVars`, `nodeSize`, `treeWidth`, and intermediate
   ADD DAG size upper bounds `dagSize_le_of_subset_nodeVars` and
   `dagSize_le_of_subset_nodeVars_union_pi`.
2. **Bipartite Incidence Graph & Treewidth Bound**: `incidenceGraph`,
   `incidenceGraph_hasTreewidthLe`, and `incidenceGraph_treewidth_le`.
3. **Operation Work Complexity (`theo:treewidth`)**: `formulaSize`, `subformulaSize`,
   `subtreeWork`, `dpmsWork`, `subtreeWork_le`, `dpmsWork_le`,
   `dpmsWork_le_of_nonempty_clauses` (MaxSAT `O(k * 2^k * |f|)` bound), and
   `graded_dpmsWork_le_of_nonempty_clauses` (Min-MaxSAT `O(k * 2^k * |f|)` bound).

## Source correspondence
- Section 4.5 (`theo:treewidth`): node active variables `Vars(v)`, node size
  `size(v)`, tree width `width(T)`, incidence-graph treewidth bound, and `O(k * 2^k * |f|)`
  running-time bound for project-join trees and graded project-join trees.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

open PaperLib

/-! ### Node Variables, Node Size, Tree Width, and ADD Size Bounds -/

section WidthAndSize

variable {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
  {f : ConjunctiveFormula V}

/-- Active decision variables `Vars(v)` appearing in the valuation of node `v` of `P`. -/
noncomputable def nodeVars (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) : Finset V :=
  if v ∈ treeLeaves P.T hT P.root then (P.gamma v).vars
  else ((nodeChildren P.T hT P.root v).attach.biUnion fun u ↦ nodeVars P hT u.1) \ P.pi v
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

/-- At a leaf `v`, `nodeVars P hT v` equals `(P.gamma v).vars`. -/
theorem nodeVars_leaf (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) : nodeVars P hT v = (P.gamma v).vars := by
  simp only [nodeVars.eq_def, hv, ↓reduceIte]

/-- At an internal node `v`, `nodeVars P hT v` unites child `nodeVars` minus `P.pi v`. -/
theorem nodeVars_internal (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    nodeVars P hT v = (nodeChildren P.T hT P.root v).biUnion (nodeVars P hT) \ P.pi v := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [nodeVars.eq_def]; split_ifs; ext x; simp

lemma mem_treeInternalNodes_of_not_leaf {T : SimpleGraph Node} {hT : T.IsTree}
    {root v : Node} (hv : v ∉ treeLeaves T hT root) : v ∈ treeInternalNodes T hT root := by
  rw [mem_treeInternalNodes_iff]; rw [mem_treeLeaves_iff] at hv; push Not at hv; exact hv

/-- Non-recursive characterization of `nodeVars P hT v`: all variables in `subtreeClauses P hT v`
that have not yet been eliminated in `subtreeElimVars P hT v`. -/
theorem nodeVars_eq_subtreeClauses_sdiff_subtreeElimVars
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) :
    nodeVars P hT v =
      (subtreeClauses P hT v).biUnion ConstraintOn.vars \ subtreeElimVars P hT v := by
  classical
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [nodeVars_leaf P hT hv, subtreeClauses_leaf P hT hv, subtreeElimVars_leaf P hT hv]; simp
    · have hvI := mem_treeInternalNodes_of_not_leaf hv
      rw [nodeVars_internal P hT hvI, subtreeClauses_internal P hT hvI,
        subtreeElimVars_internal P hT hvI]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union]; push Not
      constructor
      · rintro ⟨⟨u, hu, hxu⟩, hxpi⟩
        have hchild := (mem_nodeChildren_iff P.T hT P.root v u).mp hu
        obtain ⟨hxcl, hxelim⟩ := Finset.mem_sdiff.mp ((ih u hchild).symm ▸ hxu)
        rcases Finset.mem_biUnion.mp hxcl with ⟨c, hc, hxc⟩
        refine ⟨⟨c, ⟨u, hu, hc⟩, hxc⟩, hxpi, fun u' hu' hxu' ↦ ?_⟩
        by_cases huu' : u = u'
        · exact hxelim (huu' ▸ hxu')
        · exact notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne hP hT
            ((mem_nodeChildren_iff P.T hT P.root v u').mp hu') hchild (Ne.symm huu') hc hxu' hxc
      · rintro ⟨⟨c, ⟨u, hu, hc⟩, hxc⟩, hxpi, hxch⟩
        have hchild := (mem_nodeChildren_iff P.T hT P.root v u).mp hu
        refine ⟨⟨u, hu, ?_⟩, hxpi⟩
        rw [ih u hchild]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c, hc, hxc⟩, hxch u hu⟩

/-- Active variables at any node `v` are contained in `f.vars`. -/
theorem nodeVars_subset_fvars {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) (v : Node) : nodeVars P hT v ⊆ f.vars := by
  rw [nodeVars_eq_subtreeClauses_sdiff_subtreeElimVars hP hT v]
  intro x hx; rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1 with ⟨c, _, hxc⟩
  exact c.vars_subset hxc

/-- Active variables of a child `u` of `v` are contained in `nodeVars P hT v ∪ P.pi v`. -/
theorem nodeVars_child_subset_nodeVars_union_pi
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) {v u : Node}
    (hv : v ∈ treeInternalNodes P.T hT P.root) (hu : u ∈ nodeChildren P.T hT P.root v) :
    nodeVars P hT u ⊆ nodeVars P hT v ∪ P.pi v := by
  intro x hx; by_cases hxpi : x ∈ P.pi v
  · exact Finset.mem_union_right _ hxpi
  · rw [nodeVars_internal P hT hv]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hx⟩, hxpi⟩)

/-- Size `size(v)` of node `v` in `P`: `|Vars(v)|` on leaves, `|Vars(v) ∪ π(v)|` on internal
nodes. -/
noncomputable def nodeSize (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) : ℕ :=
  if v ∈ treeLeaves P.T hT P.root then (nodeVars P hT v).card else (nodeVars P hT v ∪ P.pi v).card

/-- At a leaf `v`, `nodeSize P hT v` equals `(nodeVars P hT v).card`. -/
theorem nodeSize_leaf (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) :
    nodeSize P hT v = (nodeVars P hT v).card := by simp only [nodeSize, hv, ↓reduceIte]

/-- At an internal node `v`, `nodeSize P hT v` equals `(nodeVars P hT v ∪ P.pi v).card`. -/
theorem nodeSize_internal (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    nodeSize P hT v = (nodeVars P hT v ∪ P.pi v).card := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  simp only [nodeSize, hnot, ↓reduceIte]

/-- At every node `v`, `(nodeVars P hT v).card ≤ nodeSize P hT v`. -/
theorem card_nodeVars_le_nodeSize (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (v : Node) : (nodeVars P hT v).card ≤ nodeSize P hT v := by
  by_cases hv : v ∈ treeLeaves P.T hT P.root
  · rw [nodeSize_leaf P hT hv]
  · simp only [nodeSize, hv, ↓reduceIte]; exact Finset.card_le_card Finset.subset_union_left

/-- Tree width `width(P)` of a project-join tree: maximum `nodeSize P hT v` over all nodes. -/
noncomputable def treeWidth (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) :
    ℕ := Finset.univ.sup (nodeSize P hT)

/-- Every node's size is bounded above by `treeWidth P hT`. -/
theorem nodeSize_le_treeWidth (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) : nodeSize P hT v ≤ treeWidth P hT := Finset.le_sup (Finset.mem_univ v)

/-- Variable count of any ADD supported on `nodeVars P hT v` is bounded by `k`. -/
theorem card_vars_le_of_subset_nodeVars {α : Type*}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hT : P.T.IsTree) {k : ℕ}
    (hk : treeWidth P hT ≤ k) {v : Node} {D : AlgebraicDecisionDiagram V α}
    (hvars : D.vars ⊆ nodeVars P hT v) : D.vars.card ≤ k :=
  (Finset.card_le_card hvars).trans
    ((card_nodeVars_le_nodeSize P hT v).trans ((nodeSize_le_treeWidth P hT v).trans hk))

/-- Variable count of any ADD supported on `nodeVars P hT v ∪ P.pi v` is bounded by `k`. -/
theorem card_vars_le_of_subset_nodeVars_union_pi {α : Type*}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hT : P.T.IsTree) {k : ℕ}
    (hk : treeWidth P hT ≤ k) {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root)
    {D : AlgebraicDecisionDiagram V α} (hvars : D.vars ⊆ nodeVars P hT v ∪ P.pi v) :
    D.vars.card ≤ k := by
  refine (Finset.card_le_card hvars).trans ?_
  rw [← nodeSize_internal P hT hv]; exact (nodeSize_le_treeWidth P hT v).trans hk

end WidthAndSize

section LinearOrderADDSizes

variable {V Node α : Type*} [LinearOrder V] [Fintype Node] [DecidableEq Node] [DecidableEq α]
  {f : ConjunctiveFormula V}

/-- DAG size of any reduced ADD supported on `nodeVars P hT v` is at most `2 ^ (k + 1) - 1`. -/
theorem dagSize_le_of_subset_nodeVars {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hT : P.T.IsTree) {k : ℕ} (hk : treeWidth P hT ≤ k) {v : Node}
    {D : AlgebraicDecisionDiagram V α} (hred : D.IsReduced) (hvars : D.vars ⊆ nodeVars P hT v) :
    D.dagSize ≤ 2 ^ (k + 1) - 1 :=
  AlgebraicDecisionDiagram.dagSize_le_two_pow_sub_one hred
    (card_vars_le_of_subset_nodeVars hT hk hvars)

/-- DAG size of any reduced ADD supported on `nodeVars P hT v ∪ P.pi v` is at most
`2 ^ (k + 1) - 1`. -/
theorem dagSize_le_of_subset_nodeVars_union_pi
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hT : P.T.IsTree) {k : ℕ}
    (hk : treeWidth P hT ≤ k) {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root)
    {D : AlgebraicDecisionDiagram V α} (hred : D.IsReduced)
    (hvars : D.vars ⊆ nodeVars P hT v ∪ P.pi v) : D.dagSize ≤ 2 ^ (k + 1) - 1 :=
  AlgebraicDecisionDiagram.dagSize_le_two_pow_sub_one hred
    (card_vars_le_of_subset_nodeVars_union_pi hT hk hv hvars)

end LinearOrderADDSizes

/-! ### Bipartite Incidence Graph and Treewidth Upper Bound -/

section IncidenceGraph

/-- Bipartite incidence graph of a conjunctive formula `f`: variable vertex `Sum.inl x` is
adjacent to constraint vertex `Sum.inr c` iff `x.1 ∈ c.1.vars`. -/
def incidenceGraph {V : Type*} [DecidableEq V] (f : ConjunctiveFormula V) :
    SimpleGraph (f.vars ⊕ {c // c ∈ f.clauses}) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr c => x.1 ∈ c.1.vars
    | Sum.inr c, Sum.inl x => x.1 ∈ c.1.vars
    | _, _ => False
  symm := ⟨by rintro (x | c) (y | d) h <;> exact h⟩
  loopless := ⟨by rintro (x | c) h <;> exact h⟩

@[simp, grind =]
theorem incidenceGraph_adj_inl_inr {V : Type*} [DecidableEq V] (f : ConjunctiveFormula V)
    (x : f.vars) (c : {c // c ∈ f.clauses}) :
    (incidenceGraph f).Adj (Sum.inl x) (Sum.inr c) ↔ x.1 ∈ c.1.vars := Iff.rfl

@[simp, grind =]
theorem incidenceGraph_adj_inr_inl {V : Type*} [DecidableEq V] (f : ConjunctiveFormula V)
    (c : {c // c ∈ f.clauses}) (x : f.vars) :
    (incidenceGraph f).Adj (Sum.inr c) (Sum.inl x) ↔ x.1 ∈ c.1.vars := Iff.rfl

lemma mem_uniquePath_support_between {Node : Type*} {T : SimpleGraph Node}
    (hT : T.IsTree) {r a b w : Node} (hab : hT.IsAncestor r a b)
    (hw : w ∈ (hT.uniquePath a b).support) : hT.IsAncestor r a w ∧ hT.IsAncestor r w b := by
  have hwb : hT.IsAncestor r w b := by
    rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support hab]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hw)
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hab
  have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hwb
  exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega), hwb⟩

private lemma finite_ncard_inl_image {V C : Type*} {fvars : Finset V}
    (U : Finset V) (hU : U ⊆ fvars) :
    let B : Set (fvars ⊕ C) := {w | ∃ x : fvars, w = Sum.inl x ∧ x.1 ∈ U}
    B.Finite ∧ B.ncard ≤ U.card := by
  classical
  intro B
  let S : Finset (fvars ⊕ C) := U.attach.image fun x ↦ (Sum.inl ⟨x.1, hU x.2⟩ : fvars ⊕ C)
  have hB : B = (S : Set (fvars ⊕ C)) := by
    ext w; simp only [B, S, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨x, _, hwx, hx⟩ ↦ ⟨x, hx, hwx.symm⟩,
      fun ⟨v, hv, hvw⟩ ↦ ⟨v, hU hv, hvw.symm, hv⟩⟩
  rw [hB, Set.ncard_coe_finset]
  exact ⟨S.finite_toSet, Finset.card_image_le.trans (by rw [Finset.card_attach])⟩

/-- For any project-join tree `P` of `f`, the incidence graph `incidenceGraph f` has treewidth
at most `treeWidth P hP.isTree`. -/
theorem incidenceGraph_hasTreewidthLe {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P) :
    (incidenceGraph f).HasTreewidthLe (treeWidth P hP.isTree) := by
  classical
  obtain ⟨hT, hbij, hdisj_pi, hunion_pi, hdesc⟩ := id hP
  change (incidenceGraph f).HasTreewidthLe (treeWidth P hT)
  let bag : Node → Set (f.vars ⊕ {c // c ∈ f.clauses}) := fun t ↦
    if ht : t ∈ treeLeaves P.T hT P.root then
      insert (Sum.inr ⟨P.gamma t, hbij.mapsTo ht⟩)
        {w | ∃ x : f.vars, w = Sum.inl x ∧ x.1 ∈ nodeVars P hT t}
    else {w | ∃ x : f.vars, w = Sum.inl x ∧ x.1 ∈ nodeVars P hT t ∪ P.pi t}
  have hmem_inl : ∀ (t : Node) (x : f.vars), Sum.inl x ∈ bag t ↔
      if t ∈ treeLeaves P.T hT P.root then x.1 ∈ nodeVars P hT t
      else x.1 ∈ nodeVars P hT t ∪ P.pi t := fun t x ↦ by dsimp only [bag]; split_ifs <;> simp
  have hmem_inr : ∀ (t : Node) (c : {c // c ∈ f.clauses}), Sum.inr c ∈ bag t ↔
      ∃ ht : t ∈ treeLeaves P.T hT P.root, P.gamma t = c.1 := fun t c ↦ by
    dsimp only [bag]; split_ifs with ht
    · simp only [Set.mem_insert_iff, Sum.inr.injEq, Subtype.ext_iff, Set.mem_ofPred_eq,
        reduceCtorEq, false_and, exists_false, or_false]
      exact ⟨fun h ↦ ⟨ht, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
    · simp [ht]
  refine SimpleGraph.HasTreewidthLe.of_finite (X := bag) ⟨⟨hT, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; rcases w with x | c
    · have hfx : x.1 ∈ (treeInternalNodes P.T hT P.root).biUnion P.pi := hunion_pi.symm ▸ x.2
      obtain ⟨t, htI, hxt⟩ := Finset.mem_biUnion.mp hfx
      have htL := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) htI
      refine ⟨t, (hmem_inl t x).mpr ?_⟩
      simp only [htL, ↓reduceIte]; exact Finset.mem_union_right _ hxt
    · obtain ⟨t, htL, hgt⟩ := hbij.surjOn c.2; exact ⟨t, (hmem_inr t c).mpr ⟨htL, hgt⟩⟩
  · intro u v hadj
    suffices ∀ (x : f.vars) (c : {c // c ∈ f.clauses}),
        x.1 ∈ c.1.vars → ∃ t, Sum.inl x ∈ bag t ∧ Sum.inr c ∈ bag t by
      rcases u with x | c <;> rcases v with y | d
      · simp [incidenceGraph] at hadj
      · exact this x d hadj
      · obtain ⟨t, hx, hc⟩ := this y c hadj; exact ⟨t, hc, hx⟩
      · simp [incidenceGraph] at hadj
    intro x c hxc; obtain ⟨t, htL, hgt⟩ := hbij.surjOn c.2
    refine ⟨t, (hmem_inl t x).mpr ?_, (hmem_inr t c).mpr ⟨htL, hgt⟩⟩
    have htL' : t ∈ treeLeaves P.T hT P.root := htL
    simp only [htL', ↓reduceIte, nodeVars_leaf P hT htL', hgt]; exact hxc
  · intro w; rcases w with x | c
    · have hfx : x.1 ∈ (treeInternalNodes P.T hT P.root).biUnion P.pi := hunion_pi.symm ▸ x.2
      obtain ⟨vx, hvxI, hxpi⟩ := Finset.mem_biUnion.mp hfx
      have hvxL := Finset.disjoint_right.mp
        (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hvxI
      have hvx_bag : Sum.inl x ∈ bag vx := (hmem_inl vx x).mpr (by
        simp only [hvxL, ↓reduceIte]; exact Finset.mem_union_right _ hxpi)
      have hchar : ∀ t : Node, Sum.inl x ∈ bag t ↔ t = vx ∨
          ∃ l ∈ treeLeaves P.T hT P.root,
            x.1 ∈ (P.gamma l).vars ∧ hT.IsAncestor P.root vx t ∧ hT.IsAncestor P.root t l := by
        intro t; rw [hmem_inl]; constructor
        · intro ht; split_ifs at ht with htL
          · rw [nodeVars_leaf P hT htL] at ht
            exact Or.inr ⟨t, htL, ht,
              (hT.mem_sector_iff).mp (hdesc vx hvxI x.1 hxpi t htL ht),
              hT.isAncestor_refl P.root t⟩
          · have htI := mem_treeInternalNodes_of_not_leaf htL
            rcases Finset.mem_union.mp ht with hnv | hpi
            · rw [nodeVars_eq_subtreeClauses_sdiff_subtreeElimVars hP hT t, Finset.mem_sdiff] at hnv
              obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hnv.1
              obtain ⟨l, hlL, hlS, rfl⟩ := (mem_subtreeClauses_iff P hT t c).mp hc
              have hvx_l : hT.IsAncestor P.root vx l :=
                (hT.mem_sector_iff).mp (hdesc vx hvxI x.1 hxpi l hlL hxc)
              have hnot : ¬ hT.IsAncestor P.root t vx := fun htv ↦
                hnv.2 ((mem_subtreeElimVars_iff P hT t x.1).mpr ⟨vx, hvxI, htv, hxpi⟩)
              rw [SimpleGraph.IsTree.isAncestor_def,
                ← hT.uniquePath_append_of_mem_support hlS, SimpleGraph.Walk.support_append] at hvx_l
              rcases List.mem_append.mp hvx_l with hvx_t | hvx_tl
              · exact Or.inr ⟨l, hlL, hxc, hvx_t, hlS⟩
              · exact (hnot (mem_uniquePath_support_between hT hlS
                  (List.mem_of_mem_tail hvx_tl)).1).elim
            · exact Or.inl (by_contra fun hne ↦ Finset.disjoint_left.mp
                (hdisj_pi htI hvxI hne) hpi hxpi)
        · rintro (rfl | ⟨l, hlL, hxl, hvxt, htl⟩)
          · simp only [hvxL, ↓reduceIte]; exact Finset.mem_union_right _ hxpi
          · split_ifs with htL
            · rw [nodeVars_leaf P hT htL]
              obtain rfl : l = t := by
                by_contra hne
                obtain ⟨u, hu, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨htl, hne⟩
                exact (mem_treeLeaves_iff P.T hT P.root t).mp htL u hu.1
              exact hxl
            · by_cases htv : t = vx
              · subst htv; exact Finset.mem_union_right _ hxpi
              · refine Finset.mem_union_left _ ?_
                rw [nodeVars_eq_subtreeClauses_sdiff_subtreeElimVars hP hT t, Finset.mem_sdiff]
                refine ⟨Finset.mem_biUnion.mpr ⟨P.gamma l,
                  (mem_subtreeClauses_iff P hT t (P.gamma l)).mpr ⟨l, hlL, htl, rfl⟩, hxl⟩, ?_⟩
                rw [mem_subtreeElimVars_iff]; rintro ⟨w, hwI, htw, hxpi_w⟩
                have hwv : w = vx := by_contra fun hne ↦
                  Finset.disjoint_left.mp (hdisj_pi hwI hvxI hne) hxpi_w hxpi
                exact htv (hT.isAncestor_antisymm (hwv ▸ htw) hvxt)
      have hreach : ∀ t (ht : Sum.inl x ∈ bag t),
          (P.T.induce {t | Sum.inl x ∈ bag t}).Reachable ⟨vx, hvx_bag⟩ ⟨t, ht⟩ := fun t ht ↦ by
        rcases (hchar t).mp ht with rfl | ⟨l, hlL, hxl, hvxt, htl⟩
        · exact SimpleGraph.Reachable.rfl
        · refine ⟨(hT.uniquePath vx t).induce {t | Sum.inl x ∈ bag t} fun w hw ↦ (hchar w).mpr ?_⟩
          obtain ⟨hvxw, hwt⟩ := mem_uniquePath_support_between hT hvxt hw
          exact Or.inr ⟨l, hlL, hxl, hvxw, hT.isAncestor_trans hwt htl⟩
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact (hreach t₁ ht₁).symm.trans (hreach t₂ ht₂)
    · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      obtain ⟨hl₁, hg₁⟩ := (hmem_inr t₁ c).mp ht₁; obtain ⟨hl₂, hg₂⟩ := (hmem_inr t₂ c).mp ht₂
      obtain rfl : t₁ = t₂ := hbij.injOn hl₁ hl₂ (hg₁.trans hg₂.symm)
      exact SimpleGraph.Reachable.rfl
  · dsimp only [bag]; split_ifs with ht
    · obtain ⟨hfin, hnc⟩ := finite_ncard_inl_image (nodeVars P hT t) (nodeVars_subset_fvars hP hT t)
      refine ⟨hfin.insert _, (Set.ncard_insert_le _ _).trans ?_⟩
      rw [← nodeSize_leaf P hT ht] at hnc
      exact (Nat.add_le_add_right hnc 1).trans
        (Nat.add_le_add_right (nodeSize_le_treeWidth P hT t) 1)
    · have htI := mem_treeInternalNodes_of_not_leaf ht
      obtain ⟨hfin, hnc⟩ := finite_ncard_inl_image (nodeVars P hT t ∪ P.pi t)
        (Finset.union_subset (nodeVars_subset_fvars hP hT t)
          ((Finset.subset_biUnion_of_mem P.pi htI).trans hunion_pi.subset))
      rw [← nodeSize_internal P hT htI] at hnc
      exact ⟨hfin, hnc.trans ((nodeSize_le_treeWidth P hT t).trans (Nat.le_succ _))⟩

/-- The treewidth of `incidenceGraph f` is at most `treeWidth P hP.isTree` for any valid
project-join tree `P` of `f`. -/
theorem incidenceGraph_treewidth_le {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P) :
    (incidenceGraph f).treewidth ≤ treeWidth P hP.isTree :=
  SimpleGraph.treewidth_le_iff.mpr (incidenceGraph_hasTreewidthLe hP)

end IncidenceGraph

/-! ### Formula Size and Operation Work Complexity (Lemma 7 and Theorem 3) -/

section TreeSumHelpers

variable {V Node : Type*} [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}

private noncomputable def treeSum (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (leafVal nodeVal : Node → ℕ) (v : Node) : ℕ :=
  if v ∈ treeLeaves P.T hT P.root then leafVal v
  else nodeVal v + ∑ u ∈ (nodeChildren P.T hT P.root v).attach, treeSum P hT leafVal nodeVal u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

private lemma treeSum_leaf (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (leafVal nodeVal : Node → ℕ) {v : Node} (hv : v ∈ treeLeaves P.T hT P.root) :
    treeSum P hT leafVal nodeVal v = leafVal v := by
  simp only [treeSum.eq_def, hv, ↓reduceIte]

private lemma treeSum_internal (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (leafVal nodeVal : Node → ℕ) {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    treeSum P hT leafVal nodeVal v =
      nodeVal v + ∑ u ∈ nodeChildren P.T hT P.root v, treeSum P hT leafVal nodeVal u := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [treeSum.eq_def]; split_ifs
  exact congrArg (nodeVal v + ·) (Finset.sum_attach _ _)

private lemma treeSum_add (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (l₁ l₂ n₁ n₂ : Node → ℕ) (v : Node) :
    treeSum P hT (fun w ↦ l₁ w + l₂ w) (fun w ↦ n₁ w + n₂ w) v =
      treeSum P hT l₁ n₁ v + treeSum P hT l₂ n₂ v := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [treeSum_leaf _ _ _ _ hv, treeSum_leaf _ _ _ _ hv, treeSum_leaf _ _ _ _ hv]
    · have hvI := mem_treeInternalNodes_of_not_leaf hv
      rw [treeSum_internal _ _ _ _ hvI, treeSum_internal _ _ _ _ hvI,
        treeSum_internal _ _ _ _ hvI]
      have hs : ∑ u ∈ nodeChildren P.T hT P.root v,
          treeSum P hT (fun w ↦ l₁ w + l₂ w) (fun w ↦ n₁ w + n₂ w) u =
          ∑ u ∈ nodeChildren P.T hT P.root v, (treeSum P hT l₁ n₁ u + treeSum P hT l₂ n₂ u) :=
        Finset.sum_congr rfl fun u hu ↦ ih u ((mem_nodeChildren_iff P.T hT P.root v u).mp hu)
      rw [hs, Finset.sum_add_distrib]; omega

private lemma treeSum_mul_le (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (n₁ n₂ : Node → ℕ) (C : ℕ) (hn : ∀ w, n₁ w ≤ n₂ w * C) (v : Node) :
    treeSum P hT (fun _ ↦ 0) n₁ v ≤ treeSum P hT (fun _ ↦ 0) n₂ v * C := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [treeSum_leaf _ _ _ _ hv, treeSum_leaf _ _ _ _ hv]; simp
    · have hvI := mem_treeInternalNodes_of_not_leaf hv
      rw [treeSum_internal _ _ _ _ hvI, treeSum_internal _ _ _ _ hvI, Nat.add_mul, Finset.sum_mul]
      exact Nat.add_le_add (hn v) (Finset.sum_le_sum fun u hu ↦
        ih u ((mem_nodeChildren_iff P.T hT P.root v u).mp hu))

end TreeSumHelpers

section ComplexityBounds

variable {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
  {f : ConjunctiveFormula V}

/-- Input size `|f| = ∑_{c ∈ C_f} |Vars(c)|` of a conjunctive formula `f`. -/
def formulaSize (f : ConjunctiveFormula V) : ℕ := ∑ c ∈ f.clauses, c.vars.card

/-- Subformula size `|f_v| = ∑_{c ∈ Φ(v)} |Vars(c)|` associated with node `v` of `P`. -/
noncomputable def subformulaSize {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : ℕ :=
  ∑ c ∈ subtreeClauses P hT v, c.vars.card

/-- At a leaf `v`, `subformulaSize P hT v` equals `(P.gamma v).vars.card`. -/
theorem subformulaSize_leaf {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) {v : Node}
    (hv : v ∈ treeLeaves P.T hT P.root) : subformulaSize P hT v = (P.gamma v).vars.card := by
  rw [subformulaSize, subtreeClauses_leaf P hT hv, Finset.sum_singleton]

/-- At an internal node `v`, `subformulaSize P hT v` sums `subformulaSize` over children. -/
theorem subformulaSize_internal {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    subformulaSize P hT v = ∑ u ∈ nodeChildren P.T hT P.root v, subformulaSize P hT u := by
  classical
  rw [subformulaSize, subtreeClauses_internal P hT hv]
  exact Finset.sum_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ disjoint_subtreeClauses_of_isChild_ne hP hT
    ((mem_nodeChildren_iff P.T hT P.root v u₁).mp hu₁)
    ((mem_nodeChildren_iff P.T hT P.root v u₂).mp hu₂) hne

/-- At `P.root`, `subformulaSize P hT P.root` equals `formulaSize f`. -/
theorem subformulaSize_root {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) : subformulaSize P hT P.root = formulaSize f := by
  rw [subformulaSize, subtreeClauses_root hP hT, formulaSize]

/-- ADD compilation work at a leaf constraint `c`. -/
def leafCompileWork {f : ConjunctiveFormula V} (c : ConstraintOn f.vars) : ℕ :=
  4 * (c.vars.card + 1) * 2 ^ c.vars.card * c.vars.card

/-- Children of `v` whose subformula has strictly positive variable count. -/
noncomputable def nonemptyChildren {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : Finset Node :=
  (nodeChildren P.T hT P.root v).filter fun u ↦ 0 < subformulaSize P hT u

/-- Variables eliminated at node `v` that appear in at least one constraint under `v`. -/
noncomputable def activeElimVars {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : Finset V :=
  P.pi v ∩ (subtreeClauses P hT v).biUnion ConstraintOn.vars

/-- ADD join work performed at internal node `v`. -/
noncomputable def nodeJoinWork {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : ℕ :=
  ((nonemptyChildren P hT v).card - 1) * (4 * (nodeSize P hT v + 1) * 2 ^ nodeSize P hT v)

/-- ADD variable-elimination and derivative-sign work performed at internal node `v`. -/
noncomputable def nodeElimWork {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : ℕ :=
  (activeElimVars P hT v).card * (8 * (nodeSize P hT v + 1) * 2 ^ nodeSize P hT v)

/-- Cumulative bottom-up ADD operation work `subtreeWork P hT v` in the subtree rooted at `v`. -/
noncomputable def subtreeWork {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : ℕ :=
  if v ∈ treeLeaves P.T hT P.root then leafCompileWork (P.gamma v)
  else nodeJoinWork P hT v + nodeElimWork P hT v +
    ∑ u ∈ (nodeChildren P.T hT P.root v).attach, subtreeWork P hT u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

/-- Total DPMS operation work `dpmsWork P hT`. -/
noncomputable def dpmsWork {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) : ℕ :=
  subtreeWork P hT P.root + 4 * (treeWidth P hT + 1) * f.vars.card

private lemma leafW_le {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) {k : ℕ} (hk : treeWidth P hT ≤ k) (v : Node) :
    treeSum P hT (fun w ↦ leafCompileWork (P.gamma w)) (fun _ ↦ 0) v ≤
      4 * (k + 1) * 2 ^ k * subformulaSize P hT v := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [treeSum_leaf _ _ _ _ hv, subformulaSize_leaf P hT hv, leafCompileWork]
      have hm : (P.gamma v).vars.card ≤ k := by
        rw [← nodeVars_leaf P hT hv]
        exact (card_nodeVars_le_nodeSize P hT v).trans ((nodeSize_le_treeWidth P hT v).trans hk)
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hm 1))
          (Nat.pow_le_pow_right (by omega) hm))
    · have hvI := mem_treeInternalNodes_of_not_leaf hv
      rw [treeSum_internal _ _ _ _ hvI, zero_add, subformulaSize_internal hP hT hvI, Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu ↦ ih u ((mem_nodeChildren_iff P.T hT P.root v u).mp hu)

private lemma joinC_le {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) :
    treeSum P hT (fun _ ↦ 0) (fun w ↦ (nonemptyChildren P hT w).card - 1) v ≤
      subformulaSize P hT v := by
  classical
  let joinC := treeSum P hT (fun _ ↦ 0) (fun w ↦ (nonemptyChildren P hT w).card - 1)
  let nzClauses : Node → Finset (ConstraintOn f.vars) := fun w ↦
    (subtreeClauses P hT w).filter fun c ↦ 0 < c.vars.card
  have hnz_le : ∀ w, (nzClauses w).card ≤ subformulaSize P hT w := fun w ↦ by
    calc (nzClauses w).card = ∑ _c ∈ nzClauses w, 1 := by simp
      _ ≤ ∑ c ∈ nzClauses w, c.vars.card :=
          Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ ≤ subformulaSize P hT w := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hjoin : ∀ w, joinC w ≤ (nzClauses w).card - 1 := fun w ↦ by
    induction w using treeInduction P.T hT P.root with
    | hstep w ih =>
      by_cases hw : w ∈ treeLeaves P.T hT P.root
      · change treeSum P hT (fun _ ↦ 0) (fun w ↦ (nonemptyChildren P hT w).card - 1) w ≤ _
        rw [treeSum_leaf _ _ _ _ hw]; simp
      · have hwI := mem_treeInternalNodes_of_not_leaf hw
        change treeSum P hT (fun _ ↦ 0) (fun w ↦ (nonemptyChildren P hT w).card - 1) w ≤ _
        rw [treeSum_internal _ _ _ _ hwI]
        have hnz_eq : (nzClauses w).card =
            ∑ u ∈ nodeChildren P.T hT P.root w, (nzClauses u).card := by
          simp only [nzClauses, subtreeClauses_internal P hT hwI, Finset.filter_biUnion]
          exact Finset.card_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ Finset.disjoint_filter_filter
            (disjoint_subtreeClauses_of_isChild_ne hP hT
              ((mem_nodeChildren_iff P.T hT P.root w u₁).mp hu₁)
              ((mem_nodeChildren_iff P.T hT P.root w u₂).mp hu₂) hne)
        have hpos_iff : ∀ u, 1 ≤ (nzClauses u).card ↔ 0 < subformulaSize P hT u := fun u ↦ by
          refine ⟨fun h ↦ lt_of_lt_of_le h (hnz_le u), fun h ↦ ?_⟩
          by_contra h0
          have hemp : nzClauses u = ∅ := Finset.card_eq_zero.mp (by omega)
          have hsub0 : subformulaSize P hT u = 0 := Finset.sum_eq_zero fun c hc ↦ by
            by_contra hc0
            exact Finset.notMem_empty c
              (hemp ▸ Finset.mem_filter.mpr ⟨hc, Nat.pos_of_ne_zero hc0⟩)
          omega
        have hsum_ne : ∑ u ∈ nodeChildren P.T hT P.root w, joinC u =
            ∑ u ∈ nonemptyChildren P hT w, joinC u := by
          rw [← Finset.sum_filter_add_sum_filter_not (nodeChildren P.T hT P.root w)
            (fun u ↦ 0 < subformulaSize P hT u)]
          have h0 : ∑ u ∈ (nodeChildren P.T hT P.root w).filter
              (fun u ↦ ¬ 0 < subformulaSize P hT u), joinC u = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              have hle := ih u ((mem_nodeChildren_iff P.T hT P.root w u).mp
                (Finset.mem_filter.mp hu).1)
              have h0' : (nzClauses u).card = 0 := by
                by_contra hne; exact (Finset.mem_filter.mp hu).2 ((hpos_iff u).mp (by omega))
              omega
          rw [h0, add_zero]; rfl
        have hsub_sum : ∑ u ∈ nonemptyChildren P hT w, joinC u +
            (nonemptyChildren P hT w).card ≤ (nzClauses w).card := by
          calc ∑ u ∈ nonemptyChildren P hT w, joinC u + (nonemptyChildren P hT w).card
              = ∑ u ∈ nonemptyChildren P hT w, (joinC u + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ u ∈ nonemptyChildren P hT w, (nzClauses u).card :=
              Finset.sum_le_sum fun u hu ↦ by
                have h1 : 1 ≤ (nzClauses u).card := (hpos_iff u).mpr (Finset.mem_filter.mp hu).2
                have hih := ih u ((mem_nodeChildren_iff P.T hT P.root w u).mp
                  (Finset.mem_filter.mp hu).1)
                omega
            _ ≤ ∑ u ∈ nodeChildren P.T hT P.root w, (nzClauses u).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (nzClauses w).card := hnz_eq.symm
        change ((nonemptyChildren P hT w).card - 1) +
          ∑ u ∈ nodeChildren P.T hT P.root w, joinC u ≤ (nzClauses w).card - 1
        rw [hsum_ne]
        by_cases hne_ch : (nonemptyChildren P hT w).card = 0
        · have hemp : nonemptyChildren P hT w = ∅ := Finset.card_eq_zero.mp hne_ch
          simp [hemp]
        · omega
  exact (hjoin v).trans ((Nat.sub_le _ 1).trans (hnz_le v))

private noncomputable def subtreeActiveVars {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) (v : Node) : Finset V :=
  if v ∈ treeLeaves P.T hT P.root then ∅
  else activeElimVars P hT v ∪
    (nodeChildren P.T hT P.root v).attach.biUnion fun u ↦ subtreeActiveVars P hT u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

private lemma elimC_le {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) :
    treeSum P hT (fun _ ↦ 0) (fun w ↦ (activeElimVars P hT w).card) v ≤ subformulaSize P hT v := by
  classical
  let elimC := treeSum P hT (fun _ ↦ 0) (fun w ↦ (activeElimVars P hT w).card)
  have hspec : ∀ w, subtreeActiveVars P hT w ⊆ subtreeElimVars P hT w ∧
      subtreeActiveVars P hT w ⊆ (subtreeClauses P hT w).biUnion ConstraintOn.vars ∧
      elimC w = (subtreeActiveVars P hT w).card := fun w ↦ by
    induction w using treeInduction P.T hT P.root with
    | hstep w ih =>
      by_cases hw : w ∈ treeLeaves P.T hT P.root
      · rw [subtreeActiveVars.eq_def]; simp only [hw, ↓reduceIte]
        dsimp only [elimC]; rw [treeSum_leaf _ _ _ _ hw]
        exact ⟨Finset.empty_subset _, Finset.empty_subset _, by simp⟩
      · have hwI := mem_treeInternalNodes_of_not_leaf hw
        rw [subtreeActiveVars.eq_def]; simp only [hw, ↓reduceIte]
        rw [Finset.attach_biUnion (s := nodeChildren P.T hT P.root w)]
        refine ⟨?_, ?_, ?_⟩
        · rw [subtreeElimVars_internal P hT hwI]
          exact Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_left)
            ((Finset.biUnion_mono fun u hu ↦
              (ih u ((mem_nodeChildren_iff P.T hT P.root w u).mp hu)).1).trans
              Finset.subset_union_right)
        · rw [subtreeClauses_internal P hT hwI, Finset.biUnion_biUnion]
          exact Finset.union_subset (Finset.inter_subset_right.trans (by
            rw [subtreeClauses_internal P hT hwI, Finset.biUnion_biUnion]))
            (Finset.biUnion_mono fun u hu ↦
              (ih u ((mem_nodeChildren_iff P.T hT P.root w u).mp hu)).2.1)
        · have hdisj_ch : ∀ u₁ ∈ nodeChildren P.T hT P.root w,
              ∀ u₂ ∈ nodeChildren P.T hT P.root w, u₁ ≠ u₂ →
              Disjoint (subtreeActiveVars P hT u₁) (subtreeActiveVars P hT u₂) :=
              fun u₁ hu₁ u₂ hu₂ hne ↦
            Disjoint.mono (ih u₁ ((mem_nodeChildren_iff P.T hT P.root w u₁).mp hu₁)).1
              (ih u₂ ((mem_nodeChildren_iff P.T hT P.root w u₂).mp hu₂)).1
              (disjoint_subtreeElimVars_of_isChild_ne hP hT
                ((mem_nodeChildren_iff P.T hT P.root w u₁).mp hu₁)
                ((mem_nodeChildren_iff P.T hT P.root w u₂).mp hu₂) hne)
          have hdisj_w : Disjoint (activeElimVars P hT w)
              ((nodeChildren P.T hT P.root w).biUnion (subtreeActiveVars P hT)) := by
            rw [Finset.disjoint_left]; intro x hxw hxch
            rcases Finset.mem_biUnion.mp hxch with ⟨u, hu, hxu⟩
            have hchild := (mem_nodeChildren_iff P.T hT P.root w u).mp hu
            obtain ⟨z, hzI, hzS, hxpi⟩ := (mem_subtreeElimVars_iff P hT u x).mp
              ((ih u hchild).1 hxu)
            obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
            have hne : w ≠ z := fun h ↦ hP.isTree.notMem_sector_of_isChild hchild (h ▸ hzS)
            exact Finset.disjoint_left.mp (hP.pairwiseDisjoint_pi hwI hzI hne)
              (Finset.inter_subset_left hxw) hxpi
          dsimp only [elimC]; rw [treeSum_internal _ _ _ _ hwI]
          rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_biUnion hdisj_ch]
          congr 1; exact Finset.sum_congr rfl fun u hu ↦
            (ih u ((mem_nodeChildren_iff P.T hT P.root w u).mp hu)).2.2
  obtain ⟨_, hsub, hcard⟩ := hspec v
  change elimC v ≤ subformulaSize P hT v
  rw [hcard]; exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Lemma 7 (`subtreeWork_le`)**: If `treeWidth P hT ≤ k`, then `subtreeWork P hT v` is bounded
by `16 * (k + 1) * 2 ^ k * subformulaSize P hT v`. -/
theorem subtreeWork_le {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) {k : ℕ} (hk : treeWidth P hT ≤ k) (v : Node) :
    subtreeWork P hT v ≤ 16 * (k + 1) * 2 ^ k * subformulaSize P hT v := by
  have hsub_eq : subtreeWork P hT v = treeSum P hT (fun w ↦ leafCompileWork (P.gamma w))
      (fun w ↦ nodeJoinWork P hT w + nodeElimWork P hT w) v := by
    induction v using treeInduction P.T hT P.root with
    | hstep v ih =>
      rw [subtreeWork.eq_def, treeSum.eq_def]; split_ifs
      · rfl
      · congr 1; exact Finset.sum_congr rfl fun u hu ↦
          ih u.1 ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)
  have hsplit : treeSum P hT (fun w ↦ leafCompileWork (P.gamma w))
      (fun w ↦ nodeJoinWork P hT w + nodeElimWork P hT w) v =
      treeSum P hT (fun w ↦ leafCompileWork (P.gamma w)) (fun _ ↦ 0) v +
      (treeSum P hT (fun _ ↦ 0) (nodeJoinWork P hT) v +
       treeSum P hT (fun _ ↦ 0) (nodeElimWork P hT) v) := by
    rw [← treeSum_add, ← treeSum_add]; simp
  have hunit : ∀ w, 4 * (nodeSize P hT w + 1) * 2 ^ nodeSize P hT w ≤ 4 * (k + 1) * 2 ^ k :=
      fun w ↦
    have hsz : nodeSize P hT w ≤ k := (nodeSize_le_treeWidth P hT w).trans hk
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hsz 1))
      (Nat.pow_le_pow_right (by omega) hsz)
  have hj_le : treeSum P hT (fun _ ↦ 0) (nodeJoinWork P hT) v ≤
      4 * (k + 1) * 2 ^ k * subformulaSize P hT v :=
    (treeSum_mul_le P hT (nodeJoinWork P hT) (fun w ↦ (nonemptyChildren P hT w).card - 1)
      (4 * (k + 1) * 2 ^ k) (fun w ↦ Nat.mul_le_mul_left _ (hunit w)) v).trans
      ((Nat.mul_le_mul_right _ (joinC_le hP hT v)).trans (by rw [mul_comm]))
  have he_le : treeSum P hT (fun _ ↦ 0) (nodeElimWork P hT) v ≤
      8 * (k + 1) * 2 ^ k * subformulaSize P hT v :=
    (treeSum_mul_le P hT (nodeElimWork P hT) (fun w ↦ (activeElimVars P hT w).card)
      (8 * (k + 1) * 2 ^ k) (fun w ↦ Nat.mul_le_mul_left _ (by
        rw [show 8 * (nodeSize P hT w + 1) * 2 ^ nodeSize P hT w =
          2 * (4 * (nodeSize P hT w + 1) * 2 ^ nodeSize P hT w) by ring,
          show 8 * (k + 1) * 2 ^ k = 2 * (4 * (k + 1) * 2 ^ k) by ring]
        exact Nat.mul_le_mul_left 2 (hunit w))) v).trans
      ((Nat.mul_le_mul_right _ (elimC_le hP hT v)).trans (by rw [mul_comm]))
  calc subtreeWork P hT v
      = treeSum P hT (fun w ↦ leafCompileWork (P.gamma w)) (fun _ ↦ 0) v +
          (treeSum P hT (fun _ ↦ 0) (nodeJoinWork P hT) v +
           treeSum P hT (fun _ ↦ 0) (nodeElimWork P hT) v) := hsub_eq.trans hsplit
    _ ≤ 4 * (k + 1) * 2 ^ k * subformulaSize P hT v +
          (4 * (k + 1) * 2 ^ k * subformulaSize P hT v +
           8 * (k + 1) * 2 ^ k * subformulaSize P hT v) :=
        Nat.add_le_add (leafW_le hP hT hk v) (Nat.add_le_add hj_le he_le)
    _ = 16 * (k + 1) * 2 ^ k * subformulaSize P hT v := by ring

/-- **Theorem 3 (General DPMS Complexity Bound)**: If `treeWidth P hT ≤ k`, then `dpmsWork P hT`
is bounded by `20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card)`. -/
theorem dpmsWork_le {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) {k : ℕ} (hk : treeWidth P hT ≤ k) :
    dpmsWork P hT ≤ 20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card) := by
  rw [dpmsWork]
  have hsub : subtreeWork P hT P.root ≤ 16 * (k + 1) * 2 ^ k * formulaSize f := by
    rw [← subformulaSize_root hP hT]; exact subtreeWork_le hP hT hk P.root
  have hmax : 4 * (treeWidth P hT + 1) * f.vars.card ≤ 4 * (k + 1) * 2 ^ k * f.vars.card := by
    calc 4 * (treeWidth P hT + 1) * f.vars.card
        ≤ 4 * (k + 1) * f.vars.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hk 1))
      _ = 4 * (k + 1) * 1 * f.vars.card := by ring
      _ ≤ 4 * (k + 1) * 2 ^ k * f.vars.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.one_le_two_pow)
  calc subtreeWork P hT P.root + 4 * (treeWidth P hT + 1) * f.vars.card
      ≤ 16 * (k + 1) * 2 ^ k * formulaSize f + 4 * (k + 1) * 2 ^ k * f.vars.card :=
        Nat.add_le_add hsub hmax
    _ = 20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card) -
          (4 * (k + 1) * 2 ^ k * formulaSize f + 16 * (k + 1) * 2 ^ k * f.vars.card) := by
        have hring : 20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card) =
            (16 * (k + 1) * 2 ^ k * formulaSize f + 4 * (k + 1) * 2 ^ k * f.vars.card) +
            (4 * (k + 1) * 2 ^ k * formulaSize f + 16 * (k + 1) * 2 ^ k * f.vars.card) := by ring
        omega
    _ ≤ 20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card) := Nat.sub_le _ _

/-- **Theorem 3 (Exact `O(k * 2^k * |f|)` Bound)**: When `f` has at least one constraint, every
constraint has nonempty variable scope, and `f.vars ⊆ f.clauses.biUnion ConstraintOn.vars`,
`dpmsWork P hT ≤ 80 * k * 2 ^ k * formulaSize f`. -/
theorem dpmsWork_le_of_nonempty_clauses {P : ProjectJoinTree V (ConstraintOn f.vars) Node}
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) {k : ℕ} (hk : treeWidth P hT ≤ k)
    (hne_clauses : f.clauses.Nonempty) (hne_vars : ∀ c ∈ f.clauses, c.vars.Nonempty)
    (hcover : f.vars ⊆ f.clauses.biUnion ConstraintOn.vars) :
    dpmsWork P hT ≤ 80 * k * 2 ^ k * formulaSize f := by
  have hvars_le : f.vars.card ≤ formulaSize f :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hk_pos : 1 ≤ k := by
    obtain ⟨c, hc⟩ := hne_clauses; obtain ⟨x, hx⟩ := hne_vars c hc
    have hxf : x ∈ f.vars := c.vars_subset hx
    have hxf_pi : x ∈ (treeInternalNodes P.T hT P.root).biUnion P.pi :=
      (Subsingleton.elim hP.isTree hT ▸ hP.biUnion_pi).symm ▸ hxf
    obtain ⟨v₀, hv₀, hxv₀⟩ := Finset.mem_biUnion.mp hxf_pi
    have h1 : 1 ≤ (nodeVars P hT v₀ ∪ P.pi v₀).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_union_right _ hxv₀⟩
    rw [← nodeSize_internal P hT hv₀] at h1
    exact h1.trans ((nodeSize_le_treeWidth P hT v₀).trans hk)
  calc dpmsWork P hT
      ≤ 20 * (k + 1) * 2 ^ k * (formulaSize f + f.vars.card) := dpmsWork_le hP hT hk
    _ ≤ 20 * (2 * k) * 2 ^ k * (formulaSize f + formulaSize f) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (by omega)))
          (Nat.add_le_add_left hvars_le _)
    _ = 80 * k * 2 ^ k * formulaSize f := by ring

/-- **Theorem 3 (Graded `O(k * 2^k * |f|)` Bound)**: For any `(X, Y)`-graded project-join tree
`P` of width at most `k` on a nonempty formula `f`,
`dpmsWork P hG.2.2.choose.isTree ≤ 80 * k * 2 ^ k * formulaSize f`. -/
theorem graded_dpmsWork_le_of_nonempty_clauses
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) {k : ℕ}
    (hk : treeWidth P hG.2.2.choose.isTree ≤ k)
    (hne_clauses : f.clauses.Nonempty) (hne_vars : ∀ c ∈ f.clauses, c.vars.Nonempty)
    (hcover : f.vars ⊆ f.clauses.biUnion ConstraintOn.vars) :
    dpmsWork P hG.2.2.choose.isTree ≤ 80 * k * 2 ^ k * formulaSize f :=
  dpmsWork_le_of_nonempty_clauses hG.2.2.choose hG.2.2.choose.isTree hk hne_clauses hne_vars hcover

end ComplexityBounds

end Papers.arxiv_2205_03747
