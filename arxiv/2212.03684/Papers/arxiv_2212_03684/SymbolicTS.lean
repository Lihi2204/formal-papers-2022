module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Thomas Bäck, Alfons
   Laarman, "A Decision Diagram Operation for Reachability", arXiv:2212.03684,
   https://arxiv.org/abs/2212.03684, DOI: https://doi.org/10.1007/978-3-031-27481-7_29. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation
public import Cslib.Foundations.Semantics.LTS.SetImage
public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2212_03684.Defs

import Mathlib.Data.Fintype.Powerset

/-!
# Branching Program DAG Bridge, Symbolic Transition Systems, and Fixed-Point Loops

This module connects `DecisionDiagram` to DAG branching programs
(`Cslib.BranchingPrograms.BranchingProgram`), formalizes symbolic transition systems and
reachability semantics (`main.tex:541-627, 925, 1199`) via `Cslib.LTS`,
`Relation.RelatesInSteps`, and Mathlib's Knaster–Tarski `OrderHom.lfp`, and provides the generic
fuel-free inflationary fixed-point loop `fixpointLoop` and schedule-invariance theorem used to
prove every algorithm transformation in Appendix A (`main.tex:1179-1322`).

## Main definitions

- `Papers.arxiv_2212_03684.DecisionDiagram.toGraph`,
  `Papers.arxiv_2212_03684.DecisionDiagram.toBranchingProgram`,
  `Papers.arxiv_2212_03684.DecisionDiagram.ofOrderedGraph`: equivalence between ordered
  decision diagrams and DAG branching programs.
- `Papers.arxiv_2212_03684.relImage`, `reachableStates`, `relImageSteps`,
  `reachStepOrderHom`, `extendLocalRel`: symbolic image and reachability `S.R*`.
- `Papers.arxiv_2212_03684.fixpointLoop`, `fixpointLoopSteps`: fuel-free well-founded
  inflationary fixed-point loop and exact iteration counter.

## Main results

- `Papers.arxiv_2212_03684.DecisionDiagram.eval_toBranchingProgram`,
  `Papers.arxiv_2212_03684.DecisionDiagram.eval_ofOrderedGraph`: semantic equivalence of
  decision diagrams and DAG branching programs.
- `Papers.arxiv_2212_03684.reachableStates_eq_lfp`: Knaster–Tarski characterization of `S.R*`.
- `Papers.arxiv_2212_03684.reachableStates_eq_iUnion_steps`: `S.R* = ⋃ k, S.R^k`.
- `Papers.arxiv_2212_03684.fixpointLoop_eq_of_closed_and_invariant`: general fixed-point
  schedule-invariance theorem justifying all loop transformations and permutations in Appendix A.
-/

public section

namespace Papers.arxiv_2212_03684

namespace DecisionDiagram

/-! ### Exact DAG / Branching Program bridge (`Cslib.BranchingPrograms`) -/

/-- The finite set of all distinct subdiagrams reachable from `d` (maximal isomorphic-subgraph
sharing, corresponding to the unique table in Section 2.1, `main.tex:381-394`). -/
def subdiagrams {m : ℕ} : DecisionDiagram m → Finset (DecisionDiagram m)
  | .leaf b => {.leaf b}
  | .branch v ch => insert (.branch v ch) (Finset.univ.biUnion fun a => subdiagrams (ch a))

/-- Every diagram belongs to its own `subdiagrams` finset. -/
theorem mem_subdiagrams_self {m : ℕ} (d : DecisionDiagram m) : d ∈ d.subdiagrams := by
  cases d with
  | leaf _ => simp [subdiagrams]
  | branch v ch => simp [subdiagrams]

/-- Every child of a branch node in `d.subdiagrams` also lies in `d.subdiagrams`. -/
theorem mem_subdiagrams_child {m : ℕ} {d : DecisionDiagram m} {v : ℕ}
    {ch : Fin m → DecisionDiagram m} (h : .branch v ch ∈ d.subdiagrams) (a : Fin m) :
    ch a ∈ d.subdiagrams := by
  induction d with
  | leaf b =>
    simp only [subdiagrams, Finset.mem_singleton] at h
    cases h
  | branch v' ch' ih =>
    simp only [subdiagrams, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at h
    rcases h with heq | ⟨a', ha'⟩
    · cases heq
      simp only [subdiagrams, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      right
      exact ⟨a, mem_subdiagrams_self (ch a)⟩
    · simp only [subdiagrams, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      right
      exact ⟨a', ih a' ha'⟩

/-- Every subdiagram of an `Ordered n k` diagram is `Ordered n k`. -/
theorem Ordered.of_mem_subdiagrams {m n : ℕ} {d : DecisionDiagram m} :
    ∀ {k : ℕ}, d.Ordered n k → ∀ {u : DecisionDiagram m}, u ∈ d.subdiagrams → u.Ordered n k := by
  induction d with
  | leaf b =>
    intro k _ u hu
    simp only [subdiagrams, Finset.mem_singleton] at hu
    subst hu
    exact ordered_leaf n k b
  | branch v ch ih =>
    intro k hord u hu
    simp only [subdiagrams, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hu
    rcases hu with rfl | ⟨a, ha⟩
    · exact hord
    · rw [ordered_branch_iff] at hord
      rcases hord with ⟨hkv, _, hch⟩
      exact (ih a (hch a) ha).mono_level (by omega)

/-- Structural height of a decision diagram (used as an acyclic DAG rank). -/
def depth {m : ℕ} : DecisionDiagram m → ℕ
  | .leaf _ => 0
  | .branch _ ch => 1 + Finset.univ.sup (fun a => depth (ch a))

/-- Every child of a branch node has strictly smaller `depth`. -/
theorem depth_lt_branch {m : ℕ} (v : ℕ) (ch : Fin m → DecisionDiagram m) (a : Fin m) :
    (ch a).depth < (DecisionDiagram.branch v ch).depth := by
  simp only [depth]
  have hle : (ch a).depth ≤ Finset.univ.sup (fun b => (ch b).depth) :=
    Finset.le_sup (f := fun b => (ch b).depth) (Finset.mem_univ a)
  omega

/-- Converts an `Ordered n 0` decision diagram into a maximally shared acyclic
`Cslib.BranchingPrograms.BranchingProgram.Graph` whose vertices are its distinct subdiagrams. -/
def toGraph {m n : ℕ} (d : DecisionDiagram m) (hd : d.Ordered n 0) :
    Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) {u // u ∈ d.subdiagrams} where
  start := ⟨d, mem_subdiagrams_self d⟩
  node u :=
    match h : u.val with
    | .leaf b => .sink b
    | .branch v ch =>
      have hv : v < n := by
        have ho := hd.of_mem_subdiagrams u.property
        rw [h, ordered_branch_iff] at ho
        exact ho.2.1
      .branch ⟨v, hv⟩ (fun a => ⟨ch a, mem_subdiagrams_child (h ▸ u.property) a⟩)
  rank u := u.val.depth
  rank_lt u i next a hstep := by
    rcases u with ⟨uval, hu⟩
    cases uval with
    | leaf b => cases hstep
    | branch v ch =>
      simp only at hstep
      injection hstep with _ hnext
      have ha : (next a).val = ch a := by
        have := congrFun hnext a
        exact congrArg Subtype.val this.symm
      rw [ha]
      exact depth_lt_branch v ch a

/-- Compiles an `Ordered n 0` decision diagram into a `Cslib.BranchingPrograms.BranchingProgram`
whose size equals the number of distinct shared subdiagrams (`d.subdiagrams.card`). -/
noncomputable def toBranchingProgram {m n : ℕ} (d : DecisionDiagram m) (hd : d.Ordered n 0) :
    Cslib.BranchingPrograms.BranchingProgram (Fin n) (Fin m) :=
  (d.toGraph hd).toBranchingProgram

/-- The size of the compiled branching program equals the number of distinct shared nodes. -/
theorem size_toBranchingProgram {m n : ℕ} (d : DecisionDiagram m) (hd : d.Ordered n 0) :
    (d.toBranchingProgram hd).size = d.subdiagrams.card := by
  simp only [toBranchingProgram,
    Cslib.BranchingPrograms.BranchingProgram.Graph.size_toBranchingProgram,
    Fintype.card_coe]

/-- Helper: `toGraph` evaluates each subdiagram vertex identically to `DecisionDiagram.eval`. -/
private theorem evalNode_toGraph {m n : ℕ} (d : DecisionDiagram m) (hd : d.Ordered n 0)
    (x : Fin n → Fin m) :
    ∀ (u : {u // u ∈ d.subdiagrams}), (d.toGraph hd).evalNode x u = u.val.eval x := by
  intro u
  rcases u with ⟨uval, hu⟩
  induction uval with
  | leaf b =>
    rw [eval_leaf]
    exact Cslib.BranchingPrograms.BranchingProgram.Graph.evalNode_sink x (b := b) rfl
  | branch v ch ih =>
    have hv : v < n := ((ordered_branch_iff n 0 v ch).mp (hd.of_mem_subdiagrams hu)).2.1
    have hstep :
        (d.toGraph hd).node ⟨.branch v ch, hu⟩ =
          .branch ⟨v, hv⟩ (fun a => ⟨ch a, mem_subdiagrams_child hu a⟩) := rfl
    rw [Cslib.BranchingPrograms.BranchingProgram.Graph.evalNode_branch x hstep]
    rw [eval_branch v ch x hv]
    exact ih (x ⟨v, hv⟩) (mem_subdiagrams_child hu (x ⟨v, hv⟩))

/-- Compiling an ordered decision diagram to a `Cslib.BranchingPrograms.BranchingProgram`
preserves its Boolean function semantics exactly. -/
theorem eval_toBranchingProgram {m n : ℕ} (d : DecisionDiagram m) (hd : d.Ordered n 0)
    (x : Fin n → Fin m) :
    (d.toBranchingProgram hd).eval x = d.eval x := by
  rw [toBranchingProgram,
    Cslib.BranchingPrograms.BranchingProgram.Graph.eval_toBranchingProgram]
  exact evalNode_toGraph d hd x ⟨d, mem_subdiagrams_self d⟩

/-- A `BranchingProgram.Graph (Fin n) (Fin m) Node` is ordered (`IsOrderedGraph`) if along every
edge from a query node labeled `i` to a child query node labeled `j`, we have `i < j`
(`main.tex:321-323`). -/
def IsOrderedGraph {m n : ℕ} {Node : Type*}
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node) : Prop :=
  ∀ (u : Node) (i : Fin n) (next : Fin m → Node),
    G.node u = .branch i next →
      ∀ (a : Fin m) (j : Fin n) (next' : Fin m → Node),
        G.node (next a) = .branch j next' → i.val < j.val

/-- Unrolls a ranked acyclic DAG node `u` of `G` into a `DecisionDiagram m`. -/
def ofGraphNode {m n : ℕ} {Node : Type*}
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node) (u : Node) :
    DecisionDiagram m :=
  match h : G.node u with
  | .sink b => .leaf b
  | .branch i next =>
    .branch i.val (fun a =>
      have : G.rank (next a) < G.rank u := G.rank_lt u i next a h
      ofGraphNode G (next a))
termination_by G.rank u

/-- Unrolls an ordered DAG `BranchingProgram.Graph` from its start node into a
`DecisionDiagram m`. -/
def ofOrderedGraph {m n : ℕ} {Node : Type*}
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node) :
    DecisionDiagram m :=
  ofGraphNode G G.start

/-- Unrolling an ordered graph preserves orderedness at every vertex. -/
theorem ordered_ofGraphNode {m n : ℕ} {Node : Type*}
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node)
    (hord : IsOrderedGraph G) (u : Node) (k : ℕ)
    (hk : ∀ i next, G.node u = .branch i next → k ≤ i.val) :
    (ofGraphNode G u).Ordered n k := by
  rw [ofGraphNode]
  split
  · exact ordered_leaf n k _
  · rename_i i next hnode
    have hi : k ≤ i.val := hk i next hnode
    rw [ordered_branch_iff]
    refine ⟨hi, i.isLt, fun a => ?_⟩
    have : G.rank (next a) < G.rank u := G.rank_lt u i next a hnode
    exact ordered_ofGraphNode G hord (next a) (i.val + 1) fun j next' hj =>
      Nat.succ_le_of_lt (hord u i next hnode a j next' hj)
termination_by G.rank u

/-- Unrolling an ordered `BranchingProgram.Graph` produces an `Ordered n 0` decision diagram. -/
theorem ordered_ofOrderedGraph {m n : ℕ} {Node : Type*}
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node)
    (hord : IsOrderedGraph G) :
    (ofOrderedGraph G).Ordered n 0 :=
  ordered_ofGraphNode G hord G.start 0 (fun _ _ _ => Nat.zero_le _)

/-- Evaluating an unrolled graph node matches `BranchingProgram.Graph.evalNode`. -/
theorem eval_ofGraphNode {m n : ℕ} {Node : Type*} [Fintype Node]
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node)
    (x : Fin n → Fin m) (u : Node) :
    (ofGraphNode G u).eval x = G.evalNode x u := by
  rw [ofGraphNode]
  split
  · rename_i b hnode
    rw [eval_leaf, Cslib.BranchingPrograms.BranchingProgram.Graph.evalNode_sink x hnode]
  · rename_i i next hnode
    rw [eval_branch i.val _ x i.isLt,
      Cslib.BranchingPrograms.BranchingProgram.Graph.evalNode_branch x hnode]
    have : G.rank (next (x i)) < G.rank u := G.rank_lt u i next (x i) hnode
    exact eval_ofGraphNode G x (next (x i))
termination_by G.rank u

/-- Unrolling an ordered `BranchingProgram.Graph` preserves Boolean function semantics. -/
theorem eval_ofOrderedGraph {m n : ℕ} {Node : Type*} [Fintype Node]
    (G : Cslib.BranchingPrograms.BranchingProgram.Graph (Fin n) (Fin m) Node)
    (x : Fin n → Fin m) :
    (ofOrderedGraph G).eval x = G.toBranchingProgram.eval x := by
  rw [ofOrderedGraph, eval_ofGraphNode,
    Cslib.BranchingPrograms.BranchingProgram.Graph.eval_toBranchingProgram]

end DecisionDiagram

/-! ### Symbolic transition systems, `Image`, and Knaster–Tarski reachability -/

/-- One-step symbolic relational image `S.R = {y | ∃ x ∈ S, R x y}` (Eq. 3,
`main.tex:598-601`). -/
def relImage {α : Type*} (S : Set α) (R : α → α → Prop) : Set α :=
  {y | ∃ x ∈ S, R x y}

/-- Membership characterization of `relImage`. -/
theorem mem_relImage {α : Type*} {S : Set α} {R : α → α → Prop} {y : α} :
    y ∈ relImage S R ↔ ∃ x ∈ S, R x y :=
  Iff.rfl

/-- `relImage` is monotone in the state set `S`. -/
theorem relImage_mono {α : Type*} {S₁ S₂ : Set α} {R : α → α → Prop} (h : S₁ ⊆ S₂) :
    relImage S₁ R ⊆ relImage S₂ R :=
  fun _ ⟨x, hx, hxy⟩ => ⟨x, h hx, hxy⟩

/-- `relImage` of the empty set is empty. -/
@[simp]
theorem relImage_empty {α : Type*} (R : α → α → Prop) : relImage ∅ R = ∅ := by
  ext y
  simp [relImage]

/-- `relImage` under the empty relation is empty. -/
@[simp]
theorem relImage_bot {α : Type*} (S : Set α) : relImage S (fun _ _ => False) = ∅ := by
  ext y
  simp [relImage]

/-- `relImage` distributes over binary unions of state sets. -/
theorem relImage_union {α : Type*} (S₁ S₂ : Set α) (R : α → α → Prop) :
    relImage (S₁ ∪ S₂) R = relImage S₁ R ∪ relImage S₂ R := by
  ext y
  simp only [mem_relImage, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hxy⟩
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨x, hx, hxy⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · exact ⟨x, Or.inl hx, hxy⟩
    · exact ⟨x, Or.inr hx, hxy⟩

/-- `relImage` distributes over indexed unions of transition relations (`main.tex:606-615`). -/
theorem relImage_iUnion_rel {α ι : Type*} (S : Set α) (R : ι → α → α → Prop) :
    relImage S (fun x y => ∃ i, R i x y) = ⋃ i, relImage S (R i) := by
  ext y
  simp only [mem_relImage, Set.mem_iUnion]
  exact ⟨fun ⟨x, hx, i, hxy⟩ => ⟨i, x, hx, hxy⟩, fun ⟨i, x, hx, hxy⟩ => ⟨x, hx, i, hxy⟩⟩

/-- Characterization of transitions in `Cslib.LTS.Relation.toLTS R ()`. -/
private theorem toLTS_tr_iff {α : Type*} (R : α → α → Prop) (x y : α) :
    (Cslib.LTS.Relation.toLTS R ()).Tr x () y ↔ R x y := by
  change (if () = () then R x y else False) ↔ R x y
  simp

/-- Exact bridge between `relImage` and `Cslib.LTS.setImage` for the unlabelled LTS
`Cslib.LTS.Relation.toLTS R ()`. -/
theorem relImage_eq_lts_setImage {α : Type*} (S : Set α) (R : α → α → Prop) :
    relImage S R = (Cslib.LTS.Relation.toLTS R ()).setImage S () := by
  ext y
  rw [mem_relImage, Cslib.LTS.mem_setImage]
  exact exists_congr fun x => and_congr_right fun _ => (toLTS_tr_iff R x y).symm

/-- The set of reachable states `S.R* = {y | ∃ x ∈ S, R* x y}` under the reflexive-transitive
closure of `R` (`main.tex:617, 921, 1199`). -/
def reachableStates {α : Type*} (S : Set α) (R : α → α → Prop) : Set α :=
  {y | ∃ x ∈ S, Relation.ReflTransGen R x y}

/-- Membership characterization of `reachableStates`. -/
theorem mem_reachableStates {α : Type*} {S : Set α} {R : α → α → Prop} {y : α} :
    y ∈ reachableStates S R ↔ ∃ x ∈ S, Relation.ReflTransGen R x y :=
  Iff.rfl

/-- Exact bridge between `reachableStates` and `Cslib.LTS.CanReach`. -/
theorem mem_reachableStates_iff_lts_canReach {α : Type*} (S : Set α) (R : α → α → Prop) (y : α) :
    y ∈ reachableStates S R ↔ ∃ x ∈ S, (Cslib.LTS.Relation.toLTS R ()).CanReach x y := by
  rw [mem_reachableStates]
  constructor
  · rintro ⟨x, hx, hrt⟩
    refine ⟨x, hx, (Cslib.LTS.reflTransGen_unlabelledTr_iff _).mp ?_⟩
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail ⟨(), (toLTS_tr_iff R _ _).mpr hstep⟩
  · rintro ⟨x, hx, hreach⟩
    have hrt := (Cslib.LTS.reflTransGen_unlabelledTr_iff _).mpr hreach
    clear hreach
    refine ⟨x, hx, ?_⟩
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨u, hu⟩
      cases u
      exact ih.tail ((toLTS_tr_iff R _ _).mp hu)

/-- `k`-step forward image `S.R^k = {y | ∃ x ∈ S, RelatesInSteps R x y k}` via
`Cslib.Foundations.Relation.RelatesInSteps`. -/
def relImageSteps {α : Type*} (S : Set α) (R : α → α → Prop) (k : ℕ) : Set α :=
  {y | ∃ x ∈ S, Relation.RelatesInSteps R x y k}

/-- `relImageSteps` matches `Cslib.LTS.setImageMultistep` along `List.replicate k ()`. -/
theorem relImageSteps_eq_lts_setImageMultistep {α : Type*} (S : Set α) (R : α → α → Prop)
    (k : ℕ) :
    relImageSteps S R k =
      (Cslib.LTS.Relation.toLTS R ()).setImageMultistep S (List.replicate k ()) := by
  ext y
  rw [relImageSteps, Set.mem_ofPred_eq, Cslib.LTS.mem_setImageMultistep]
  constructor
  · rintro ⟨x, hx, hsteps⟩
    refine ⟨x, hx, ?_⟩
    induction hsteps with
    | refl => exact .refl
    | tail _ _ _ _ hstep ih =>
      rw [List.replicate_succ']
      exact ih.stepR _ ((toLTS_tr_iff R _ _).mpr hstep)
  · rintro ⟨x, hx, hmtr⟩
    refine ⟨x, hx, ?_⟩
    suffices ∀ (μs : List Unit) (a b : α),
        (Cslib.LTS.Relation.toLTS R ()).MTr a μs b → Relation.RelatesInSteps R a b μs.length by
      simpa only [List.length_replicate] using this (List.replicate k ()) x y hmtr
    intro μs a b hm
    induction hm with
    | refl => exact Relation.RelatesInSteps.refl _
    | stepL htr _ ih =>
      exact Relation.RelatesInSteps.head _ _ _ _ ((toLTS_tr_iff R _ _).mp htr) ih

/-- Characterization `S.R* = ⋃ k, S.R^k` (`main.tex:925, 1199`). -/
theorem reachableStates_eq_iUnion_steps {α : Type*} (S : Set α) (R : α → α → Prop) :
    reachableStates S R = ⋃ k : ℕ, relImageSteps S R k := by
  ext y
  simp only [mem_reachableStates, Set.mem_iUnion, relImageSteps, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hrt⟩
    obtain ⟨k, hk⟩ := Relation.ReflTransGen.relatesInSteps hrt
    exact ⟨k, x, hx, hk⟩
  · rintro ⟨k, x, hx, hk⟩
    exact ⟨x, hx, hk.reflTransGen⟩

/-- The initial state set is contained in `reachableStates S R`. -/
theorem subset_reachableStates {α : Type*} (S : Set α) (R : α → α → Prop) :
    S ⊆ reachableStates S R :=
  fun x hx => ⟨x, hx, .refl⟩

/-- `reachableStates S R` is closed under one-step transitions of `R`. -/
theorem relImage_reachableStates_subset {α : Type*} (S : Set α) (R : α → α → Prop) :
    relImage (reachableStates S R) R ⊆ reachableStates S R := by
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  exact ⟨x, hx, hxy.tail hyz⟩

/-- Any set `U` containing `S` and closed under `relImage · R` contains `reachableStates S R`. -/
theorem reachableStates_subset_of_closed {α : Type*} {S U : Set α} {R : α → α → Prop}
    (hS : S ⊆ U) (hU : relImage U R ⊆ U) : reachableStates S R ⊆ U := by
  rintro y ⟨x, hx, hxy⟩
  induction hxy with
  | refl => exact hS hx
  | tail _ hstep ih => exact hU ⟨_, ih, hstep⟩

/-- Monotonicity of `reachableStates` in the initial set `S`. -/
theorem reachableStates_mono_left {α : Type*} {S₁ S₂ : Set α} {R : α → α → Prop}
    (h : S₁ ⊆ S₂) : reachableStates S₁ R ⊆ reachableStates S₂ R :=
  fun _ ⟨x, hx, hxy⟩ => ⟨x, h hx, hxy⟩

/-- Monotonicity of `reachableStates` in the transition relation `R`. -/
theorem reachableStates_mono_right {α : Type*} {S : Set α} {R₁ R₂ : α → α → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) : reachableStates S R₁ ⊆ reachableStates S R₂ := by
  rintro y ⟨x, hx, hrt⟩
  refine ⟨x, hx, ?_⟩
  induction hrt with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (h _ _ hstep)

/-- Idempotence of `reachableStates`: `(S.R*).R* = S.R*`. -/
theorem reachableStates_idem {α : Type*} (S : Set α) (R : α → α → Prop) :
    reachableStates (reachableStates S R) R = reachableStates S R := by
  apply Set.Subset.antisymm
  · exact reachableStates_subset_of_closed Set.Subset.rfl (relImage_reachableStates_subset S R)
  · exact subset_reachableStates _ R

/-- Monotone BFS step operator `F(X) = S ∪ relImage X R` on the complete lattice `Set α`. -/
def reachStepOrderHom {α : Type*} (S : Set α) (R : α → α → Prop) : Set α →o Set α where
  toFun X := S ∪ relImage X R
  monotone' _ _ h := Set.union_subset_union_right S (relImage_mono h)

/-- **Knaster–Tarski characterization of reachability** (`main.tex:925, 1199`):
`S.R*` is the least fixed point `OrderHom.lfp` of `X ↦ S ∪ relImage X R`. -/
theorem reachableStates_eq_lfp {α : Type*} (S : Set α) (R : α → α → Prop) :
    reachableStates S R = (reachStepOrderHom S R).lfp := by
  apply Set.Subset.antisymm
  · apply reachableStates_subset_of_closed
    · have hfp := (reachStepOrderHom S R).map_lfp
      intro x hx
      rw [← hfp]
      exact Or.inl hx
    · have hfp := (reachStepOrderHom S R).map_lfp
      intro y hy
      rw [← hfp]
      exact Or.inr hy
  · apply OrderHom.lfp_le
    exact Set.union_subset (subset_reachableStates S R) (relImage_reachableStates_subset S R)

/-- Terminal case 1 (`main.tex:1288`): `∅.R* = ∅`. -/
@[simp]
theorem reachableStates_empty {α : Type*} (R : α → α → Prop) :
    reachableStates ∅ R = ∅ := by
  ext y
  simp [reachableStates]

/-- Terminal case 2 (`main.tex:1289`): `S.∅* = S`. -/
@[simp]
theorem reachableStates_bot {α : Type*} (S : Set α) :
    reachableStates S (fun _ _ => False) = S := by
  ext y
  simp only [mem_reachableStates]
  constructor
  · rintro ⟨x, hx, hrt⟩
    cases hrt with
    | refl => exact hx
    | tail _ hfalse => exact hfalse.elim
  · intro hy
    exact ⟨y, hy, .refl⟩

/-- Terminal case 3 (`main.tex:1290`): `univ.R* = univ`. -/
@[simp]
theorem reachableStates_univ {α : Type*} (R : α → α → Prop) :
    reachableStates Set.univ R = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_reachableStates Set.univ R)

/-- Terminal case 4 (`main.tex:1291`): if `S` is nonempty and `R` is the universal relation, then
`S.R* = univ`. -/
theorem reachableStates_top_of_nonempty {α : Type*} {S : Set α} (hS : S.Nonempty) :
    reachableStates S (fun _ _ => True) = Set.univ := by
  ext y
  simp only [mem_reachableStates, Set.mem_univ, iff_true]
  obtain ⟨x, hx⟩ := hS
  exact ⟨x, hx, .single trivial⟩

/-- Extension of a local transition relation `R_local` supported on a variable subset
`supp : Finset (Fin n)` by adding frame conditions `x_i = y_i` for all `i ∉ supp`
(Sec. 2.4, `main.tex:567-579`). -/
def extendLocalRel {m n : ℕ} (supp : Finset (Fin n))
    (R_local : (Fin n → Fin m) → (Fin n → Fin m) → Prop)
    (x y : Fin n → Fin m) : Prop :=
  R_local x y ∧ ∀ i : Fin n, i ∉ supp → x i = y i

/-- Merging extended local transition relations `R = ⋁_i 𝓡_i` yields an image equal to the union
of the individual extended local images (Sec. 2.5, `main.tex:606-615`). -/
theorem relImage_global_of_local {m n : ℕ} {ι : Type*} (S : Set (Fin n → Fin m))
    (supp : ι → Finset (Fin n))
    (R_local : ι → (Fin n → Fin m) → (Fin n → Fin m) → Prop) :
    relImage S (fun x y => ∃ i, extendLocalRel (supp i) (R_local i) x y) =
      ⋃ i, relImage S (extendLocalRel (supp i) (R_local i)) :=
  relImage_iUnion_rel S (fun i => extendLocalRel (supp i) (R_local i))

/-! ### Generic fuel-free inflationary fixed-point loop -/

/-- Generic fuel-free inflationary fixed-point loop `while d ≠ step d do d ← step d; return d`
on any type `D` with decidable equality and a bounded weight strictly increasing on every
non-trivial step. -/
def fixpointLoop {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ) (bound : ℕ)
    (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) : D :=
  if h : step d = d then d
  else
    have : bound - weight (step d) < bound - weight d := by
      have h1 := h_bound (step d)
      have h2 := h_strict d h
      omega
    fixpointLoop step weight bound h_bound h_strict (step d)
termination_by bound - weight d

/-- Exact number of non-trivial loop iterations executed by `fixpointLoop` before reaching a
fixed point (`step d = d` executes `0` non-trivial iterations). -/
def fixpointLoopSteps {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ) (bound : ℕ)
    (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) : ℕ :=
  if h : step d = d then 0
  else
    have : bound - weight (step d) < bound - weight d := by
      have h1 := h_bound (step d)
      have h2 := h_strict d h
      omega
    1 + fixpointLoopSteps step weight bound h_bound h_strict (step d)
termination_by bound - weight d

/-- One-step unfolding equation for `fixpointLoop`. -/
theorem fixpointLoop_unfold {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) :
    fixpointLoop step weight bound h_bound h_strict d =
      if step d = d then d
      else fixpointLoop step weight bound h_bound h_strict (step d) := by
  rw [fixpointLoop]
  split_ifs <;> rfl

/-- One-step unfolding equation for `fixpointLoopSteps`. -/
theorem fixpointLoopSteps_unfold {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) :
    fixpointLoopSteps step weight bound h_bound h_strict d =
      if step d = d then 0
      else 1 + fixpointLoopSteps step weight bound h_bound h_strict (step d) := by
  rw [fixpointLoopSteps]
  split_ifs <;> rfl

/-- If `d` is already a fixed point of `step`, `fixpointLoop` returns `d` immediately. -/
theorem fixpointLoop_eq_self_of_fixed {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) {d : D} (h : step d = d) :
    fixpointLoop step weight bound h_bound h_strict d = d := by
  rw [fixpointLoop_unfold]
  simp only [h, ↓reduceIte]

/-- If `d` is already a fixed point of `step`, `fixpointLoopSteps` is `0`. -/
theorem fixpointLoopSteps_eq_zero_of_fixed {D : Type*} [DecidableEq D] (step : D → D)
    (weight : D → ℕ) (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) {d : D} (h : step d = d) :
    fixpointLoopSteps step weight bound h_bound h_strict d = 0 := by
  rw [fixpointLoopSteps_unfold]
  simp only [h, ↓reduceIte]

/-- If `step d ≠ d` and `step (step d) = step d`, then `fixpointLoopSteps` is `1`. -/
theorem fixpointLoopSteps_eq_one_of {D : Type*} [DecidableEq D] (step : D → D)
    (weight : D → ℕ) (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) {d : D}
    (hne : step d ≠ d) (hfix : step (step d) = step d) :
    fixpointLoopSteps step weight bound h_bound h_strict d = 1 := by
  rw [fixpointLoopSteps_unfold]
  simp only [hne, ↓reduceIte,
    fixpointLoopSteps_eq_zero_of_fixed step weight bound h_bound h_strict hfix]

/-- `fixpointLoop` always outputs a fixed point of `step`. -/
theorem fixpointLoop_isFixedPt {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) :
    step (fixpointLoop step weight bound h_bound h_strict d) =
      fixpointLoop step weight bound h_bound h_strict d := by
  rw [fixpointLoop_unfold]
  split_ifs with h
  · exact h
  · have : bound - weight (step d) < bound - weight d := by
      have h1 := h_bound (step d)
      have h2 := h_strict d h
      omega
    exact fixpointLoop_isFixedPt step weight bound h_bound h_strict (step d)
termination_by bound - weight d

/-- Any predicate preserved by `step` is preserved by `fixpointLoop`. -/
theorem fixpointLoop_invariant {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d))
    (P : D → Prop) (hP : ∀ x, P x → P (step x)) {d : D} (hd : P d) :
    P (fixpointLoop step weight bound h_bound h_strict d) := by
  rw [fixpointLoop_unfold]
  split_ifs with h
  · exact hd
  · have : bound - weight (step d) < bound - weight d := by
      have h1 := h_bound (step d)
      have h2 := h_strict d h
      omega
    exact fixpointLoop_invariant step weight bound h_bound h_strict P hP (hP d hd)
termination_by bound - weight d

/-- `fixpointLoop` equals iterating `step` exactly `fixpointLoopSteps` times. -/
theorem fixpointLoop_eq_iterate {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) (d : D) :
    fixpointLoop step weight bound h_bound h_strict d =
      step^[fixpointLoopSteps step weight bound h_bound h_strict d] d := by
  rw [fixpointLoop_unfold, fixpointLoopSteps_unfold]
  split_ifs with h
  · rfl
  · have : bound - weight (step d) < bound - weight d := by
      have h1 := h_bound (step d)
      have h2 := h_strict d h
      omega
    rw [Nat.add_comm, Function.iterate_succ_apply]
    exact fixpointLoop_eq_iterate step weight bound h_bound h_strict (step d)
termination_by bound - weight d

/-- If `step` is inflationary (`∀ x, rel d x → rel d (step x)` for a transitive relation, or
directly `∀ x, x ≤ step x`), then `fixpointLoop` is above the initial state `d`. -/
theorem fixpointLoop_le_of_step_infl {D : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d))
    (R : D → D → Prop) (h_refl : ∀ x, R x x) (h_trans : ∀ x y z, R x y → R y z → R x z)
    (h_infl : ∀ x, R x (step x)) (d : D) :
    R d (fixpointLoop step weight bound h_bound h_strict d) :=
  fixpointLoop_invariant step weight bound h_bound h_strict (fun x => R d x)
    (fun x hx => h_trans d x (step x) hx (h_infl x)) (h_refl d)

/-- **General schedule-invariance characterization**: on a set-valued projection `proj : D → Set α`,
if `step` is inflationary, preserves `proj x ⊆ target`, and every fixed point `x` of `step`
containing `proj d` satisfies `target ⊆ proj x`, then `proj (fixpointLoop ... d) = target`. -/
theorem fixpointLoop_proj_eq {D α : Type*} [DecidableEq D] (step : D → D) (weight : D → ℕ)
    (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d))
    (proj : D → Set α) (target : Set α) {d : D}
    (hd_le : proj d ⊆ target)
    (h_infl : ∀ x, proj x ⊆ proj (step x))
    (h_inv : ∀ x, proj x ⊆ target → proj (step x) ⊆ target)
    (h_closed : ∀ x, proj d ⊆ proj x → step x = x → target ⊆ proj x) :
    proj (fixpointLoop step weight bound h_bound h_strict d) = target := by
  apply Set.Subset.antisymm
  · exact fixpointLoop_invariant step weight bound h_bound h_strict
      (fun x => proj x ⊆ target) h_inv hd_le
  · have hge : proj d ⊆ proj (fixpointLoop step weight bound h_bound h_strict d) :=
      fixpointLoop_le_of_step_infl step weight bound h_bound h_strict
        (fun a b => proj a ⊆ proj b) (fun _ => Set.Subset.rfl)
        (fun _ _ _ h1 h2 => Set.Subset.trans h1 h2) h_infl d
    exact h_closed _ hge (fixpointLoop_isFixedPt step weight bound h_bound h_strict d)

/-- Exact step-count characterization: if `step^[k] d` has not converged for any `j < k` and
`step (step^[k] d) = step^[k] d`, then `fixpointLoopSteps ... d = k`. -/
theorem fixpointLoopSteps_eq_of_first_fixed {D : Type*} [DecidableEq D] (step : D → D)
    (weight : D → ℕ) (bound : ℕ) (h_bound : ∀ d, weight d ≤ bound)
    (h_strict : ∀ d, step d ≠ d → weight d < weight (step d)) :
    ∀ (k : ℕ) (d : D),
      (∀ j < k, step (step^[j] d) ≠ step^[j] d) →
      step (step^[k] d) = step^[k] d →
      fixpointLoopSteps step weight bound h_bound h_strict d = k
  | 0, d, _, hfix =>
    fixpointLoopSteps_eq_zero_of_fixed step weight bound h_bound h_strict hfix
  | k + 1, d, hne, hfix => by
    have h0 : step d ≠ d := hne 0 (Nat.zero_lt_succ k)
    rw [fixpointLoopSteps_unfold]
    simp only [h0, ↓reduceIte]
    have hrec : fixpointLoopSteps step weight bound h_bound h_strict (step d) = k := by
      apply fixpointLoopSteps_eq_of_first_fixed step weight bound h_bound h_strict k (step d)
      · intro j hj
        have h := hne (j + 1) (Nat.succ_lt_succ hj)
        simpa only [Function.iterate_succ_apply] using h
      · simpa only [Function.iterate_succ_apply] using hfix
    omega

end Papers.arxiv_2212_03684
