module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "A Gaze into the Internal Logic
   of Graph Neural Networks, with Logic", arXiv:2208.03093, https://arxiv.org/abs/2208.03093,
   DOI: https://doi.org/10.4204/EPTCS.364.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Dedup

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Citation Fact Databases, Non-Leaking Digraphs, and Weighted Voting

This module formalizes the `at/5` ground fact database, `{tr, va, te}` dataset splits, masked
non-leaking citation digraph, and key-grouped weighted label voting (`vote_for_best_label/2`) from
Sections 2.1 and 3 of Paul Tarau's *"A Gaze into the Internal Logic of Graph Neural Networks, with
Logic"* (`arXiv:2208.03093`, EPTCS 364, 2022), under standard Lean axioms.

## Main declarations

- `SplitKind`, `isTrainerSplit`, `isTesterSplit`, `isStrictTrainSplit`: `{tr, va, te}` markers.
- `NodeFact`, `NodeDatabase`, `trainerNodes`, `testerNodes`, `strictTrainNodes`, `TrainerAt`,
  `TesterAt`, `toDigraph`, `toInferenceDigraph`: `at/5` database and masked citation digraph.
- `voteGroups`, `sumGroup`, `labelTotalWeight`, `keySortGroups`, `voteForBestLabel`,
  `uniformVotes`, `mostFreqLabel?`: key-grouping, group summation, weighted voting with
  `List.Perm` invariance, optimality, and plurality equivalence under uniform weights.

## Source correspondence

- `nodeprop.tex` (`\section{The Dataset : a Logical View}`,
  `\section{The Label Inference Algorithm}`): `SplitKind`, `NodeFact` (`at/5`), `NodeDatabase`,
  `toInferenceDigraph`, `voteGroups` (`keygroups/2`), `sumGroup` (`sum_up/2`),
  `voteForBestLabel` (`vote_for_best_label/2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03093

section SplitsAndDatabase

/-- Dataset split marker `{tr, va, te}` indicating training, validation, or test membership. -/
inductive SplitKind : Type | tr | va | te deriving DecidableEq, Repr
instance : Fintype SplitKind := ⟨{.tr, .va, .te}, fun s => by cases s <;> simp⟩

/-- Algorithmic training split predicate merging training (`tr`) and validation (`va`) nodes. -/
def isTrainerSplit : SplitKind → Bool | .tr => true | .va => true | .te => false
lemma isTrainerSplit_def (s : SplitKind) :
    isTrainerSplit s = match s with | .tr => true | .va => true | .te => false := rfl
@[simp, grind =] theorem isTrainerSplit_tr : isTrainerSplit .tr = true := rfl
@[simp, grind =] theorem isTrainerSplit_va : isTrainerSplit .va = true := rfl
@[simp, grind =] theorem isTrainerSplit_te : isTrainerSplit .te = false := rfl

/-- Test split predicate holding exclusively for test (`te`) nodes. -/
def isTesterSplit : SplitKind → Bool | .tr => false | .va => false | .te => true
lemma isTesterSplit_def (s : SplitKind) :
    isTesterSplit s = match s with | .tr => false | .va => false | .te => true := rfl
@[simp, grind =] theorem isTesterSplit_tr : isTesterSplit .tr = false := rfl
@[simp, grind =] theorem isTesterSplit_va : isTesterSplit .va = false := rfl
@[simp, grind =] theorem isTesterSplit_te : isTesterSplit .te = true := rfl

/-- Strict training split predicate holding exclusively for `tr` nodes. -/
def isStrictTrainSplit : SplitKind → Bool | .tr => true | .va => false | .te => false
lemma isStrictTrainSplit_def (s : SplitKind) :
    isStrictTrainSplit s = match s with | .tr => true | .va => false | .te => false := rfl
@[simp, grind =] theorem isStrictTrainSplit_tr : isStrictTrainSplit .tr = true := rfl
@[simp, grind =] theorem isStrictTrainSplit_va : isStrictTrainSplit .va = false := rfl
@[simp, grind =] theorem isStrictTrainSplit_te : isStrictTrainSplit .te = false := rfl
theorem isTesterSplit_eq_not_isTrainerSplit (s : SplitKind) :
    isTesterSplit s = !isTrainerSplit s := by cases s <;> rfl
theorem isTrainerSplit_or_isTesterSplit (s : SplitKind) :
    isTrainerSplit s = true ∨ isTesterSplit s = true := by cases s <;> simp
theorem not_isTrainerSplit_and_isTesterSplit (s : SplitKind) :
    ¬ (isTrainerSplit s = true ∧ isTesterSplit s = true) := by cases s <;> simp
theorem isStrictTrainSplit_implies_isTrainerSplit {s : SplitKind}
    (h : isStrictTrainSplit s = true) : isTrainerSplit s = true := by cases s <;> simp at h ⊢

/-- A single `at/5` ground fact with identifier, split, label, content term, and neighbors. -/
@[ext]
structure NodeFact (Node Label Term : Type*) where
  /-- Unique node identifier in the citation network. -/
  id : Node
  /-- Dataset partition marker (`tr`, `va`, or `te`). -/
  split : SplitKind
  /-- Ground-truth class label of the node. -/
  label : Label
  /-- Content term encoding the node's distilled document DAG. -/
  textTerm : Term
  /-- Ordered list of cited neighbor node identifiers. -/
  neighbors : List Node
  deriving DecidableEq

/-- A finite citation-network fact database with pairwise distinct node identifiers. -/
@[ext]
structure NodeDatabase (Node Label Term : Type*) where
  /-- List of `at/5` node facts comprising the database. -/
  facts : List (NodeFact Node Label Term)
  nodupIds : (facts.map NodeFact.id).Nodup

namespace NodeDatabase

variable {Node Label Term : Type*}

/-- Facts in a `NodeDatabase` are uniquely determined by their node identifier. -/
theorem eq_of_mem_of_id_eq (db : NodeDatabase Node Label Term)
    {f g : NodeFact Node Label Term} (hf : f ∈ db.facts) (hg : g ∈ db.facts)
    (hid : f.id = g.id) : f = g := by
  rcases db with ⟨facts, hnodup⟩
  induction facts with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hf with rfl | hfx <;> rcases List.mem_cons.mp hg with rfl | hgx
    · rfl
    · exact absurd (hid ▸ List.mem_map.mpr ⟨g, hgx, rfl⟩) hnodup.1
    · exact absurd (hid.symm ▸ List.mem_map.mpr ⟨f, hfx, rfl⟩) hnodup.1
    · exact ih hnodup.2 hfx hgx

/-- Filtered list of algorithmic trainer facts (`tr` or `va`) in `db`. -/
def trainerFacts (db : NodeDatabase Node Label Term) : List (NodeFact Node Label Term) :=
  db.facts.filter fun f => isTrainerSplit f.split
lemma trainerFacts_def (db : NodeDatabase Node Label Term) :
    db.trainerFacts = db.facts.filter fun f => isTrainerSplit f.split := rfl
@[simp, grind =] theorem mem_trainerFacts_iff (db : NodeDatabase Node Label Term)
    {f : NodeFact Node Label Term} :
    f ∈ db.trainerFacts ↔ f ∈ db.facts ∧ isTrainerSplit f.split = true := by simp [trainerFacts]

/-- Filtered list of hidden test facts (`te`) in `db`. -/
def testerFacts (db : NodeDatabase Node Label Term) : List (NodeFact Node Label Term) :=
  db.facts.filter fun f => isTesterSplit f.split
lemma testerFacts_def (db : NodeDatabase Node Label Term) :
    db.testerFacts = db.facts.filter fun f => isTesterSplit f.split := rfl
@[simp, grind =] theorem mem_testerFacts_iff (db : NodeDatabase Node Label Term)
    {f : NodeFact Node Label Term} :
    f ∈ db.testerFacts ↔ f ∈ db.facts ∧ isTesterSplit f.split = true := by simp [testerFacts]

/-- Filtered list of strict training facts (`tr` only) in `db`. -/
def strictTrainFacts (db : NodeDatabase Node Label Term) : List (NodeFact Node Label Term) :=
  db.facts.filter fun f => isStrictTrainSplit f.split
lemma strictTrainFacts_def (db : NodeDatabase Node Label Term) :
    db.strictTrainFacts = db.facts.filter fun f => isStrictTrainSplit f.split := rfl
@[simp, grind =] theorem mem_strictTrainFacts_iff (db : NodeDatabase Node Label Term)
    {f : NodeFact Node Label Term} :
    f ∈ db.strictTrainFacts ↔ f ∈ db.facts ∧ isStrictTrainSplit f.split = true := by
  simp [strictTrainFacts]
theorem nodupIds_trainerFacts (db : NodeDatabase Node Label Term) :
    (db.trainerFacts.map NodeFact.id).Nodup := db.nodupIds.sublist (List.filter_sublist.map _)
theorem nodupIds_testerFacts (db : NodeDatabase Node Label Term) :
    (db.testerFacts.map NodeFact.id).Nodup := db.nodupIds.sublist (List.filter_sublist.map _)
theorem nodupIds_strictTrainFacts (db : NodeDatabase Node Label Term) :
    (db.strictTrainFacts.map NodeFact.id).Nodup := db.nodupIds.sublist (List.filter_sublist.map _)

/-- The finite set of all node identifiers indexed in `db`. -/
def nodeIds (db : NodeDatabase Node Label Term) : Finset Node :=
  ⟨↑(db.facts.map NodeFact.id), db.nodupIds⟩
lemma nodeIds_def (db : NodeDatabase Node Label Term) :
    db.nodeIds = ⟨↑(db.facts.map NodeFact.id), db.nodupIds⟩ := rfl
@[simp, grind =] theorem mem_nodeIds_iff (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.nodeIds ↔ ∃ f ∈ db.facts, f.id = n := by
  change n ∈ (db.facts.map NodeFact.id : Multiset Node) ↔ _; simp

/-- The finite set of algorithmic trainer node identifiers (`tr` or `va`). -/
def trainerNodes (db : NodeDatabase Node Label Term) : Finset Node :=
  ⟨↑(db.trainerFacts.map NodeFact.id), db.nodupIds_trainerFacts⟩
lemma trainerNodes_def (db : NodeDatabase Node Label Term) :
    db.trainerNodes = ⟨↑(db.trainerFacts.map NodeFact.id), db.nodupIds_trainerFacts⟩ := rfl
@[simp, grind =] theorem mem_trainerNodes_iff (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.trainerNodes ↔ ∃ f ∈ db.facts, f.id = n ∧ isTrainerSplit f.split = true := by
  change n ∈ (db.trainerFacts.map NodeFact.id : Multiset Node) ↔ _
  simp only [Multiset.mem_coe, List.mem_map, mem_trainerFacts_iff]
  exact ⟨fun ⟨f, ⟨hf, h⟩, hid⟩ => ⟨f, hf, hid, h⟩, fun ⟨f, hf, hid, h⟩ => ⟨f, ⟨hf, h⟩, hid⟩⟩

/-- The finite set of test node identifiers (`te`). -/
def testerNodes (db : NodeDatabase Node Label Term) : Finset Node :=
  ⟨↑(db.testerFacts.map NodeFact.id), db.nodupIds_testerFacts⟩
lemma testerNodes_def (db : NodeDatabase Node Label Term) :
    db.testerNodes = ⟨↑(db.testerFacts.map NodeFact.id), db.nodupIds_testerFacts⟩ := rfl
@[simp, grind =] theorem mem_testerNodes_iff (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.testerNodes ↔ ∃ f ∈ db.facts, f.id = n ∧ isTesterSplit f.split = true := by
  change n ∈ (db.testerFacts.map NodeFact.id : Multiset Node) ↔ _
  simp only [Multiset.mem_coe, List.mem_map, mem_testerFacts_iff]
  exact ⟨fun ⟨f, ⟨hf, h⟩, hid⟩ => ⟨f, hf, hid, h⟩, fun ⟨f, hf, hid, h⟩ => ⟨f, ⟨hf, h⟩, hid⟩⟩

/-- The finite set of strict training node identifiers (`tr`). -/
def strictTrainNodes (db : NodeDatabase Node Label Term) : Finset Node :=
  ⟨↑(db.strictTrainFacts.map NodeFact.id), db.nodupIds_strictTrainFacts⟩
lemma strictTrainNodes_def (db : NodeDatabase Node Label Term) :
    db.strictTrainNodes =
      ⟨↑(db.strictTrainFacts.map NodeFact.id), db.nodupIds_strictTrainFacts⟩ := rfl
@[simp, grind =] theorem mem_strictTrainNodes_iff (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.strictTrainNodes ↔ ∃ f ∈ db.facts, f.id = n ∧ isStrictTrainSplit f.split = true := by
  change n ∈ (db.strictTrainFacts.map NodeFact.id : Multiset Node) ↔ _
  simp only [Multiset.mem_coe, List.mem_map, mem_strictTrainFacts_iff]
  exact ⟨fun ⟨f, ⟨hf, h⟩, hid⟩ => ⟨f, hf, hid, h⟩, fun ⟨f, hf, hid, h⟩ => ⟨f, ⟨hf, h⟩, hid⟩⟩

theorem trainerNodes_subset_nodeIds (db : NodeDatabase Node Label Term) :
    db.trainerNodes ⊆ db.nodeIds := fun _ hn => by
  rcases (db.mem_trainerNodes_iff).mp hn with ⟨f, hf, rfl, _⟩
  exact (db.mem_nodeIds_iff).mpr ⟨f, hf, rfl⟩
theorem testerNodes_subset_nodeIds (db : NodeDatabase Node Label Term) :
    db.testerNodes ⊆ db.nodeIds := fun _ hn => by
  rcases (db.mem_testerNodes_iff).mp hn with ⟨f, hf, rfl, _⟩
  exact (db.mem_nodeIds_iff).mpr ⟨f, hf, rfl⟩
theorem strictTrainNodes_subset_trainerNodes (db : NodeDatabase Node Label Term) :
    db.strictTrainNodes ⊆ db.trainerNodes := fun _ hn => by
  rcases (db.mem_strictTrainNodes_iff).mp hn with ⟨f, hf, rfl, h⟩
  exact (db.mem_trainerNodes_iff).mpr ⟨f, hf, rfl, isStrictTrainSplit_implies_isTrainerSplit h⟩

/-- Trainer and test node sets are disjoint. -/
theorem disjoint_trainerNodes_testerNodes (db : NodeDatabase Node Label Term) :
    Disjoint db.trainerNodes db.testerNodes := by
  rw [Finset.disjoint_left]; intro n htr hte
  rcases (db.mem_trainerNodes_iff).mp htr with ⟨f, hf, rfl, hspf⟩
  rcases (db.mem_testerNodes_iff).mp hte with ⟨g, hg, hid, hspg⟩
  have hfg := db.eq_of_mem_of_id_eq hf hg hid.symm
  subst hfg; exact not_isTrainerSplit_and_isTesterSplit f.split ⟨hspf, hspg⟩

/-- Trainer and test node sets partition all database node identifiers. -/
theorem trainerNodes_union_testerNodes [DecidableEq Node] (db : NodeDatabase Node Label Term) :
    db.trainerNodes ∪ db.testerNodes = db.nodeIds := by
  ext n; simp only [Finset.mem_union, mem_trainerNodes_iff, mem_testerNodes_iff, mem_nodeIds_iff]
  constructor
  · rintro (⟨f, hf, rfl, _⟩ | ⟨f, hf, rfl, _⟩) <;> exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rcases isTrainerSplit_or_isTesterSplit f.split with h | h <;>
      [exact Or.inl ⟨f, hf, rfl, h⟩; exact Or.inr ⟨f, hf, rfl, h⟩]

@[simp] theorem card_trainerNodes (db : NodeDatabase Node Label Term) :
    db.trainerNodes.card = db.trainerFacts.length := by
  change (db.trainerFacts.map NodeFact.id : Multiset Node).card = _; simp
@[simp] theorem card_testerNodes (db : NodeDatabase Node Label Term) :
    db.testerNodes.card = db.testerFacts.length := by
  change (db.testerFacts.map NodeFact.id : Multiset Node).card = _; simp
private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with | nil => simp | cons x xs ih => cases h : p x <;> simp [h] <;> omega
theorem card_trainerNodes_add_card_testerNodes (db : NodeDatabase Node Label Term) :
    db.trainerNodes.card + db.testerNodes.card = db.nodeIds.card := by
  change (db.trainerFacts.map NodeFact.id : Multiset Node).card +
      (db.testerFacts.map NodeFact.id : Multiset Node).card =
      (db.facts.map NodeFact.id : Multiset Node).card
  simp only [Multiset.coe_card, List.length_map, trainerFacts, testerFacts]
  have hnot : (fun f : NodeFact Node Label Term => isTesterSplit f.split) =
      fun f => !isTrainerSplit f.split := funext fun f => isTesterSplit_eq_not_isTrainerSplit _
  rw [hnot]; exact length_filter_add_not _ _

/-- Look up the unique node fact with identifier `n`, if present. -/
def findFact? [DecidableEq Node] (db : NodeDatabase Node Label Term) (n : Node) :
    Option (NodeFact Node Label Term) := db.facts.find? fun f => decide (f.id = n)
lemma findFact?_def [DecidableEq Node] (db : NodeDatabase Node Label Term) (n : Node) :
    db.findFact? n = db.facts.find? fun f => decide (f.id = n) := rfl
private theorem find?_eq_some_of_nodup [DecidableEq Node]
    {xs : List (NodeFact Node Label Term)} (hnodup : (xs.map NodeFact.id).Nodup)
    {n : Node} {f : NodeFact Node Label Term} (hf : f ∈ xs) (hid : f.id = n) :
    xs.find? (fun g => decide (g.id = n)) = some f := by
  induction xs with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [List.find?_cons]
    by_cases hxn : x.id = n
    · simp only [hxn, decide_true]; rcases List.mem_cons.mp hf with rfl | hm
      · rfl
      · exact absurd (hid.trans hxn.symm ▸ List.mem_map.mpr ⟨f, hm, rfl⟩) hnodup.1
    · simp only [hxn, decide_false]; rcases List.mem_cons.mp hf with rfl | hm
      · exact absurd hid hxn
      · exact ih hnodup.2 hm
@[simp, grind =] theorem findFact?_eq_some_iff [DecidableEq Node]
    (db : NodeDatabase Node Label Term) {n : Node} {f : NodeFact Node Label Term} :
    db.findFact? n = some f ↔ f ∈ db.facts ∧ f.id = n := by
  constructor
  · intro h; rw [findFact?] at h
    have hp := List.find?_some (p := fun g : NodeFact Node Label Term => decide (g.id = n)) h
    exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hp⟩
  · rintro ⟨hf, hid⟩; exact find?_eq_some_of_nodup db.nodupIds hf hid
@[simp, grind =] theorem findFact?_eq_none_iff [DecidableEq Node]
    (db : NodeDatabase Node Label Term) {n : Node} :
    db.findFact? n = none ↔ n ∉ db.nodeIds := by
  simp only [findFact?, List.find?_eq_none, decide_eq_true_eq, mem_nodeIds_iff, not_exists, not_and]

/-- Algorithmic trainer relation (`trainer_at/4`), matching `tr` and `va` facts. -/
def TrainerAt (db : NodeDatabase Node Label Term) (n : Node) (y : Label)
    (t : Term) (ns : List Node) : Prop :=
  ∃ s, isTrainerSplit s = true ∧ ⟨n, s, y, t, ns⟩ ∈ db.facts
lemma trainerAt_def (db : NodeDatabase Node Label Term) (n : Node) (y : Label)
    (t : Term) (ns : List Node) :
    db.TrainerAt n y t ns = ∃ s, isTrainerSplit s = true ∧ ⟨n, s, y, t, ns⟩ ∈ db.facts := rfl
/-- Hidden test relation (`tester_at/4`), matching `te` facts. -/
def TesterAt (db : NodeDatabase Node Label Term) (n : Node) (y : Label)
    (t : Term) (ns : List Node) : Prop := ⟨n, .te, y, t, ns⟩ ∈ db.facts
lemma testerAt_def (db : NodeDatabase Node Label Term) (n : Node) (y : Label)
    (t : Term) (ns : List Node) :
    db.TesterAt n y t ns = (⟨n, .te, y, t, ns⟩ ∈ db.facts) := rfl
theorem mem_trainerNodes_iff_exists_trainerAt (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.trainerNodes ↔ ∃ y t ns, db.TrainerAt n y t ns := by
  constructor
  · intro hn; rcases (db.mem_trainerNodes_iff).mp hn with ⟨f, hf, hid, hsp⟩
    exact ⟨f.label, f.textTerm, f.neighbors, f.split, hsp, by simpa [← hid] using hf⟩
  · rintro ⟨y, t, ns, s, hsp, hf⟩
    exact (db.mem_trainerNodes_iff).mpr ⟨⟨n, s, y, t, ns⟩, hf, rfl, hsp⟩
theorem mem_testerNodes_iff_exists_testerAt (db : NodeDatabase Node Label Term) {n : Node} :
    n ∈ db.testerNodes ↔ ∃ y t ns, db.TesterAt n y t ns := by
  constructor
  · intro hn; rcases (db.mem_testerNodes_iff).mp hn with ⟨f, hf, hid, hsp⟩
    have hte : f.split = .te := by cases h : f.split <;> simp [h] at hsp; rfl
    exact ⟨f.label, f.textTerm, f.neighbors, by simpa [TesterAt, ← hid, ← hte] using hf⟩
  · rintro ⟨y, t, ns, hf⟩; exact (db.mem_testerNodes_iff).mpr ⟨⟨n, .te, y, t, ns⟩, hf, rfl, rfl⟩
theorem not_trainerAt_and_testerAt (db : NodeDatabase Node Label Term) {n : Node}
    {y₁ y₂ : Label} {t₁ t₂ : Term} {ns₁ ns₂ : List Node} :
    ¬ (db.TrainerAt n y₁ t₁ ns₁ ∧ db.TesterAt n y₂ t₂ ns₂) := by
  rintro ⟨htr, hte⟩
  exact Finset.disjoint_left.mp db.disjoint_trainerNodes_testerNodes
    ((db.mem_trainerNodes_iff_exists_trainerAt).mpr ⟨y₁, t₁, ns₁, htr⟩)
    ((db.mem_testerNodes_iff_exists_testerAt).mpr ⟨y₂, t₂, ns₂, hte⟩)

/-- The raw citation digraph of `db`, with an arc `u → v` whenever `u` cites `v`. -/
def toDigraph (db : NodeDatabase Node Label Term) : Digraph Node where
  Adj u v := ∃ f ∈ db.facts, f.id = u ∧ v ∈ f.neighbors
lemma toDigraph_def (db : NodeDatabase Node Label Term) :
    db.toDigraph = ⟨fun u v => ∃ f ∈ db.facts, f.id = u ∧ v ∈ f.neighbors⟩ := rfl
@[simp, grind =] theorem toDigraph_adj (db : NodeDatabase Node Label Term) (u v : Node) :
    db.toDigraph.Adj u v ↔ ∃ f ∈ db.facts, f.id = u ∧ v ∈ f.neighbors := .rfl

/-- The masked non-leaking citation digraph of `db`, permitting outgoing arcs from test nodes
only to trainer nodes and forbidding test-to-test citation leakage. -/
def toInferenceDigraph (db : NodeDatabase Node Label Term) : Digraph Node where
  Adj u v := db.toDigraph.Adj u v ∧ (u ∈ db.testerNodes → v ∈ db.trainerNodes)
lemma toInferenceDigraph_def (db : NodeDatabase Node Label Term) :
    db.toInferenceDigraph =
      ⟨fun u v => db.toDigraph.Adj u v ∧ (u ∈ db.testerNodes → v ∈ db.trainerNodes)⟩ := rfl
@[simp, grind =] theorem toInferenceDigraph_adj (db : NodeDatabase Node Label Term)
    (u v : Node) :
    db.toInferenceDigraph.Adj u v ↔
      db.toDigraph.Adj u v ∧ (u ∈ db.testerNodes → v ∈ db.trainerNodes) := .rfl
theorem toInferenceDigraph_le_toDigraph (db : NodeDatabase Node Label Term) :
    db.toInferenceDigraph ≤ db.toDigraph := fun _ _ hadj => hadj.1
theorem not_toInferenceDigraph_adj_of_mem_testerNodes (db : NodeDatabase Node Label Term)
    {u v : Node} (hu : u ∈ db.testerNodes) (hv : v ∈ db.testerNodes) :
    ¬ db.toInferenceDigraph.Adj u v :=
  fun hadj => Finset.disjoint_left.mp db.disjoint_trainerNodes_testerNodes (hadj.2 hu) hv
theorem not_toInferenceDigraph_adj_self_of_mem_testerNodes (db : NodeDatabase Node Label Term)
    {u : Node} (hu : u ∈ db.testerNodes) : ¬ db.toInferenceDigraph.Adj u u :=
  db.not_toInferenceDigraph_adj_of_mem_testerNodes hu hu
theorem outNeighborSet_toInferenceDigraph_of_mem_testerNodes
    (db : NodeDatabase Node Label Term) {u : Node} (hu : u ∈ db.testerNodes) :
    db.toInferenceDigraph.outNeighborSet u =
      db.toDigraph.outNeighborSet u ∩ (db.trainerNodes : Set Node) := by
  ext v; simp only [Digraph.mem_outNeighborSet_iff, toInferenceDigraph_adj, Set.mem_inter_iff,
    Finset.mem_coe]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 hu⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩

end NodeDatabase
end SplitsAndDatabase

section WeightedVoting
variable {Label : Type*}

/-- Group label-weight pairs by distinct label (`keygroups/2`). -/
def voteGroups [DecidableEq Label] (pairs : List (Label × ℝ)) : List (Label × List ℝ) :=
  (pairs.map Prod.fst).dedup.map fun y =>
    (y, (pairs.filter fun p => decide (p.1 = y)).map Prod.snd)
lemma voteGroups_def [DecidableEq Label] (pairs : List (Label × ℝ)) :
    voteGroups pairs = (pairs.map Prod.fst).dedup.map fun y =>
      (y, (pairs.filter fun p => decide (p.1 = y)).map Prod.snd) := rfl

/-- Sum the weight bucket of a grouped label entry (`sum_up/2`). -/
def sumGroup : Label × List ℝ → ℝ × Label | (y, ws) => (ws.sum, y)
lemma sumGroup_def (g : Label × List ℝ) : sumGroup g = (g.2.sum, g.1) := rfl
@[simp, grind =] theorem sumGroup_apply (y : Label) (ws : List ℝ) :
    sumGroup (y, ws) = (ws.sum, y) := rfl

/-- Total accumulated weight assigned to label `y` in `pairs`. -/
def labelTotalWeight [DecidableEq Label] (pairs : List (Label × ℝ)) (y : Label) : ℝ :=
  ((pairs.filter fun p => decide (p.1 = y)).map Prod.snd).sum
lemma labelTotalWeight_def [DecidableEq Label] (pairs : List (Label × ℝ)) (y : Label) :
    labelTotalWeight pairs y = ((pairs.filter fun p => decide (p.1 = y)).map Prod.snd).sum := rfl
@[simp] theorem labelTotalWeight_nil [DecidableEq Label] (y : Label) :
    labelTotalWeight ([] : List (Label × ℝ)) y = 0 := by simp [labelTotalWeight]
@[simp] theorem labelTotalWeight_cons [DecidableEq Label]
    (p : Label × ℝ) (pairs : List (Label × ℝ)) (y : Label) :
    labelTotalWeight (p :: pairs) y = (if p.1 = y then p.2 else 0) + labelTotalWeight pairs y := by
  simp only [labelTotalWeight, List.filter_cons]; by_cases h : p.1 = y <;> simp [h]
theorem labelTotalWeight_eq_zero_of_not_mem [DecidableEq Label]
    {pairs : List (Label × ℝ)} {y : Label} (hy : y ∉ pairs.map Prod.fst) :
    labelTotalWeight pairs y = 0 := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    rw [labelTotalWeight_cons, ite_eq_right_iff.mpr (fun h => absurd h.symm hy.1), zero_add]
    exact ih hy.2
theorem labelTotalWeight_nonneg [DecidableEq Label]
    {pairs : List (Label × ℝ)} (hw : ∀ p ∈ pairs, 0 ≤ p.2) (y : Label) :
    0 ≤ labelTotalWeight pairs y := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    rw [labelTotalWeight_cons]; have hp := hw p List.mem_cons_self
    have hps := ih fun q hq => hw q (List.mem_cons_of_mem p hq); split_ifs <;> linarith
theorem labelTotalWeight_perm [DecidableEq Label]
    {pairs₁ pairs₂ : List (Label × ℝ)} (hperm : pairs₁.Perm pairs₂) (y : Label) :
    labelTotalWeight pairs₁ y = labelTotalWeight pairs₂ y := by
  rw [labelTotalWeight_def, labelTotalWeight_def]
  exact ((hperm.filter fun p => decide (p.1 = y)).map Prod.snd).sum_eq
theorem nodup_map_fst_voteGroups [DecidableEq Label] (pairs : List (Label × ℝ)) :
    ((voteGroups pairs).map Prod.fst).Nodup := by
  have h : (voteGroups pairs).map Prod.fst = (pairs.map Prod.fst).dedup := by
    simp [voteGroups, List.map_map, Function.comp_def]
  rw [h]; exact List.nodup_dedup _
theorem mem_voteGroups_iff [DecidableEq Label] {pairs : List (Label × ℝ)}
    {y : Label} {ws : List ℝ} :
    (y, ws) ∈ voteGroups pairs ↔
      y ∈ pairs.map Prod.fst ∧ ws = (pairs.filter fun p => decide (p.1 = y)).map Prod.snd := by
  simp only [voteGroups, List.mem_map, List.mem_dedup]; constructor
  · rintro ⟨z, hz, heq⟩; injection heq with hzy hws; subst hzy
    exact ⟨by simpa [List.mem_map] using hz, hws.symm⟩
  · rintro ⟨hy, rfl⟩; exact ⟨y, by simpa [List.mem_map] using hy, rfl⟩
theorem mem_map_sumGroup_voteGroups_iff [DecidableEq Label]
    {pairs : List (Label × ℝ)} {w : ℝ} {y : Label} :
    (w, y) ∈ (voteGroups pairs).map sumGroup ↔
      y ∈ pairs.map Prod.fst ∧ w = labelTotalWeight pairs y := by
  rw [List.mem_map]; constructor
  · rintro ⟨g, hg, hsum⟩; rcases mem_voteGroups_iff.mp hg with ⟨hy, hws⟩
    rw [sumGroup_def, hws] at hsum; injection hsum with hw hgy; subst hgy; exact ⟨hy, hw.symm⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨(y, (pairs.filter fun p => decide (p.1 = y)).map Prod.snd),
      mem_voteGroups_iff.mpr ⟨hy, rfl⟩, rfl⟩
theorem map_sumGroup_voteGroups_perm [DecidableEq Label]
    {pairs₁ pairs₂ : List (Label × ℝ)} (hperm : pairs₁.Perm pairs₂) :
    ((voteGroups pairs₁).map sumGroup).Perm ((voteGroups pairs₂).map sumGroup) := by
  have hn1 : ((voteGroups pairs₁).map sumGroup).Nodup := List.Nodup.of_map Prod.snd
    (by simpa [List.map_map, Function.comp_def, sumGroup] using nodup_map_fst_voteGroups pairs₁)
  have hn2 : ((voteGroups pairs₂).map sumGroup).Nodup := List.Nodup.of_map Prod.snd
    (by simpa [List.map_map, Function.comp_def, sumGroup] using nodup_map_fst_voteGroups pairs₂)
  refine (List.perm_ext_iff_of_nodup hn1 hn2).mpr ?_
  rintro ⟨w, y⟩; simp only [mem_map_sumGroup_voteGroups_iff]
  rw [(hperm.map Prod.fst).mem_iff, labelTotalWeight_perm hperm y]

/-- Sorted key-grouping matching Prolog's `keysort` followed by `group_pairs_by_key`. -/
def keySortGroups [LinearOrder Label] (pairs : List (Label × ℝ)) : List (Label × List ℝ) :=
  (voteGroups pairs).mergeSort fun a b => decide (a.1 ≤ b.1)
lemma keySortGroups_def [LinearOrder Label] (pairs : List (Label × ℝ)) :
    keySortGroups pairs = (voteGroups pairs).mergeSort fun a b => decide (a.1 ≤ b.1) := rfl
theorem keySortGroups_perm [LinearOrder Label] (pairs : List (Label × ℝ)) :
    (keySortGroups pairs).Perm (voteGroups pairs) := List.mergeSort_perm _ _
theorem pairwise_keySortGroups [LinearOrder Label] (pairs : List (Label × ℝ)) :
    (keySortGroups pairs).Pairwise fun a b => a.1 ≤ b.1 := by
  rw [keySortGroups]
  have h := List.pairwise_mergeSort (l := voteGroups pairs)
    (le := fun a b : Label × List ℝ => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simpa using le_trans (by simpa using h1) (by simpa using h2))
    (fun a b => by simpa using le_total a.1 b.1)
  simpa using h

/-- Lexicographical order on `(totalWeight, label)` matching `max_member` in weighted voting. -/
def voteLe [LinearOrder Label] (a b : ℝ × Label) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
lemma voteLe_def [LinearOrder Label] (a b : ℝ × Label) :
    voteLe a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := rfl
private theorem voteLe_refl [LinearOrder Label] (a : ℝ × Label) : voteLe a a := Or.inr ⟨rfl, le_rfl⟩
private theorem voteLe_antisymm [LinearOrder Label] {a b : ℝ × Label}
    (hab : voteLe a b) (hba : voteLe b a) : a = b := by
  rcases hab with h | ⟨e, l⟩ <;> rcases hba with h' | ⟨e', l'⟩
  · exact absurd h' (lt_asymm h)
  · exact absurd e'.symm h.ne
  · exact absurd e.symm h'.ne
  · exact Prod.ext e (le_antisymm l l')
private theorem voteLe_trans [LinearOrder Label] {a b c : ℝ × Label}
    (hab : voteLe a b) (hbc : voteLe b c) : voteLe a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩
private theorem voteLe_total [LinearOrder Label] (a b : ℝ × Label) : voteLe a b ∨ voteLe b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.2 b.2 with l | l <;>
      [exact Or.inl (Or.inr ⟨h, l⟩); exact Or.inr (Or.inr ⟨h.symm, l⟩)]
  · exact Or.inr (Or.inl h)

/-- Binary maximum under the lexicographical `(totalWeight, label)` order `voteLe`. -/
noncomputable def votePairMax [LinearOrder Label] (a b : ℝ × Label) : ℝ × Label := by
  classical exact if voteLe a b then b else a
private theorem votePairMax_mem [LinearOrder Label] (a b : ℝ × Label) :
    votePairMax a b = a ∨ votePairMax a b = b := by
  classical dsimp [votePairMax]; split_ifs <;> simp
private theorem left_voteLe_votePairMax [LinearOrder Label] (a b : ℝ × Label) :
    voteLe a (votePairMax a b) := by
  classical dsimp [votePairMax]; split_ifs with h <;> [exact h; exact voteLe_refl a]
private theorem right_voteLe_votePairMax [LinearOrder Label] (a b : ℝ × Label) :
    voteLe b (votePairMax a b) := by
  classical dsimp [votePairMax]
  split_ifs with h <;> [exact voteLe_refl b; exact (voteLe_total a b).resolve_left h]

/-- Lifting `votePairMax` to optional scored candidates. -/
noncomputable def optVoteMax [LinearOrder Label] :
    Option (ℝ × Label) → Option (ℝ × Label) → Option (ℝ × Label)
  | none, b => b | a, none => a | some a, some b => some (votePairMax a b)

/-- Maximum scored candidate `(totalWeight, label)` from a list (`max_member`). -/
noncomputable def pickMaxVote [LinearOrder Label] (scored : List (ℝ × Label)) :
    Option (ℝ × Label) := scored.foldr (fun x acc => optVoteMax (some x) acc) none
lemma pickMaxVote_def [LinearOrder Label] (scored : List (ℝ × Label)) :
    pickMaxVote scored = scored.foldr (fun x acc => optVoteMax (some x) acc) none := rfl
@[simp] theorem pickMaxVote_nil [LinearOrder Label] :
    pickMaxVote ([] : List (ℝ × Label)) = none := rfl
@[simp] theorem pickMaxVote_cons [LinearOrder Label] (x : ℝ × Label) (xs : List (ℝ × Label)) :
    pickMaxVote (x :: xs) = optVoteMax (some x) (pickMaxVote xs) := rfl
theorem pickMaxVote_singleton [LinearOrder Label] (x : ℝ × Label) :
    pickMaxVote [x] = some x := rfl
@[simp] theorem pickMaxVote_eq_none_iff [LinearOrder Label] {xs : List (ℝ × Label)} :
    pickMaxVote xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons x xs => simp only [pickMaxVote_cons]; cases pickMaxVote xs <;> simp [optVoteMax]
@[simp] theorem pickMaxVote_isSome_iff [LinearOrder Label] {xs : List (ℝ × Label)} :
    (pickMaxVote xs).isSome ↔ xs ≠ [] := by
  cases h : pickMaxVote xs with
  | none => simp [pickMaxVote_eq_none_iff.mp h]
  | some _ => simp only [Option.isSome_some, ne_eq, true_iff]; intro hn; subst hn; simp at h
theorem pickMaxVote_mem [LinearOrder Label] {xs : List (ℝ × Label)} {m : ℝ × Label}
    (hm : pickMaxVote xs = some m) : m ∈ xs := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [pickMaxVote_cons] at hm; cases hxs : pickMaxVote xs with
    | none => simp only [hxs, optVoteMax, Option.some.injEq] at hm; exact hm ▸ List.mem_cons_self
    | some m' =>
      simp only [hxs, optVoteMax, Option.some.injEq] at hm
      rcases votePairMax_mem x m' with h1 | h2
      · rw [← hm, h1]; exact List.mem_cons_self
      · rw [← hm, h2]; exact List.mem_cons_of_mem x (ih hxs)
theorem pickMaxVote_le [LinearOrder Label] {xs : List (ℝ × Label)} {m : ℝ × Label}
    (hm : pickMaxVote xs = some m) : ∀ x ∈ xs, voteLe x m := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons y ys ih =>
    intro x hx; simp only [pickMaxVote_cons] at hm; cases hys : pickMaxVote ys with
    | none =>
      have hnil := pickMaxVote_eq_none_iff.mp hys; subst hnil
      simp only [hys, optVoteMax, Option.some.injEq] at hm; subst hm
      simp only [List.mem_singleton] at hx; subst hx; exact voteLe_refl _
    | some m' =>
      simp only [hys, optVoteMax, Option.some.injEq] at hm; rw [← hm]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact left_voteLe_votePairMax x m'
      · exact voteLe_trans (ih hys x hx') (right_voteLe_votePairMax y m')
theorem pickMaxVote_eq_some_iff [LinearOrder Label] {xs : List (ℝ × Label)} {m : ℝ × Label} :
    pickMaxVote xs = some m ↔ m ∈ xs ∧ ∀ x ∈ xs, voteLe x m := by
  refine ⟨fun hm => ⟨pickMaxVote_mem hm, pickMaxVote_le hm⟩, fun ⟨hmem, hmax⟩ => ?_⟩
  rcases Option.isSome_iff_exists.mp (pickMaxVote_isSome_iff.mpr (List.ne_nil_of_mem hmem)) with
    ⟨m', hm'⟩
  have heq := voteLe_antisymm (pickMaxVote_le hm' m hmem) (hmax m' (pickMaxVote_mem hm'))
  rwa [← heq] at hm'
theorem pickMaxVote_perm [LinearOrder Label] {xs ys : List (ℝ × Label)} (h : xs.Perm ys) :
    pickMaxVote xs = pickMaxVote ys := by
  cases hx : pickMaxVote xs with
  | none => rw [pickMaxVote_eq_none_iff.mp hx] at h; rw [h.symm.eq_nil, pickMaxVote_nil]
  | some m =>
    have hm := pickMaxVote_eq_some_iff.mp hx
    exact (pickMaxVote_eq_some_iff.mpr ⟨h.mem_iff.mp hm.1,
      fun x hx' => hm.2 x (h.symm.mem_iff.mp hx')⟩).symm

/-- Select the highest-total-weight label (`vote_for_best_label/2`) via `voteGroups`,
`sumGroup`, and `pickMaxVote`. -/
noncomputable def voteForBestLabel [LinearOrder Label] (pairs : List (Label × ℝ)) :
    Option Label := (pickMaxVote ((voteGroups pairs).map sumGroup)).map Prod.snd
lemma voteForBestLabel_def [LinearOrder Label] (pairs : List (Label × ℝ)) :
    voteForBestLabel pairs = (pickMaxVote ((voteGroups pairs).map sumGroup)).map Prod.snd := rfl
@[simp] theorem voteForBestLabel_nil [LinearOrder Label] :
    voteForBestLabel ([] : List (Label × ℝ)) = none := by simp [voteForBestLabel, voteGroups]
@[simp] theorem voteForBestLabel_singleton [LinearOrder Label] (y : Label) (w : ℝ) :
    voteForBestLabel [(y, w)] = some y := by simp [voteForBestLabel, voteGroups, optVoteMax]
theorem voteForBestLabel_eq_keySortGroups [LinearOrder Label] (pairs : List (Label × ℝ)) :
    voteForBestLabel pairs = (pickMaxVote ((keySortGroups pairs).map sumGroup)).map Prod.snd := by
  rw [voteForBestLabel, pickMaxVote_perm ((keySortGroups_perm pairs).map sumGroup)]
theorem voteForBestLabel_eq_of_groups [LinearOrder Label] {pairs : List (Label × ℝ)}
    {groups : List (Label × List ℝ)} (hnodup : (groups.map Prod.fst).Nodup)
    (hkeys : ∀ y, y ∈ groups.map Prod.fst ↔ y ∈ pairs.map Prod.fst)
    (hsums : ∀ g ∈ groups, g.2.sum = labelTotalWeight pairs g.1) :
    voteForBestLabel pairs = (pickMaxVote (groups.map sumGroup)).map Prod.snd := by
  rw [voteForBestLabel]; congr 1; apply pickMaxVote_perm
  have hn1 : ((voteGroups pairs).map sumGroup).Nodup := List.Nodup.of_map Prod.snd
    (by simpa [List.map_map, Function.comp_def, sumGroup] using nodup_map_fst_voteGroups pairs)
  have hn2 : (groups.map sumGroup).Nodup := List.Nodup.of_map Prod.snd
    (by simpa [List.map_map, Function.comp_def, sumGroup] using hnodup)
  refine (List.perm_ext_iff_of_nodup hn1 hn2).mpr ?_
  rintro ⟨w, y⟩; rw [mem_map_sumGroup_voteGroups_iff]; constructor
  · rintro ⟨hy, rfl⟩
    rcases List.mem_map.mp ((hkeys y).mpr hy) with ⟨g, hg, hgf⟩
    exact List.mem_map.mpr ⟨g, hg, by simp [sumGroup, hgf, hsums g hg]⟩
  · intro hmem; rcases List.mem_map.mp hmem with ⟨g, hg, hsum⟩
    simp only [sumGroup, Prod.mk.injEq] at hsum; rcases hsum with ⟨rfl, rfl⟩
    exact ⟨(hkeys g.1).mp (List.mem_map.mpr ⟨g, hg, rfl⟩), hsums g hg⟩
@[simp] theorem voteForBestLabel_isSome_iff [LinearOrder Label] {pairs : List (Label × ℝ)} :
    (voteForBestLabel pairs).isSome ↔ pairs ≠ [] := by
  rw [voteForBestLabel, Option.isSome_map, pickMaxVote_isSome_iff]; simp [voteGroups]

/-- `voteForBestLabel` is strictly invariant under permutations of the vote list. -/
theorem voteForBestLabel_perm [LinearOrder Label]
    {pairs₁ pairs₂ : List (Label × ℝ)} (hperm : pairs₁.Perm pairs₂) :
    voteForBestLabel pairs₁ = voteForBestLabel pairs₂ := by
  simp only [voteForBestLabel, pickMaxVote_perm (map_sumGroup_voteGroups_perm hperm)]
theorem voteForBestLabel_mem [LinearOrder Label] {pairs : List (Label × ℝ)} {y₀ : Label}
    (h : voteForBestLabel pairs = some y₀) : y₀ ∈ pairs.map Prod.fst := by
  simp only [voteForBestLabel, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨w, y⟩, hpick, rfl⟩
  exact (mem_map_sumGroup_voteGroups_iff.mp (pickMaxVote_mem hpick)).1
theorem voteForBestLabel_max_mem [LinearOrder Label] {pairs : List (Label × ℝ)} {y₀ : Label}
    (h : voteForBestLabel pairs = some y₀) :
    ∀ y ∈ pairs.map Prod.fst, labelTotalWeight pairs y ≤ labelTotalWeight pairs y₀ := by
  simp only [voteForBestLabel, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨w, y⟩, hpick, rfl⟩
  have hm := mem_map_sumGroup_voteGroups_iff.mp (pickMaxVote_mem hpick); intro z hz
  have hle := pickMaxVote_le hpick (labelTotalWeight pairs z, z)
    (mem_map_sumGroup_voteGroups_iff.mpr ⟨hz, rfl⟩)
  rw [← hm.2]; rcases hle with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]
theorem voteForBestLabel_max [LinearOrder Label] {pairs : List (Label × ℝ)}
    (hw : ∀ p ∈ pairs, 0 ≤ p.2) {y₀ : Label} (h : voteForBestLabel pairs = some y₀) :
    ∀ y : Label, labelTotalWeight pairs y ≤ labelTotalWeight pairs y₀ := by
  intro y; by_cases hy : y ∈ pairs.map Prod.fst
  · exact voteForBestLabel_max_mem h y hy
  · rw [labelTotalWeight_eq_zero_of_not_mem hy]; exact labelTotalWeight_nonneg hw y₀
theorem voteForBestLabel_tie_break [LinearOrder Label] {pairs : List (Label × ℝ)} {y₀ : Label}
    (h : voteForBestLabel pairs = some y₀) {y : Label} (hy : y ∈ pairs.map Prod.fst)
    (heq : labelTotalWeight pairs y = labelTotalWeight pairs y₀) : y ≤ y₀ := by
  simp only [voteForBestLabel, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨w, z⟩, hpick, rfl⟩
  have hm := mem_map_sumGroup_voteGroups_iff.mp (pickMaxVote_mem hpick)
  have hle := pickMaxVote_le hpick (labelTotalWeight pairs y, y)
    (mem_map_sumGroup_voteGroups_iff.mpr ⟨hy, rfl⟩)
  rcases hle with hlt | ⟨_, hle'⟩
  · exfalso; rw [heq, ← hm.2] at hlt; exact lt_irrefl _ hlt
  · exact hle'
theorem voteForBestLabel_eq_some_iff [LinearOrder Label] {pairs : List (Label × ℝ)} {y₀ : Label} :
    voteForBestLabel pairs = some y₀ ↔
      y₀ ∈ pairs.map Prod.fst ∧
      ∀ y ∈ pairs.map Prod.fst,
        labelTotalWeight pairs y ≤ labelTotalWeight pairs y₀ ∧
          (labelTotalWeight pairs y = labelTotalWeight pairs y₀ → y ≤ y₀) := by
  constructor
  · intro h; exact ⟨voteForBestLabel_mem h,
      fun y hy => ⟨voteForBestLabel_max_mem h y hy, voteForBestLabel_tie_break h hy⟩⟩
  · rintro ⟨hmem, hmax⟩
    have hne : pairs ≠ [] := fun hnil => by subst hnil; simp at hmem
    rcases Option.isSome_iff_exists.mp (voteForBestLabel_isSome_iff.mpr hne) with ⟨y', hy'⟩
    have hy'_mem := voteForBestLabel_mem hy'
    have heq := le_antisymm (voteForBestLabel_max_mem hy' y₀ hmem) (hmax y' hy'_mem).1
    have hle := le_antisymm (voteForBestLabel_tie_break hy' hmem heq)
      ((hmax y' hy'_mem).2 heq.symm)
    rwa [← hle] at hy'

/-- Uniform-weight vote list (`mock_similarity = 1.0`) assigning weight `1` to each voted label. -/
def uniformVotes (labels : List Label) : List (Label × ℝ) := labels.map fun y => (y, (1 : ℝ))
lemma uniformVotes_def (labels : List Label) :
    uniformVotes labels = labels.map fun y => (y, (1 : ℝ)) := rfl
theorem labelTotalWeight_uniformVotes [DecidableEq Label] (labels : List Label) (y : Label) :
    labelTotalWeight (uniformVotes labels) y = (labels.count y : ℝ) := by
  induction labels with
  | nil => simp [uniformVotes]
  | cons x xs ih =>
    simp only [uniformVotes, List.map_cons, labelTotalWeight_cons, List.count_cons]
    rw [← uniformVotes, ih]; by_cases h : x = y
    · subst h; simp [add_comm]
    · simp [h, beq_false_of_ne h]
theorem labelTotalWeight_const [DecidableEq Label] (labels : List Label) (c : ℝ) (y : Label) :
    labelTotalWeight (labels.map fun x => (x, c)) y = (labels.count y : ℝ) * c := by
  induction labels with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, labelTotalWeight_cons, List.count_cons]; rw [ih]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte, beq_self_eq_true, Nat.cast_add, Nat.cast_one]; ring
    · simp [h, beq_false_of_ne h]

/-- Most frequent (plurality) label in a list of labels, breaking ties by `≤`. -/
noncomputable def mostFreqLabel? [LinearOrder Label] (labels : List Label) : Option Label :=
  voteForBestLabel (uniformVotes labels)
lemma mostFreqLabel?_def [LinearOrder Label] (labels : List Label) :
    mostFreqLabel? labels = voteForBestLabel (uniformVotes labels) := rfl
theorem voteForBestLabel_uniformVotes_eq_mostFreqLabel? [LinearOrder Label]
    (labels : List Label) : voteForBestLabel (uniformVotes labels) = mostFreqLabel? labels := rfl
theorem voteForBestLabel_const_pos_eq_mostFreqLabel? [LinearOrder Label]
    (labels : List Label) {c : ℝ} (hc : 0 < c) :
    voteForBestLabel (labels.map fun y => (y, c)) = mostFreqLabel? labels := by
  rw [mostFreqLabel?]
  cases hy₀ : voteForBestLabel (uniformVotes labels) with
  | none =>
    have hnil : labels = [] := by
      by_contra hne
      have hs := (voteForBestLabel_isSome_iff (pairs := uniformVotes labels)).mpr
        (by simpa [uniformVotes])
      simp [hy₀] at hs
    subst hnil; simp
  | some y₀ =>
    rw [voteForBestLabel_eq_some_iff] at hy₀ ⊢
    simp only [uniformVotes, List.map_map, Function.comp_def, List.map_id'] at hy₀ ⊢
    refine ⟨hy₀.1, fun y hy => ?_⟩; have hspec := hy₀.2 y hy
    rw [labelTotalWeight_const, labelTotalWeight_const, mul_one, mul_one] at hspec
    rw [labelTotalWeight_const, labelTotalWeight_const]
    refine ⟨mul_le_mul_of_nonneg_right hspec.1 hc.le, fun heq => hspec.2 ?_⟩
    exact Nat.cast_inj.mpr (Nat.cast_inj.mp (mul_right_cancel₀ hc.ne' heq))

/-- Democratic/uniform voting (`mock_similarity = 1.0`) chooses a plurality (most frequent) label
among the voted items. -/
theorem voteForBestLabel_uniformVotes_plurality [LinearOrder Label]
    {labels : List Label} {y₀ : Label}
    (h : voteForBestLabel (uniformVotes labels) = some y₀) :
    y₀ ∈ labels ∧ ∀ y : Label, labels.count y ≤ labels.count y₀ := by
  have hmem : y₀ ∈ labels := by
    simpa [uniformVotes, List.map_map, Function.comp_def] using voteForBestLabel_mem h
  refine ⟨hmem, fun y => ?_⟩
  have hw : ∀ p ∈ uniformVotes labels, 0 ≤ p.2 := by
    intro p hp; simp only [uniformVotes, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; norm_num
  have hmax := voteForBestLabel_max hw h y
  rw [labelTotalWeight_uniformVotes, labelTotalWeight_uniformVotes] at hmax
  exact Nat.cast_le.mp hmax
theorem voteForBestLabel_const_pos_plurality [LinearOrder Label]
    {labels : List Label} {c : ℝ} (hc : 0 < c) {y₀ : Label}
    (h : voteForBestLabel (labels.map fun y => (y, c)) = some y₀) :
    y₀ ∈ labels ∧ ∀ y : Label, labels.count y ≤ labels.count y₀ := by
  rw [voteForBestLabel_const_pos_eq_mostFreqLabel? labels hc, mostFreqLabel?] at h
  exact voteForBestLabel_uniformVotes_plurality h

end WeightedVoting

end Papers.arxiv_2208_03093
