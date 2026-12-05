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
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Multiset.Count

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Ground Prolog Terms, Ordered Trees, and Canonical Shared-Subterm DAGs

Formalization of ground Prolog terms, structural size measures, subterm occurrence counts,
ordered rooted trees, canonical hash-consed shared-subterm DAGs, and the running paragraph
example from Sections 2.2–2.3 and Section 4 of Paul Tarau's *"A Gaze into the Internal Logic of
Graph Neural Networks, with Logic"* (`arXiv:2208.03093`, EPTCS 364, 2022), in Lean with standard
axioms.

## Main declarations

- `GroundTerm`, `GroundTerm.atom`, `GroundTerm.rootSym`, `GroundTerm.args`, `GroundTerm.arity`,
  `GroundTerm.isAtom`, `GroundTerm.induction`, `GroundTerm.nodeCount`, `GroundTerm.edgeCount`,
  `GroundTerm.compoundCount`, `GroundTerm.termSize0`, `GroundTerm.subtermWeight`.
- `GroundTerm.subtermsList`, `GroundTerm.subtermsMultiset`, `GroundTerm.subtermsFinset`,
  `GroundTerm.IsSubterm`, `GroundTerm.occurrences`, `card_subtermsFinset_lt_nodeCount_iff`.
- `PathAddr`, `GroundTerm.positions`, `GroundTerm.positionsFinset`, `GroundTerm.nodeSymbols`,
  `GroundTerm.labelledNodes`, `GroundTerm.labelledEdges`, `GroundTerm.labelledPosEdges`.
- `OrderedTree`, `GroundTerm.toOrderedTree`, `OrderedTree.toGroundTerm`, `termEquivOrderedTree`.
- `GroundTerm.sharedDAG`, `GroundTerm.isAcyclic_sharedDAG`, `OrderedDAG`,
  `OrderedDAG.IsCanonicalShared`, `GroundTerm.sharedOrderedDAG`, `OrderedDAG.Iso`,
  `SubtermSharedDAG`, `termEquivSharedDAGQuotient`, and `paragraphExampleTerm`.

## Source correspondence

- `nodeprop.tex`, Sections 2.2–2.3 and Section 4.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2208_03093

section GroundTerms

/-- Ground Prolog term over symbols `Sym`: atoms `.app s []` and compound terms `.app f ts`. -/
inductive GroundTerm (Sym : Type u) : Type u
  | app (functor : Sym) (args : List (GroundTerm Sym)) : GroundTerm Sym

/-- Structural decidable equality for `GroundTerm Sym` and argument lists. -/
def GroundTerm.decEq {Sym : Type u} [DecidableEq Sym] :
    (a b : GroundTerm Sym) → Decidable (a = b)
  | .app f₁ ts₁, .app f₂ ts₂ =>
    match _root_.decEq f₁ f₂ with
    | isFalse hf => isFalse fun h => hf (GroundTerm.app.inj h).1
    | isTrue hf => match decEqList ts₁ ts₂ with
      | isFalse hts => isFalse fun h => hts (GroundTerm.app.inj h).2
      | isTrue hts => isTrue (by subst hf hts; rfl)
where
  /-- Structural decidable equality for lists of `GroundTerm Sym`. -/
  decEqList : (xs ys : List (GroundTerm Sym)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (List.cons_ne_nil _ _).symm
    | _ :: _, [] => isFalse (List.cons_ne_nil _ _)
    | x :: xs, y :: ys => match GroundTerm.decEq x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by subst hx hxs; rfl)
      | isFalse hx, _ => isFalse fun h => hx (List.cons.inj h).1
      | _, isFalse hxs => isFalse fun h => hxs (List.cons.inj h).2

instance {Sym : Type u} [DecidableEq Sym] : DecidableEq (GroundTerm Sym) := GroundTerm.decEq

namespace GroundTerm
variable {Sym : Type u}

/-- Ground Prolog atom `s` (`0`-ary ground term `.app s []`). -/
def atom (s : Sym) : GroundTerm Sym := .app s []
lemma atom_def (s : Sym) : atom s = .app s [] := rfl
instance [Inhabited Sym] : Inhabited (GroundTerm Sym) := ⟨atom default⟩
@[simp, grind =] theorem atom_inj {s₁ s₂ : Sym} : atom s₁ = atom s₂ ↔ s₁ = s₂ :=
  ⟨fun h => (app.inj h).1, fun h => h ▸ rfl⟩
theorem atom_injective : Function.Injective (atom (Sym := Sym)) := fun _ _ h => atom_inj.mp h

/-- Root functor or atom symbol of a ground term. -/
def rootSym : GroundTerm Sym → Sym | .app f _ => f
lemma rootSym_def (t : GroundTerm Sym) : t.rootSym = match t with | .app f _ => f := rfl
@[simp, grind =] theorem rootSym_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).rootSym = f := rfl
@[simp, grind =] theorem rootSym_atom (s : Sym) : (atom s).rootSym = s := rfl

/-- Ordered argument list of a ground term (`[]` for an atom). -/
def args : GroundTerm Sym → List (GroundTerm Sym) | .app _ ts => ts
lemma args_def (t : GroundTerm Sym) : t.args = match t with | .app _ ts => ts := rfl
@[simp, grind =] theorem args_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).args = ts := rfl
@[simp, grind =] theorem args_atom (s : Sym) : (atom s).args = [] := rfl

/-- Arity of the root functor (`0` for an atom). -/
def arity (t : GroundTerm Sym) : ℕ := t.args.length
lemma arity_def (t : GroundTerm Sym) : t.arity = t.args.length := rfl
@[simp, grind =] theorem arity_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).arity = ts.length := rfl
@[simp, grind =] theorem arity_atom (s : Sym) : (atom s).arity = 0 := rfl

/-- Boolean test whether a ground term is an atom. -/
def isAtom (t : GroundTerm Sym) : Bool := t.args.isEmpty
lemma isAtom_def (t : GroundTerm Sym) : t.isAtom = t.args.isEmpty := rfl
@[simp, grind =] theorem isAtom_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).isAtom = ts.isEmpty := rfl
@[simp, grind =] theorem isAtom_atom (s : Sym) : (atom s).isAtom = true := rfl
theorem isAtom_eq_true_iff (t : GroundTerm Sym) : t.isAtom = true ↔ t.args = [] := by
  cases t; simp [isAtom]
theorem isAtom_iff_eq_atom (t : GroundTerm Sym) : t.isAtom = true ↔ t = atom t.rootSym := by
  cases t; simp only [isAtom_app, List.isEmpty_iff, rootSym_app, atom_def, app.injEq, true_and]
@[simp] theorem eta (t : GroundTerm Sym) : GroundTerm.app t.rootSym t.args = t := by cases t; rfl
theorem ext_iff {t₁ t₂ : GroundTerm Sym} :
    t₁ = t₂ ↔ t₁.rootSym = t₂.rootSym ∧ t₁.args = t₂.args := by cases t₁; cases t₂; simp

/-- Total number of nodes (functor and atom occurrences) in the tree of `t`. -/
def nodeCount : GroundTerm Sym → ℕ
  | .app _ ts => 1 + nodeCountList ts
where
  /-- Auxiliary sum of `nodeCount` over an argument list. -/
  nodeCountList : List (GroundTerm Sym) → ℕ
    | [] => 0
    | c :: cs => nodeCount c + nodeCountList cs
private theorem nodeCountList_eq (ts : List (GroundTerm Sym)) :
    nodeCount.nodeCountList ts = (ts.map nodeCount).sum := by
  induction ts with | nil => rfl | cons _ _ ih => simp [nodeCount.nodeCountList, ih]
lemma nodeCount_def (t : GroundTerm Sym) : t.nodeCount = 1 + (t.args.map nodeCount).sum := by
  cases t; exact congrArg (1 + ·) (nodeCountList_eq _)
@[simp, grind =] theorem nodeCount_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).nodeCount = 1 + (ts.map nodeCount).sum := nodeCount_def (.app f ts)
@[simp, grind =] theorem nodeCount_atom (s : Sym) : (atom s).nodeCount = 1 := rfl
theorem one_le_nodeCount (t : GroundTerm Sym) : 1 ≤ t.nodeCount := by
  cases t; rw [nodeCount_app]; omega
theorem lt_nodeCount_of_mem_args {c t : GroundTerm Sym} (hc : c ∈ t.args) :
    c.nodeCount < t.nodeCount := by
  cases t with | app _ ts =>
    simp only [args_app] at hc
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := nodeCount) hc)
    rw [nodeCount_app]; omega

/-- Structural induction principle for `GroundTerm Sym`. -/
@[elab_as_elim] theorem induction {motive : GroundTerm Sym → Prop}
    (app : ∀ (f : Sym) (ts : List (GroundTerm Sym)), (∀ c ∈ ts, motive c) → motive (.app f ts))
    (t : GroundTerm Sym) : motive t := by
  induction hn : t.nodeCount using Nat.strong_induction_on generalizing t with
  | ind n ih => cases t with | app f ts =>
    exact app f ts fun c hc => ih _ (hn ▸ lt_nodeCount_of_mem_args (t := .app f ts) hc) c rfl

theorem nodeCount_eq_one_iff (t : GroundTerm Sym) : t.nodeCount = 1 ↔ t.isAtom = true := by
  cases t with | app f ts =>
    rw [nodeCount_app, isAtom_app, List.isEmpty_iff]
    refine ⟨fun h => ?_, fun h => by subst h; simp⟩
    cases ts with | nil => rfl | cons c _ => have := c.one_le_nodeCount; simp at h; omega

end GroundTerm
end GroundTerms

section Measures
namespace GroundTerm
variable {Sym : Type u}

/-- Total number of parent-child edges (sum of arities) in the tree of `t`. -/
def edgeCount : GroundTerm Sym → ℕ
  | .app _ ts => ts.length + edgeCountList ts
where
  /-- Auxiliary sum of `edgeCount` over an argument list. -/
  edgeCountList : List (GroundTerm Sym) → ℕ
    | [] => 0
    | c :: cs => edgeCount c + edgeCountList cs
private theorem edgeCountList_eq (ts : List (GroundTerm Sym)) :
    edgeCount.edgeCountList ts = (ts.map edgeCount).sum := by
  induction ts with | nil => rfl | cons _ _ ih => simp [edgeCount.edgeCountList, ih]
lemma edgeCount_def (t : GroundTerm Sym) :
    t.edgeCount = t.args.length + (t.args.map edgeCount).sum := by
  cases t; exact congrArg (_ + ·) (edgeCountList_eq _)
@[simp, grind =] theorem edgeCount_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).edgeCount = ts.length + (ts.map edgeCount).sum :=
  edgeCount_def (.app f ts)
@[simp, grind =] theorem edgeCount_atom (s : Sym) : (atom s).edgeCount = 0 := rfl

private theorem sum_map_add_one {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x => f x + 1).sum = (l.map f).sum + l.length := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; omega

/-- Tree identity: `t.edgeCount + 1 = t.nodeCount`. -/
theorem edgeCount_add_one_eq_nodeCount (t : GroundTerm Sym) : t.edgeCount + 1 = t.nodeCount := by
  induction t using GroundTerm.induction with | app f ts ih =>
    rw [edgeCount_app, nodeCount_app,
      List.map_congr_left (g := fun c => c.edgeCount + 1) fun c hc => (ih c hc).symm,
      sum_map_add_one]; omega
theorem edgeCount_eq_nodeCount_sub_one (t : GroundTerm Sym) : t.edgeCount = t.nodeCount - 1 := by
  have := t.edgeCount_add_one_eq_nodeCount; omega

/-- Number of compound (non-atomic) subterm nodes in the tree of `t`. -/
def compoundCount : GroundTerm Sym → ℕ
  | .app _ [] => 0
  | .app _ ts => 1 + compoundCountList ts
where
  /-- Auxiliary sum of `compoundCount` over an argument list. -/
  compoundCountList : List (GroundTerm Sym) → ℕ
    | [] => 0
    | c :: cs => compoundCount c + compoundCountList cs
private theorem compoundCountList_eq (ts : List (GroundTerm Sym)) :
    compoundCount.compoundCountList ts = (ts.map compoundCount).sum := by
  induction ts with | nil => rfl | cons _ _ ih => simp [compoundCount.compoundCountList, ih]
lemma compoundCount_def (t : GroundTerm Sym) :
    t.compoundCount = if t.args.isEmpty then 0 else 1 + (t.args.map compoundCount).sum := by
  cases t with | app _ ts => cases ts with
    | nil => rfl | cons _ _ => simp [compoundCount, compoundCountList_eq]
@[simp, grind =] theorem compoundCount_atom (s : Sym) : (atom s).compoundCount = 0 := rfl

/-- SWI-Prolog's `term_size(T, Size0)`: `0` on atoms, `1 + arity + ∑ arg.termSize0` otherwise. -/
def termSize0 : GroundTerm Sym → ℕ
  | .app _ [] => 0
  | .app _ ts => 1 + ts.length + termSize0List ts
where
  /-- Auxiliary sum of `termSize0` over an argument list. -/
  termSize0List : List (GroundTerm Sym) → ℕ
    | [] => 0
    | c :: cs => termSize0 c + termSize0List cs
private theorem termSize0List_eq (ts : List (GroundTerm Sym)) :
    termSize0.termSize0List ts = (ts.map termSize0).sum := by
  induction ts with | nil => rfl | cons _ _ ih => simp [termSize0.termSize0List, ih]
lemma termSize0_def (t : GroundTerm Sym) :
    t.termSize0 = if t.args.isEmpty then 0 else 1 + t.args.length + (t.args.map termSize0).sum := by
  cases t with | app _ ts => cases ts with
    | nil => rfl | cons _ _ => simp [termSize0, termSize0List_eq]
@[simp, grind =] theorem termSize0_atom (s : Sym) : (atom s).termSize0 = 0 := rfl
theorem termSize0_app_of_ne_nil (f : Sym) {ts : List (GroundTerm Sym)} (hts : ts ≠ []) :
    (GroundTerm.app f ts).termSize0 = 1 + ts.length + (ts.map termSize0).sum := by
  rw [termSize0_def, args_app, List.isEmpty_eq_false_iff.mpr hts]; rfl

private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; omega

/-- Exact relation `compoundCount + edgeCount = termSize0`. -/
theorem compoundCount_add_edgeCount_eq_termSize0 (t : GroundTerm Sym) :
    t.compoundCount + t.edgeCount = t.termSize0 := by
  induction t using GroundTerm.induction with | app f ts ih =>
    cases ts with
    | nil => simp [compoundCount_def, termSize0_def]
    | cons c cs =>
      have hne : c :: cs ≠ [] := List.cons_ne_nil _ _
      have hmap : ((c :: cs).map termSize0) =
          (c :: cs).map (fun x => x.compoundCount + x.edgeCount) :=
        List.map_congr_left fun x hx => (ih x hx).symm
      rw [compoundCount_def, termSize0_app_of_ne_nil f hne, edgeCount_app, args_app,
        List.isEmpty_eq_false_iff.mpr hne, hmap, sum_map_add]; simp; omega
theorem edgeCount_le_termSize0 (t : GroundTerm Sym) : t.edgeCount ≤ t.termSize0 := by
  rw [← t.compoundCount_add_edgeCount_eq_termSize0]; omega

/-- Shifted Prolog subterm weight `1 + Size0` used in `sharing_count`. -/
def subtermWeight (t : GroundTerm Sym) : ℕ := 1 + t.termSize0
lemma subtermWeight_def (t : GroundTerm Sym) : t.subtermWeight = 1 + t.termSize0 := rfl
@[simp, grind =] theorem subtermWeight_atom (s : Sym) : (atom s).subtermWeight = 1 := rfl
theorem nodeCount_le_subtermWeight (t : GroundTerm Sym) : t.nodeCount ≤ t.subtermWeight := by
  rw [← t.edgeCount_add_one_eq_nodeCount, subtermWeight_def]
  have := t.edgeCount_le_termSize0; omega
theorem lt_subtermWeight_of_mem_args {c t : GroundTerm Sym} (hc : c ∈ t.args) :
    c.subtermWeight < t.subtermWeight := by
  cases t with | app f ts =>
    simp only [args_app] at hc
    rw [subtermWeight_def, subtermWeight_def, termSize0_app_of_ne_nil f (List.ne_nil_of_mem hc)]
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := termSize0) hc)
    have hlen := List.length_pos_of_mem hc; omega

end GroundTerm
end Measures

section Subterms
namespace GroundTerm
variable {Sym : Type u}

/-- Preorder list of all subterm occurrences of `t`, matching SWI-Prolog `sub_term/2`. -/
def subtermsList : GroundTerm Sym → List (GroundTerm Sym)
  | .app f ts => (.app f ts) :: subtermsListAux ts
where
  /-- Auxiliary preorder concatenation of `subtermsList` over an argument list. -/
  subtermsListAux : List (GroundTerm Sym) → List (GroundTerm Sym)
    | [] => []
    | c :: cs => subtermsList c ++ subtermsListAux cs
private theorem subtermsListAux_eq (ts : List (GroundTerm Sym)) :
    subtermsList.subtermsListAux ts = ts.flatMap subtermsList := by
  induction ts with | nil => rfl | cons _ _ ih => simp [subtermsList.subtermsListAux, ih]
lemma subtermsList_def (t : GroundTerm Sym) :
    t.subtermsList = t :: t.args.flatMap subtermsList := by
  cases t; exact congrArg (_ :: ·) (subtermsListAux_eq _)
@[simp, grind =] theorem subtermsList_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).subtermsList = GroundTerm.app f ts :: ts.flatMap subtermsList :=
  subtermsList_def (.app f ts)
@[simp, grind =] theorem subtermsList_atom (s : Sym) : (atom s).subtermsList = [atom s] := rfl
@[simp] theorem length_subtermsList (t : GroundTerm Sym) : t.subtermsList.length = t.nodeCount := by
  induction t using GroundTerm.induction with | app f ts ih =>
    rw [subtermsList_app, nodeCount_app, List.length_cons, List.length_flatMap,
      List.map_congr_left ih]; omega
theorem self_mem_subtermsList (t : GroundTerm Sym) : t ∈ t.subtermsList := by cases t; simp

/-- Multiset of all subterm occurrences of `t`. -/
def subtermsMultiset (t : GroundTerm Sym) : Multiset (GroundTerm Sym) := ↑t.subtermsList
lemma subtermsMultiset_def (t : GroundTerm Sym) : t.subtermsMultiset = ↑t.subtermsList := rfl
private theorem coe_flatMap_subtermsList (ts : List (GroundTerm Sym)) :
    (↑(ts.flatMap subtermsList) : Multiset (GroundTerm Sym)) = (ts.map subtermsMultiset).sum := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]; exact Multiset.coe_add _ _
@[simp, grind =] theorem subtermsMultiset_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).subtermsMultiset =
      GroundTerm.app f ts ::ₘ (ts.map subtermsMultiset).sum := by
  rw [subtermsMultiset_def, subtermsList_app]
  change GroundTerm.app f ts ::ₘ (↑(ts.flatMap subtermsList) : Multiset (GroundTerm Sym)) = _
  rw [coe_flatMap_subtermsList]
@[simp, grind =] theorem subtermsMultiset_atom (s : Sym) : (atom s).subtermsMultiset = {atom s} :=
  rfl
@[simp] theorem card_subtermsMultiset (t : GroundTerm Sym) :
    t.subtermsMultiset.card = t.nodeCount := by
  rw [subtermsMultiset_def, Multiset.coe_card, length_subtermsList]
/-- Every ground term belongs to its own multiset of subterms. -/
@[simp] theorem self_mem_subterms (t : GroundTerm Sym) : t ∈ t.subtermsMultiset := by
  rw [subtermsMultiset_def, Multiset.mem_coe]; exact t.self_mem_subtermsList

/-- `IsSubterm sub t` holds when `sub` occurs as a subterm of `t`. -/
def IsSubterm (sub t : GroundTerm Sym) : Prop := sub ∈ t.subtermsMultiset
lemma isSubterm_def (sub t : GroundTerm Sym) : sub.IsSubterm t = (sub ∈ t.subtermsMultiset) := rfl
theorem isSubterm_iff_mem_subtermsList {sub t : GroundTerm Sym} :
    sub.IsSubterm t ↔ sub ∈ t.subtermsList := by
  rw [isSubterm_def, subtermsMultiset_def, Multiset.mem_coe]
theorem isSubterm_app_iff {sub : GroundTerm Sym} {f : Sym} {ts : List (GroundTerm Sym)} :
    sub.IsSubterm (.app f ts) ↔ sub = .app f ts ∨ ∃ c ∈ ts, sub.IsSubterm c := by
  simp only [isSubterm_iff_mem_subtermsList, subtermsList_app, List.mem_cons, List.mem_flatMap]
@[simp, grind =] theorem isSubterm_atom_iff {sub : GroundTerm Sym} {s : Sym} :
    sub.IsSubterm (atom s) ↔ sub = atom s := by rw [atom_def, isSubterm_app_iff]; simp
@[simp] theorem isSubterm_refl (t : GroundTerm Sym) : t.IsSubterm t :=
  isSubterm_iff_mem_subtermsList.mpr t.self_mem_subtermsList
theorem isSubterm_of_mem_args {c t : GroundTerm Sym} (hc : c ∈ t.args) : c.IsSubterm t := by
  cases t with | app _ _ => exact isSubterm_app_iff.mpr (.inr ⟨c, hc, c.isSubterm_refl⟩)
theorem IsSubterm.trans {a b c : GroundTerm Sym} (hab : a.IsSubterm b) (hbc : b.IsSubterm c) :
    a.IsSubterm c := by
  induction c using GroundTerm.induction with | app _ _ ih =>
    rw [isSubterm_app_iff] at hbc ⊢; rcases hbc with rfl | ⟨d, hd, hbd⟩
    exacts [isSubterm_app_iff.mp hab, .inr ⟨d, hd, ih d hd hbd⟩]
theorem IsSubterm.nodeCount_le {sub t : GroundTerm Sym} (h : sub.IsSubterm t) :
    sub.nodeCount ≤ t.nodeCount := by
  induction t using GroundTerm.induction with | app _ _ ih =>
    rw [isSubterm_app_iff] at h; rcases h with rfl | ⟨c, hc, hsub⟩
    exacts [le_rfl, (ih c hc hsub).trans (lt_nodeCount_of_mem_args hc).le]
theorem IsSubterm.antisymm {a b : GroundTerm Sym} (hab : a.IsSubterm b) (hba : b.IsSubterm a) :
    a = b := by
  cases b with | app f ts =>
    rw [isSubterm_app_iff] at hab; rcases hab with rfl | ⟨c, hc, hac⟩
    · rfl
    · have := hac.nodeCount_le; have := hba.nodeCount_le
      have := lt_nodeCount_of_mem_args (t := .app f ts) hc; omega
theorem not_isSubterm_of_nodeCount_lt {sub t : GroundTerm Sym} (h : t.nodeCount < sub.nodeCount) :
    ¬ sub.IsSubterm t := fun hsub => by have := hsub.nodeCount_le; omega

section DecidableSubterms
variable [DecidableEq Sym]

/-- Finite set of distinct subterms of `t`. -/
def subtermsFinset (t : GroundTerm Sym) : Finset (GroundTerm Sym) := t.subtermsMultiset.toFinset
lemma subtermsFinset_def (t : GroundTerm Sym) :
    t.subtermsFinset = t.subtermsMultiset.toFinset := rfl
@[simp, grind =] theorem mem_subtermsFinset_iff {s t : GroundTerm Sym} :
    s ∈ t.subtermsFinset ↔ s.IsSubterm t := by
  rw [subtermsFinset_def, Multiset.mem_toFinset, isSubterm_def]
theorem self_mem_subtermsFinset (t : GroundTerm Sym) : t ∈ t.subtermsFinset :=
  mem_subtermsFinset_iff.mpr t.isSubterm_refl
theorem mem_subtermsFinset_of_mem_args {t v c : GroundTerm Sym}
    (hv : v ∈ t.subtermsFinset) (hc : c ∈ v.args) : c ∈ t.subtermsFinset :=
  mem_subtermsFinset_iff.mpr ((isSubterm_of_mem_args hc).trans (mem_subtermsFinset_iff.mp hv))
@[simp, grind =] theorem subtermsFinset_atom (s : Sym) : (atom s).subtermsFinset = {atom s} := by
  ext; simp

/-- Number of occurrences of `sub` inside `t`, matching SWI-Prolog `occurrences_of_term/3`. -/
def occurrences (sub t : GroundTerm Sym) : ℕ := t.subtermsMultiset.count sub
lemma occurrences_def (sub t : GroundTerm Sym) :
    occurrences sub t = t.subtermsMultiset.count sub := rfl
@[simp, grind =] theorem occurrences_pos_iff_isSubterm {sub t : GroundTerm Sym} :
    0 < occurrences sub t ↔ sub.IsSubterm t := by
  rw [occurrences_def, Multiset.count_pos, isSubterm_def]
@[simp, grind =] theorem occurrences_eq_zero_iff {sub t : GroundTerm Sym} :
    occurrences sub t = 0 ↔ ¬ sub.IsSubterm t := by
  rw [occurrences_def, Multiset.count_eq_zero, isSubterm_def]
instance instDecidableIsSubterm (sub t : GroundTerm Sym) : Decidable (sub.IsSubterm t) :=
  decidable_of_iff (0 < occurrences sub t) occurrences_pos_iff_isSubterm

private theorem count_sum_map_subtermsMultiset (sub : GroundTerm Sym)
    (ts : List (GroundTerm Sym)) :
    (ts.map subtermsMultiset).sum.count sub = (ts.map fun c => occurrences sub c).sum := by
  induction ts with | nil => simp | cons _ _ ih => simp [occurrences_def, ih]
theorem occurrences_app (sub : GroundTerm Sym) (f : Sym) (ts : List (GroundTerm Sym)) :
    occurrences sub (.app f ts) =
      (if sub = .app f ts then 1 else 0) + (ts.map fun c => occurrences sub c).sum := by
  rw [occurrences_def, subtermsMultiset_app, Multiset.count_cons, count_sum_map_subtermsMultiset]
  split_ifs with h <;> omega
@[simp, grind =] theorem occurrences_self (t : GroundTerm Sym) : occurrences t t = 1 := by
  cases t with | app f ts =>
    rw [occurrences_app]; split_ifs with h
    · have hzero : ∀ c ∈ ts, occurrences (.app f ts) c = 0 := fun c hc =>
        occurrences_eq_zero_iff.mpr (not_isSubterm_of_nodeCount_lt (lt_nodeCount_of_mem_args hc))
      have hmap : (ts.map fun c => occurrences (.app f ts) c) = List.replicate ts.length 0 :=
        List.ext_getElem (by simp) fun i hi _ => by
          have hi' : i < ts.length := by simpa using hi
          simp only [List.getElem_map, List.getElem_replicate]
          exact hzero ts[i] (List.getElem_mem hi')
      rw [hmap, List.sum_replicate, smul_zero]; rfl
    · exact (h rfl).elim
@[simp, grind =] theorem occurrences_atom (sub : GroundTerm Sym) (s : Sym) :
    occurrences sub (atom s) = if sub = atom s then 1 else 0 := by
  rw [atom_def, occurrences_app]; simp
theorem sum_occurrences_subtermsFinset (t : GroundTerm Sym) :
    ∑ s ∈ t.subtermsFinset, occurrences s t = t.nodeCount := by
  rw [subtermsFinset_def]; simp only [occurrences_def]
  rw [Multiset.toFinset_sum_count_eq, card_subtermsMultiset]
theorem card_subtermsFinset_le_nodeCount (t : GroundTerm Sym) :
    t.subtermsFinset.card ≤ t.nodeCount := by
  calc t.subtermsFinset.card = ∑ _s ∈ t.subtermsFinset, 1 := by simp
    _ ≤ ∑ s ∈ t.subtermsFinset, occurrences s t := Finset.sum_le_sum fun s hs =>
      Nat.succ_le_of_lt (occurrences_pos_iff_isSubterm.mpr (mem_subtermsFinset_iff.mp hs))
    _ = t.nodeCount := t.sum_occurrences_subtermsFinset

/-- Strict DAG compression (`subtermsFinset.card < nodeCount`) iff some subterm repeats. -/
theorem card_subtermsFinset_lt_nodeCount_iff (t : GroundTerm Sym) :
    t.subtermsFinset.card < t.nodeCount ↔ ∃ s ∈ t.subtermsFinset, 1 < occurrences s t := by
  have hle : ∀ s ∈ t.subtermsFinset, 1 ≤ occurrences s t := fun s hs =>
    Nat.succ_le_of_lt (occurrences_pos_iff_isSubterm.mpr (mem_subtermsFinset_iff.mp hs))
  rw [← t.sum_occurrences_subtermsFinset]; constructor
  · intro hlt; by_contra hnone; push Not at hnone
    have heq : ∑ s ∈ t.subtermsFinset, occurrences s t = t.subtermsFinset.card := by
      calc ∑ s ∈ t.subtermsFinset, occurrences s t = ∑ _s ∈ t.subtermsFinset, 1 :=
          Finset.sum_congr rfl fun s hs => by have := hle s hs; have := hnone s hs; omega
        _ = t.subtermsFinset.card := by simp
    omega
  · rintro ⟨s, hs, hgt⟩; simpa using Finset.sum_lt_sum hle ⟨s, hs, hgt⟩

end DecidableSubterms
end GroundTerm
end Subterms

section TreesAndBags

/-- Gorn tree address (`[]` is the root; `i :: p` selects child `i`). -/
abbrev PathAddr : Type := List ℕ

namespace GroundTerm
variable {Sym : Type u}

/-- Subterm of `t` at tree address `p`, or `none` if `p` leaves the tree domain. -/
def subtermAt? : GroundTerm Sym → PathAddr → Option (GroundTerm Sym)
  | t, [] => some t
  | .app _ ts, i :: p => (ts[i]?).bind (·.subtermAt? p)
@[simp, grind =] theorem subtermAt?_nil (t : GroundTerm Sym) : t.subtermAt? [] = some t := by
  cases t; rfl
@[simp, grind =] theorem subtermAt?_cons (f : Sym) (ts : List (GroundTerm Sym))
    (i : ℕ) (p : PathAddr) :
    (GroundTerm.app f ts).subtermAt? (i :: p) = (ts[i]?).bind (·.subtermAt? p) := rfl

/-- Symbol label at tree address `p`, or `none` if `p` is out of bounds. -/
def labelAt? (t : GroundTerm Sym) (p : PathAddr) : Option Sym := (t.subtermAt? p).map rootSym
lemma labelAt?_def (t : GroundTerm Sym) (p : PathAddr) :
    t.labelAt? p = (t.subtermAt? p).map rootSym := rfl
@[simp, grind =] theorem labelAt?_nil (t : GroundTerm Sym) : t.labelAt? [] = some t.rootSym := by
  rw [labelAt?_def, subtermAt?_nil]; rfl

/-- Preorder list of all valid tree addresses `PathAddr` in `t`. -/
def positions : GroundTerm Sym → List PathAddr
  | .app _ ts => [] :: positionsAux 0 ts
where
  /-- Auxiliary preorder Gorn address traversal indexed from child `i`. -/
  positionsAux (i : ℕ) : List (GroundTerm Sym) → List PathAddr
    | [] => []
    | c :: cs => c.positions.map (i :: ·) ++ positionsAux (i + 1) cs
@[simp, grind =] theorem positions_atom (s : Sym) : (atom s).positions = [[]] := rfl
@[simp] theorem nil_mem_positions (t : GroundTerm Sym) : [] ∈ t.positions := by
  cases t; simp [positions]

private theorem mem_positionsAux_iff (i : ℕ) (ts : List (GroundTerm Sym)) (p : PathAddr) :
    p ∈ positions.positionsAux i ts ↔
      ∃ (j : ℕ) (hj : j < ts.length) (q : PathAddr), p = (i + j) :: q ∧ q ∈ ts[j].positions := by
  induction ts generalizing i with
  | nil => simp [positions.positionsAux]
  | cons c cs ih =>
    simp only [positions.positionsAux, List.mem_append, List.mem_map, ih (i + 1)]; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨j, hj, q, rfl, hq⟩)
      · exact ⟨0, Nat.succ_pos _, q, rfl, hq⟩
      · refine ⟨j + 1, Nat.succ_lt_succ hj, q, ?_, hq⟩; congr 1; omega
    · rintro ⟨j, hj, q, hp, hq⟩; cases j with
      | zero => exact .inl ⟨q, hq, by simpa using hp.symm⟩
      | succ j' => refine .inr ⟨j', Nat.lt_of_succ_lt_succ hj, q, ?_, hq⟩; rw [hp]; congr 1; omega

theorem mem_positions_cons_iff {f : Sym} {ts : List (GroundTerm Sym)} {i : ℕ} {p : PathAddr} :
    (i :: p) ∈ (GroundTerm.app f ts).positions ↔
      ∃ (hi : i < ts.length), p ∈ ts[i].positions := by
  rw [positions, List.mem_cons, mem_positionsAux_iff]
  simp only [Nat.zero_add, List.cons_ne_nil, false_or]; constructor
  · rintro ⟨j, hj, q, hc, hq⟩; obtain ⟨rfl, rfl⟩ := List.cons.inj hc; exact ⟨hj, hq⟩
  · rintro ⟨hi, hp⟩; exact ⟨i, hi, p, rfl, hp⟩

theorem mem_positions_iff_isSome (t : GroundTerm Sym) (p : PathAddr) :
    p ∈ t.positions ↔ (t.subtermAt? p).isSome := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih => cases t with | app _ ts =>
    rw [mem_positions_cons_iff, subtermAt?_cons]; by_cases hi : i < ts.length
    · simp only [hi, exists_true_left, List.getElem?_eq_getElem, Option.bind_some]; exact ih ts[i]
    · simp [hi]

private theorem nodup_positionsAux (i : ℕ) (ts : List (GroundTerm Sym))
    (ih : ∀ c ∈ ts, c.positions.Nodup) : (positions.positionsAux i ts).Nodup := by
  induction ts generalizing i with
  | nil => simp [positions.positionsAux]
  | cons c cs ihcs =>
    rw [positions.positionsAux, List.nodup_append]
    refine ⟨(ih c List.mem_cons_self).map fun _ _ h => (List.cons.inj h).2,
      ihcs (i + 1) (fun d hd => ih d (List.mem_cons_of_mem c hd)), fun a ha b hb heq => ?_⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, _, rfl, _⟩ := (mem_positionsAux_iff (i + 1) cs b).mp hb
    have : i = i + 1 + j := (List.cons.inj heq).1; omega

theorem nodup_positions (t : GroundTerm Sym) : t.positions.Nodup := by
  induction t using GroundTerm.induction with | app _ ts ih =>
    rw [positions, List.nodup_cons]; refine ⟨fun h => ?_, nodup_positionsAux 0 ts ih⟩
    obtain ⟨_, _, _, hc, _⟩ := (mem_positionsAux_iff 0 ts []).mp h
    exact List.cons_ne_nil _ _ hc.symm

private theorem length_positionsAux (i : ℕ) (ts : List (GroundTerm Sym))
    (ih : ∀ c ∈ ts, c.positions.length = c.nodeCount) :
    (positions.positionsAux i ts).length = (ts.map nodeCount).sum := by
  induction ts generalizing i with
  | nil => simp [positions.positionsAux]
  | cons c cs ihcs => simp [positions.positionsAux, ih c List.mem_cons_self,
      ihcs (i + 1) (fun d hd => ih d (List.mem_cons_of_mem c hd))]

@[simp] theorem length_positions (t : GroundTerm Sym) : t.positions.length = t.nodeCount := by
  induction t using GroundTerm.induction with
  | app _ ts ih =>
    rw [positions, nodeCount_app, List.length_cons, length_positionsAux 0 ts ih]; omega

/-- Finite set of tree addresses of `t`. -/
def positionsFinset (t : GroundTerm Sym) : Finset PathAddr := t.positions.toFinset
lemma positionsFinset_def (t : GroundTerm Sym) : t.positionsFinset = t.positions.toFinset := rfl
@[simp, grind =] theorem mem_positionsFinset_iff {p : PathAddr} {t : GroundTerm Sym} :
    p ∈ t.positionsFinset ↔ p ∈ t.positions := List.mem_toFinset
theorem nil_mem_positionsFinset (t : GroundTerm Sym) : [] ∈ t.positionsFinset :=
  mem_positionsFinset_iff.mpr t.nil_mem_positions
@[simp] theorem card_positionsFinset (t : GroundTerm Sym) :
    t.positionsFinset.card = t.nodeCount := by
  rw [positionsFinset_def, List.toFinset_card_of_nodup t.nodup_positions, length_positions]

/-- Symbol label at valid tree address `p ∈ t.positionsFinset`. -/
def labelAt (t : GroundTerm Sym) (p : PathAddr) (hp : p ∈ t.positionsFinset) : Sym :=
  ((t.subtermAt? p).get ((t.mem_positions_iff_isSome p).mp (mem_positionsFinset_iff.mp hp))).rootSym
@[simp] theorem labelAt_nil (t : GroundTerm Sym) (hp : [] ∈ t.positionsFinset) :
    t.labelAt [] hp = t.rootSym := by simp [labelAt]
theorem labelAt_cons (f : Sym) (ts : List (GroundTerm Sym)) (i : ℕ) (p : PathAddr)
    (hp : (i :: p) ∈ (GroundTerm.app f ts).positionsFinset) :
    (GroundTerm.app f ts).labelAt (i :: p) hp =
      let hcons := mem_positions_cons_iff.mp (mem_positionsFinset_iff.mp hp)
      ts[i]'(hcons.1) |>.labelAt p (mem_positionsFinset_iff.mpr hcons.2) := by
  have hcons := mem_positions_cons_iff.mp (mem_positionsFinset_iff.mp hp)
  simp only [labelAt, subtermAt?_cons, List.getElem?_eq_getElem hcons.1, Option.bind_some]

/-- Preorder list of position-indexed tree edges `(childAddr, parentSym, childSym)` in `t`. -/
def labelledPosEdgesList : GroundTerm Sym → List (PathAddr × Sym × Sym)
  | .app f ts => labelledPosEdgesAux f 0 ts
where
  /-- Auxiliary preorder traversal of position-indexed edges from child `i`. -/
  labelledPosEdgesAux (f : Sym) (i : ℕ) : List (GroundTerm Sym) → List (PathAddr × Sym × Sym)
    | [] => []
    | c :: cs =>
      ([i], f, c.rootSym) ::
        (((labelledPosEdgesList c).map fun e => (i :: e.1, e.2.1, e.2.2)) ++
          labelledPosEdgesAux f (i + 1) cs)

private theorem head_mem_labelledPosEdgesAux (f : Sym) (i : ℕ) (ts : List (GroundTerm Sym))
    {e : PathAddr × Sym × Sym} (he : e ∈ labelledPosEdgesList.labelledPosEdgesAux f i ts) :
    ∃ k ≥ i, e.1.head? = some k := by
  induction ts generalizing i with
  | nil => simp [labelledPosEdgesList.labelledPosEdgesAux] at he
  | cons _ _ ih =>
    rw [labelledPosEdgesList.labelledPosEdgesAux, List.mem_cons, List.mem_append, List.mem_map]
      at he
    rcases he with rfl | (⟨⟨_, _, _, rfl⟩ | hcs⟩)
    · exact ⟨i, le_rfl, rfl⟩
    · exact ⟨i, le_rfl, rfl⟩
    · obtain ⟨k, hk, hh⟩ := ih (i + 1) hcs; exact ⟨k, by omega, hh⟩

private theorem nodup_labelledPosEdgesAux (f : Sym) (i : ℕ) (ts : List (GroundTerm Sym))
    (ih : ∀ c ∈ ts, c.labelledPosEdgesList.Nodup) :
    (labelledPosEdgesList.labelledPosEdgesAux f i ts).Nodup := by
  induction ts generalizing i with
  | nil => simp [labelledPosEdgesList.labelledPosEdgesAux]
  | cons c cs ihcs =>
    rw [labelledPosEdgesList.labelledPosEdgesAux, List.nodup_cons, List.mem_append, List.mem_map]
    refine ⟨?_, List.nodup_append.mpr
      ⟨?_, ihcs (i + 1) (fun d hd => ih d (List.mem_cons_of_mem c hd)), fun a ha b hb heq => ?_⟩⟩
    · rintro (⟨⟨p, u, v⟩, hp, heq⟩ | hcs)
      · obtain ⟨_, _, hh⟩ := by
          cases c with | app g us => exact head_mem_labelledPosEdgesAux g 0 us hp
        have hlen := congrArg List.length (Prod.mk.inj heq).1
        cases p with | nil => simp at hh | cons _ _ => simp at hlen
      · obtain ⟨k, hk, hh⟩ := head_mem_labelledPosEdgesAux f (i + 1) cs hcs
        have : i = k := Option.some.inj hh; omega
    · refine (ih c List.mem_cons_self).map fun ⟨p₁, u₁, v₁⟩ ⟨p₂, u₂, v₂⟩ h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have := (List.cons.inj h1).2; subst this; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, hk, hh⟩ := head_mem_labelledPosEdgesAux f (i + 1) cs hb
      rw [← heq] at hh; have : i = k := Option.some.inj hh; omega

private theorem nodup_labelledPosEdgesList (t : GroundTerm Sym) : t.labelledPosEdgesList.Nodup := by
  induction t using GroundTerm.induction with
  | app f ts ih => exact nodup_labelledPosEdgesAux f 0 ts ih

private theorem length_labelledPosEdgesList (t : GroundTerm Sym) :
    t.labelledPosEdgesList.length = t.edgeCount := by
  suffices h : ∀ (f : Sym) (i : ℕ) (ts : List (GroundTerm Sym)),
      (∀ c ∈ ts, c.labelledPosEdgesList.length = c.edgeCount) →
      (labelledPosEdgesList.labelledPosEdgesAux f i ts).length =
        ts.length + (ts.map edgeCount).sum by
    induction t using GroundTerm.induction with
    | app f ts ih => rw [labelledPosEdgesList, edgeCount_app]; exact h f 0 ts ih
  intro f i ts; induction ts generalizing i with
  | nil => simp [labelledPosEdgesList.labelledPosEdgesAux]
  | cons c cs ihcs =>
    intro ih; simp [labelledPosEdgesList.labelledPosEdgesAux, ih c List.mem_cons_self,
      ihcs (i + 1) (fun d hd => ih d (List.mem_cons_of_mem c hd))]; omega

private theorem mem_labelledPosEdgesAux_snd_iff (f : Sym) (i : ℕ) (ts : List (GroundTerm Sym))
    (e : Sym × Sym) :
    (∃ p, (p, e) ∈ labelledPosEdgesList.labelledPosEdgesAux f i ts) ↔
      (∃ c ∈ ts, e = (f, c.rootSym)) ∨ ∃ c ∈ ts, ∃ p, (p, e) ∈ c.labelledPosEdgesList := by
  induction ts generalizing i with
  | nil => simp [labelledPosEdgesList.labelledPosEdgesAux]
  | cons c cs ih =>
    simp only [labelledPosEdgesList.labelledPosEdgesAux, List.mem_cons, List.mem_append,
      List.mem_map, Prod.exists]; constructor
    · rintro ⟨p, (heq | ⟨⟨q, _, _, hq, heq⟩ | hcs⟩)⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj heq; exact .inl ⟨c, .inl rfl, rfl⟩
      · obtain ⟨-, h2⟩ := Prod.mk.inj heq; rw [← h2]; exact .inr ⟨c, .inl rfl, q, hq⟩
      · rcases (ih (i + 1)).mp ⟨p, hcs⟩ with ⟨d, hd, hde⟩ | ⟨d, hd, q, hqd⟩
        exacts [.inl ⟨d, .inr hd, hde⟩, .inr ⟨d, .inr hd, q, hqd⟩]
    · rintro (⟨d, (rfl | hcs), rfl⟩ | ⟨d, (rfl | hcs), q, hqd⟩)
      · exact ⟨[i], .inl rfl⟩
      · obtain ⟨p, hp⟩ := (ih (i + 1)).mpr (.inl ⟨d, hcs, rfl⟩); exact ⟨p, .inr (.inr hp)⟩
      · exact ⟨i :: q, .inr (.inl ⟨q, e.1, e.2, hqd, rfl⟩)⟩
      · obtain ⟨p, hp⟩ := (ih (i + 1)).mpr (.inr ⟨d, hcs, q, hqd⟩); exact ⟨p, .inr (.inr hp)⟩

private theorem isSubterm_of_subtermAt? {t u : GroundTerm Sym} {p : PathAddr}
    (h : t.subtermAt? p = some u) : u.IsSubterm t := by
  induction p generalizing t with
  | nil => simp only [subtermAt?_nil, Option.some.injEq] at h; subst h; exact isSubterm_refl _
  | cons _ _ ih => cases t with | app _ ts =>
    obtain ⟨c, hc, hcu⟩ := Option.bind_eq_some_iff.mp (by simpa [subtermAt?_cons] using h)
    exact (ih hcu).trans (isSubterm_of_mem_args (List.mem_of_getElem? hc))

private theorem exists_subtermAt?_of_isSubterm {t u : GroundTerm Sym} (hu : u.IsSubterm t) :
    ∃ p, t.subtermAt? p = some u := by
  induction t using GroundTerm.induction with | app _ ts ih =>
    rw [isSubterm_app_iff] at hu; rcases hu with rfl | ⟨c, hc, huc⟩
    · exact ⟨[], subtermAt?_nil _⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨q, hq⟩ := ih ts[i] hc huc
      exact ⟨i :: q, by simp [subtermAt?_cons, List.getElem?_eq_getElem hi, hq]⟩

private theorem mem_labelledPosEdgesList_snd_iff {e : Sym × Sym} {t : GroundTerm Sym} :
    (∃ p, (p, e) ∈ t.labelledPosEdgesList) ↔
      ∃ u c : GroundTerm Sym, u.IsSubterm t ∧ c ∈ u.args ∧ e = (u.rootSym, c.rootSym) := by
  induction t using GroundTerm.induction with | app f ts ih =>
    rw [labelledPosEdgesList, mem_labelledPosEdgesAux_snd_iff]; constructor
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, p, hp⟩)
      · exact ⟨.app f ts, c, (GroundTerm.app f ts).isSubterm_refl, hc, rfl⟩
      · obtain ⟨u, d, hud, hdu, rfl⟩ := (ih c hc).mp ⟨p, hp⟩
        exact ⟨u, d, hud.trans (isSubterm_of_mem_args hc), hdu, rfl⟩
    · rintro ⟨u, d, hu, hd, rfl⟩; rw [isSubterm_app_iff] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      exacts [.inl ⟨d, hd, rfl⟩, .inr ⟨c, hc, (ih c hc).mpr ⟨u, d, huc, hd, rfl⟩⟩]

section DecidableBags
variable [DecidableEq Sym]

/-- Finite set of distinct functor/atom symbols appearing in `t` (`jaccard_node` carrier). -/
def nodeSymbols (t : GroundTerm Sym) : Finset Sym := t.subtermsFinset.image rootSym
lemma nodeSymbols_def (t : GroundTerm Sym) :
    t.nodeSymbols = t.subtermsFinset.image rootSym := rfl
@[simp, grind =] theorem mem_nodeSymbols_iff {s : Sym} {t : GroundTerm Sym} :
    s ∈ t.nodeSymbols ↔ ∃ u : GroundTerm Sym, u.IsSubterm t ∧ u.rootSym = s := by
  simp [nodeSymbols_def]
@[simp, grind =] theorem nodeSymbols_atom (s : Sym) : (atom s).nodeSymbols = {s} := by
  ext a; simp [eq_comm]
theorem nodeSymbols_app (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).nodeSymbols = insert f (ts.toFinset.biUnion nodeSymbols) := by
  ext a; simp only [mem_nodeSymbols_iff, isSubterm_app_iff, Finset.mem_insert,
    Finset.mem_biUnion, List.mem_toFinset]; constructor
  · rintro ⟨u, (rfl | ⟨c, hc, huc⟩), rfl⟩; exacts [.inl rfl, .inr ⟨c, hc, u, huc, rfl⟩]
  · rintro (rfl | ⟨c, hc, u, huc, rfl⟩)
    exacts [⟨.app a ts, .inl rfl, rfl⟩, ⟨u, .inr ⟨c, hc, huc⟩, rfl⟩]

/-- Finite set of position-labeled nodes `(addr, sym)` in the tree of `t`. -/
def labelledNodes (t : GroundTerm Sym) : Finset (PathAddr × Sym) :=
  t.positionsFinset.attach.image fun p => (p.1, t.labelAt p.1 p.2)
lemma labelledNodes_def (t : GroundTerm Sym) :
    t.labelledNodes = t.positionsFinset.attach.image fun p => (p.1, t.labelAt p.1 p.2) := rfl
@[simp] theorem card_labelledNodes (t : GroundTerm Sym) : t.labelledNodes.card = t.nodeCount := by
  rw [labelledNodes_def, Finset.card_image_of_injective, Finset.card_attach, card_positionsFinset]
  intro _ _ h; exact Subtype.ext (Prod.mk.inj h).1

theorem mem_labelledNodes_iff {p : PathAddr} {s : Sym} {t : GroundTerm Sym} :
    (p, s) ∈ t.labelledNodes ↔ t.labelAt? p = some s := by
  rw [labelledNodes_def, Finset.mem_image]; constructor
  · rintro ⟨⟨q, hq⟩, -, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      ((t.mem_positions_iff_isSome q).mp (mem_positionsFinset_iff.mp hq))
    simp [labelAt?_def, labelAt, hu]
  · intro hlab; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hlab
    have hq := mem_positionsFinset_iff.mpr
      ((t.mem_positions_iff_isSome p).mpr (Option.isSome_iff_exists.mpr ⟨u, hu⟩))
    exact ⟨⟨p, hq⟩, Finset.mem_attach _ _, by simp [labelAt, hu]⟩

theorem labelledNodes_image_fst (t : GroundTerm Sym) :
    t.labelledNodes.image Prod.fst = t.positionsFinset := by
  ext p; simp only [Finset.mem_image, Prod.exists, mem_labelledNodes_iff, mem_positionsFinset_iff,
    mem_positions_iff_isSome, labelAt?_def]; constructor
  · rintro ⟨_, _, hlab, rfl⟩; obtain ⟨u, hu, _⟩ := Option.map_eq_some_iff.mp hlab
    exact Option.isSome_iff_exists.mpr ⟨u, hu⟩
  · intro hs; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨p, u.rootSym, Option.map_eq_some_iff.mpr ⟨u, hu, rfl⟩, rfl⟩

theorem labelledNodes_image_snd (t : GroundTerm Sym) :
    t.labelledNodes.image Prod.snd = t.nodeSymbols := by
  ext s; simp only [Finset.mem_image, Prod.exists, mem_labelledNodes_iff, mem_nodeSymbols_iff,
    labelAt?_def]; constructor
  · rintro ⟨_, _, hlab, rfl⟩; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hlab
    exact ⟨u, isSubterm_of_subtermAt? hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; obtain ⟨p, hp⟩ := exists_subtermAt?_of_isSubterm hu
    exact ⟨p, u.rootSym, Option.map_eq_some_iff.mpr ⟨u, hp, rfl⟩, rfl⟩

/-- Finite set of ordered parent-child functor pairs `(f, g)` (`jaccard_edge` carrier). -/
def labelledEdges (t : GroundTerm Sym) : Finset (Sym × Sym) :=
  t.subtermsFinset.biUnion fun u => u.args.toFinset.image fun c => (u.rootSym, c.rootSym)
lemma labelledEdges_def (t : GroundTerm Sym) :
    t.labelledEdges =
      t.subtermsFinset.biUnion fun u => u.args.toFinset.image fun c => (u.rootSym, c.rootSym) :=
  rfl
@[simp, grind =] theorem labelledEdges_atom (s : Sym) : (atom s).labelledEdges = ∅ := by
  simp [labelledEdges_def]
theorem mem_labelledEdges_iff {e : Sym × Sym} {t : GroundTerm Sym} :
    e ∈ t.labelledEdges ↔
      ∃ u c : GroundTerm Sym, u.IsSubterm t ∧ c ∈ u.args ∧ e = (u.rootSym, c.rootSym) := by
  simp [labelledEdges_def, eq_comm]

/-- Finite set of position-indexed tree edges `(childAddr, parentSym, childSym)` of `t`. -/
def labelledPosEdges (t : GroundTerm Sym) : Finset (PathAddr × Sym × Sym) :=
  t.labelledPosEdgesList.toFinset
lemma labelledPosEdges_def (t : GroundTerm Sym) :
    t.labelledPosEdges = t.labelledPosEdgesList.toFinset := rfl
@[simp, grind =] theorem labelledPosEdges_atom (s : Sym) : (atom s).labelledPosEdges = ∅ := rfl
@[simp] theorem card_labelledPosEdges (t : GroundTerm Sym) :
    t.labelledPosEdges.card = t.edgeCount := by
  rw [labelledPosEdges_def, List.toFinset_card_of_nodup t.nodup_labelledPosEdgesList,
    length_labelledPosEdgesList]
theorem labelledPosEdges_image_snd (t : GroundTerm Sym) :
    t.labelledPosEdges.image Prod.snd = t.labelledEdges := by
  ext e; simp [labelledPosEdges_def, mem_labelledEdges_iff, mem_labelledPosEdgesList_snd_iff]

end DecidableBags
end GroundTerm

/-- Finite ordered rooted tree with Gorn tree-domain addresses `dom : Finset PathAddr`. -/
structure OrderedTree (Sym : Type u) : Type u where
  /-- Finite tree domain of valid Gorn addresses. -/
  dom : Finset PathAddr
  root_mem : [] ∈ dom
  prefix_closed : ∀ ⦃p : PathAddr⦄ ⦃i : ℕ⦄, p ++ [i] ∈ dom → p ∈ dom
  left_sibling_closed : ∀ ⦃p : PathAddr⦄ ⦃i j : ℕ⦄, j < i → p ++ [i] ∈ dom → p ++ [j] ∈ dom
  /-- Symbol label assigned to each address in `dom`. -/
  label : ∀ p : PathAddr, p ∈ dom → Sym

namespace OrderedTree
variable {Sym : Type u}

@[ext (iff := false)] theorem ext {T₁ T₂ : OrderedTree Sym} (hdom : T₁.dom = T₂.dom)
    (hlab : ∀ (p : PathAddr) (h₁ : p ∈ T₁.dom), T₁.label p h₁ = T₂.label p (hdom ▸ h₁)) :
    T₁ = T₂ := by
  cases T₁; cases T₂; dsimp at hdom; subst hdom; congr; funext p hp; exact hlab p hp

theorem prefix_mem_of_append_mem (T : OrderedTree Sym) {p q : PathAddr}
    (hpq : p ++ q ∈ T.dom) : p ∈ T.dom := by
  induction q using List.reverseRecOn with
  | nil => simpa using hpq
  | append_singleton _ _ ih => rw [← List.append_assoc] at hpq; exact ih (T.prefix_closed hpq)

theorem lt_card_of_singleton_mem (T : OrderedTree Sym) {i : ℕ} (hi : [i] ∈ T.dom) :
    i < T.dom.card := by
  let S : Finset PathAddr := insert [] ((Finset.range (i + 1)).image fun j => [j])
  have hsub : S ⊆ T.dom := fun p hp => by
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with rfl | ⟨j, hj, rfl⟩
    · exact T.root_mem
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      exacts [T.left_sibling_closed (p := []) hlt hi, hi]
  have hcard : S.card = i + 2 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1), Finset.card_range]
  have := Finset.card_le_card hsub; omega

/-- Number of direct children of the root of `T`. -/
def rootArity (T : OrderedTree Sym) : ℕ :=
  ((Finset.range T.dom.card).filter fun i => [i] ∈ T.dom).card

theorem mem_rootChild_iff (T : OrderedTree Sym) {i : ℕ} : [i] ∈ T.dom ↔ i < T.rootArity := by
  let A : Finset ℕ := (Finset.range T.dom.card).filter fun k => [k] ∈ T.dom
  have hmem : ∀ k, k ∈ A ↔ [k] ∈ T.dom := fun k => by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hk => ⟨T.lt_card_of_singleton_mem hk, hk⟩⟩
  have hdown : ∀ ⦃k j : ℕ⦄, j < k → k ∈ A → j ∈ A := fun k j hjk hk =>
    (hmem j).mpr (T.left_sibling_closed (p := []) hjk ((hmem k).mp hk))
  rw [← hmem i]; change i ∈ A ↔ i < A.card; constructor
  · intro hi
    have hsub : Finset.range (i + 1) ⊆ A := fun j hj => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with hlt | rfl
      exacts [hdown hlt hi, hi]
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  · intro hlt; by_contra hnot
    have hsub : A ⊆ Finset.range i := fun x hx => Finset.mem_range.mpr <| by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hilt | rfl
      exacts [hnot (hdown hilt hx), hnot hx]
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega

private theorem mem_drop_image_iff {S : Finset PathAddr} {p q : PathAddr} :
    q ∈ (S.filter fun r => List.isPrefixOf p r = true).image (List.drop p.length) ↔
      p ++ q ∈ S := by
  simp only [Finset.mem_image, Finset.mem_filter, List.isPrefixOf_iff_prefix]; constructor
  · rintro ⟨r, ⟨hr, _, rfl⟩, rfl⟩; simpa using hr
  · intro hpq; exact ⟨p ++ q, ⟨hpq, q, rfl⟩, by simp⟩

/-- Subtree of `T` rooted at valid tree address `p ∈ T.dom`. -/
def subtree (T : OrderedTree Sym) (p : PathAddr) (hp : p ∈ T.dom) : OrderedTree Sym where
  dom := (T.dom.filter fun r => List.isPrefixOf p r = true).image (List.drop p.length)
  root_mem := by exact mem_drop_image_iff.mpr (by simpa using hp)
  prefix_closed := fun q i hq => by
    exact mem_drop_image_iff.mpr <| T.prefix_closed (p := p ++ q) (i := i)
      (by rw [List.append_assoc]; exact mem_drop_image_iff.mp hq)
  left_sibling_closed := fun q i j hji hq => by
    refine mem_drop_image_iff.mpr ?_; rw [← List.append_assoc]
    exact T.left_sibling_closed (p := p ++ q) (i := i) (j := j) hji
      (by rw [List.append_assoc]; exact mem_drop_image_iff.mp hq)
  label q hq := T.label (p ++ q) (by exact mem_drop_image_iff.mp hq)

@[simp] theorem mem_subtree_dom (T : OrderedTree Sym) {p : PathAddr} (hp : p ∈ T.dom)
    (q : PathAddr) : q ∈ (T.subtree p hp).dom ↔ p ++ q ∈ T.dom := mem_drop_image_iff
@[simp] theorem subtree_label (T : OrderedTree Sym) {p : PathAddr} (hp : p ∈ T.dom)
    (q : PathAddr) (hq : q ∈ (T.subtree p hp).dom) :
    (T.subtree p hp).label q hq = T.label (p ++ q) ((T.mem_subtree_dom hp q).mp hq) := rfl

theorem card_child_lt (T : OrderedTree Sym) (i : ℕ) (hi : [i] ∈ T.dom) :
    (T.subtree [i] hi).dom.card < T.dom.card := by
  have himg : ((T.subtree [i] hi).dom.image (i :: ·)) ⊆ T.dom.erase [] := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact Finset.mem_erase.mpr ⟨List.cons_ne_nil i q, (T.mem_subtree_dom hi q).mp hq⟩
  have hle : (T.subtree [i] hi).dom.card ≤ (T.dom.erase []).card := by
    rw [← Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
    exact Finset.card_le_card himg
  rw [Finset.card_erase_of_mem T.root_mem] at hle
  have hpos : 0 < T.dom.card := Finset.card_pos.mpr ⟨[], T.root_mem⟩; omega

/-- Convert a finite ordered rooted tree `T` into its `GroundTerm Sym`. -/
def toGroundTerm (T : OrderedTree Sym) : GroundTerm Sym :=
  (InvImage.wf (fun T' : OrderedTree Sym => T'.dom.card) wellFounded_lt).fix
    (C := fun _ => GroundTerm Sym)
    (fun T' rec => GroundTerm.app (T'.label [] T'.root_mem)
      ((List.finRange T'.rootArity).map fun i =>
        rec (T'.subtree [i.1] (T'.mem_rootChild_iff.mpr i.2))
          (by dsimp [InvImage]; exact T'.card_child_lt i.1 _))) T

theorem toGroundTerm_eq (T : OrderedTree Sym) :
    T.toGroundTerm = GroundTerm.app (T.label [] T.root_mem)
      ((List.finRange T.rootArity).map fun i =>
        (T.subtree [i.1] (T.mem_rootChild_iff.mpr i.2)).toGroundTerm) :=
  WellFounded.fix_eq _ _ T

private theorem subtree_nil (T : OrderedTree Sym) : T.subtree [] T.root_mem = T :=
  OrderedTree.ext (by ext; simp) (fun _ _ => by simp)

private theorem subtree_cons (T : OrderedTree Sym) (i : ℕ) (hi : [i] ∈ T.dom) (q : PathAddr)
    (hq : q ∈ (T.subtree [i] hi).dom) (hiq : (i :: q) ∈ T.dom) :
    (T.subtree [i] hi).subtree q hq = T.subtree (i :: q) hiq :=
  OrderedTree.ext (by ext; simp) (fun _ _ => by simp)

private theorem subtermAt?_toGroundTerm (T : OrderedTree Sym) (p : PathAddr) :
    T.toGroundTerm.subtermAt? p =
      if hp : p ∈ T.dom then some (T.subtree p hp).toGroundTerm else none := by
  induction p generalizing T with
  | nil =>
    rw [GroundTerm.subtermAt?_nil]; split_ifs with h
    · rw [subtree_nil]
    · exact absurd T.root_mem h
  | cons i q ih =>
    rw [toGroundTerm_eq T, GroundTerm.subtermAt?_cons]; by_cases hi : i < T.rootArity
    · have hi_dom : [i] ∈ T.dom := T.mem_rootChild_iff.mpr hi
      have hget : ((List.finRange T.rootArity).map fun k =>
          (T.subtree [k.1] (T.mem_rootChild_iff.mpr k.2)).toGroundTerm)[i]? =
          some (T.subtree [i] hi_dom).toGroundTerm := by simp [hi]
      rw [hget, Option.bind_some, ih (T.subtree [i] hi_dom)]
      by_cases hq : q ∈ (T.subtree [i] hi_dom).dom
      · have hiq : (i :: q) ∈ T.dom := (T.mem_subtree_dom hi_dom q).mp hq
        split_ifs with hq'
        · rw [subtree_cons T i hi_dom q hq hiq]
        · exact absurd hq hq'
      · have hnot : (i :: q) ∉ T.dom := fun hmem => hq ((T.mem_subtree_dom hi_dom q).mpr hmem)
        simp [hq, hnot]
    · have hnot : (i :: q) ∉ T.dom := fun h =>
        hi (T.mem_rootChild_iff.mp (T.prefix_mem_of_append_mem (p := [i]) (q := q) h))
      have hnone : ((List.finRange T.rootArity).map fun k =>
          (T.subtree [k.1] (T.mem_rootChild_iff.mpr k.2)).toGroundTerm)[i]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [hnone, hnot]

end OrderedTree

namespace GroundTerm
variable {Sym : Type u}

private theorem positions_prefix_closed (t : GroundTerm Sym) :
    ∀ ⦃p : PathAddr⦄ ⦃i : ℕ⦄, p ++ [i] ∈ t.positions → p ∈ t.positions := by
  induction t using GroundTerm.induction with | app f ts ih =>
    intro p i hp; cases p with
    | nil => exact (GroundTerm.app f ts).nil_mem_positions
    | cons k _ =>
      have hc := mem_positions_cons_iff.mp hp
      exact mem_positions_cons_iff.mpr ⟨hc.1, ih (ts[k]'hc.1) (List.getElem_mem hc.1) hc.2⟩

private theorem positions_left_sibling_closed (t : GroundTerm Sym) :
    ∀ ⦃p : PathAddr⦄ ⦃i j : ℕ⦄, j < i → p ++ [i] ∈ t.positions → p ++ [j] ∈ t.positions := by
  induction t using GroundTerm.induction with | app _ ts ih =>
    intro p i j hji hp; cases p with
    | nil =>
      have hc := mem_positions_cons_iff.mp hp; have hj := Nat.lt_trans hji hc.1
      exact mem_positions_cons_iff.mpr ⟨hj, (ts[j]'hj).nil_mem_positions⟩
    | cons k _ =>
      have hc := mem_positions_cons_iff.mp hp
      exact mem_positions_cons_iff.mpr ⟨hc.1, ih (ts[k]'hc.1) (List.getElem_mem hc.1) hji hc.2⟩

/-- Convert a ground Prolog term `t` into its Gorn ordered rooted tree `OrderedTree Sym`. -/
def toOrderedTree (t : GroundTerm Sym) : OrderedTree Sym where
  dom := t.positionsFinset
  root_mem := t.nil_mem_positionsFinset
  prefix_closed := by
    intro _ _ hp
    exact mem_positionsFinset_iff.mpr (t.positions_prefix_closed (mem_positionsFinset_iff.mp hp))
  left_sibling_closed := by
    intro _ _ _ hji hp
    exact mem_positionsFinset_iff.mpr
      (t.positions_left_sibling_closed hji (mem_positionsFinset_iff.mp hp))
  label p hp := t.labelAt p hp

@[simp] theorem toOrderedTree_dom (t : GroundTerm Sym) :
    t.toOrderedTree.dom = t.positionsFinset := rfl
@[simp] theorem toOrderedTree_label (t : GroundTerm Sym) (p : PathAddr)
    (hp : p ∈ t.toOrderedTree.dom) : t.toOrderedTree.label p hp = t.labelAt p hp := rfl

private theorem toOrderedTree_rootArity (f : Sym) (ts : List (GroundTerm Sym)) :
    (GroundTerm.app f ts).toOrderedTree.rootArity = ts.length := by
  have hiff : ∀ i, i < (GroundTerm.app f ts).toOrderedTree.rootArity ↔ i < ts.length := fun i => by
    rw [← (GroundTerm.app f ts).toOrderedTree.mem_rootChild_iff]
    simp only [toOrderedTree_dom, mem_positionsFinset_iff, mem_positions_cons_iff]
    exact ⟨fun ⟨hi, _⟩ => hi, fun hi => ⟨hi, ts[i].nil_mem_positions⟩⟩
  rcases Nat.lt_trichotomy (GroundTerm.app f ts).toOrderedTree.rootArity ts.length with
    hlt | heq | hgt
  · exact False.elim (Nat.lt_irrefl _ ((hiff _).mpr hlt))
  · exact heq
  · exact False.elim (Nat.lt_irrefl _ ((hiff _).mp hgt))

private theorem toOrderedTree_subtree_singleton (f : Sym) (ts : List (GroundTerm Sym)) (i : ℕ)
    (hi : [i] ∈ (GroundTerm.app f ts).toOrderedTree.dom) :
    (GroundTerm.app f ts).toOrderedTree.subtree [i] hi =
      (ts[i]'(mem_positions_cons_iff.mp (mem_positionsFinset_iff.mp hi)).1).toOrderedTree := by
  have hi' : i < ts.length := (mem_positions_cons_iff.mp (mem_positionsFinset_iff.mp hi)).1
  refine OrderedTree.ext (by ext p; simp [mem_positions_cons_iff, hi']) fun p _ => ?_
  simp only [OrderedTree.subtree_label, toOrderedTree_label]; exact labelAt_cons f ts i p _

@[simp] theorem toGroundTerm_toOrderedTree (t : GroundTerm Sym) :
    t.toOrderedTree.toGroundTerm = t := by
  induction t using GroundTerm.induction with | app f ts ih =>
    rw [OrderedTree.toGroundTerm_eq]
    have hroot : (GroundTerm.app f ts).toOrderedTree.label []
        (GroundTerm.app f ts).toOrderedTree.root_mem = f := by simp [labelAt]
    rw [hroot]; congr 1
    refine List.ext_getElem (by simp [toOrderedTree_rootArity]) fun i hi _ => ?_
    have hi_len : i < ts.length := by simpa [toOrderedTree_rootArity] using hi
    have hi_fin : i < (GroundTerm.app f ts).toOrderedTree.rootArity := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [toOrderedTree_subtree_singleton f ts i
      ((GroundTerm.app f ts).toOrderedTree.mem_rootChild_iff.mpr hi_fin)]
    exact ih ts[i] (List.getElem_mem hi_len)

end GroundTerm

namespace OrderedTree
variable {Sym : Type u}

@[simp] theorem toOrderedTree_toGroundTerm (T : OrderedTree Sym) :
    T.toGroundTerm.toOrderedTree = T := by
  refine OrderedTree.ext ?_ ?_
  · ext p; simp only [GroundTerm.toOrderedTree_dom, GroundTerm.mem_positionsFinset_iff,
      GroundTerm.mem_positions_iff_isSome, subtermAt?_toGroundTerm]; split_ifs with hp <;> simp [hp]
  · intro p hp
    have hp' : p ∈ T.dom := by
      rw [GroundTerm.toOrderedTree_dom, GroundTerm.mem_positionsFinset_iff,
        GroundTerm.mem_positions_iff_isSome, subtermAt?_toGroundTerm] at hp
      split_ifs at hp with h <;> simp_all
    simp only [GroundTerm.toOrderedTree_label, GroundTerm.labelAt]
    have hsub := subtermAt?_toGroundTerm T p; split_ifs at hsub
    simp [hsub, toGroundTerm_eq (T.subtree p hp')]

end OrderedTree

/-- Explicit isomorphism `GroundTerm Sym ≃ OrderedTree Sym`. -/
def termEquivOrderedTree {Sym : Type u} : GroundTerm Sym ≃ OrderedTree Sym where
  toFun := GroundTerm.toOrderedTree; invFun := OrderedTree.toGroundTerm
  left_inv := GroundTerm.toGroundTerm_toOrderedTree
  right_inv := OrderedTree.toOrderedTree_toGroundTerm
@[simp] theorem termEquivOrderedTree_apply {Sym : Type u} (t : GroundTerm Sym) :
    termEquivOrderedTree t = t.toOrderedTree := rfl
@[simp] theorem termEquivOrderedTree_symm_apply {Sym : Type u} (T : OrderedTree Sym) :
    termEquivOrderedTree.symm T = T.toGroundTerm := rfl
theorem toOrderedTree_symm_toGroundTerm {Sym : Type u} (T : OrderedTree Sym) :
    (termEquivOrderedTree.symm T).toOrderedTree = T := OrderedTree.toOrderedTree_toGroundTerm T
theorem toGroundTerm_symm_toOrderedTree {Sym : Type u} (t : GroundTerm Sym) :
    (termEquivOrderedTree t).toGroundTerm = t := GroundTerm.toGroundTerm_toOrderedTree t

end TreesAndBags

section SharedDAG

namespace GroundTerm
section InducedDigraph
variable {Sym : Type u} [DecidableEq Sym]

/-- Vertex type of the canonical shared-subterm DAG of `t`: distinct subterms of `t`. -/
abbrev SharedVertex (t : GroundTerm Sym) : Type u := { s : GroundTerm Sym // s ∈ t.subtermsFinset }
/-- Root vertex of the canonical shared-subterm DAG of `t`. -/
def sharedRoot (t : GroundTerm Sym) : t.SharedVertex := ⟨t, t.self_mem_subtermsFinset⟩
lemma sharedRoot_def (t : GroundTerm Sym) :
    t.sharedRoot = ⟨t, t.self_mem_subtermsFinset⟩ := rfl
theorem card_sharedVertex (t : GroundTerm Sym) :
    Fintype.card t.SharedVertex = t.subtermsFinset.card := Fintype.card_coe t.subtermsFinset
theorem card_sharedVertex_le_nodeCount (t : GroundTerm Sym) :
    Fintype.card t.SharedVertex ≤ t.nodeCount := by
  rw [card_sharedVertex]; exact t.card_subtermsFinset_le_nodeCount

/-- Directed graph induced by fusing identical subterms of `t` (`u → v` iff `v.1 ∈ u.1.args`). -/
def sharedDAG (t : GroundTerm Sym) : Digraph t.SharedVertex where Adj u v := v.1 ∈ u.1.args
lemma sharedDAG_def (t : GroundTerm Sym) :
    t.sharedDAG = ⟨fun u v => v.1 ∈ u.1.args⟩ := rfl
@[simp, grind =] theorem sharedDAG_adj (t : GroundTerm Sym) (u v : t.SharedVertex) :
    t.sharedDAG.Adj u v ↔ v.1 ∈ u.1.args := .rfl
theorem nodeCount_lt_of_sharedDAG_adj {t : GroundTerm Sym} {u v : t.SharedVertex}
    (h : t.sharedDAG.Adj u v) : v.1.nodeCount < u.1.nodeCount := lt_nodeCount_of_mem_args h
theorem nodeCount_lt_of_transGen_sharedDAG {t : GroundTerm Sym} {u v : t.SharedVertex}
    (h : Relation.TransGen t.sharedDAG.Adj u v) : v.1.nodeCount < u.1.nodeCount := by
  induction h with
  | single huv => exact nodeCount_lt_of_sharedDAG_adj huv
  | tail _ hbc ih => exact (nodeCount_lt_of_sharedDAG_adj hbc).trans ih
theorem isAcyclic_sharedDAG (t : GroundTerm Sym) : t.sharedDAG.IsAcyclic :=
  fun _ hv => Nat.lt_irrefl _ (nodeCount_lt_of_transGen_sharedDAG hv)
theorem isSource_sharedRoot (t : GroundTerm Sym) : t.sharedDAG.IsSource t.sharedRoot := by
  intro u hu; have hlt : t.nodeCount < u.1.nodeCount := nodeCount_lt_of_sharedDAG_adj hu
  have hle := (mem_subtermsFinset_iff.mp u.2).nodeCount_le; omega
theorem reflTransGen_sharedRoot (t : GroundTerm Sym) (v : t.SharedVertex) :
    Relation.ReflTransGen t.sharedDAG.Adj t.sharedRoot v := by
  obtain ⟨s, hs⟩ := v
  suffices h : ∀ (u : GroundTerm Sym) (hu : u ∈ t.subtermsFinset),
      s.IsSubterm u → Relation.ReflTransGen t.sharedDAG.Adj ⟨u, hu⟩ ⟨s, hs⟩ from
    h t t.self_mem_subtermsFinset (mem_subtermsFinset_iff.mp hs)
  intro u hu hsu; induction u using GroundTerm.induction with | app f ts ih =>
    rw [isSubterm_app_iff] at hsu; rcases hsu with rfl | ⟨c, hc, hsc⟩
    · exact .refl
    · have hadj : t.sharedDAG.Adj ⟨.app f ts, hu⟩ ⟨c, t.mem_subtermsFinset_of_mem_args hu hc⟩ := hc
      exact .head hadj (ih c hc (t.mem_subtermsFinset_of_mem_args hu hc) hsc)
theorem isSource_sharedDAG_iff {t : GroundTerm Sym} {v : t.SharedVertex} :
    t.sharedDAG.IsSource v ↔ v = t.sharedRoot :=
  ⟨fun hv => (hv.eq_of_reflTransGen (t.reflTransGen_sharedRoot v)).symm,
   fun h => h ▸ t.isSource_sharedRoot⟩
theorem isSink_sharedDAG_iff {t : GroundTerm Sym} {v : t.SharedVertex} :
    t.sharedDAG.IsSink v ↔ v.1.isAtom = true := by
  rw [Digraph.isSink_iff, isAtom_eq_true_iff]; constructor
  · intro hv; cases hargs : v.1.args with
    | nil => rfl
    | cons c _ =>
      have hc : c ∈ v.1.args := by rw [hargs]; simp
      exact (hv ⟨c, t.mem_subtermsFinset_of_mem_args v.2 hc⟩ hc).elim
  · intro hnil w hw; rw [sharedDAG_adj, hnil] at hw; exact List.not_mem_nil hw

end InducedDigraph
end GroundTerm

/-- Ordered rooted labeled acyclic DAG over symbols `Sym` and vertices `V`. -/
structure OrderedDAG (Sym : Type u) (V : Type v) : Type (max u v) where
  /-- Distinguished root vertex of the DAG. -/
  root : V
  /-- Symbol label at each vertex. -/
  label : V → Sym
  /-- Ordered list of child vertices for each vertex. -/
  children : V → List V
  isAcyclic : (Digraph.mk fun u v => v ∈ children u).IsAcyclic

namespace OrderedDAG
variable {Sym : Type u} {V : Type v}

/-- Underlying `Digraph V` of an `OrderedDAG`. -/
def toDigraph (G : OrderedDAG Sym V) : Digraph V where Adj u v := v ∈ G.children u
lemma toDigraph_def (G : OrderedDAG Sym V) :
    G.toDigraph = ⟨fun u v => v ∈ G.children u⟩ := rfl
@[simp, grind =] theorem toDigraph_adj (G : OrderedDAG Sym V) (u v : V) :
    G.toDigraph.Adj u v ↔ v ∈ G.children u := .rfl
theorem isAcyclic_toDigraph (G : OrderedDAG Sym V) : G.toDigraph.IsAcyclic := G.isAcyclic

theorem wellFounded_flip_transGen [Finite V] (G : OrderedDAG Sym V) :
    WellFounded (fun v u => Relation.TransGen G.toDigraph.Adj u v) :=
  have : IsTrans V (fun v u => Relation.TransGen G.toDigraph.Adj u v) :=
    ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  have : Std.Irrefl (fun v u => Relation.TransGen G.toDigraph.Adj u v) := ⟨G.isAcyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- Unfold an acyclic finite `OrderedDAG` at vertex `v` into a `GroundTerm Sym`. -/
def unfold [Finite V] (G : OrderedDAG Sym V) (v : V) : GroundTerm Sym :=
  (wellFounded_flip_transGen G).fix (C := fun _ => GroundTerm Sym)
    (fun u rec =>
      .app (G.label u) ((G.children u).attach.map fun ⟨c, hc⟩ => rec c (.single hc))) v

private theorem map_attach_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.attach_cons, List.map_cons, List.map_map]; exact congrArg (f x :: ·) ih

theorem unfold_eq [Finite V] (G : OrderedDAG Sym V) (v : V) :
    G.unfold v = .app (G.label v) ((G.children v).map G.unfold) := by
  rw [unfold, WellFounded.fix_eq]; congr 1; exact map_attach_eq (G.children v) G.unfold

theorem isSubterm_unfold_of_reflTransGen [Finite V] (G : OrderedDAG Sym V) {u v : V}
    (h : Relation.ReflTransGen G.toDigraph.Adj u v) : (G.unfold v).IsSubterm (G.unfold u) := by
  induction h with
  | refl => exact (G.unfold u).isSubterm_refl
  | @tail w z _ hwc ih =>
    have hadj : (G.unfold z).IsSubterm (G.unfold w) := by
      rw [unfold_eq G w, GroundTerm.isSubterm_app_iff]
      exact .inr ⟨G.unfold z, List.mem_map_of_mem hwc, (G.unfold z).isSubterm_refl⟩
    exact hadj.trans ih

theorem exists_unfold_eq_of_isSubterm [Finite V] (G : OrderedDAG Sym V) {u : V}
    {s : GroundTerm Sym} (hs : s.IsSubterm (G.unfold u)) :
    ∃ v : V, Relation.ReflTransGen G.toDigraph.Adj u v ∧ G.unfold v = s := by
  suffices h : ∀ (t : GroundTerm Sym) (u : V), G.unfold u = t → s.IsSubterm t →
      ∃ v : V, Relation.ReflTransGen G.toDigraph.Adj u v ∧ G.unfold v = s from
    h (G.unfold u) u rfl hs
  intro t; induction t using GroundTerm.induction with | app _ _ ih =>
    intro u hu hst; rw [GroundTerm.isSubterm_app_iff] at hst
    rcases hst with rfl | ⟨c, hc, hsc⟩
    · exact ⟨u, .refl, hu⟩
    · rw [unfold_eq G u, GroundTerm.app.injEq] at hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hu.2 ▸ hc)
      obtain ⟨v, hwv, hvs⟩ := ih (G.unfold w) (hu.2 ▸ hc) w rfl hsc; exact ⟨v, .head hw hwv, hvs⟩

/-- Canonical shared-subterm DAG predicate: root-reachable and hash-consed deduplicated. -/
def IsCanonicalShared (G : OrderedDAG Sym V) : Prop :=
  (∀ v : V, Relation.ReflTransGen G.toDigraph.Adj G.root v) ∧
    ∀ ⦃u v : V⦄, G.label u = G.label v → G.children u = G.children v → u = v
lemma isCanonicalShared_def (G : OrderedDAG Sym V) :
    G.IsCanonicalShared =
      ((∀ v : V, Relation.ReflTransGen G.toDigraph.Adj G.root v) ∧
        ∀ ⦃u v : V⦄, G.label u = G.label v → G.children u = G.children v → u = v) := rfl

theorem IsCanonicalShared.unfold_injective [Finite V] {G : OrderedDAG Sym V}
    (hG : G.IsCanonicalShared) : Function.Injective G.unfold := by
  intro u v huv
  induction hn : (G.unfold u).nodeCount using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    rw [unfold_eq G u, unfold_eq G v, GroundTerm.app.injEq] at huv
    rcases huv with ⟨hlab, hmap⟩
    refine hG.2 hlab (List.ext_getElem (by simpa using congrArg List.length hmap)
      fun i hi₁ hi₂ => ?_)
    have hci : G.unfold (G.children u)[i] = G.unfold (G.children v)[i] := by
      have := congrArg (fun l : List (GroundTerm Sym) => l[i]?) hmap; simpa [hi₁, hi₂] using this
    have hlt : (G.unfold (G.children u)[i]).nodeCount < n := by
      rw [← hn]; apply GroundTerm.lt_nodeCount_of_mem_args
      rw [unfold_eq G u, GroundTerm.args_app]; exact List.mem_map_of_mem (List.getElem_mem hi₁)
    exact ih _ hlt hci rfl

theorem isCanonicalShared_iff_unfold_injective [Finite V] (G : OrderedDAG Sym V) :
    G.IsCanonicalShared ↔
      (∀ v : V, Relation.ReflTransGen G.toDigraph.Adj G.root v) ∧ Function.Injective G.unfold :=
  ⟨fun h => ⟨h.1, h.unfold_injective⟩,
   fun ⟨hr, hi⟩ => ⟨hr, fun u v hl hc => hi (by rw [unfold_eq G u, unfold_eq G v, hl, hc])⟩⟩

theorem IsCanonicalShared.range_unfold [Finite V] {G : OrderedDAG Sym V}
    (hG : G.IsCanonicalShared) :
    Set.range G.unfold = { s : GroundTerm Sym | s.IsSubterm (G.unfold G.root) } := by
  ext s; exact ⟨fun ⟨v, hv⟩ => hv ▸ G.isSubterm_unfold_of_reflTransGen (hG.1 v),
    fun hs => let ⟨v, _, hvs⟩ := G.exists_unfold_eq_of_isSubterm hs; ⟨v, hvs⟩⟩

/-- Isomorphism between two ordered rooted labeled DAGs preserving root, labels, and children. -/
structure Iso {Sym : Type u} {V₁ : Type v} {V₂ : Type w}
    (G₁ : OrderedDAG Sym V₁) (G₂ : OrderedDAG Sym V₂) : Type (max u v w) where
  /-- Underlying bijection between vertex sets. -/
  toEquiv : V₁ ≃ V₂
  map_root : toEquiv G₁.root = G₂.root
  map_label : ∀ v : V₁, G₂.label (toEquiv v) = G₁.label v
  map_children : ∀ v : V₁, G₂.children (toEquiv v) = (G₁.children v).map toEquiv

/-- Identity DAG isomorphism. -/
def Iso.refl (G : OrderedDAG Sym V) : G.Iso G where
  toEquiv := Equiv.refl V; map_root := rfl; map_label _ := rfl; map_children _ := by simp
/-- Inverse of a DAG isomorphism. -/
def Iso.symm {V₁ : Type v} {V₂ : Type w} {G₁ : OrderedDAG Sym V₁} {G₂ : OrderedDAG Sym V₂}
    (φ : G₁.Iso G₂) : G₂.Iso G₁ where
  toEquiv := φ.toEquiv.symm
  map_root := φ.toEquiv.symm_apply_eq.mpr φ.map_root.symm
  map_label v := by simpa using (φ.map_label (φ.toEquiv.symm v)).symm
  map_children v := by
    have h := φ.map_children (φ.toEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h; rw [h, List.map_map]; simp
/-- Composition of DAG isomorphisms. -/
def Iso.trans {V₁ : Type*} {V₂ : Type*} {V₃ : Type*}
    {G₁ : OrderedDAG Sym V₁} {G₂ : OrderedDAG Sym V₂} {G₃ : OrderedDAG Sym V₃}
    (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) : G₁.Iso G₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_root := by simp [φ.map_root, ψ.map_root]
  map_label v := by simp [ψ.map_label, φ.map_label]
  map_children v := by simp [ψ.map_children, φ.map_children, List.map_map, Function.comp_def]
/-- Underlying `Digraph.Iso` induced by an `OrderedDAG.Iso`. -/
def Iso.toDigraphIso {V₁ : Type v} {V₂ : Type w}
    {G₁ : OrderedDAG Sym V₁} {G₂ : OrderedDAG Sym V₂} (φ : G₁.Iso G₂) :
    G₁.toDigraph.Iso G₂.toDigraph where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; simp only [toDigraph_adj, φ.map_children, List.mem_map]
    exact ⟨fun ⟨w, hw, hweq⟩ => φ.toEquiv.injective hweq ▸ hw, fun h => ⟨v, h, rfl⟩⟩

theorem Iso.unfold_apply {V₁ : Type v} {V₂ : Type w} [Finite V₁] [Finite V₂]
    {G₁ : OrderedDAG Sym V₁} {G₂ : OrderedDAG Sym V₂} (φ : G₁.Iso G₂) (v : V₁) :
    G₂.unfold (φ.toEquiv v) = G₁.unfold v := by
  induction hn : (G₁.unfold v).nodeCount using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rw [unfold_eq G₂ (φ.toEquiv v), unfold_eq G₁ v, φ.map_label, φ.map_children, List.map_map]
    congr 1; refine List.map_congr_left fun c hc => ?_
    have hlt : (G₁.unfold c).nodeCount < n := by
      rw [← hn]; apply GroundTerm.lt_nodeCount_of_mem_args
      rw [unfold_eq G₁ v, GroundTerm.args_app]; exact List.mem_map_of_mem hc
    exact ih _ hlt c rfl
theorem Iso.unfold_root {V₁ : Type v} {V₂ : Type w} [Finite V₁] [Finite V₂]
    {G₁ : OrderedDAG Sym V₁} {G₂ : OrderedDAG Sym V₂} (φ : G₁.Iso G₂) :
    G₂.unfold G₂.root = G₁.unfold G₁.root := by rw [← φ.map_root]; exact φ.unfold_apply G₁.root

end OrderedDAG

namespace GroundTerm
variable {Sym : Type u} [DecidableEq Sym]

/-- Canonical ordered shared-subterm DAG induced by a ground term `t`. -/
def sharedOrderedDAG (t : GroundTerm Sym) : OrderedDAG Sym t.SharedVertex where
  root := t.sharedRoot
  label v := v.1.rootSym
  children v := v.1.args.attach.map fun ⟨c, hc⟩ => ⟨c, t.mem_subtermsFinset_of_mem_args v.2 hc⟩
  isAcyclic := by
    have heq : (Digraph.mk fun u v : t.SharedVertex =>
        v ∈ (u.1.args.attach.map fun ⟨c, hc⟩ =>
          (⟨c, t.mem_subtermsFinset_of_mem_args u.2 hc⟩ : t.SharedVertex))) = t.sharedDAG := by
      ext u v; simp only [sharedDAG_adj, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨c, hc, hce⟩ => hce ▸ hc, fun hv => ⟨v.1, hv, Subtype.eta v v.2⟩⟩
    rw [heq]; exact t.isAcyclic_sharedDAG

@[simp] theorem sharedOrderedDAG_toDigraph (t : GroundTerm Sym) :
    t.sharedOrderedDAG.toDigraph = t.sharedDAG := by
  ext u v; simp only [OrderedDAG.toDigraph_adj, sharedOrderedDAG, sharedDAG_adj, List.mem_map,
    List.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨c, hc, hce⟩ => hce ▸ hc, fun hv => ⟨v.1, hv, Subtype.eta v v.2⟩⟩
@[simp] theorem sharedOrderedDAG_root (t : GroundTerm Sym) :
    t.sharedOrderedDAG.root = t.sharedRoot := rfl
@[simp, grind =] theorem sharedOrderedDAG_label (t : GroundTerm Sym) (v : t.SharedVertex) :
    t.sharedOrderedDAG.label v = v.1.rootSym := rfl

@[simp, grind =] theorem unfold_sharedOrderedDAG (t : GroundTerm Sym) (v : t.SharedVertex) :
    t.sharedOrderedDAG.unfold v = v.1 := by
  obtain ⟨s, hs⟩ := v
  suffices h : ∀ (s : GroundTerm Sym) (hs : s ∈ t.subtermsFinset),
      t.sharedOrderedDAG.unfold ⟨s, hs⟩ = s from h s hs
  intro s; induction s using GroundTerm.induction with | app f ts ih =>
    intro hs; rw [OrderedDAG.unfold_eq]
    have hlab : t.sharedOrderedDAG.label ⟨.app f ts, hs⟩ = f := rfl
    have hch :
        (t.sharedOrderedDAG.children ⟨.app f ts, hs⟩).map t.sharedOrderedDAG.unfold = ts := by
      refine List.ext_getElem (by simp [sharedOrderedDAG]) fun i hi _ => ?_
      have hi' : i < ts.length := by simpa [sharedOrderedDAG] using hi
      have hlen : i < (t.sharedOrderedDAG.children ⟨.app f ts, hs⟩).length := by
        simpa [sharedOrderedDAG] using hi'
      have hchild : (t.sharedOrderedDAG.children ⟨.app f ts, hs⟩)[i]'hlen =
          ⟨ts[i], t.mem_subtermsFinset_of_mem_args hs (List.getElem_mem hi')⟩ := by
        simp [sharedOrderedDAG]
      rw [List.getElem_map, hchild]; exact ih ts[i] (List.getElem_mem hi') _
    rw [hlab, hch]

theorem unfold_sharedOrderedDAG_root (t : GroundTerm Sym) :
    t.sharedOrderedDAG.unfold t.sharedOrderedDAG.root = t :=
  t.unfold_sharedOrderedDAG t.sharedRoot

theorem isCanonicalShared_sharedOrderedDAG (t : GroundTerm Sym) :
    t.sharedOrderedDAG.IsCanonicalShared := by
  refine ⟨fun v => by rw [sharedOrderedDAG_toDigraph]; exact t.reflTransGen_sharedRoot v, ?_⟩
  intro u v hlab hchildren; apply Subtype.ext; rw [ext_iff]; refine ⟨hlab, ?_⟩
  have hvals := congrArg (List.map Subtype.val) hchildren
  simp only [sharedOrderedDAG, List.map_map, Function.comp_def] at hvals
  simpa [List.attach_map_val] using hvals

end GroundTerm

namespace OrderedDAG

/-- Every finite canonical shared DAG `G` is isomorphic to `(G.unfold G.root).sharedOrderedDAG`. -/
theorem IsCanonicalShared.iso_sharedOrderedDAG {Sym : Type u} {V : Type v}
    [DecidableEq Sym] [Finite V] {G : OrderedDAG Sym V} (hG : G.IsCanonicalShared) :
    Nonempty (G.Iso (G.unfold G.root).sharedOrderedDAG) := by
  classical
  let t := G.unfold G.root
  let f : V → t.SharedVertex := fun v =>
    ⟨G.unfold v,
      GroundTerm.mem_subtermsFinset_iff.mpr (G.isSubterm_unfold_of_reflTransGen (hG.1 v))⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ huv => hG.unfold_injective (congrArg Subtype.val huv), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨v, -, hvs⟩ := G.exists_unfold_eq_of_isSubterm (GroundTerm.mem_subtermsFinset_iff.mp hs)
    exact ⟨v, Subtype.ext hvs⟩
  let e : V ≃ t.SharedVertex := Equiv.ofBijective f hbij
  refine ⟨{
    toEquiv := e, map_root := by apply Subtype.ext; rfl
    map_label := fun v => by
      simp only [GroundTerm.sharedOrderedDAG_label, e, Equiv.ofBijective_apply, f]
      rw [unfold_eq G v, GroundTerm.rootSym_app]
    map_children := fun v => by
      apply List.map_injective_iff.mpr Subtype.val_injective
      have hev : (↑(e v) : GroundTerm Sym) = G.unfold v := rfl
      have hleft : ((t.sharedOrderedDAG.children (e v)).map Subtype.val) =
          (↑(e v) : GroundTerm Sym).args := by
        simp [GroundTerm.sharedOrderedDAG, List.map_map, Function.comp_def]
      rw [hleft, hev, unfold_eq G v, GroundTerm.args_app, List.map_map]; rfl }⟩

theorem eq_iff_nonempty_sharedOrderedDAG_iso {Sym : Type u} [DecidableEq Sym]
    {t₁ t₂ : GroundTerm Sym} :
    t₁ = t₂ ↔ Nonempty (t₁.sharedOrderedDAG.Iso t₂.sharedOrderedDAG) :=
  ⟨fun h => h ▸ ⟨Iso.refl _⟩, fun ⟨φ⟩ => by
    have h := φ.unfold_root; simp only [GroundTerm.unfold_sharedOrderedDAG_root] at h; exact h.symm⟩

end OrderedDAG

/-- Bundled finite canonical shared-subterm DAG over symbol type `Sym`. -/
structure SubtermSharedDAG (Sym : Type u) : Type (u + 1) where
  /-- Carrier type of DAG vertices. -/
  Vertex : Type u
  finite : Finite Vertex
  /-- Underlying ordered rooted DAG structure. -/
  dag : OrderedDAG Sym Vertex
  canonical : dag.IsCanonicalShared

namespace SubtermSharedDAG
attribute [instance] finite

/-- Isomorphism equivalence relation on `SubtermSharedDAG Sym`. -/
def isoSetoid (Sym : Type u) : Setoid (SubtermSharedDAG Sym) where
  r G₁ G₂ := Nonempty (G₁.dag.Iso G₂.dag)
  iseqv := ⟨fun G => ⟨OrderedDAG.Iso.refl G.dag⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩
end SubtermSharedDAG

/-- Canonical `SubtermSharedDAG Sym` associated to a ground term `t`. -/
def GroundTerm.toSubtermSharedDAG {Sym : Type u} [DecidableEq Sym] (t : GroundTerm Sym) :
    SubtermSharedDAG Sym where
  Vertex := t.SharedVertex; finite := inferInstance
  dag := t.sharedOrderedDAG; canonical := t.isCanonicalShared_sharedOrderedDAG

/-- Exact equivalence between `GroundTerm Sym` and isomorphism classes of `SubtermSharedDAG Sym`. -/
def termEquivSharedDAGQuotient {Sym : Type u} [DecidableEq Sym] :
    GroundTerm Sym ≃ Quotient (SubtermSharedDAG.isoSetoid Sym) where
  toFun t := Quotient.mk (SubtermSharedDAG.isoSetoid Sym) t.toSubtermSharedDAG
  invFun := Quotient.lift (fun G => G.dag.unfold G.dag.root) fun _ _ ⟨φ⟩ => φ.unfold_root.symm
  left_inv t := t.unfold_sharedOrderedDAG_root
  right_inv := Quotient.ind fun G =>
    Quotient.sound ⟨(G.canonical.iso_sharedOrderedDAG).some.symm⟩

end SharedDAG

section ParagraphExample

/-- Subterm `programming(logic, functional, inference(type))` from the paragraph example. -/
def exampleProgrammingTerm : GroundTerm String :=
  .app "programming" [.atom "logic", .atom "functional", .app "inference" [.atom "type"]]

/-- Subterm `program(logic, functional)` from the paragraph example. -/
def exampleProgramTerm : GroundTerm String :=
  .app "program" [.atom "logic", .atom "functional"]

/-- Subterm `evaluation(programming(...), program(...))` from the paragraph example. -/
def exampleEvaluationTerm : GroundTerm String :=
  .app "evaluation" [exampleProgrammingTerm, exampleProgramTerm]

/-- Concrete ground term for the logic/functional programming paragraph in Section 2.3. -/
def paragraphExampleTerm : GroundTerm String :=
  .app "text_term"
    [ .app "paradigm" [exampleProgrammingTerm, .atom "declarative"]
    , .app "eager" [exampleEvaluationTerm, .app "lazy" [exampleProgramTerm]]
    , .app "use" [exampleEvaluationTerm, .app "feature" [.atom "common"], .atom "unification"] ]

theorem paragraphExampleTerm_nodeCount : paragraphExampleTerm.nodeCount = 35 := by decide
theorem paragraphExampleTerm_edgeCount : paragraphExampleTerm.edgeCount = 34 := by decide
theorem paragraphExampleTerm_occurrences_programming :
    GroundTerm.occurrences exampleProgrammingTerm paragraphExampleTerm = 3 := by decide
theorem paragraphExampleTerm_occurrences_program :
    GroundTerm.occurrences exampleProgramTerm paragraphExampleTerm = 3 := by decide
theorem paragraphExampleTerm_occurrences_evaluation :
    GroundTerm.occurrences exampleEvaluationTerm paragraphExampleTerm = 2 := by decide
theorem paragraphExampleTerm_card_subtermsFinset :
    paragraphExampleTerm.subtermsFinset.card = 16 := by decide
theorem paragraphExampleTerm_dag_compression :
    paragraphExampleTerm.subtermsFinset.card < paragraphExampleTerm.nodeCount := by
  rw [paragraphExampleTerm_card_subtermsFinset, paragraphExampleTerm_nodeCount]; decide

end ParagraphExample

end Papers.arxiv_2208_03093
