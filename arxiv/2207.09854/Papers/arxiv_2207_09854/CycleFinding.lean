module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Castanho, Mário Pereira,
   "Auto-active Verification of Graph Algorithms, Written in OCaml", arXiv:2207.09854,
   https://arxiv.org/abs/2207.09854. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2207_09854.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

/-!
# Cycle Finding, Certificate Validation, and Topological-Sort Acyclicity

This module formalizes Section 4.2 (*Cycle finding*, `main.tex:527-671`) of Daniel Castanho and
Mário Pereira, *Auto-active Verification of Graph Algorithms, Written in OCaml*
(`arXiv:2207.09854`):

1. The executable path and cycle certificate validators `isSucc`, `iterPath`, `isPathFunc`,
   `getLastVertex`, and `isCycleFunc`, together with their exact specifications against
   `GraphModel.IsPath` and `GraphModel.IsCycle` (`main.tex:589-665`).
2. A terminating three-color DFS cycle finder `findCycle` and certifying solver
   `certifyCycleOrTopoSort` returning either a cycle validated by `isCycleFunc` or a
   topological order certifying acyclicity (`main.tex:534-556, 670`).
3. A direct bridge to `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`
   (`Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, `acyclic_iff_exists_isTopologicalOrder`).

## Main definitions

* `isSucc`, `iterPath`, `isPathFunc`: executable path validator (`main.tex:589-615`).
* `getLastVertex`, `isCycleFunc`: executable cycle certificate validator (`main.tex:641-655`).
* `IsDomTopologicalOrder`: topological order on the finite vertex domain `g.dom`.
* `certifyCycleOrTopoSort`, `findCycle`: terminating DFS cycle finder and acyclicity certifier.

## Main results

* `isSucc_eq_true_iff`, `iterPath_eq_true_iff`, `isPathFunc_eq_true_iff`: verification of
  `is_path` (`main.tex:593-615`).
* `getLastVertex_mem`, `getLastVertex_eq_getElem`, `isCycleFunc_eq_true_iff`: verification of
  `is_cycle` (`main.tex:646-655`).
* `certifyCycleOrTopoSort_spec`, `findCycle_isCycleFunc`, `findCycle_ne_nil_iff`:
  termination, certificate soundness, and completeness of `findCycle` (`main.tex:538-556`).
* `IsDomTopologicalOrder.no_cycle`, `not_exists_isCycle_iff_exists_topologicalOrder`:
  equivalence between acyclicity and topological ordering via `CslibFrontier` (`main.tex:670`).
-/

public section

namespace Papers.arxiv_2207_09854

open scoped List

variable {V G : Type*}

/-! ### Section 4.2: Executable Path Validator (`main.tex:589-616`) -/

/-- Recursive membership test `is_succ` using `G.V.equal` (`main.tex:590-595`). -/
def isSucc (ops : GraphOps V G) (v : V) : List V → Bool
  | [] => false
  | v' :: vs => ops.vertex.equal v' v || isSucc ops v vs

/-- Specification of `is_succ` (`main.tex:593-595`): `isSucc ops v l = true ↔ v ∈ l`. -/
theorem isSucc_eq_true_iff (ops : GraphOps V G) (v : V) (l : List V) :
    isSucc ops v l = true ↔ v ∈ l := by
  induction l with
  | nil => simp [isSucc]
  | cons v' vs ih =>
    simp only [isSucc, Bool.or_eq_true, ops.vertex.equal_iff, ih, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact Or.inl rfl
      · exact Or.inr hmem
    · rintro (rfl | hmem)
      · exact Or.inl rfl
      · exact Or.inr hmem

/-- Consecutive-edge and endpoint checker `iter_path` (`main.tex:596-607`). -/
def iterPath (ops : GraphOps V G) (v₂ : V) (g : G) : List V → Bool
  | [] => false
  | [v'] => ops.vertex.equal v' v₂
  | v' :: v'' :: vs => isSucc ops v'' (ops.succ g v') && iterPath ops v₂ g (v'' :: vs)

/-- Specification of `iter_path` (`main.tex:601-607`): on a nonempty list of vertices in
`g.dom`, `iterPath` returns `true` iff every consecutive pair is an edge and the last vertex
equals `v₂`. -/
theorem iterPath_eq_true_iff (ops : GraphOps V G) (v₂ : V) (g : G) {l : List V}
    (hne : l ≠ []) (hdom : ∀ v ∈ l, v ∈ (ops.model g).dom) :
    iterPath ops v₂ g l = true ↔
      (∀ (i : ℕ) (hi : i + 1 < l.length), (ops.model g).Edge l[i] l[i + 1]) ∧
      l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) = v₂ := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [iterPath, ops.vertex.equal_iff, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.sub_self, List.getElem_cons_zero]
      constructor
      · intro h
        exact ⟨fun i hi => by omega, h⟩
      · rintro ⟨_, h⟩
        exact h
    | cons y ys =>
      have hxdom : x ∈ (ops.model g).dom := hdom x List.mem_cons_self
      have hdom' : ∀ v ∈ y :: ys, v ∈ (ops.model g).dom :=
        fun v hv => hdom v (List.mem_cons_of_mem x hv)
      have ih' := ih (List.cons_ne_nil y ys) hdom'
      simp only [iterPath, Bool.and_eq_true, isSucc_eq_true_iff,
        ops.mem_succ_iff g x hxdom y, ih']
      rw [← GraphModel.edge_iff]
      constructor
      · rintro ⟨hxy, hrest, hlast⟩
        refine ⟨?_, by simpa using hlast⟩
        intro i hi
        cases i with
        | zero => simpa using hxy
        | succ k => exact hrest k (by simpa using Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hall, hlast⟩
        refine ⟨by simpa using hall 0 (by simp), ?_, by simpa using hlast⟩
        intro i hi
        exact hall (i + 1) (by simpa using Nat.succ_lt_succ hi)

/-- Executable path checker `is_path` (`main.tex:589-615`). -/
def isPathFunc (ops : GraphOps V G) (v₁ : V) (l : List V) (v₂ : V) (g : G) : Bool :=
  match l with
  | [] => ops.vertex.equal v₁ v₂
  | x :: _ => isSucc ops x (ops.succ g v₁) && iterPath ops v₂ g l

/-- `isPathFunc` on the empty list checks equality of `v₁` and `v₂`. -/
@[simp]
theorem isPathFunc_nil (ops : GraphOps V G) (v₁ v₂ : V) (g : G) :
    isPathFunc ops v₁ [] v₂ g = ops.vertex.equal v₁ v₂ := by
  rfl

/-- `isPathFunc` equation on a nonempty list `x :: xs`. -/
theorem isPathFunc_cons (ops : GraphOps V G) (v₁ x : V) (xs : List V) (v₂ : V) (g : G) :
    isPathFunc ops v₁ (x :: xs) v₂ g =
      (isSucc ops x (ops.succ g v₁) && iterPath ops v₂ g (x :: xs)) := by
  rfl

/-- Verification of `is_path` (`main.tex:611-615`): whenever `v₁` and all vertices in `l`
belong to `g.dom`, `isPathFunc ops v₁ l v₂ g = true` iff `(ops.model g).IsPath v₁ l v₂`.
(Generalizes `main.tex:613` by not requiring `v₂ ∈ g.dom` separately.) -/
theorem isPathFunc_eq_true_iff (ops : GraphOps V G) (v₁ : V) (l : List V) (v₂ : V) (g : G)
    (hv₁ : v₁ ∈ (ops.model g).dom) (hdom : ∀ v ∈ l, v ∈ (ops.model g).dom) :
    isPathFunc ops v₁ l v₂ g = true ↔ (ops.model g).IsPath v₁ l v₂ := by
  cases l with
  | nil =>
    simp [isPathFunc, ops.vertex.equal_iff]
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    simp only [isPathFunc, Bool.and_eq_true, isSucc_eq_true_iff,
      ops.mem_succ_iff g v₁ hv₁ x, iterPath_eq_true_iff ops v₂ g hne hdom]
    rw [GraphModel.isPath_of_ne_nil_iff (ops.model g) v₁ hne v₂, ← GraphModel.edge_iff]
    simp only [List.getElem_cons_zero]
    constructor
    · rintro ⟨hhead, hsteps, hlast⟩
      exact ⟨hhead, hlast, hv₁, hsteps⟩
    · rintro ⟨hhead, hlast, _, hsteps⟩
      exact ⟨hhead, hsteps, hlast⟩

/-! ### Section 4.2: Executable Cycle Certificate Validator (`main.tex:641-665`) -/

/-- Recursive extraction of the last element of a nonempty list (`get_last`, `main.tex:642-650`). -/
def getLastVertex : (l : List V) → l ≠ [] → V
  | [x], _ => x
  | _ :: y :: ys, _ => getLastVertex (y :: ys) (List.cons_ne_nil y ys)

/-- First postcondition of `get_last` (`main.tex:649`): `getLastVertex l hne ∈ l`. -/
theorem getLastVertex_mem : ∀ (l : List V) (hne : l ≠ []), getLastVertex l hne ∈ l
  | [], hne => absurd rfl hne
  | [_], _ => List.mem_cons_self
  | x :: y :: ys, _ =>
    List.mem_cons_of_mem x (getLastVertex_mem (y :: ys) (List.cons_ne_nil y ys))

/-- Second postcondition of `get_last` (`main.tex:650`): `getLastVertex l hne = l[l.length - 1]`. -/
theorem getLastVertex_eq_getElem : ∀ (l : List V) (hne : l ≠ []),
    getLastVertex l hne =
      l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    simpa [getLastVertex] using getLastVertex_eq_getElem (y :: ys) (List.cons_ne_nil y ys)

/-- Executable cycle certificate validator `is_cycle` (`main.tex:641-656`). -/
def isCycleFunc (ops : GraphOps V G) (l : List V) (g : G) : Bool :=
  match h : l with
  | [] => false
  | _ :: _ =>
    let v := getLastVertex l (by simp [h])
    isPathFunc ops v l v g

/-- Verification of `is_cycle` (`main.tex:653-655`): for any vertex list `l` contained in
`g.dom`, `isCycleFunc ops l g = true` iff `(ops.model g).IsCycle l`. -/
theorem isCycleFunc_eq_true_iff (ops : GraphOps V G) (l : List V) (g : G)
    (hdom : ∀ v ∈ l, v ∈ (ops.model g).dom) :
    isCycleFunc ops l g = true ↔ (ops.model g).IsCycle l := by
  cases l with
  | nil =>
    simp [isCycleFunc]
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    have hvmem : getLastVertex (x :: xs) hne ∈ x :: xs := getLastVertex_mem (x :: xs) hne
    have hvdom : getLastVertex (x :: xs) hne ∈ (ops.model g).dom := hdom _ hvmem
    have hveq : getLastVertex (x :: xs) hne =
        (x :: xs)[(x :: xs).length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) :=
      getLastVertex_eq_getElem (x :: xs) hne
    simp only [isCycleFunc]
    rw [isPathFunc_eq_true_iff ops _ (x :: xs) _ g hvdom hdom, hveq,
      GraphModel.isCycle_of_ne_nil_iff (ops.model g) hne]

/-! ### Topological Order on `GraphModel` and Bridge to `CslibFrontier` (`main.tex:670`) -/

/-- A topological order of the vertex domain `g.dom` of a `GraphModel`: a duplicate-free list
of all vertices in `g.dom` in which the source of every edge appears before its target. -/
structure IsDomTopologicalOrder (g : GraphModel V) (l : List V) : Prop where
  /-- No vertex is repeated. -/
  nodup : l.Nodup
  /-- Exact vertex domain coverage. -/
  mem_iff : ∀ v, v ∈ l ↔ v ∈ g.dom
  /-- Source precedes target for every edge from `g.dom`. -/
  sublist : ∀ u v, u ∈ g.dom → g.Edge u v → [u, v] <+ l

namespace IsDomTopologicalOrder

private theorem sublist_pmap {α β : Type*} {p : α → Prop} (f : ∀ a, p a → β) :
    ∀ {l₁ l₂ : List α} (_hsub : l₁ <+ l₂) (h₂ : ∀ a ∈ l₂, p a),
      l₁.pmap f (fun a ha => h₂ a (_hsub.subset ha)) <+ l₂.pmap f h₂
  | [], _, List.Sublist.slnil, _ => List.Sublist.slnil
  | _, a :: _, List.Sublist.cons _ hsub, h₂ =>
    List.Sublist.cons (f a (h₂ a List.mem_cons_self))
      (sublist_pmap f hsub fun x hx => h₂ x (List.mem_cons_of_mem a hx))
  | a :: _, _ :: _, List.Sublist.cons_cons _ hsub, h₂ =>
    List.Sublist.cons_cons (f a (h₂ a List.mem_cons_self))
      (sublist_pmap f hsub fun x hx => h₂ x (List.mem_cons_of_mem a hx))

private theorem to_cslib_isTopologicalOrder {g : GraphModel V} [DecidableRel g.Edge]
    {l : List V} (hl : IsDomTopologicalOrder g l) :
    let adj : {v // v ∈ g.dom} → List {v // v ∈ g.dom} :=
      fun u => (g.dom.attach).toList.filter fun v => decide (g.Edge u.1 v.1)
    let lDom : List {v // v ∈ g.dom} := l.pmap Subtype.mk fun v hv => (hl.mem_iff v).mp hv
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder adj lDom := by
  intro adj lDom
  refine ⟨?_, ?_, ?_⟩
  · exact hl.nodup.pmap fun _ _ _ _ h => congrArg Subtype.val h
  · intro ⟨v, hv⟩
    exact List.mem_pmap.mpr ⟨v, (hl.mem_iff v).mpr hv, rfl⟩
  · intro u v huv
    have hed : g.Edge u.1 v.1 := by
      simpa [Cslib.Algorithms.Lean.DFS.Edge, adj] using huv
    have hsub : [u.1, v.1] <+ l := hl.sublist u.1 v.1 u.2 hed
    have hpmap := sublist_pmap (p := (· ∈ g.dom)) Subtype.mk hsub (fun x hx => (hl.mem_iff x).mp hx)
    simpa using hpmap

/-- **Acyclicity certificate (`main.tex:670`)**: a topological order of `g.dom` certifies
that `g` has no cycles, proved via `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder.acyclic`. -/
theorem no_cycle {g : GraphModel V} {l : List V} (hl : IsDomTopologicalOrder g l) :
    ∀ c, ¬ g.IsCycle c := by
  classical
  have hcslib := hl.to_cslib_isTopologicalOrder
  have hacycDom := hcslib.acyclic
  intro c hc
  apply (g.exists_isCycle_iff_not_acyclic).mp ⟨c, hc⟩
  refine ⟨fun v hv => ?_⟩
  have liftTg : ∀ {a b : V}, Relation.TransGen g.DomEdge a b →
      ∃ ha : a ∈ g.dom, ∃ hb : b ∈ g.dom,
        Relation.TransGen
          (Cslib.Algorithms.Lean.DFS.Edge
            (fun u : {x // x ∈ g.dom} =>
              g.dom.attach.toList.filter fun w => decide (g.Edge u.1 w.1)))
          ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | @single b h =>
      rw [GraphModel.domEdge_iff] at h
      have hb : b ∈ g.dom := g.mem_dom_of_edge h.1 h.2
      refine ⟨h.1, hb, Relation.TransGen.single ?_⟩
      simp [Cslib.Algorithms.Lean.DFS.Edge, h.2]
    | @tail b c _ hbc ih =>
      rw [GraphModel.domEdge_iff] at hbc
      obtain ⟨ha, hb, htg⟩ := ih
      have hc' : c ∈ g.dom := g.mem_dom_of_edge hbc.1 hbc.2
      refine ⟨ha, hc', Relation.TransGen.tail htg ?_⟩
      simp [Cslib.Algorithms.Lean.DFS.Edge, hbc.2]
  obtain ⟨hvdom, _, htg⟩ := liftTg hv
  exact hacycDom.irrefl ⟨v, hvdom⟩ htg

end IsDomTopologicalOrder

/-- Equivalence between absence of cycles and existence of a topological order on `g.dom`
(`main.tex:670`), derived directly from
`Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder`. -/
theorem not_exists_isCycle_iff_exists_topologicalOrder (g : GraphModel V) :
    (¬ ∃ c, g.IsCycle c) ↔ ∃ l, IsDomTopologicalOrder g l := by
  classical
  constructor
  · intro hno
    have hacyc : Relation.Acyclic g.DomEdge := by
      by_contra hnot
      exact hno ((g.exists_isCycle_iff_not_acyclic).mpr hnot)
    let adj : {v // v ∈ g.dom} → List {v // v ∈ g.dom} :=
      fun u => g.dom.attach.toList.filter fun w => decide (g.Edge u.1 w.1)
    have hacycSub : Relation.Acyclic (Cslib.Algorithms.Lean.DFS.Edge adj) := by
      refine ⟨fun ⟨v, hv⟩ htg => ?_⟩
      have dropTg : ∀ {a b : {x // x ∈ g.dom}},
          Relation.TransGen (Cslib.Algorithms.Lean.DFS.Edge adj) a b →
          Relation.TransGen g.DomEdge a.1 b.1 := by
        intro a b hab
        induction hab with
        | @single b h =>
          have hed : g.Edge a.1 b.1 := by
            simpa [Cslib.Algorithms.Lean.DFS.Edge, adj] using h
          exact Relation.TransGen.single ((g.domEdge_iff a.1 b.1).mpr ⟨a.2, hed⟩)
        | @tail b c _ hbc ih =>
          have hed : g.Edge b.1 c.1 := by
            simpa [Cslib.Algorithms.Lean.DFS.Edge, adj] using hbc
          exact Relation.TransGen.tail ih ((g.domEdge_iff b.1 c.1).mpr ⟨b.2, hed⟩)
      exact hacyc.irrefl v (dropTg htg)
    obtain ⟨lSub, hlSub⟩ :=
      (Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder (adj := adj)).mp hacycSub
    refine ⟨lSub.map Subtype.val, ?_, ?_, ?_⟩
    · exact hlSub.nodup.map Subtype.val_injective
    · intro v
      simp only [List.mem_map]
      constructor
      · rintro ⟨⟨x, hx⟩, _, rfl⟩
        exact hx
      · intro hv
        exact ⟨⟨v, hv⟩, hlSub.mem ⟨v, hv⟩, rfl⟩
    · intro u v hu huv
      have hv : v ∈ g.dom := g.mem_dom_of_edge hu huv
      have hed : Cslib.Algorithms.Lean.DFS.Edge adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        simp [Cslib.Algorithms.Lean.DFS.Edge, adj, huv]
      have hsub := hlSub.sublist ⟨u, hu⟩ ⟨v, hv⟩ hed
      simpa using hsub.map Subtype.val
  · rintro ⟨l, hl⟩ ⟨c, hc⟩
    exact hl.no_cycle c hc

/-! ### Section 4.2: Certifying DFS Cycle Finder (`find_cycle`, `main.tex:529-556, 670`) -/

section FindCycle

private def takeUntil (eq : V → V → Bool) (target : V) : List V → List V
  | [] => []
  | x :: xs => if eq x target then [x] else x :: takeUntil eq target xs

private def IsRevPath (g : GraphModel V) : List V → Prop
  | [] => True
  | [x] => x ∈ g.dom
  | x :: y :: rest => g.Edge y x ∧ x ∈ g.dom ∧ IsRevPath g (y :: rest)

private theorem isRevPath_mem_dom {g : GraphModel V} {s : List V} (hs : IsRevPath g s) :
    ∀ v ∈ s, v ∈ g.dom := by
  induction s with
  | nil => intro v hv; cases hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro v hv
      rcases List.mem_singleton.mp hv with rfl
      exact hs
    | cons y ys =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hs.2.1
      · exact ih hs.2.2 v hmem

private theorem isPath_reverse_of_isRevPath (g : GraphModel V) :
    ∀ {p : List V} (hne : p ≠ []) (_hr : IsRevPath g p) {start : V}
      (_hs : start ∈ g.dom) (_he : g.Edge start (p.getLast hne)),
      g.IsPath start p.reverse (p.head hne)
  | [], hne, _, _, _, _ => absurd rfl hne
  | [x], _, _, _, hs, he => by
    simpa [GraphModel.isPath_singleton_iff] using And.intro he hs
  | x :: y :: rest, _, hr, start, hs, he => by
    have hne' : y :: rest ≠ [] := List.cons_ne_nil y rest
    have he' : g.Edge start ((y :: rest).getLast hne') := by
      simpa [List.getLast_cons hne'] using he
    have ih := isPath_reverse_of_isRevPath g hne' hr.2.2 hs he'
    have hydom : y ∈ g.dom := isRevPath_mem_dom hr.2.2 y List.mem_cons_self
    have hstep : g.IsPath y [x] x := (g.isPath_singleton_iff y x).mpr ⟨hr.1, hydom⟩
    simpa [List.reverse_cons] using g.isPath_append ih hstep

private theorem takeUntil_spec (cV : Comparable V) (g : GraphModel V) {target : V} :
    ∀ {s : List V} (_ht : target ∈ s) (_hr : IsRevPath g s),
      let p := takeUntil cV.equal target s
      ∃ hne : p ≠ [],
        IsRevPath g p ∧
        p.head hne = s.head (List.ne_nil_of_mem _ht) ∧
        p.getLast hne = target ∧
        ∀ v ∈ p, v ∈ s
  | [], ht, _ => absurd ht List.not_mem_nil
  | [x], ht, hr => by
    rcases List.mem_singleton.mp ht with rfl
    have heq : takeUntil cV.equal target [target] = [target] := by simp [takeUntil]
    refine ⟨by simp [heq], ?_, ?_, ?_, ?_⟩
    · simpa [heq] using hr
    · simp [heq]
    · simp [heq]
    · intro v hv
      simpa [heq] using hv
  | x :: y :: rest, ht, hr => by
    by_cases hxt : x = target
    · subst hxt
      have heq : takeUntil cV.equal x (x :: y :: rest) = [x] := by simp [takeUntil]
      refine ⟨by simp [heq], ?_, ?_, ?_, ?_⟩
      · rw [heq]
        exact hr.2.1
      · simp [heq]
      · simp [heq]
      · intro v hv
        rw [heq, List.mem_singleton] at hv
        exact hv ▸ List.mem_cons_self
    · have hfalse : cV.equal x target = false := (cV.equal_eq_false_iff x target).mpr hxt
      have ht' : target ∈ y :: rest := by
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact absurd rfl hxt
        · exact hmem
      obtain ⟨hne', hr', hhead', hlast', hsub'⟩ :=
        takeUntil_spec cV g ht' hr.2.2
      set q := takeUntil cV.equal target (y :: rest)
      have heq : takeUntil cV.equal target (x :: y :: rest) = x :: q := by
        simp [takeUntil, hfalse, q]
      refine ⟨by simp [heq], ?_, ?_, ?_, ?_⟩
      · rw [heq]
        cases hq : q with
        | nil => exact absurd hq hne'
        | cons z zs =>
          have hzy : z = y := by simpa [q, hq] using hhead'
          subst hzy
          exact ⟨hr.1, hr.2.1, hq ▸ hr'⟩
      · simp [heq]
      · simpa [heq, List.getLast_cons hne'] using hlast'
      · intro v hv
        rw [heq] at hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub' v hmem)

/-- Extract a cycle list from the active DFS stack upon finding a back-edge `u → target`. -/
def extractCycle (ops : GraphOps V G) (target : V) (stack : List V) : List V :=
  (takeUntil ops.vertex.equal target stack).reverse

private theorem extractCycle_isCycle (ops : GraphOps V G) (g : G) {u target : V} {rest : List V}
    (hr : IsRevPath (ops.model g) (u :: rest)) (ht : target ∈ u :: rest)
    (he : (ops.model g).Edge u target) :
    let c := extractCycle ops target (u :: rest)
    c ≠ [] ∧ (∀ v ∈ c, v ∈ (ops.model g).dom) ∧ (ops.model g).IsCycle c := by
  obtain ⟨hne, hrp, hhead, hlast, hsub⟩ := takeUntil_spec ops.vertex (ops.model g) ht hr
  set p := takeUntil ops.vertex.equal target (u :: rest)
  have hneRev : p.reverse ≠ [] := by simpa using hne
  have hudom : u ∈ (ops.model g).dom := isRevPath_mem_dom hr u List.mem_cons_self
  have hheadEq : p.head hne = u := by simpa using hhead
  have hpath : (ops.model g).IsPath u p.reverse u := by
    have h1 := isPath_reverse_of_isRevPath (ops.model g) hne hrp hudom (hlast.symm ▸ he)
    rwa [hheadEq] at h1
  have hlastRev :
      p.reverse[p.reverse.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hneRev) Nat.one_pos) =
        u := by
    rw [List.getElem_length_sub_one_eq_getLast, List.getLast_reverse]
    exact hheadEq
  dsimp only [extractCycle]
  refine ⟨hneRev, ?_, (GraphModel.isCycle_of_ne_nil_iff (ops.model g) hneRev).mpr ?_⟩
  · intro v hv
    rw [List.mem_reverse] at hv
    exact isRevPath_mem_dom hr v (hsub v hv)
  · rw [hlastRev]
    exact hpath

/-- Three-color DFS state for finished vertices: `done` tracks completely explored vertices
and `finished` stores them in reverse postorder (a topological order of `done`). -/
structure CycleDfsState (V : Type*) where
  /-- Completely explored vertices (black set). -/
  done : Finset V
  /-- Finished vertices in reverse postorder. -/
  finished : List V

private def dfsVisitList [DecidableEq V] (ops : GraphOps V G) (g : G) :
    ℕ → List V → List V → CycleDfsState V → Sum (List V) (CycleDfsState V)
  | _, [], _, st => Sum.inr st
  | k, u :: us, stack, st =>
    if u ∈ stack then
      Sum.inl (extractCycle ops u stack)
    else if u ∈ st.done then
      dfsVisitList ops g k us stack st
    else
      match k with
      | 0 => Sum.inr st
      | k' + 1 =>
        match dfsVisitList ops g k' (ops.succ g u) (u :: stack) st with
        | Sum.inl c => Sum.inl c
        | Sum.inr st' =>
          dfsVisitList ops g (k' + 1) us stack ⟨insert u st'.done, u :: st'.finished⟩
termination_by k ws _ _ => (k, ws.length)

/-- Structural invariant of `CycleDfsState`: `done` and `finished` agree, `finished` is
duplicate-free, contained in `g.dom`, closed under edges, and topologically ordered. -/
private structure CycleDfsInv (g : GraphModel V) (st : CycleDfsState V) : Prop where
  nodup : st.finished.Nodup
  mem_iff : ∀ v, v ∈ st.finished ↔ v ∈ st.done
  subset_dom : st.done ⊆ g.dom
  closed : ∀ u ∈ st.done, ∀ v, g.Edge u v → v ∈ st.done
  order : ∀ u ∈ st.done, ∀ v, g.Edge u v → [u, v] <+ st.finished

private theorem cycleDfsInv_empty (g : GraphModel V) : CycleDfsInv g ⟨∅, []⟩ where
  nodup := List.nodup_nil
  mem_iff v := by simp
  subset_dom := Finset.empty_subset _
  closed u hu := absurd hu (Finset.notMem_empty _)
  order u hu := absurd hu (Finset.notMem_empty _)

private theorem dfsVisitList_spec [DecidableEq V] (ops : GraphOps V G) (g : G) :
    ∀ (k : ℕ) (ws stack : List V) (st : CycleDfsState V),
      CycleDfsInv (ops.model g) st →
      IsRevPath (ops.model g) stack →
      (∀ w ∈ ws, w ∈ (ops.model g).dom) →
      (∀ w ∈ ws, ∀ top, stack.head? = some top → (ops.model g).Edge top w) →
      (∀ x ∈ stack, x ∉ st.done) →
      ((ops.model g).dom \ (st.done ∪ stack.toFinset)).card ≤ k →
      match dfsVisitList ops g k ws stack st with
      | Sum.inl c => c ≠ [] ∧ (∀ v ∈ c, v ∈ (ops.model g).dom) ∧ (ops.model g).IsCycle c
      | Sum.inr st' =>
        CycleDfsInv (ops.model g) st' ∧
        st.done ⊆ st'.done ∧
        (∀ x ∈ stack, x ∉ st'.done) ∧
        (∀ w ∈ ws, w ∈ st'.done)
  | _, [], stack, st, hInv, _, _, _, hDisj, _ => by
    simp only [dfsVisitList]
    exact ⟨hInv, Finset.Subset.rfl, hDisj, fun _ h => absurd h List.not_mem_nil⟩
  | 0, u :: us, stack, st, hInv, hStack, hwsDom, hwsEdge, hDisj, hk => by
    have huDom : u ∈ (ops.model g).dom := hwsDom u List.mem_cons_self
    have husDom : ∀ w ∈ us, w ∈ (ops.model g).dom :=
      fun w hw => hwsDom w (List.mem_cons_of_mem u hw)
    have husEdge : ∀ w ∈ us, ∀ top, stack.head? = some top → (ops.model g).Edge top w :=
      fun w hw => hwsEdge w (List.mem_cons_of_mem u hw)
    rw [dfsVisitList.eq_def]
    dsimp only
    by_cases hustack : u ∈ stack
    · simp only [hustack, ↓reduceIte]
      cases stack with
      | nil => exact absurd hustack List.not_mem_nil
      | cons top rest =>
        have hed : (ops.model g).Edge top u := hwsEdge u List.mem_cons_self top rfl
        exact extractCycle_isCycle ops g hStack hustack hed
    · simp only [hustack, ↓reduceIte]
      by_cases hudone : u ∈ st.done
      · simp only [hudone, ↓reduceIte]
        have hih := dfsVisitList_spec ops g 0 us stack st hInv hStack husDom husEdge hDisj hk
        cases hres : dfsVisitList ops g 0 us stack st with
        | inl c => simpa [hres] using hih
        | inr st' =>
          simp only [hres] at hih
          refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hih.2.1 hudone
          · exact hih.2.2.2 w hmem
      · have huRem : u ∈ (ops.model g).dom \ (st.done ∪ stack.toFinset) :=
          Finset.mem_sdiff.mpr ⟨huDom, by simp [hudone, hustack]⟩
        have hpos : 0 < ((ops.model g).dom \ (st.done ∪ stack.toFinset)).card :=
          Finset.card_pos.mpr ⟨u, huRem⟩
        omega
  | k' + 1, u :: us, stack, st, hInv, hStack, hwsDom, hwsEdge, hDisj, hk => by
    have huDom : u ∈ (ops.model g).dom := hwsDom u List.mem_cons_self
    have husDom : ∀ w ∈ us, w ∈ (ops.model g).dom :=
      fun w hw => hwsDom w (List.mem_cons_of_mem u hw)
    have husEdge : ∀ w ∈ us, ∀ top, stack.head? = some top → (ops.model g).Edge top w :=
      fun w hw => hwsEdge w (List.mem_cons_of_mem u hw)
    rw [dfsVisitList.eq_def]
    dsimp only
    by_cases hustack : u ∈ stack
    · simp only [hustack, ↓reduceIte]
      cases stack with
      | nil => exact absurd hustack List.not_mem_nil
      | cons top rest =>
        have hed : (ops.model g).Edge top u := hwsEdge u List.mem_cons_self top rfl
        exact extractCycle_isCycle ops g hStack hustack hed
    · simp only [hustack, ↓reduceIte]
      by_cases hudone : u ∈ st.done
      · simp only [hudone, ↓reduceIte]
        have hih :=
          dfsVisitList_spec ops g (k' + 1) us stack st hInv hStack husDom husEdge hDisj hk
        cases hres : dfsVisitList ops g (k' + 1) us stack st with
        | inl c => simpa [hres] using hih
        | inr st' =>
          simp only [hres] at hih
          refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hih.2.1 hudone
          · exact hih.2.2.2 w hmem
      · simp only [hudone, ↓reduceIte]
        have huRem : u ∈ (ops.model g).dom \ (st.done ∪ stack.toFinset) :=
          Finset.mem_sdiff.mpr ⟨huDom, by simp [hudone, hustack]⟩
        have hStack' : IsRevPath (ops.model g) (u :: stack) := by
          cases stack with
          | nil => exact huDom
          | cons top rest =>
            exact ⟨hwsEdge u List.mem_cons_self top rfl, huDom, hStack⟩
        have hSuccDom : ∀ w ∈ ops.succ g u, w ∈ (ops.model g).dom :=
          fun w hw => ops.mem_dom_of_mem_succ g huDom hw
        have hSuccEdge : ∀ w ∈ ops.succ g u, ∀ top,
            (u :: stack).head? = some top → (ops.model g).Edge top w := by
          intro w hw top htop
          simp only [List.head?_cons, Option.some.injEq] at htop
          subst htop
          exact (GraphModel.edge_iff _ _ _).mpr ((ops.mem_succ_iff g u huDom w).mp hw)
        have hDisj' : ∀ x ∈ u :: stack, x ∉ st.done := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hudone
          · exact hDisj x hmem
        have hk' : ((ops.model g).dom \ (st.done ∪ (u :: stack).toFinset)).card ≤ k' := by
          have heq : (ops.model g).dom \ (st.done ∪ (u :: stack).toFinset) =
              ((ops.model g).dom \ (st.done ∪ stack.toFinset)).erase u := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_cons,
              Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem huRem]
          omega
        have hih1 := dfsVisitList_spec ops g k' (ops.succ g u) (u :: stack) st
          hInv hStack' hSuccDom hSuccEdge hDisj' hk'
        cases hres1 : dfsVisitList ops g k' (ops.succ g u) (u :: stack) st with
        | inl c => simpa [hres1] using hih1
        | inr st' =>
          simp only [hres1] at hih1 ⊢
          obtain ⟨hInv', hSub', hDisj'', hSuccDone⟩ := hih1
          have huNotDone' : u ∉ st'.done := hDisj'' u List.mem_cons_self
          have hStackNotDone' : ∀ x ∈ stack, x ∉ st'.done :=
            fun x hx => hDisj'' x (List.mem_cons_of_mem u hx)
          let st₁ : CycleDfsState V := ⟨insert u st'.done, u :: st'.finished⟩
          have hInv₁ : CycleDfsInv (ops.model g) st₁ := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [List.nodup_cons]
              exact ⟨fun h => huNotDone' ((hInv'.mem_iff u).mp h), hInv'.nodup⟩
            · intro v
              simp only [st₁, List.mem_cons, Finset.mem_insert, hInv'.mem_iff]
            · intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hmem
              · exact huDom
              · exact hInv'.subset_dom hmem
            · intro x hx v hxv
              rcases Finset.mem_insert.mp hx with hxu | hmem
              · subst hxu
                exact Finset.mem_insert_of_mem
                  (hSuccDone v ((ops.mem_succ_iff g x huDom v).mpr
                    ((GraphModel.edge_iff _ _ _).mp hxv)))
              · exact Finset.mem_insert_of_mem (hInv'.closed x hmem v hxv)
            · intro x hx v hxv
              rcases Finset.mem_insert.mp hx with hxu | hmem
              · subst hxu
                have hvfin : v ∈ st'.finished :=
                  (hInv'.mem_iff v).mpr (hSuccDone v ((ops.mem_succ_iff g x huDom v).mpr
                    ((GraphModel.edge_iff _ _ _).mp hxv)))
                exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hvfin)
              · exact List.Sublist.cons u (hInv'.order x hmem v hxv)
          have hDisj₁ : ∀ x ∈ stack, x ∉ st₁.done := by
            intro x hx hxmem
            rcases Finset.mem_insert.mp hxmem with rfl | hmem
            · exact hustack hx
            · exact hStackNotDone' x hx hmem
          have hk₁ : ((ops.model g).dom \ (st₁.done ∪ stack.toFinset)).card ≤ k' + 1 := by
            have hsubSdiff : (ops.model g).dom \ (st₁.done ∪ stack.toFinset) ⊆
                (ops.model g).dom \ (st.done ∪ stack.toFinset) := by
              intro x hx
              rw [Finset.mem_sdiff] at hx ⊢
              refine ⟨hx.1, fun hmem => hx.2 ?_⟩
              rcases Finset.mem_union.mp hmem with hd | hs
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSub' hd))
              · exact Finset.mem_union_right _ hs
            exact le_trans (Finset.card_le_card hsubSdiff) hk
          have hih2 := dfsVisitList_spec ops g (k' + 1) us stack st₁
            hInv₁ hStack husDom husEdge hDisj₁ hk₁
          cases hres2 : dfsVisitList ops g (k' + 1) us stack st₁ with
          | inl c =>
            simp only [hres2] at hih2
            simpa [st₁, hres2] using hih2
          | inr st'' =>
            simp only [hres2] at hih2
            change CycleDfsInv (ops.model g) st'' ∧ st.done ⊆ st''.done ∧
              (∀ x ∈ stack, x ∉ st''.done) ∧ ∀ w ∈ u :: us, w ∈ st''.done
            refine ⟨hih2.1, ?_, hih2.2.2.1, ?_⟩
            · exact Finset.Subset.trans hSub'
                (Finset.Subset.trans (Finset.subset_insert u st'.done) hih2.2.1)
            · intro w hw
              rcases List.mem_cons.mp hw with hwu | hmem
              · subst hwu
                exact hih2.2.1 (Finset.mem_insert_self w _)
              · exact hih2.2.2.2 w hmem
termination_by k ws _ _ => (k, ws.length)

/-- Certifying cycle finder (`main.tex:534-556, 670`): returns either `Sum.inl c` (a cycle
certificate validated by `isCycleFunc`) or `Sum.inr topo` (a topological order of `g.dom`
certifying that `g` has no cycles). -/
def certifyCycleOrTopoSort (ops : GraphOps V G) (g : G) : Sum (List V) (List V) :=
  let : DecidableEq V := ops.vertex.toDecidableEq
  match dfsVisitList ops g (ops.model g).dom.card (ops.all g) [] ⟨∅, []⟩ with
  | Sum.inl c => Sum.inl c
  | Sum.inr st => Sum.inr st.finished

/-- Full soundness and completeness specification of `certifyCycleOrTopoSort`:
- on `Sum.inl c`, `c` is a nonempty list of domain vertices validated by `isCycleFunc` and
  satisfying `GraphModel.IsCycle`;
- on `Sum.inr topo`, `topo` is a topological order of `g.dom` certifying `∀ c, ¬ IsCycle c`. -/
theorem certifyCycleOrTopoSort_spec (ops : GraphOps V G) (g : G) :
    match certifyCycleOrTopoSort ops g with
    | Sum.inl c =>
      c ≠ [] ∧ (∀ v ∈ c, v ∈ (ops.model g).dom) ∧
        isCycleFunc ops c g = true ∧ (ops.model g).IsCycle c
    | Sum.inr topo =>
      IsDomTopologicalOrder (ops.model g) topo ∧ ∀ c, ¬ (ops.model g).IsCycle c := by
  let : DecidableEq V := ops.vertex.toDecidableEq
  dsimp only [certifyCycleOrTopoSort]
  have hspec := dfsVisitList_spec ops g (ops.model g).dom.card (ops.all g) [] ⟨∅, []⟩
    (cycleDfsInv_empty (ops.model g)) trivial
    (fun w hw => (ops.mem_all_iff g w).mp hw)
    (fun _ _ _ h => by simp at h)
    (fun _ h => absurd h List.not_mem_nil)
    (by simp)
  cases hres : dfsVisitList ops g (ops.model g).dom.card (ops.all g) [] ⟨∅, []⟩ with
  | inl c =>
    simp only [hres] at hspec
    obtain ⟨hne, hdom, hcyc⟩ := hspec
    exact ⟨hne, hdom, (isCycleFunc_eq_true_iff ops c g hdom).mpr hcyc, hcyc⟩
  | inr st =>
    simp only [hres] at hspec
    obtain ⟨hInv, _, _, hall⟩ := hspec
    have hdomEq : ∀ v, v ∈ st.done ↔ v ∈ (ops.model g).dom := fun v =>
      ⟨fun hv => hInv.subset_dom hv, fun hv => hall v ((ops.mem_all_iff g v).mpr hv)⟩
    have htopo : IsDomTopologicalOrder (ops.model g) st.finished :=
      ⟨hInv.nodup, fun v => (hInv.mem_iff v).trans (hdomEq v),
        fun u v hu huv => hInv.order u ((hdomEq u).mpr hu) v huv⟩
    exact ⟨htopo, htopo.no_cycle⟩

/-- Executable cycle finder `find_cycle` (`main.tex:534-556`): returns a cycle certificate if
`g` contains a cycle, or `[]` if `g` is acyclic. -/
def findCycle (ops : GraphOps V G) (g : G) : List V :=
  match certifyCycleOrTopoSort ops g with
  | Sum.inl c => c
  | Sum.inr _ => []

/-- Every vertex in `findCycle ops g` belongs to `g.dom`. -/
theorem findCycle_mem_dom (ops : GraphOps V G) (g : G) :
    ∀ v ∈ findCycle ops g, v ∈ (ops.model g).dom := by
  have h := certifyCycleOrTopoSort_spec ops g
  dsimp only [findCycle]
  cases hres : certifyCycleOrTopoSort ops g with
  | inl c =>
    simp only [hres] at h
    exact h.2.1
  | inr _ =>
    intro _ hv
    cases hv

/-- Soundness of `find_cycle` via the verified certificate validator `is_cycle`
(`main.tex:538-556`): whenever `findCycle` returns a nonempty list, `isCycleFunc` accepts it. -/
theorem findCycle_isCycleFunc (ops : GraphOps V G) (g : G) (hne : findCycle ops g ≠ []) :
    isCycleFunc ops (findCycle ops g) g = true := by
  have h := certifyCycleOrTopoSort_spec ops g
  dsimp only [findCycle] at hne ⊢
  cases hres : certifyCycleOrTopoSort ops g with
  | inl c =>
    simp only [hres] at h
    exact h.2.2.1
  | inr _ =>
    simp [hres] at hne

/-- Whenever `findCycle` returns a nonempty list, it is a valid cycle in `ops.model g`. -/
theorem findCycle_isCycle (ops : GraphOps V G) (g : G) (hne : findCycle ops g ≠ []) :
    (ops.model g).IsCycle (findCycle ops g) :=
  (isCycleFunc_eq_true_iff ops _ g (findCycle_mem_dom ops g)).mp
    (findCycle_isCycleFunc ops g hne)

/-- Complete decision characterization of `findCycle`: it returns a nonempty cycle certificate
if and only if `ops.model g` contains a cycle. -/
theorem findCycle_ne_nil_iff (ops : GraphOps V G) (g : G) :
    findCycle ops g ≠ [] ↔ ∃ c, (ops.model g).IsCycle c := by
  have h := certifyCycleOrTopoSort_spec ops g
  dsimp only [findCycle]
  cases hres : certifyCycleOrTopoSort ops g with
  | inl c =>
    simp only [hres] at h
    exact ⟨fun _ => ⟨c, h.2.2.2⟩, fun _ => h.1⟩
  | inr _ =>
    simp only [hres] at h
    exact ⟨fun hne => absurd rfl hne, fun ⟨c, hc⟩ => absurd hc (h.2 c)⟩

end FindCycle

end Papers.arxiv_2207_09854
