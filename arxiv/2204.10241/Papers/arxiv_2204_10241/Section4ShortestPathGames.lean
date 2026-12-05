module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section3PositiveVectorForms
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1): Shortest Path Games and the Bi-Shortest Path Conjecture

This module formalizes Subsections 4.1 and 4.2 of Vladimir Gurvich and Mariya Naumova, *On
Nash-Solvability of Finite Two-Person Tight Vector Game Forms* (`arXiv:2204.10241v1`), under
standard Lean axioms:

- **Subsection 4.1 (SP digraphs, path support vectors, bipartite subdivision, and the Bi-SP
  conjecture)**:
  directed arc lists `pathArcList` and arc finsets `pathArcFinset` of directed paths, shortest-path
  digraphs `IsSPDigraph` satisfying conditions `(j)`, `(jj)`, and `(jjj)`, path support vectors
  `pathSupportVec`, bipartite edge subdivision `subdivideSamePart` preserving `(j)–(jjj)` and path
  costs, two-player shortest-path games `TwoPlayerSPGame`, stationary strategy profiles, the
  terminal-versus-lasso play dichotomy, induced SP game forms `spGameForm` and $v^+$-forms
  `spVecForm`, and both the standard (`BiShortestPathConjecture`) and weak (`c`-augmented,
  `WeakBiShortestPathConjecture`) versions of the Bi-Shortest Path conjecture.
- **Subsection 4.2 (Finite $n$-person shortest-path games, Proposition 2, and Theorem 3)**:
  $n$-person shortest-path games `NPersonSPGame`, additive terminal costs and $+\infty$ cyclic
  costs `nPersonSPCost`, Nash equilibria `IsNPersonSPNashEquilibrium` and Nash-solvability
  `IsNashSolvableNPersonSP`, weak rectangularity of $n$-person SP game forms and two-person SP
  $v^+$-forms (`isWeaklyRectangular_nPersonSPGameForm`, `isWeaklyRectangularVPlus_spVecForm`,
  Proposition 2), and the equivalence between tightness / Nash-solvability of two-person SP
  $v^+$-forms and the Bi-Shortest Path conjecture (`isStrictTightVPlus_spVecForm_iff_weakBiSP`,
  `isNashSolvableVPlus_spVecForm_iff_weakBiSP`, Theorem 3).

## Main declarations

- `Papers.«arxiv-2204.10241».pathArcList`, `Papers.«arxiv-2204.10241».pathArcFinset`,
  `Papers.«arxiv-2204.10241».pathArcCost`, `Papers.«arxiv-2204.10241».IsSPDigraph`,
  `Papers.«arxiv-2204.10241».pathSupportVec`, `Papers.«arxiv-2204.10241».subdivideArcCost`,
  `Papers.«arxiv-2204.10241».subdivideSamePart`
- `Papers.«arxiv-2204.10241».TwoPlayerSPGame`, `Papers.«arxiv-2204.10241».spGameForm`,
  `Papers.«arxiv-2204.10241».spVecForm`, `Papers.«arxiv-2204.10241».BiShortestPathConjecture`,
  `Papers.«arxiv-2204.10241».WeakBiShortestPathConjecture`
- `Papers.«arxiv-2204.10241».NPersonSPGame`, `Papers.«arxiv-2204.10241».nPersonSPGameForm`,
  `Papers.«arxiv-2204.10241».nPersonSPCost`,
  `Papers.«arxiv-2204.10241».isWeaklyRectangular_nPersonSPGameForm`,
  `Papers.«arxiv-2204.10241».isWeaklyRectangularVPlus_spVecForm`
- `Papers.«arxiv-2204.10241».isStrictTightVPlus_spVecForm_iff_weakBiSP`,
  `Papers.«arxiv-2204.10241».isNashSolvableVPlus_spVecForm_iff_weakBiSP`,
  `Papers.«arxiv-2204.10241».biShortestPathConjecture_implies_isTightVPlus`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function

/-! ### Subsection 4.1: SP Digraphs, Path Support Vectors, and Bipartite Subdivision -/

section SPDigraphs

variable {V : Type*}

/-- Directed arc list `[(v₀, v₁), (v₁, v₂), ...]` traversed by a vertex list `P` (Section 4.1). -/
def pathArcList : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: vs => (u, v) :: pathArcList (v :: vs)

@[simp] theorem pathArcList_nil : pathArcList ([] : List V) = [] := rfl
@[simp] theorem pathArcList_singleton (v : V) : pathArcList [v] = [] := rfl
@[simp] theorem pathArcList_cons_cons (u v : V) (vs : List V) :
    pathArcList (u :: v :: vs) = (u, v) :: pathArcList (v :: vs) := rfl

/-- The number of arcs in `pathArcList P` equals `P.length - 1`. -/
@[simp] theorem length_pathArcList : ∀ P : List V, (pathArcList P).length = P.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: v :: vs => by
    simp only [pathArcList_cons_cons, List.length_cons, length_pathArcList (v :: vs)]; omega

/-- Every consecutive pair in `pathArcList P` is an arc of `D` when `D.IsDirectedPath P`. -/
theorem mem_pathArcList_adj {D : Digraph V} :
    ∀ {P : List V}, D.IsDirectedPath P → ∀ {p : V × V}, p ∈ pathArcList P → D.Adj p.1 p.2
  | [], _, _, hp => by simp at hp
  | [_], _, _, hp => by simp at hp
  | u :: v :: vs, hP, p, hp => by
    rw [pathArcList_cons_cons, List.mem_cons] at hp
    rcases List.isChain_cons_cons.mp hP.isChain with ⟨huv, hrest⟩
    rcases hp with rfl | hp'
    · exact huv
    · exact mem_pathArcList_adj ⟨List.cons_ne_nil v vs, hP.nodup.of_cons, hrest⟩ hp'

/-- Every arc `(u, v) ∈ pathArcList P` has `u ∈ P` and `v ∈ P`. -/
theorem mem_of_mem_pathArcList :
    ∀ {P : List V} {p : V × V}, p ∈ pathArcList P → p.1 ∈ P ∧ p.2 ∈ P
  | [], _, hp => by simp at hp
  | [_], _, hp => by simp at hp
  | u :: v :: vs, p, hp => by
    rw [pathArcList_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_of_mem_pathArcList hp'
      exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

/-- If `P` has no duplicate vertices, `pathArcList P` has no duplicate arcs. -/
theorem pathArcList_nodup : ∀ {P : List V}, P.Nodup → (pathArcList P).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | u :: v :: vs, hnd => by
    rw [pathArcList_cons_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ (List.nodup_cons.mp hnd).1 (mem_of_mem_pathArcList hmem).1,
      pathArcList_nodup hnd.of_cons⟩

/-- The finite set of directed arcs traversed by `P` (Section 4.1). -/
def pathArcFinset [DecidableEq V] (P : List V) : Finset (V × V) := (pathArcList P).toFinset
theorem pathArcFinset_def [DecidableEq V] (P : List V) :
    pathArcFinset P = (pathArcList P).toFinset := rfl
@[simp, grind =] theorem mem_pathArcFinset_iff [DecidableEq V] {P : List V} {p : V × V} :
    p ∈ pathArcFinset P ↔ p ∈ pathArcList P := List.mem_toFinset

/-- Support vector `w_p : D.arcSet → ℝ` of a path `P`, taking value `1` on arcs of `P` and `0`
elsewhere (Section 4.1, lines 1421–1424). -/
noncomputable def pathSupportVec [DecidableEq V] (D : Digraph V) (P : List V) : D.arcSet → ℝ := by
  classical
  exact fun e ↦ if e.1 ∈ pathArcFinset P then 1 else 0

@[simp, grind =] theorem pathSupportVec_apply [DecidableEq V] (D : Digraph V) (P : List V)
    (e : D.arcSet) :
    pathSupportVec D P e = if e.1 ∈ pathArcFinset P then 1 else 0 := by
  unfold pathSupportVec; congr

/-- Every coordinate of `pathSupportVec D P` is non-negative. -/
theorem pathSupportVec_nonneg [DecidableEq V] (D : Digraph V) (P : List V) (e : D.arcSet) :
    0 ≤ pathSupportVec D P e := by
  rw [pathSupportVec_apply]; split_ifs <;> norm_num

/-- A directed path between two distinct vertices `s ≠ t` has length at least `2`. -/
theorem two_le_length_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) : 2 ≤ P.length := by
  rcases P with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · exact absurd rfl hP.1.ne_nil
  · exact absurd ((by simpa using hP.2.1 : a = s).symm.trans (by simpa using hP.2.2 : a = t)) hst
  · simp

/-- Every directed path between distinct vertices `s ≠ t` has at least one arc with support
coordinate `1 > 0`. -/
theorem exists_pathSupportVec_pos [DecidableEq V] {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) :
    ∃ e : D.arcSet, 0 < pathSupportVec D P e := by
  have hlen := two_le_length_of_isDirectedPathFromTo hP hst
  rcases P with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · simp at hlen
  · simp at hlen
  · refine ⟨⟨(a, b), (List.isChain_cons_cons.mp hP.1.isChain).1⟩, ?_⟩
    rw [pathSupportVec_apply]
    split_ifs with hm
    · norm_num
    · exact absurd (mem_pathArcFinset_iff.mpr List.mem_cons_self) hm

/-- Total local cost `∑_{e ∈ P} u(e)` of a path `P` under cost vector `u : D.arcSet → ℝ`
(Section 4.1, lines 1318–1319; Section 4.2, lines 1406–1424). -/
noncomputable def pathArcCost [Fintype V] [DecidableEq V] (D : Digraph V) (u : D.arcSet → ℝ)
    (P : List V) : ℝ :=
  let instArc : Fintype ↥D.arcSet := @Subtype.fintype _ _ (Classical.decPred _) _
  Finset.sum (@Finset.univ ↥D.arcSet instArc) (fun e : D.arcSet ↦ u e * pathSupportVec D P e)

/-- Sum formula for `pathArcCost` with an arbitrary `[Fintype ↥D.arcSet]` instance. -/
theorem pathArcCost_eq_sum [Fintype V] [DecidableEq V] (D : Digraph V) [Fintype ↥D.arcSet]
    (u : D.arcSet → ℝ) (P : List V) :
    pathArcCost D u P = ∑ e : D.arcSet, u e * pathSupportVec D P e := by
  dsimp only [pathArcCost]; congr 1; ext x; simp

/-- A finite digraph `D` with distinct initial and terminal vertices `s, t` is a **shortest-path
(SP) digraph** if `(j)` every vertex `v ≠ t` has an outgoing arc and `t` has none, `(jj)` there is
a directed `(s, t)`-path, and `(jjj)` every arc of `D` lies on a directed `(s, t)`-path
(Section 4.1, lines 1294–1302). -/
structure IsSPDigraph (D : Digraph V) (s t : V) : Prop where
  /-- Initial and terminal vertices are distinct. -/
  s_ne_t : s ≠ t
  /-- Every non-terminal vertex has an outgoing arc. -/
  out_nonempty : ∀ v : V, v ≠ t → (D.outNeighborSet v).Nonempty
  /-- Terminal vertex `t` has no outgoing arcs. -/
  out_terminal_empty : D.outNeighborSet t = ∅
  /-- At least one directed path from `s` to `t` exists. -/
  exists_st_path : ∃ P : List V, D.IsDirectedPathFromTo P s t
  /-- Every directed arc lies on at least one directed `(s, t)`-path. -/
  arc_on_st_path : ∀ u v : V, D.Adj u v →
    ∃ P : List V, D.IsDirectedPathFromTo P s t ∧ (u, v) ∈ pathArcList P

/-- Subdividing a single arc `(a, b)` of a digraph `D` by inserting a new vertex `none : Option V`
(Section 4.1, lines 1350–1360). -/
def subdivideArcDigraph (D : Digraph V) (a b : V) : Digraph (Option V) where
  Adj u v :=
    match u, v with
    | some u', some v' => D.Adj u' v' ∧ ¬ (u' = a ∧ v' = b)
    | some u', none => u' = a
    | none, some v' => v' = b
    | none, none => False

/-- Subdividing arc `(a, b)` inside a vertex list `P` by inserting `none` between `some a` and
`some b` (Section 4.1, lines 1350–1360). -/
def subdividePath [DecidableEq V] (a b : V) : List V → List (Option V)
  | [] => []
  | [u] => [some u]
  | u :: v :: vs =>
    if u = a ∧ v = b then some u :: none :: subdividePath a b (v :: vs)
    else some u :: subdividePath a b (v :: vs)

private lemma subdividePath_cons [DecidableEq V] (a b u : V) (vs : List V) :
    ∃ qt : List (Option V), subdividePath a b (u :: vs) = some u :: qt := by
  cases vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs' => dsimp only [subdividePath]; split_ifs <;> exact ⟨_, rfl⟩

private lemma mem_subdividePath_some_iff [DecidableEq V] {a b : V} :
    ∀ {P : List V} {w : V}, some w ∈ subdividePath a b P ↔ w ∈ P
  | [], _ => by simp [subdividePath]
  | [u], _ => by simp [subdividePath]
  | u :: v :: vs, w => by
    dsimp only [subdividePath]; split_ifs <;> simp [mem_subdividePath_some_iff]

private lemma mem_of_none_mem_subdividePath [DecidableEq V] {a b : V} :
    ∀ {P : List V}, (none : Option V) ∈ subdividePath a b P → a ∈ P
  | [], h => by simp [subdividePath] at h
  | [u], h => by simp [subdividePath] at h
  | u :: v :: vs, h => by
    dsimp only [subdividePath] at h
    split_ifs at h with heq
    · rw [heq.1]; exact List.mem_cons_self
    · simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact List.mem_cons_of_mem u (mem_of_none_mem_subdividePath h)

private lemma subdividePath_nodup [DecidableEq V] {a b : V} :
    ∀ {P : List V}, P.Nodup → (subdividePath a b P).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | u :: v :: vs, hnd => by
    have hu : u ∉ v :: vs := (List.nodup_cons.mp hnd).1
    have hrest := subdividePath_nodup (a := a) (b := b) hnd.of_cons
    dsimp only [subdividePath]
    split_ifs with heq
    · rw [List.nodup_cons]
      refine ⟨fun hm ↦ ?_, List.nodup_cons.mpr ⟨fun hnone ↦ ?_, hrest⟩⟩
      · simp only [List.mem_cons, reduceCtorEq, false_or, mem_subdividePath_some_iff] at hm
        exact hu (List.mem_cons.mpr hm)
      · exact hu (heq.1 ▸ mem_of_none_mem_subdividePath hnone)
    · rw [List.nodup_cons]
      exact ⟨fun hm ↦ hu (mem_subdividePath_some_iff.mp hm), hrest⟩

private lemma subdividePath_isChain [DecidableEq V] {D : Digraph V} {a b : V} :
    ∀ {P : List V}, P.IsChain D.Adj →
      (subdividePath a b P).IsChain (subdivideArcDigraph D a b).Adj
  | [], _ => List.isChain_nil
  | [u], _ => List.isChain_singleton (some u)
  | u :: v :: vs, hch => by
    rcases List.isChain_cons_cons.mp hch with ⟨huv, hrest⟩
    have ih : (subdividePath a b (v :: vs)).IsChain (subdivideArcDigraph D a b).Adj :=
      subdividePath_isChain hrest
    obtain ⟨qt, hqt⟩ := subdividePath_cons a b v vs
    dsimp only [subdividePath]
    split_ifs with heq
    · rw [hqt] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨heq.1, List.isChain_cons_cons.mpr ⟨heq.2, ih⟩⟩
    · rw [hqt] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨⟨huv, heq⟩, ih⟩

private lemma subdividePath_getLast? [DecidableEq V] {a b : V} :
    ∀ {P : List V}, (subdividePath a b P).getLast? = P.getLast?.map some
  | [] => rfl
  | [u] => rfl
  | u :: v :: vs => by
    obtain ⟨qt, hqt⟩ := subdividePath_cons a b v vs
    have ih := subdividePath_getLast? (a := a) (b := b) (P := v :: vs)
    rw [hqt] at ih
    dsimp only [subdividePath]
    by_cases hcond : u = a ∧ v = b
    · rw [ite_eq_left hcond, hqt, List.getLast?_cons_cons, List.getLast?_cons_cons, ih,
        List.getLast?_cons_cons]
    · rw [ite_eq_right hcond, hqt, List.getLast?_cons_cons, ih, List.getLast?_cons_cons]

private lemma mem_pathArcList_subdividePath_some_iff [DecidableEq V] {a b u v : V}
    (hne : ¬ (u = a ∧ v = b)) :
    ∀ {P : List V}, (some u, some v) ∈ pathArcList (subdividePath a b P) ↔ (u, v) ∈ pathArcList P
  | [] => by simp [subdividePath]
  | [_] => by simp [subdividePath]
  | x :: y :: ys => by
    obtain ⟨qt, hqt⟩ := subdividePath_cons a b y ys
    have ih := mem_pathArcList_subdividePath_some_iff (a := a) (b := b) hne (P := y :: ys)
    rw [hqt] at ih
    dsimp only [subdividePath]
    by_cases hcond : x = a ∧ y = b
    · rcases hcond with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, hqt, pathArcList_cons_cons, pathArcList_cons_cons,
        pathArcList_cons_cons]
      simp [ih, hne]
    · rw [ite_eq_right hcond, hqt, pathArcList_cons_cons, pathArcList_cons_cons]
      simp [ih]

private lemma mem_pathArcList_subdividePath_new_iff [DecidableEq V] {a b : V} :
    ∀ {P : List V},
      ((some a, none) ∈ pathArcList (subdividePath a b P) ↔ (a, b) ∈ pathArcList P) ∧
      ((none, some b) ∈ pathArcList (subdividePath a b P) ↔ (a, b) ∈ pathArcList P)
  | [] => by simp [subdividePath]
  | [_] => by simp [subdividePath]
  | x :: y :: ys => by
    obtain ⟨qt, hqt⟩ := subdividePath_cons a b y ys
    obtain ⟨ih1, ih2⟩ := mem_pathArcList_subdividePath_new_iff (a := a) (b := b) (P := y :: ys)
    rw [hqt] at ih1 ih2
    dsimp only [subdividePath]
    by_cases hcond : x = a ∧ y = b
    · rw [ite_eq_left hcond, hqt, pathArcList_cons_cons, pathArcList_cons_cons,
        pathArcList_cons_cons]
      simp [hcond]
    · rw [ite_eq_right hcond, hqt, pathArcList_cons_cons, pathArcList_cons_cons]
      have hne : (a, b) ≠ (x, y) := fun h ↦ hcond (Prod.mk.inj h.symm)
      simp [ih1, ih2, hne]

/-- Subdividing an arc `(a, b)` (`a ≠ t`) of an SP digraph `D` preserves `IsSPDigraph`
(Section 4.1, lines 1350–1360). -/
theorem IsSPDigraph.subdivideArc {D : Digraph V} {s t a b : V}
    (hsp : IsSPDigraph D s t) (hab : D.Adj a b) (ha : a ≠ t) :
    IsSPDigraph (subdivideArcDigraph D a b) (some s) (some t) := by
  classical
  have expandFromTo : ∀ {P : List V}, D.IsDirectedPathFromTo P s t →
      (subdivideArcDigraph D a b).IsDirectedPathFromTo (subdividePath a b P) (some s) (some t) := by
    intro P hP
    cases P with
    | nil => exact absurd rfl hP.1.ne_nil
    | cons u vs =>
      have hu : u = s := by simpa using hP.2.1
      obtain ⟨qt, hqt⟩ := subdividePath_cons a b u vs
      refine ⟨⟨by rw [hqt]; exact List.cons_ne_nil _ _, subdividePath_nodup hP.1.nodup,
        subdividePath_isChain hP.1.isChain⟩, ?_, ?_⟩
      · rw [hqt, hu]; rfl
      · rw [subdividePath_getLast?, hP.2.2]; rfl
  refine ⟨by simp [hsp.s_ne_t], ?_, ?_, ?_, ?_⟩
  · rintro (_ | v) hv
    · exact ⟨some b, rfl⟩
    · have hvt : v ≠ t := fun h ↦ hv (congrArg some h)
      by_cases hva : v = a
      · exact ⟨none, hva⟩
      · obtain ⟨w, hw⟩ := hsp.out_nonempty v hvt
        exact ⟨some w, hw, fun ⟨h1, _⟩ ↦ hva h1⟩
  · ext (_ | w)
    · simp [subdivideArcDigraph, ha.symm]
    · simp only [Digraph.mem_outNeighborSet_iff, subdivideArcDigraph,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hw
      have hmem : w ∈ D.outNeighborSet t := hw
      rw [hsp.out_terminal_empty] at hmem
      exact False.elim hmem
  · obtain ⟨P, hP⟩ := hsp.exists_st_path
    exact ⟨subdividePath a b P, expandFromTo hP⟩
  · rintro (_ | u) (_ | v) hadj
    · exact False.elim hadj
    · have hvb : v = b := hadj; subst hvb
      obtain ⟨P, hP, hmem⟩ := hsp.arc_on_st_path a v hab
      exact ⟨subdividePath a v P, expandFromTo hP,
        (mem_pathArcList_subdividePath_new_iff.2).mpr hmem⟩
    · have hua : u = a := hadj; subst hua
      obtain ⟨P, hP, hmem⟩ := hsp.arc_on_st_path u b hab
      exact ⟨subdividePath u b P, expandFromTo hP,
        (mem_pathArcList_subdividePath_new_iff.1).mpr hmem⟩
    · obtain ⟨P, hP, hmem⟩ := hsp.arc_on_st_path u v hadj.1
      exact ⟨subdividePath a b P, expandFromTo hP,
        (mem_pathArcList_subdividePath_some_iff hadj.2).mpr hmem⟩

/-- Arc cost vector on `subdivideArcDigraph D a b` obtained from `u : D.arcSet → ℝ` by assigning
`w₁` to `(some a, none)`, `w₂` to `(none, some b)`, and `u ⟨(x, y), h.1⟩` to every remaining arc
`(some x, some y)` (Section 4.1, lines 1350–1360). -/
def subdivideArcCost {D : Digraph V} {a b : V} (u : D.arcSet → ℝ) (w₁ w₂ : ℝ) :
    (subdivideArcDigraph D a b).arcSet → ℝ
  | ⟨(some x, some y), h⟩ => u ⟨(x, y), h.1⟩
  | ⟨(some _, none), _⟩ => w₁
  | ⟨(none, some _), _⟩ => w₂
  | ⟨(none, none), h⟩ => False.elim h

/-- **Bipartite subdivision step** (Section 4.1, lines 1350–1360): subdividing an arc `(a, b)`
whose endpoints belong to the same player (`isAlice a = isAlice b`) by a vertex `none` owned by
`!isAlice a` with positive split costs `w₁ + w₂ = u ⟨(a, b), hab⟩` preserves `IsSPDigraph`,
bipartite vertex ownership on both new arcs, positivity of all arc costs, and the total cost
`pathArcCost` of every directed `(s, t)`-path. -/
theorem subdivideSamePart [Fintype V] [DecidableEq V] {D : Digraph V} {s t a b : V}
    (hsp : IsSPDigraph D s t) (isAlice : V → Bool) (hab : D.Adj a b) (ha : a ≠ t)
    (hpart : isAlice a = isAlice b) (u : D.arcSet → ℝ) (hu : ∀ e, 0 < u e)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = u ⟨(a, b), hab⟩) :
    let isAlice' : Option V → Bool :=
      fun v ↦ match v with | some v' => isAlice v' | none => !isAlice a
    let u' := subdivideArcCost (D := D) (a := a) (b := b) u w₁ w₂
    IsSPDigraph (subdivideArcDigraph D a b) (some s) (some t) ∧
      isAlice' (some a) ≠ isAlice' none ∧ isAlice' none ≠ isAlice' (some b) ∧
      (∀ e, 0 < u' e) ∧
      (∀ P : List V, D.IsDirectedPathFromTo P s t →
        pathArcCost (subdivideArcDigraph D a b) u' (subdividePath a b P) =
          pathArcCost D u P) := by
  classical
  dsimp only
  refine ⟨hsp.subdivideArc hab ha, by cases isAlice a <;> simp,
    by rw [← hpart]; cases isAlice a <;> simp, ?_, ?_⟩
  · rintro ⟨⟨_ | x, _ | y⟩, h⟩
    · exact False.elim h
    · exact hw₂
    · exact hw₁
    · exact hu ⟨(x, y), h.1⟩
  · intro P _
    set D' := subdivideArcDigraph D a b
    let _ : Fintype ↥D.arcSet := Subtype.fintype _
    let _ : Fintype ↥D'.arcSet := Subtype.fintype _
    rw [pathArcCost_eq_sum, pathArcCost_eq_sum]
    let e₀ : D.arcSet := ⟨(a, b), hab⟩
    let e₁ : D'.arcSet := ⟨(some a, none), rfl⟩
    let e₂ : D'.arcSet := ⟨(none, some b), rfl⟩
    have he12 : e₂ ∈ (Finset.univ.erase e₁ : Finset D'.arcSet) :=
      Finset.mem_erase.mpr
        ⟨fun h ↦ by simpa [e₁, e₂] using congrArg Subtype.val h, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁), ← Finset.add_sum_erase _ _ he12,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), ← add_assoc]
    congr 1
    · simp only [subdivideArcCost, pathSupportVec_apply, mem_pathArcFinset_iff, e₀, e₁, e₂,
        mem_pathArcList_subdividePath_new_iff]
      by_cases hm : (a, b) ∈ pathArcList P <;> simp [hm, hw]
    · symm
      refine Finset.sum_bij (fun e he ↦ ⟨(some e.1.1, some e.1.2),
        ⟨e.2, fun ⟨h1, h2⟩ ↦ (Finset.mem_erase.mp he).1 (Subtype.ext (Prod.ext h1 h2))⟩⟩)
        (fun e _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by simpa [e₂] using congrArg Subtype.val h,
          Finset.mem_erase.mpr ⟨fun h ↦ by simpa [e₁] using congrArg Subtype.val h,
            Finset.mem_univ _⟩⟩)
        (fun e₁' _ e₂' _ heq ↦ by
          have hp := congrArg Subtype.val heq
          exact Subtype.ext (Prod.ext (Option.some.inj (congrArg Prod.fst hp))
            (Option.some.inj (congrArg Prod.snd hp))))
        (fun e' he' ↦ by
          rcases e' with ⟨⟨_ | x, _ | y⟩, h⟩
          · exact False.elim h
          · have hy : y = b := h; subst hy; exact absurd rfl (Finset.mem_erase.mp he').1
          · have hx : x = a := h; subst hx
            exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
          · refine ⟨⟨(x, y), h.1⟩, Finset.mem_erase.mpr ⟨fun heq ↦ h.2 ?_, Finset.mem_univ _⟩, rfl⟩
            exact Prod.mk.inj (congrArg Subtype.val heq))
        (fun e he ↦ by
          have hne : ¬ (e.1.1 = a ∧ e.1.2 = b) := fun ⟨h1, h2⟩ ↦
            (Finset.mem_erase.mp he).1 (Subtype.ext (Prod.ext h1 h2))
          simp only [subdivideArcCost, pathSupportVec_apply, mem_pathArcFinset_iff,
            mem_pathArcList_subdividePath_some_iff hne])

end SPDigraphs

/-! ### Subsection 4.1–4.2: Two-Person & $n$-Person SP Games, Proposition 2, and Theorem 3 -/

section ShortestPathGames

variable {V : Type*}

/-- A finite two-person shortest-path (SP) game structure `(G, s, t, V_A, V_B)` with non-empty
player position sets `V_A, V_B` partitioning `V \ {t}` (Section 4.1, lines 1308–1311). -/
structure TwoPlayerSPGame (V : Type*) where
  /-- Underlying SP digraph. -/
  digraph : Digraph V
  /-- Initial vertex `s`. -/
  s : V
  /-- Terminal sink vertex `t`. -/
  t : V
  /-- SP digraph conditions `(j)`, `(jj)`, `(jjj)`. -/
  isSP : IsSPDigraph digraph s t
  /-- Player ownership (`true` for Alice `V_A`, `false` for Bob `V_B`). -/
  isAlice : V → Bool
  /-- Alice controls at least one non-terminal vertex. -/
  nonempty_A : ∃ v : V, v ≠ t ∧ isAlice v = true
  /-- Bob controls at least one non-terminal vertex. -/
  nonempty_B : ∃ v : V, v ≠ t ∧ isAlice v = false

/-- Stationary strategy of Alice in `G`, assigning an outgoing arc to each `v ∈ V_A`. -/
abbrev AliceSPStrategy (G : TwoPlayerSPGame V) :=
  ∀ v : {v : V // v ≠ G.t ∧ G.isAlice v = true}, G.digraph.outNeighborSet v.1

/-- Stationary strategy of Bob in `G`, assigning an outgoing arc to each `v ∈ V_B`. -/
abbrev BobSPStrategy (G : TwoPlayerSPGame V) :=
  ∀ v : {v : V // v ≠ G.t ∧ G.isAlice v = false}, G.digraph.outNeighborSet v.1

/-- One-step transition `V → V` induced by `(x, y)` (fixing `G.t`). -/
def TwoPlayerSPGame.step [DecidableEq V] (G : TwoPlayerSPGame V) (x : AliceSPStrategy G)
    (y : BobSPStrategy G) (v : V) : V :=
  if ht : v = G.t then G.t
  else if ha : G.isAlice v = true then (x ⟨v, ht, ha⟩).1
  else (y ⟨v, ht, Bool.eq_false_iff.mpr ha⟩).1

/-- Evaluation of `TwoPlayerSPGame.step` at an Alice vertex `v ≠ G.t`. -/
@[simp] theorem TwoPlayerSPGame.step_of_isAlice [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) {v : V} (ht : v ≠ G.t)
    (ha : G.isAlice v = true) :
    G.step x y v = (x ⟨v, ht, ha⟩).1 := by
  dsimp only [TwoPlayerSPGame.step]
  rw [dite_eq_right (fun h ↦ ht h), dite_eq_left ha]

/-- Evaluation of `TwoPlayerSPGame.step` at a Bob vertex `v ≠ G.t`. -/
@[simp] theorem TwoPlayerSPGame.step_of_not_isAlice [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) {v : V} (ht : v ≠ G.t)
    (ha : G.isAlice v ≠ true) :
    G.step x y v = (y ⟨v, ht, Bool.eq_false_iff.mpr ha⟩).1 := by
  dsimp only [TwoPlayerSPGame.step]
  rw [dite_eq_right (fun h ↦ ht h), dite_eq_right ha]

@[simp] theorem TwoPlayerSPGame.step_terminal [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) :
    G.step x y G.t = G.t := by
  dsimp only [TwoPlayerSPGame.step]
  simp

theorem TwoPlayerSPGame.adj_step [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) {v : V} (hv : v ≠ G.t) :
    G.digraph.Adj v (G.step x y v) := by
  dsimp only [TwoPlayerSPGame.step]
  rw [dite_eq_right (fun h ↦ hv h)]
  split_ifs with ha
  · exact (x ⟨v, hv, ha⟩).2
  · exact (y ⟨v, hv, Bool.eq_false_iff.mpr ha⟩).2

/-- Position reached after `k` steps from `G.s` under `(x, y)`. -/
def TwoPlayerSPGame.play [DecidableEq V] (G : TwoPlayerSPGame V) (x : AliceSPStrategy G)
    (y : BobSPStrategy G) (k : ℕ) : V :=
  (G.step x y)^[k] G.s

/-- Definitional unfolding of `TwoPlayerSPGame.play`. -/
theorem TwoPlayerSPGame.play_def [DecidableEq V] (G : TwoPlayerSPGame V) (x : AliceSPStrategy G)
    (y : BobSPStrategy G) (k : ℕ) :
    G.play x y k = (G.step x y)^[k] G.s :=
  rfl

@[simp] theorem TwoPlayerSPGame.play_zero [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) :
    G.play x y 0 = G.s := rfl

@[simp] theorem TwoPlayerSPGame.play_succ [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) (k : ℕ) :
    G.play x y (k + 1) = G.step x y (G.play x y k) :=
  Function.iterate_succ_apply' _ _ _

/-- Two-person SP game form `g : X × Y → Option (List V)`, returning `some P` when the play
terminates at `G.t` along the simple directed `(s, t)`-path `P`, and `none` (`c`) when the play
cycles without reaching `G.t` (Section 4.1–4.2, lines 1396–1441). -/
noncomputable def spGameForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) : Option (List V) := by
  classical
  exact if h : ∃ k ≤ Fintype.card V, G.play x y k = G.t then
    some ((List.range (Nat.find h + 1)).map (G.play x y))
  else none

/-- Cyclic outcome characterization: `spGameForm G x y = none` iff no play step `≤ Fintype.card V`
reaches `G.t`. -/
theorem spGameForm_eq_none_iff [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) :
    spGameForm G x y = none ↔ ¬ ∃ k ≤ Fintype.card V, G.play x y k = G.t := by
  classical
  dsimp only [spGameForm]
  split_ifs with h
  · exact ⟨fun hnone ↦ (by cases hnone), fun hno ↦ (hno h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- When `spGameForm G x y = some P`, `P` is given by `List.range (m + 1)` mapped by `G.play x y`
for the minimal hitting step `m ≤ Fintype.card V` with `G.play x y m = G.t`. -/
theorem exists_min_hit_of_spGameForm_eq_some [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    {x : AliceSPStrategy G} {y : BobSPStrategy G} {P : List V}
    (hsp : spGameForm G x y = some P) :
    ∃ m ≤ Fintype.card V, G.play x y m = G.t ∧
      (∀ i < m, G.play x y i ≠ G.t) ∧
      (List.range (m + 1)).map (G.play x y) = P := by
  classical
  dsimp only [spGameForm] at hsp
  split_ifs at hsp with hex
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hit ↦ ?_,
    Option.some.inj hsp⟩
  exact Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, hit⟩

private lemma play_chain_range [DecidableEq V] (G : TwoPlayerSPGame V) (x : AliceSPStrategy G)
    (y : BobSPStrategy G) (m : ℕ) (hnot : ∀ i < m, G.play x y i ≠ G.t) :
    ((List.range (m + 1)).map (G.play x y)).IsChain G.digraph.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [show i + 1 = i + 1 from rfl, TwoPlayerSPGame.play_succ]
  exact G.adj_step x y (hnot i (by omega))

private lemma play_nodup_range [DecidableEq V] (G : TwoPlayerSPGame V) (x : AliceSPStrategy G)
    (y : BobSPStrategy G) (m : ℕ) (hnot : ∀ i < m, G.play x y i ≠ G.t)
    (hm : G.play x y m = G.t) :
    ((List.range (m + 1)).map (G.play x y)).Nodup := by
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hij ↦ ?_
  rw [List.mem_range] at hi hj
  by_contra hne
  wlog hlt : i < j with H
  · exact H G x y m hnot hm j hj i hi hij.symm (Ne.symm hne) (by omega)
  have hper : ∀ r : ℕ, G.play x y (i + r * (j - i)) = G.play x y i := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have heq : i + (r + 1) * (j - i) = (j - i) + (i + r * (j - i)) := by ring
      dsimp only [TwoPlayerSPGame.play] at ih ⊢
      rw [heq, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hlt.le]
      exact hij.symm
  have hge : ∀ k ≥ i, G.play x y k ≠ G.t := by
    intro k hki hkt
    let r := (k - i) + 1
    have hle : k ≤ i + r * (j - i) := by
      have : r ≤ r * (j - i) := Nat.le_mul_of_pos_right r (by omega)
      omega
    have hfix : ∀ d : ℕ, G.play x y (k + d) = G.t := by
      intro d; induction d with
      | zero => simpa using hkt
      | succ d ihd => rw [← Nat.add_assoc, TwoPlayerSPGame.play_succ, ihd, G.step_terminal]
    have hcontra := hfix (i + r * (j - i) - k)
    rw [Nat.add_sub_cancel' hle, hper] at hcontra
    exact hnot i (by omega) hcontra
  exact hge m (by omega) hm

private lemma pathArcList_range_iterate (f : V → V) (s : V) :
    ∀ m : ℕ, ∀ p ∈ pathArcList ((List.range (m + 1)).map (fun k ↦ f^[k] s)), f p.1 = p.2
  | 0, _, hp => by simp [List.range_one] at hp
  | m + 1, p, hp => by
    have hsplit : (List.range (m + 2)).map (fun k ↦ f^[k] s) =
        s :: f s :: ((List.range m).map fun i ↦ f^[i + 2] s) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ_eq_map,
        List.map_cons, List.map_map]; rfl
    have htail : f s :: ((List.range m).map fun i ↦ f^[i + 2] s) =
        ((List.range (m + 1)).map (fun k ↦ f^[k] s)).map f := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      simp only [Function.iterate_zero, id_eq, Function.comp_def, Function.iterate_succ_apply']
    rw [hsplit, pathArcList_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rfl
    · rw [htail] at hp'
      have hmap : ∀ {L : List V} {q : V × V}, q ∈ pathArcList (L.map f) →
          ∃ r ∈ pathArcList L, q = (f r.1, f r.2) := by
        intro L; induction L with
        | nil => intro _ h; simp at h
        | cons a as ihL =>
          intro q h; cases as with
          | nil => simp at h
          | cons b bs =>
            rw [List.map_cons, List.map_cons, pathArcList_cons_cons, List.mem_cons] at h
            rcases h with rfl | h'
            · exact ⟨(a, b), List.mem_cons_self, rfl⟩
            · obtain ⟨r, hr, rfl⟩ := ihL h'; exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hmap hp'
      rw [pathArcList_range_iterate f s m r hr]

private lemma follow_path_reaches_last_gen (f : V → V) :
    ∀ {P : List V} {u v : V}, P.Nodup → (∀ p ∈ pathArcList P, f p.1 = p.2) →
      P.head? = some u → P.getLast? = some v → f^[P.length - 1] u = v
  | [], _, _, _, _, h, _ => by simp at h
  | [a], u₀, v₀, _, _, hu, hv => by
    have ha : a = u₀ := by simpa using hu
    have hv' : a = v₀ := by simpa using hv
    simp [ha.symm.trans hv']
  | a :: b :: bs, u₀, v₀, hnd, hfollow, hu, hv => by
    have ha : a = u₀ := by simpa using hu
    subst ha
    have hab : f a = b := hfollow (a, b) List.mem_cons_self
    have ih := follow_path_reaches_last_gen f hnd.of_cons
      (fun p hp ↦ hfollow p (List.mem_cons_of_mem _ hp)) rfl
      (by simpa [List.getLast?_cons_cons] using hv)
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply, hab]
    exact ih

private lemma getElem_pair_mem_pathArcList : ∀ {L : List V} (i : ℕ) (hi : i + 1 < L.length),
    (L[i]'(by omega), L[i + 1]'hi) ∈ pathArcList L
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | _ :: _ :: _, 0, _ => List.mem_cons_self
  | _ :: b :: bs, i + 1, hi =>
    List.mem_cons_of_mem _ (getElem_pair_mem_pathArcList (L := b :: bs) i (by simp at hi ⊢; omega))

private lemma range_iterate_eq_of_follow [Fintype V] [DecidableEq V] (f : V → V) {s t : V}
    {P : List V} (hne : P ≠ []) (hnd : P.Nodup) (hhead : P.head? = some s)
    (hlast : P.getLast? = some t) (hfollow : ∀ p ∈ pathArcList P, f p.1 = p.2) :
    (∃ k ≤ Fintype.card V, f^[k] s = t) ∧
      ∀ (hex : ∃ k ≤ Fintype.card V, f^[k] s = t),
        (List.range (Nat.find hex + 1)).map (fun k ↦ f^[k] s) = P := by
  have hreach : f^[P.length - 1] s = t := follow_path_reaches_last_gen f hnd hfollow hhead hlast
  have hlen_pos : 1 ≤ P.length := List.length_pos_iff.mpr hne
  have hlen_le : P.length ≤ Fintype.card V := hnd.length_le_card
  refine ⟨⟨P.length - 1, by omega, hreach⟩, fun hex ↦ ?_⟩
  set m := Nat.find hex
  have hm_t : f^[m] s = t := (Nat.find_spec hex).2
  have hm_le : m ≤ P.length - 1 := Nat.find_min' hex ⟨by omega, hreach⟩
  have hP_play : ∀ (i : ℕ) (hi : i < P.length), f^[i] s = P[i] := by
    intro i; induction i with
    | zero =>
      intro hi; cases P with
      | nil => simp at hi
      | cons a as => simpa using hhead.symm
    | succ i ihi =>
      intro hi
      rw [Function.iterate_succ_apply', ihi (by omega)]
      exact hfollow _ (getElem_pair_mem_pathArcList i hi)
  have hm_eq : m = P.length - 1 := by
    by_contra hne_m
    have hlt : m < P.length - 1 := by omega
    have h1 : t = P[m]'(by omega) := hm_t.symm.trans (hP_play m (by omega))
    have h2 : P[P.length - 1]'(by omega) = t := by
      rw [List.getLast?_eq_getElem?, getElem?_pos P (P.length - 1) (by omega),
        Option.some.injEq] at hlast
      exact hlast
    have heq_idx := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨m, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩) (h1.symm.trans h2.symm)
    have := congrArg Fin.val heq_idx; dsimp at this; omega
  rw [hm_eq]
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hP_play i hi₂

/-- **Path realization characterization** (Section 4.1–4.2, lines 1448–1468): `spGameForm G x y =
some P` if and only if `P` is a directed `(s, t)`-path in `G.digraph` and `(x, y)` follows every
arc of `P`. -/
theorem spGameForm_eq_some_iff [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) (P : List V) :
    spGameForm G x y = some P ↔
      G.digraph.IsDirectedPathFromTo P G.s G.t ∧ ∀ p ∈ pathArcList P, G.step x y p.1 = p.2 := by
  classical
  constructor
  · intro hsp
    dsimp only [spGameForm] at hsp
    split_ifs at hsp with hex
    injection hsp with hP_eq
    subst hP_eq
    set m := Nat.find hex
    have hm_t : G.play x y m = G.t := (Nat.find_spec hex).2
    have hm_min : ∀ i < m, G.play x y i ≠ G.t := fun i hi hit ↦
      Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, hit⟩
    refine ⟨⟨⟨by simp [List.range_succ_eq_map], play_nodup_range G x y m hm_min hm_t,
        play_chain_range G x y m hm_min⟩,
      by rw [List.range_succ_eq_map, List.map_cons]; rfl, ?_⟩,
      pathArcList_range_iterate (G.step x y) G.s m⟩
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_range, lt_add_iff_pos_right, Nat.lt_one_iff, pos_of_gt,
      Option.map_some, Option.some.injEq]
    exact hm_t
  · rintro ⟨hP, hfollow⟩
    obtain ⟨hex, hmap⟩ :=
      range_iterate_eq_of_follow (G.step x y) hP.1.ne_nil hP.1.nodup hP.2.1 hP.2.2 hfollow
    dsimp only [spGameForm]
    split_ifs with h
    · exact congrArg some (hmap h)
    · exact (h hex).elim

/-- Two-person SP $v^+$-form `g^+_v : X × Y → WithTop (Fin m → ℝ)` induced by `G`, mapping
terminal `(s, t)`-paths `P` to their arc-support vectors `w_p` and cyclic plays `c` to `⊤`
(Section 4.2, lines 1475–1484). -/
noncomputable def spVecForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] (x : AliceSPStrategy G) (y : BobSPStrategy G) :
    WithTop (Fin (Fintype.card ↥G.digraph.arcSet) → ℝ) :=
  match spGameForm G x y with
  | some P => ↑(pathSupportVec G.digraph P ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm)
  | none => ⊤

/-- Evaluation of `spVecForm` in terms of `spGameForm`. -/
@[simp, grind =]
theorem spVecForm_apply [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] (x : AliceSPStrategy G) (y : BobSPStrategy G) :
    spVecForm G x y =
      match spGameForm G x y with
      | some P => ↑(pathSupportVec G.digraph P ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm)
      | none => ⊤ := rfl

/-- Every two-person SP $v^+$-form is a genuine $v^+$-form (`IsVPlusForm`) (lines 1475–1484). -/
theorem isVPlusForm_spVecForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] :
    IsVPlusForm (spVecForm G) := by
  intro x y w hw
  dsimp only [spVecForm] at hw
  cases hsp : spGameForm G x y with
  | none => rw [hsp] at hw; simp at hw
  | some P =>
    rw [hsp] at hw
    have hw_eq := WithTop.coe_injective hw
    subst hw_eq
    have hP := ((spGameForm_eq_some_iff G x y P).mp hsp).1
    refine ⟨fun i ↦ pathSupportVec_nonneg G.digraph P _, ?_⟩
    obtain ⟨e, he⟩ := exists_pathSupportVec_pos hP G.isSP.s_ne_t
    refine ⟨Fintype.equivFin ↥G.digraph.arcSet e, ?_⟩
    simpa [Function.comp_apply] using he

/-- Residual digraph `G.restrictAlice x` obtained by keeping only `x v` at each `v ∈ V_A`
(Section 4.1, lines 1313–1316). -/
def TwoPlayerSPGame.restrictAlice [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) : Digraph V where
  Adj u v := if ht : u = G.t then False else if ha : G.isAlice u = true then (x ⟨u, ht, ha⟩).1 = v
    else G.digraph.Adj u v

@[simp] theorem TwoPlayerSPGame.restrictAlice_adj_iff [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (u v : V) :
    (G.restrictAlice x).Adj u v ↔
      if ht : u = G.t then False else if ha : G.isAlice u = true then (x ⟨u, ht, ha⟩).1 = v
      else G.digraph.Adj u v := Iff.rfl

/-- Residual digraph `G.restrictBob y` obtained by keeping only `y v` at each `v ∈ V_B`
(Section 4.1, line 1321). -/
def TwoPlayerSPGame.restrictBob [DecidableEq V] (G : TwoPlayerSPGame V)
    (y : BobSPStrategy G) : Digraph V where
  Adj u v := if ht : u = G.t then False else if ha : G.isAlice u = true then G.digraph.Adj u v
    else (y ⟨u, ht, Bool.eq_false_iff.mpr ha⟩).1 = v

@[simp] theorem TwoPlayerSPGame.restrictBob_adj_iff [DecidableEq V] (G : TwoPlayerSPGame V)
    (y : BobSPStrategy G) (u v : V) :
    (G.restrictBob y).Adj u v ↔
      if ht : u = G.t then False else if ha : G.isAlice u = true then G.digraph.Adj u v
      else (y ⟨u, ht, Bool.eq_false_iff.mpr ha⟩).1 = v := Iff.rfl

/-- `P` is a `uB`-shortest directed `(s, t)`-path in the residual digraph `G.restrictAlice x`
(Section 4.1, lines 1317–1320). -/
def IsAliceResidualSP [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uB : G.digraph.arcSet → ℝ) (x : AliceSPStrategy G) (P : List V) : Prop :=
  (G.restrictAlice x).IsDirectedPathFromTo P G.s G.t ∧
    ∀ Q : List V, (G.restrictAlice x).IsDirectedPathFromTo Q G.s G.t →
      pathArcCost G.digraph uB P ≤ pathArcCost G.digraph uB Q

/-- `P` is a `uA`-shortest directed `(s, t)`-path in the residual digraph `G.restrictBob y`
(Section 4.1, lines 1321–1322). -/
def IsBobResidualSP [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uA : G.digraph.arcSet → ℝ) (y : BobSPStrategy G) (P : List V) : Prop :=
  (G.restrictBob y).IsDirectedPathFromTo P G.s G.t ∧
    ∀ Q : List V, (G.restrictBob y).IsDirectedPathFromTo Q G.s G.t →
      pathArcCost G.digraph uA P ≤ pathArcCost G.digraph uA Q

/-- Set of directed `(s, t)`-paths chosen by Alice's residual shortest-path rule under `uB`
(Section 4.1, lines 1317–1326). -/
def AliceSPBestPaths [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uB : G.digraph.arcSet → ℝ) : Set (List V) :=
  {P : List V | ∃ x : AliceSPStrategy G, IsAliceResidualSP G uB x P}

/-- Set of directed `(s, t)`-paths chosen by Bob's residual shortest-path rule under `uA`
(Section 4.1, lines 1321–1326). -/
def BobSPBestPaths [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uA : G.digraph.arcSet → ℝ) : Set (List V) :=
  {P : List V | ∃ y : BobSPStrategy G, IsBobResidualSP G uA y P}

/-- **Bi-Shortest Path (Bi-SP) Conjecture** (Section 4.1, lines 1324–1326): for every finite
two-person SP game `G` and strictly positive edge cost vectors `uA, uB`, the sets of Alice's and
Bob's residual shortest `(s, t)`-paths share a common directed `(s, t)`-path. -/
def BiShortestPathConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
      (AliceSPBestPaths G uB ∩ BobSPBestPaths G uA).Nonempty

/-- Symbolic-outcome-augmented best-response path set of Alice in `Option (List V)`, including
`none` (`c`) whenever some strategy `x` leaves no `(s, t)`-path (Section 4.1, lines 1338–1346). -/
def AliceSPBestOutcomes [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uB : G.digraph.arcSet → ℝ) : Set (Option (List V)) :=
  {o : Option (List V) |
    (∃ P : List V, o = some P ∧ P ∈ AliceSPBestPaths G uB) ∨
    (o = none ∧ ∃ x : AliceSPStrategy G,
      ∀ P : List V, ¬ (G.restrictAlice x).IsDirectedPathFromTo P G.s G.t)}

/-- Symbolic-outcome-augmented best-response path set of Bob in `Option (List V)`
(Section 4.1, lines 1338–1346). -/
def BobSPBestOutcomes [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uA : G.digraph.arcSet → ℝ) : Set (Option (List V)) :=
  {o : Option (List V) |
    (∃ P : List V, o = some P ∧ P ∈ BobSPBestPaths G uA) ∨
    (o = none ∧ ∃ y : BobSPStrategy G,
      ∀ P : List V, ¬ (G.restrictBob y).IsDirectedPathFromTo P G.s G.t)}

/-- **Weak Bi-Shortest Path Conjecture** (Section 4.1, lines 1342–1346): for every finite
two-person SP game `G` and strictly positive edge cost vectors `uA, uB`, the `c`-augmented best
outcome sets `AliceSPBestOutcomes G uB` and `BobSPBestOutcomes G uA` intersect. -/
def WeakBiShortestPathConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
      (AliceSPBestOutcomes G uB ∩ BobSPBestOutcomes G uA).Nonempty

variable {V : Type*} {n : ℕ}

/-- Finite `$n$-person` shortest-path (SP) game with players `Fin n` (`2 ≤ n`) partitioning
`V \ {t}` into non-empty position sets `V_i` (Section 4.2, lines 1364–1380). -/
structure NPersonSPGame (V : Type*) (n : ℕ) where
  /-- At least two players. -/
  two_le_n : 2 ≤ n
  /-- Underlying SP digraph. -/
  digraph : Digraph V
  /-- Initial vertex `s`. -/
  s : V
  /-- Terminal vertex `t`. -/
  t : V
  /-- SP digraph conditions `(j)`, `(jj)`, `(jjj)`. -/
  isSP : IsSPDigraph digraph s t
  /-- Partition `V \ {t} = V_0 ∪ ... ∪ V_{n-1}` assigning each non-terminal vertex to a player. -/
  owner : V → Fin n
  /-- Every player controls at least one non-terminal position. -/
  nonempty_part : ∀ i : Fin n, ∃ v : V, v ≠ t ∧ owner v = i

/-- Stationary strategy of player `i : Fin n` in `G` (Section 4.2, lines 1385–1389). -/
abbrev NPersonSPStrategy (G : NPersonSPGame V n) (i : Fin n) :=
  ∀ v : {v : V // v ≠ G.t ∧ G.owner v = i}, G.digraph.outNeighborSet v.1

/-- Strategy profile `z = (z_1, ..., z_n)` in `G` (Section 4.2, lines 1390–1391). -/
abbrev NPersonSPProfile (G : NPersonSPGame V n) :=
  ∀ i : Fin n, NPersonSPStrategy G i

/-- One-step transition `V → V` induced by strategy profile `z` in `G`. -/
def NPersonSPGame.step [DecidableEq V] (G : NPersonSPGame V n) (z : NPersonSPProfile G)
    (v : V) : V :=
  if ht : v = G.t then G.t else (z (G.owner v) ⟨v, ht, rfl⟩).1

/-- Position reached after `k` steps from `G.s` under strategy profile `z` (lines 1392–1395). -/
def NPersonSPGame.play [DecidableEq V] (G : NPersonSPGame V n) (z : NPersonSPProfile G)
    (k : ℕ) : V :=
  (G.step z)^[k] G.s

/-- `$n$-person` SP game form `g : Z → Option (List V)` mapping strategy profiles `z` to their
realized `(s, t)`-path `some P` or cyclic outcome `none` (`c`) (Section 4.2, lines 1433–1441). -/
noncomputable def nPersonSPGameForm [Fintype V] [DecidableEq V] (G : NPersonSPGame V n)
    (z : NPersonSPProfile G) : Option (List V) := by
  classical
  exact if h : ∃ k ≤ Fintype.card V, G.play z k = G.t then
    some ((List.range (Nat.find h + 1)).map (G.play z))
  else none

/-- Effective cost `r^i(p(z)) ∈ WithTop ℝ` of player `i` in `G` under local cost vector
`u : Fin n → G.digraph.arcSet → ℝ` (Section 4.2, lines 1404–1424). -/
noncomputable def nPersonSPCost [Fintype V] [DecidableEq V] (G : NPersonSPGame V n)
    (u : Fin n → G.digraph.arcSet → ℝ) (i : Fin n) (z : NPersonSPProfile G) : WithTop ℝ :=
  match nPersonSPGameForm G z with
  | some P => ↑(pathArcCost G.digraph (u i) P)
  | none => ⊤

/-- Inner-product identity `r^i(p) = (u^i, w_p)` for terminal plays `p` (lines 1417–1424). -/
theorem nPersonSPCost_eq_some [Fintype V] [DecidableEq V] (G : NPersonSPGame V n)
    (u : Fin n → G.digraph.arcSet → ℝ) (i : Fin n)
    {z : NPersonSPProfile G} {P : List V} (hz : nPersonSPGameForm G z = some P) :
    nPersonSPCost G u i z = ↑(pathArcCost G.digraph (u i) P) := by
  dsimp only [nPersonSPCost]
  rw [hz]

/-- Pure stationary Nash equilibrium in an `$n$-person` SP game (minimizers; lines 1426–1428). -/
def IsNPersonSPNashEquilibrium [Fintype V] [DecidableEq V] (G : NPersonSPGame V n)
    (u : Fin n → G.digraph.arcSet → ℝ) (z : NPersonSPProfile G) : Prop :=
  ∀ (i : Fin n) (zi' : NPersonSPStrategy G i),
    nPersonSPCost G u i z ≤ nPersonSPCost G u i (Function.update z i zi')

/-- `$n$-person` SP game form `G` is **Nash-solvable** if every positive local cost assignment
admits a pure stationary Nash equilibrium (Section 4.2, lines 1426–1428). -/
def IsNashSolvableNPersonSP [Fintype V] [DecidableEq V] (G : NPersonSPGame V n) : Prop :=
  ∀ u : Fin n → G.digraph.arcSet → ℝ, (∀ i e, 0 < u i e) →
    ∃ z : NPersonSPProfile G, IsNPersonSPNashEquilibrium G u z

/-- **Proposition 2** (Section 4.2, lines 1443–1468): every `$n$-person` SP game form `g` is
weakly rectangular — every directed `(s, t)`-path `P` fills a Cartesian box
`g⁻¹(P) = Z*_0 × ... × Z*_{n-1} ⊆ Z`. -/
theorem isWeaklyRectangular_nPersonSPGameForm [Fintype V] [DecidableEq V]
    (G : NPersonSPGame V n) {P : List V} (hP : G.digraph.IsDirectedPathFromTo P G.s G.t) :
    ∃ Zstar : ∀ i : Fin n, Set (NPersonSPStrategy G i),
      ∀ z : NPersonSPProfile G, nPersonSPGameForm G z = some P ↔ ∀ i : Fin n, z i ∈ Zstar i := by
  classical
  refine ⟨fun i ↦ {zi : NPersonSPStrategy G i |
      ∀ p ∈ pathArcList P, (hp1 : p.1 ≠ G.t) → (hown : G.owner p.1 = i) →
        (zi ⟨p.1, hp1, hown⟩).1 = p.2}, fun z ↦ ?_⟩
  constructor
  · intro hz i p hp hp1 hown
    dsimp only [nPersonSPGameForm] at hz
    split_ifs at hz with hex
    injection hz with hP_eq
    have harc : G.step z p.1 = p.2 :=
      pathArcList_range_iterate (G.step z) G.s (Nat.find hex) p (hP_eq ▸ hp)
    dsimp only [NPersonSPGame.step] at harc
    rw [dite_eq_right (fun h ↦ hp1 h)] at harc
    subst hown
    exact harc
  · intro hbox
    have hfollow : ∀ p ∈ pathArcList P, G.step z p.1 = p.2 := by
      intro p hp
      have hp1 : p.1 ≠ G.t := by
        intro hpt
        have hadj : G.digraph.Adj p.1 p.2 := mem_pathArcList_adj hP.1 hp
        rw [hpt] at hadj
        have hmem : p.2 ∈ G.digraph.outNeighborSet G.t := hadj
        rw [G.isSP.out_terminal_empty] at hmem; exact hmem
      dsimp only [NPersonSPGame.step]
      rw [dite_eq_right (fun h ↦ hp1 h)]
      exact hbox (G.owner p.1) p hp hp1 rfl
    obtain ⟨hex, hmap⟩ :=
      range_iterate_eq_of_follow (G.step z) hP.1.ne_nil hP.1.nodup hP.2.1 hP.2.2 hfollow
    dsimp only [nPersonSPGameForm]
    split_ifs with h
    · exact congrArg some (hmap h)
    · exact (h hex).elim

/-- **Proposition 2 (for two-person SP $v^+$-forms)** (Section 4.2, lines 1482–1484): every
two-person SP $v^+$-form `spVecForm G` is weakly rectangular (`IsWeaklyRectangularVPlus`). -/
theorem isWeaklyRectangularVPlus_spVecForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] :
    IsWeaklyRectangularVPlus (spVecForm G) := by
  intro w
  rw [fillsBox_iff_corner]
  intro x₁ x₂ y₁ y₂ h₁ h₂
  dsimp only [spVecForm] at h₁ h₂ ⊢
  cases hsp₁ : spGameForm G x₁ y₁ with
  | none => rw [hsp₁] at h₁; simp at h₁
  | some P₁ =>
    cases hsp₂ : spGameForm G x₂ y₂ with
    | none => rw [hsp₂] at h₂; simp at h₂
    | some P₂ =>
      rw [hsp₁] at h₁
      rw [hsp₂] at h₂
      have hw₁ := WithTop.coe_injective h₁
      have hw₂ := WithTop.coe_injective h₂
      have harc_eq : pathArcFinset P₁ = pathArcFinset P₂ := by
        ext ⟨u, v⟩
        by_cases hadj : G.digraph.Adj u v
        · have hcoord := congrFun (hw₁.trans hw₂.symm)
            (Fintype.equivFin ↥G.digraph.arcSet ⟨(u, v), hadj⟩)
          simp only [Function.comp_apply, Equiv.symm_apply_apply, pathSupportVec_apply] at hcoord
          by_cases hp1 : (u, v) ∈ pathArcFinset P₁ <;>
            by_cases hp2 : (u, v) ∈ pathArcFinset P₂ <;> simp [hp1, hp2] at hcoord
          · exact iff_of_true hp1 hp2
          · exact iff_of_false hp1 hp2
        · have hP₁ := ((spGameForm_eq_some_iff G x₁ y₁ P₁).mp hsp₁).1.1
          have hP₂ := ((spGameForm_eq_some_iff G x₂ y₂ P₂).mp hsp₂).1.1
          exact iff_of_false (fun hm ↦ hadj (mem_pathArcList_adj hP₁ (mem_pathArcFinset_iff.mp hm)))
            (fun hm ↦ hadj (mem_pathArcList_adj hP₂ (mem_pathArcFinset_iff.mp hm)))
      obtain ⟨hP₁, hf₁⟩ := (spGameForm_eq_some_iff G x₁ y₁ P₁).mp hsp₁
      have hfollow₁₂ : ∀ p ∈ pathArcList P₁, G.step x₁ y₂ p.1 = p.2 := by
        intro p hp
        have hp1 : p.1 ≠ G.t := by
          intro hpt
          have hadj := mem_pathArcList_adj hP₁.1 hp
          rw [hpt] at hadj
          have hemp := G.isSP.out_terminal_empty
          have hmem : p.2 ∈ G.digraph.outNeighborSet G.t := hadj
          rw [hemp] at hmem; exact hmem
        dsimp only [TwoPlayerSPGame.step]
        split_ifs with hpt ha
        · exact absurd hpt hp1
        · have h1 := hf₁ p hp
          dsimp only [TwoPlayerSPGame.step] at h1
          split_ifs at h1
          exact h1
        · obtain ⟨hP₂, hf₂⟩ := (spGameForm_eq_some_iff G x₂ y₂ P₂).mp hsp₂
          have hp_fin : p ∈ pathArcFinset P₂ := harc_eq ▸ mem_pathArcFinset_iff.mpr hp
          have h2 := hf₂ p (mem_pathArcFinset_iff.mp hp_fin)
          dsimp only [TwoPlayerSPGame.step] at h2
          split_ifs at h2
          exact h2
      have hsp₁₂ : spGameForm G x₁ y₂ = some P₁ :=
        (spGameForm_eq_some_iff G x₁ y₂ P₁).mpr ⟨hP₁, hfollow₁₂⟩
      rw [hsp₁₂, h₁]

private lemma uniq_arc_of_nodup : ∀ {L : List V} (_hnd : L.Nodup) (q₁ q₂ : V × V),
    q₁ ∈ pathArcList L → q₂ ∈ pathArcList L → q₁.1 = q₂.1 → q₁ = q₂
  | [], _, _, _, h, _, _ => by simp at h
  | a :: as, hnd, q₁, q₂, h1, h2, hfst => by
    cases as with
    | nil => simp at h1
    | cons b bs =>
      rw [pathArcList_cons_cons, List.mem_cons] at h1 h2
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · rfl
      · have hm : q₂.1 ∈ b :: bs := (mem_of_mem_pathArcList h2').1
        rw [← hfst] at hm; exact absurd hm (List.nodup_cons.mp hnd).1
      · have hm : q₁.1 ∈ b :: bs := (mem_of_mem_pathArcList h1').1
        rw [hfst] at hm; exact absurd hm (List.nodup_cons.mp hnd).1
      · exact uniq_arc_of_nodup hnd.of_cons q₁ q₂ h1' h2' hfst

/-- Any directed `(s, t)`-path in `G.restrictAlice x` is realized by some Bob strategy `y`. -/
theorem exists_bobStrategy_of_restrictAlice [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) (x : AliceSPStrategy G) {P : List V}
    (hP : (G.restrictAlice x).IsDirectedPathFromTo P G.s G.t) :
    ∃ y : BobSPStrategy G, spGameForm G x y = some P := by
  classical
  have hP_G : G.digraph.IsDirectedPathFromTo P G.s G.t :=
    hP.mono fun u v hadj ↦ by
      dsimp only [TwoPlayerSPGame.restrictAlice] at hadj
      split_ifs at hadj with h1 h2
      · subst hadj; exact (x ⟨u, h1, h2⟩).2
      · exact hadj
  let y : BobSPStrategy G := fun v ↦
    if hex : ∃ p ∈ pathArcList P, p.1 = v.1 then
      ⟨(Classical.choose hex).2, by
        have hspec := Classical.choose_spec hex
        have hadj : G.digraph.Adj (Classical.choose hex).1 (Classical.choose hex).2 :=
          mem_pathArcList_adj hP_G.1 hspec.1
        rwa [hspec.2] at hadj⟩
    else (G.isSP.out_nonempty v.1 v.2.1).to_subtype.some
  refine ⟨y, (spGameForm_eq_some_iff G x y P).mpr ⟨hP_G, fun p hp ↦ ?_⟩⟩
  have hadj := mem_pathArcList_adj hP.1 hp
  dsimp only [TwoPlayerSPGame.restrictAlice] at hadj
  dsimp only [TwoPlayerSPGame.step]
  split_ifs at hadj ⊢ with h1 h2
  · exact hadj
  · dsimp only [y]; split_ifs with hex
    · exact congrArg Prod.snd (uniq_arc_of_nodup hP.1.nodup (Classical.choose hex) p
        (Classical.choose_spec hex).1 hp (Classical.choose_spec hex).2)
    · exact absurd ⟨p, hp, rfl⟩ hex

private lemma isChain_of_forall_pathArcList {R : V → V → Prop} :
    ∀ {L : List V}, (∀ p ∈ pathArcList L, R p.1 p.2) → L.IsChain R
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: _, h => List.isChain_cons_cons.mpr
      ⟨h (a, b) List.mem_cons_self,
        isChain_of_forall_pathArcList fun p hp ↦ h p (List.mem_cons_of_mem _ hp)⟩

/-- Any path `P` realized by `spGameForm G x y = some P` lies in `G.restrictAlice x`. -/
theorem restrictAlice_of_spGameForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) {P : List V}
    (hsp : spGameForm G x y = some P) :
    (G.restrictAlice x).IsDirectedPathFromTo P G.s G.t := by
  obtain ⟨hP, hfollow⟩ := (spGameForm_eq_some_iff G x y P).mp hsp
  refine ⟨⟨hP.1.ne_nil, hP.1.nodup, isChain_of_forall_pathArcList fun p hp ↦ ?_⟩, hP.2.1, hP.2.2⟩
  have hab := mem_pathArcList_adj hP.1 hp
  have hstep := hfollow p hp
  dsimp only [TwoPlayerSPGame.restrictAlice, TwoPlayerSPGame.step] at hstep ⊢
  split_ifs at hstep ⊢ with hpt ha
  · rw [hpt] at hab; have hmem : p.2 ∈ G.digraph.outNeighborSet G.t := hab
    rw [G.isSP.out_terminal_empty] at hmem; exact hmem
  · exact hstep
  · exact hab

/-- Any directed `(s, t)`-path in `G.restrictBob y` is realized by some Alice strategy `x`. -/
theorem exists_aliceStrategy_of_restrictBob [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) (y : BobSPStrategy G) {P : List V}
    (hP : (G.restrictBob y).IsDirectedPathFromTo P G.s G.t) :
    ∃ x : AliceSPStrategy G, spGameForm G x y = some P := by
  classical
  have hP_G : G.digraph.IsDirectedPathFromTo P G.s G.t :=
    hP.mono fun u v hadj ↦ by
      dsimp only [TwoPlayerSPGame.restrictBob] at hadj
      split_ifs at hadj with h1 h2
      · exact hadj
      · subst hadj; exact (y ⟨u, h1, Bool.eq_false_iff.mpr h2⟩).2
  let x : AliceSPStrategy G := fun v ↦
    if hex : ∃ p ∈ pathArcList P, p.1 = v.1 then
      ⟨(Classical.choose hex).2, by
        have hspec := Classical.choose_spec hex
        have hadj : G.digraph.Adj (Classical.choose hex).1 (Classical.choose hex).2 :=
          mem_pathArcList_adj hP_G.1 hspec.1
        rwa [hspec.2] at hadj⟩
    else (G.isSP.out_nonempty v.1 v.2.1).to_subtype.some
  refine ⟨x, (spGameForm_eq_some_iff G x y P).mpr ⟨hP_G, fun p hp ↦ ?_⟩⟩
  have hadj := mem_pathArcList_adj hP.1 hp
  dsimp only [TwoPlayerSPGame.restrictBob] at hadj
  dsimp only [TwoPlayerSPGame.step]
  split_ifs at hadj ⊢ with h1 h2
  · dsimp only [x]; split_ifs with hex
    · exact congrArg Prod.snd (uniq_arc_of_nodup hP.1.nodup (Classical.choose hex) p
        (Classical.choose_spec hex).1 hp (Classical.choose_spec hex).2)
    · exact absurd ⟨p, hp, rfl⟩ hex
  · exact hadj

/-- Any path `P` realized by `spGameForm G x y = some P` lies in `G.restrictBob y`. -/
theorem restrictBob_of_spGameForm [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) {P : List V}
    (hsp : spGameForm G x y = some P) :
    (G.restrictBob y).IsDirectedPathFromTo P G.s G.t := by
  obtain ⟨hP, hfollow⟩ := (spGameForm_eq_some_iff G x y P).mp hsp
  refine ⟨⟨hP.1.ne_nil, hP.1.nodup, isChain_of_forall_pathArcList fun p hp ↦ ?_⟩, hP.2.1, hP.2.2⟩
  have hab := mem_pathArcList_adj hP.1 hp
  have hstep := hfollow p hp
  dsimp only [TwoPlayerSPGame.restrictBob, TwoPlayerSPGame.step] at hstep ⊢
  split_ifs at hstep ⊢ with hpt ha
  · rw [hpt] at hab; have hmem : p.2 ∈ G.digraph.outNeighborSet G.t := hab
    rw [G.isSP.out_terminal_empty] at hmem; exact hmem
  · exact hab
  · exact hstep

private lemma vPlusCost_spVecForm_some [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] (u : G.digraph.arcSet → ℝ)
    {x : AliceSPStrategy G} {y : BobSPStrategy G} {P : List V}
    (hsp : spGameForm G x y = some P) :
    vPlusCost (u ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm) (spVecForm G x y) =
      ↑(pathArcCost G.digraph u P) := by
  dsimp only [spVecForm, pathArcCost]
  rw [hsp, vPlusCost_coe]
  congr 1
  have huniv : @Finset.univ ↥G.digraph.arcSet (@Subtype.fintype _ _ (Classical.decPred _) _) =
      Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [huniv]
  let eqv := Fintype.equivFin ↥G.digraph.arcSet
  exact Fintype.sum_equiv eqv.symm
    (fun i ↦ (u ∘ eqv.symm) i * (pathSupportVec G.digraph P ∘ eqv.symm) i)
    (fun e ↦ u e * pathSupportVec G.digraph P e) (fun _ ↦ rfl)

private lemma vPlusCost_spVecForm_none [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] (u : G.digraph.arcSet → ℝ)
    {x : AliceSPStrategy G} {y : BobSPStrategy G}
    (hsp : spGameForm G x y = none) :
    vPlusCost (u ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm) (spVecForm G x y) = ⊤ := by
  dsimp only [spVecForm]
  rw [hsp, vPlusCost_top]

private lemma nonempty_aliceSPStrategy (G : TwoPlayerSPGame V) : Nonempty (AliceSPStrategy G) :=
  ⟨fun v ↦ Classical.choice (G.isSP.out_nonempty v.1 v.2.1).to_subtype⟩

private lemma nonempty_bobSPStrategy (G : TwoPlayerSPGame V) : Nonempty (BobSPStrategy G) :=
  ⟨fun v ↦ Classical.choice (G.isSP.out_nonempty v.1 v.2.1).to_subtype⟩

/-- **Theorem 3 (Weak / $c$-augmented Bi-SP equivalence)** (Section 4.2, lines 1492–1496;
Section 4.1, lines 1342–1346): a two-person SP $v^+$-form `spVecForm G` is tight
(`IsStrictTightVPlus`, and implied by `IsTightVPlus`) if and only if for every pair of strictly
positive cost vectors `(uA, uB)`, the `c`-augmented best outcome sets `AliceSPBestOutcomes G uB`
and `BobSPBestOutcomes G uA` intersect. -/
theorem isStrictTightVPlus_spVecForm_iff_weakBiSP [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet] :
    IsStrictTightVPlus (spVecForm G) ↔
      ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
        (AliceSPBestOutcomes G uB ∩ BobSPBestOutcomes G uA).Nonempty := by
  classical
  have : Nonempty (AliceSPStrategy G) := nonempty_aliceSPStrategy G
  have : Nonempty (BobSPStrategy G) := nonempty_bobSPStrategy G
  have : Finite (AliceSPStrategy G) := Pi.finite
  have : Finite (BobSPStrategy G) := Pi.finite
  let _ : Fintype (AliceSPStrategy G) := Fintype.ofFinite _
  let _ : Fintype (BobSPStrategy G) := Fintype.ofFinite _
  let eqv := Fintype.equivFin ↥G.digraph.arcSet
  constructor
  · intro hstrict uA uB huA huB
    let uA' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ := uA ∘ eqv.symm
    let uB' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ := uB ∘ eqv.symm
    have hφ₀_ex : ∀ x : AliceSPStrategy G,
        ∃ y : BobSPStrategy G, ∀ y' : BobSPStrategy G,
          vPlusCost uB' (spVecForm G x y) ≤ vPlusCost uB' (spVecForm G x y') := by
      intro x
      obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ
        (fun y ↦ vPlusCost uB' (spVecForm G x y)) Finset.univ_nonempty
      exact ⟨y, fun y' ↦ hy y' (Finset.mem_univ y')⟩
    choose φ₀ hφ₀ using hφ₀_ex
    have hψ₀_ex : ∀ y : BobSPStrategy G,
        ∃ x : AliceSPStrategy G, ∀ x' : AliceSPStrategy G,
          vPlusCost uA' (spVecForm G x y) ≤ vPlusCost uA' (spVecForm G x' y) := by
      intro y
      obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ
        (fun x ↦ vPlusCost uA' (spVecForm G x y)) Finset.univ_nonempty
      exact ⟨x, fun x' ↦ hx x' (Finset.mem_univ x')⟩
    choose ψ₀ hψ₀ using hψ₀_ex
    obtain ⟨u'B, φ, hu'B, horig_B, _, hstrict_B⟩ :=
      exists_unique_bestResponse_of_costVec (fun i ↦ huB _) hφ₀
    obtain ⟨u'A, ψ, hu'A, horig_A, _, hstrict_A⟩ :=
      exists_unique_bestResponse_of_costVec (g := fun y x ↦ spVecForm G x y) (fun i ↦ huA _) hψ₀
    obtain ⟨w, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ :=
      hstrict φ ψ ⟨u'B, hu'B, hstrict_B⟩ ⟨u'A, hu'A, hstrict_A⟩
    dsimp only at hx₀ hy₀
    have hφ_opt : ∀ y' : BobSPStrategy G,
        vPlusCost uB' (spVecForm G x₀ (φ x₀)) ≤ vPlusCost uB' (spVecForm G x₀ y') := fun y' ↦
      (horig_B x₀).le.trans (hφ₀ x₀ y')
    have hψ_opt : ∀ x' : AliceSPStrategy G,
        vPlusCost uA' (spVecForm G (ψ y₀) y₀) ≤ vPlusCost uA' (spVecForm G x' y₀) := fun x' ↦
      (horig_A y₀).le.trans (hψ₀ y₀ x')
    cases hspA : spGameForm G x₀ (φ x₀) with
    | none =>
      have hw_top : w = ⊤ := by rw [← hx₀]; dsimp only [spVecForm]; rw [hspA]
      have hspB : spGameForm G (ψ y₀) y₀ = none := by
        by_contra hne
        cases hspB' : spGameForm G (ψ y₀) y₀ with
        | none => exact hne hspB'
        | some PB =>
          have h1 : spVecForm G (ψ y₀) y₀ = ⊤ := hy₀.trans hw_top
          dsimp only [spVecForm] at h1; rw [hspB'] at h1; exact WithTop.coe_ne_top h1
      refine ⟨none, ?_, ?_⟩
      · right; refine ⟨rfl, x₀, fun P hP ↦ ?_⟩
        obtain ⟨y', hy'⟩ := exists_bobStrategy_of_restrictAlice G x₀ hP
        have hle := hφ_opt y'
        rw [vPlusCost_spVecForm_none G uB hspA, vPlusCost_spVecForm_some G uB hy'] at hle
        exact not_lt_of_ge hle (WithTop.coe_lt_top _)
      · right; refine ⟨rfl, y₀, fun P hP ↦ ?_⟩
        obtain ⟨x', hx'⟩ := exists_aliceStrategy_of_restrictBob G y₀ hP
        have hle := hψ_opt x'
        rw [vPlusCost_spVecForm_none G uA hspB, vPlusCost_spVecForm_some G uA hx'] at hle
        exact not_lt_of_ge hle (WithTop.coe_lt_top _)
    | some PA =>
      have hw_coe : w = ↑(pathSupportVec G.digraph PA ∘ eqv.symm) := by
        rw [← hx₀]; dsimp only [spVecForm]; rw [hspA]
      cases hspB : spGameForm G (ψ y₀) y₀ with
      | none =>
        have h1 : spVecForm G (ψ y₀) y₀ = ⊤ := by dsimp only [spVecForm]; rw [hspB]
        rw [hy₀, hw_coe] at h1; exact False.elim (WithTop.coe_ne_top h1)
      | some PB =>
        have hwB_coe : spVecForm G (ψ y₀) y₀ = ↑(pathSupportVec G.digraph PB ∘ eqv.symm) := by
          dsimp only [spVecForm]; rw [hspB]
        have hvec_eq : pathSupportVec G.digraph PA = pathSupportVec G.digraph PB := by
          have h := WithTop.coe_injective (hwB_coe.symm.trans (hy₀.trans hw_coe))
          ext e
          have hc := congrFun h (eqv e)
          simpa [Function.comp_apply] using hc.symm
        refine ⟨some PA, ?_, ?_⟩
        · left; refine ⟨PA, rfl, x₀, restrictAlice_of_spGameForm G x₀ (φ x₀) hspA, fun Q hQ ↦ ?_⟩
          obtain ⟨y', hy'⟩ := exists_bobStrategy_of_restrictAlice G x₀ hQ
          have hle := hφ_opt y'
          rw [vPlusCost_spVecForm_some G uB hspA, vPlusCost_spVecForm_some G uB hy',
            WithTop.coe_le_coe] at hle
          exact hle
        · left; refine ⟨PA, rfl, y₀, ?_, fun Q hQ ↦ ?_⟩
          · have hPB := restrictBob_of_spGameForm G (ψ y₀) y₀ hspB
            have hPA_G := ((spGameForm_eq_some_iff G x₀ (φ x₀) PA).mp hspA).1
            have harc_eq : pathArcFinset PA = pathArcFinset PB := by
              ext ⟨u, v⟩
              by_cases hadj : G.digraph.Adj u v
              · have hc := congrFun hvec_eq ⟨(u, v), hadj⟩
                simp only [pathSupportVec_apply] at hc
                by_cases h1 : (u, v) ∈ pathArcList PA <;>
                  by_cases h2 : (u, v) ∈ pathArcList PB <;> simp [h1, h2] at hc
                · exact iff_of_true (mem_pathArcFinset_iff.mpr h1) (mem_pathArcFinset_iff.mpr h2)
                · exact iff_of_false (fun hm ↦ h1 (mem_pathArcFinset_iff.mp hm))
                    (fun hm ↦ h2 (mem_pathArcFinset_iff.mp hm))
              · have hPB_G : G.digraph.IsDirectedPathFromTo PB G.s G.t :=
                  hPB.mono fun a b hab ↦ by
                    dsimp only [TwoPlayerSPGame.restrictBob] at hab
                    split_ifs at hab with h1 h2
                    · exact hab
                    · subst hab; exact (y₀ ⟨a, h1, Bool.eq_false_iff.mpr h2⟩).2
                exact iff_of_false
                  (fun hm ↦ hadj (mem_pathArcList_adj hPA_G.1 (mem_pathArcFinset_iff.mp hm)))
                  (fun hm ↦ hadj (mem_pathArcList_adj hPB_G.1 (mem_pathArcFinset_iff.mp hm)))
            refine ⟨⟨hPA_G.1.ne_nil, hPA_G.1.nodup, isChain_of_forall_pathArcList fun p hp ↦
              mem_pathArcList_adj hPB.1 (mem_pathArcFinset_iff.mp
                (harc_eq ▸ mem_pathArcFinset_iff.mpr hp))⟩, hPA_G.2.1, hPA_G.2.2⟩
          · obtain ⟨x', hx'⟩ := exists_aliceStrategy_of_restrictBob G y₀ hQ
            have hle := hψ_opt x'
            rw [vPlusCost_spVecForm_some G uA hspB, vPlusCost_spVecForm_some G uA hx',
              WithTop.coe_le_coe] at hle
            have hcost_eq : pathArcCost G.digraph uA PA = pathArcCost G.digraph uA PB := by
              dsimp only [pathArcCost]; rw [hvec_eq]
            rwa [hcost_eq]
  · intro hwBiSP φ ψ ⟨uB', huB', hφ⟩ ⟨uA', huA', hψ⟩
    let uA : G.digraph.arcSet → ℝ := fun e ↦ uA' (eqv e)
    let uB : G.digraph.arcSet → ℝ := fun e ↦ uB' (eqv e)
    have huA_eq : uA ∘ eqv.symm = uA' := by ext i; simp [uA, eqv]
    have huB_eq : uB ∘ eqv.symm = uB' := by ext i; simp [uB, eqv]
    obtain ⟨o, hoA, hoB⟩ := hwBiSP uA uB (fun e ↦ huA' _) (fun e ↦ huB' _)
    rcases hoA with ⟨P, rfl, x₁, hP_A, hmin_A⟩ | ⟨rfl, x₁, hno_A⟩
    · rcases hoB with ⟨P', hP'_eq, y₁, hP_B, hmin_B⟩ | ⟨hnone_eq, _⟩
      · cases hP'_eq
        obtain ⟨y₂, hy₂⟩ := exists_bobStrategy_of_restrictAlice G x₁ hP_A
        obtain ⟨x₂, hx₂⟩ := exists_aliceStrategy_of_restrictBob G y₁ hP_B
        have hφ_eq : spVecForm G x₁ (φ x₁) = spVecForm G x₁ y₂ := by
          by_contra hne
          have hlt := hφ x₁ y₂ (Ne.symm hne)
          rw [← huB_eq, vPlusCost_spVecForm_some G uB hy₂] at hlt
          cases hspφ : spGameForm G x₁ (φ x₁) with
          | none => rw [vPlusCost_spVecForm_none G uB hspφ] at hlt; exact not_lt_of_ge le_top hlt
          | some Pφ =>
            rw [vPlusCost_spVecForm_some G uB hspφ, WithTop.coe_lt_coe] at hlt
            have hle := hmin_A Pφ (restrictAlice_of_spGameForm G x₁ (φ x₁) hspφ); linarith
        have hψ_eq : spVecForm G (ψ y₁) y₁ = spVecForm G x₂ y₁ := by
          by_contra hne
          have hlt := hψ y₁ x₂ (Ne.symm hne)
          rw [← huA_eq, vPlusCost_spVecForm_some G uA hx₂] at hlt
          cases hspψ : spGameForm G (ψ y₁) y₁ with
          | none => rw [vPlusCost_spVecForm_none G uA hspψ] at hlt; exact not_lt_of_ge le_top hlt
          | some Pψ =>
            rw [vPlusCost_spVecForm_some G uA hspψ, WithTop.coe_lt_coe] at hlt
            have hle := hmin_B Pψ (restrictBob_of_spGameForm G (ψ y₁) y₁ hspψ); linarith
        have hsame : spVecForm G x₁ y₂ = spVecForm G x₂ y₁ := by
          dsimp only [spVecForm]; rw [hy₂, hx₂]
        exact ⟨spVecForm G x₁ y₂, ⟨x₁, hφ_eq⟩, ⟨y₁, hψ_eq.trans hsame.symm⟩⟩
      · cases hnone_eq
    · rcases hoB with ⟨_, hsome_eq, _⟩ | ⟨_, y₁, hno_B⟩
      · cases hsome_eq
      · have hspA : spGameForm G x₁ (φ x₁) = none := by
          by_contra hne; cases hsp : spGameForm G x₁ (φ x₁) with
          | none => exact hne hsp
          | some P => exact hno_A P (restrictAlice_of_spGameForm G x₁ (φ x₁) hsp)
        have hspB : spGameForm G (ψ y₁) y₁ = none := by
          by_contra hne; cases hsp : spGameForm G (ψ y₁) y₁ with
          | none => exact hne hsp
          | some P => exact hno_B P (restrictBob_of_spGameForm G (ψ y₁) y₁ hsp)
        refine ⟨⊤, ⟨x₁, ?_⟩, ⟨y₁, ?_⟩⟩ <;> dsimp only [spVecForm]
        · rw [hspA]
        · rw [hspB]

/-- **Theorem 3 (Nash-solvability corollary via Theorem 2)** (Section 4.2, lines 1498–1499):
a two-person SP $v^+$-form `spVecForm G` is Nash-solvable if and only if the `c`-augmented Bi-SP
intersection property holds for `G`. -/
theorem isNashSolvableVPlus_spVecForm_iff_weakBiSP [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet] :
    IsNashSolvableVPlus (spVecForm G) ↔
      ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
        (AliceSPBestOutcomes G uB ∩ BobSPBestOutcomes G uA).Nonempty := by
  have : Nonempty (AliceSPStrategy G) := nonempty_aliceSPStrategy G
  have : Nonempty (BobSPStrategy G) := nonempty_bobSPStrategy G
  have : Finite (AliceSPStrategy G) := Pi.finite
  have : Finite (BobSPStrategy G) := Pi.finite
  rw [← isStrictTightVPlus_spVecForm_iff_weakBiSP]
  exact (isStrictTightVPlus_iff_isNashSolvableVPlus (isWeaklyRectangularVPlus_spVecForm G)).symm

private lemma pathArcList_map {α β : Type*} (f : α → β) :
    ∀ L : List α, pathArcList (L.map f) = (pathArcList L).map (Prod.map f f)
  | [] => rfl
  | [_] => rfl
  | _ :: b :: bs => congrArg (List.cons _) (pathArcList_map f (b :: bs))

private lemma map_isDirectedPathFromTo {α β : Type*} {D₁ : Digraph α} {D₂ : Digraph β}
    (f : α ≃ β) (hadj : ∀ a b, D₁.Adj a b → D₂.Adj (f a) (f b)) {P : List α} {s t : α}
    (hP : D₁.IsDirectedPathFromTo P s t) : D₂.IsDirectedPathFromTo (P.map f) (f s) (f t) :=
  ⟨⟨by simp [hP.1.ne_nil], hP.1.nodup.map f.injective,
    by rw [List.isChain_map]; exact hP.1.isChain.imp hadj⟩,
    by rw [List.head?_map, hP.2.1]; rfl, by rw [List.getLast?_map, hP.2.2]; rfl⟩

/-- The standard (non-`c`-augmented) Bi-SP conjecture implies that every finite two-person SP
$v^+$-form on an arbitrary universe `{V : Type*}` is tight and Nash-solvable
(Section 4.2, lines 1492–1499). -/
theorem biShortestPathConjecture_implies_isTightVPlus (hbisp : BiShortestPathConjecture)
    {V : Type*} [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    [Fintype ↥G.digraph.arcSet] :
    IsStrictTightVPlus (spVecForm G) ∧ IsNashSolvableVPlus (spVecForm G) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun a b ↦ G.digraph.Adj (e.symm a) (e.symm b)⟩
  have hadjF : ∀ a b, G.digraph.Adj a b → D'.Adj (e a) (e b) := fun a b h ↦ by simpa [D'] using h
  let G' : TwoPlayerSPGame (Fin (Fintype.card V)) := {
    digraph := D', s := e G.s, t := e G.t, isAlice := fun a ↦ G.isAlice (e.symm a)
    isSP := ⟨e.injective.ne G.isSP.s_ne_t,
      fun a ha ↦ let ⟨w, hw⟩ := G.isSP.out_nonempty (e.symm a) (fun h ↦ ha (by rw [← h]; simp))
        ⟨e w, by simpa [D'] using hw⟩,
      by ext w; simp only [Digraph.mem_outNeighborSet_iff, D', Equiv.symm_apply_apply,
          Set.mem_empty_iff_false, iff_false]
         intro hw; have hm : e.symm w ∈ G.digraph.outNeighborSet G.t := hw
         rw [G.isSP.out_terminal_empty] at hm; exact hm,
      let ⟨P, hP⟩ := G.isSP.exists_st_path; ⟨P.map e, map_isDirectedPathFromTo e hadjF hP⟩,
      fun a b hab ↦ let ⟨P, hP, hm⟩ := G.isSP.arc_on_st_path (e.symm a) (e.symm b) hab
        ⟨P.map e, map_isDirectedPathFromTo e hadjF hP, by
          rw [pathArcList_map]; exact List.mem_map.mpr ⟨(e.symm a, e.symm b), hm, by simp⟩⟩⟩
    nonempty_A := let ⟨v, ht, hA⟩ := G.nonempty_A; ⟨e v, e.injective.ne ht, by simpa using hA⟩
    nonempty_B := let ⟨v, ht, hB⟩ := G.nonempty_B; ⟨e v, e.injective.ne ht, by simpa using hB⟩ }
  have hw : ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ a, 0 < uA a) → (∀ a, 0 < uB a) →
      (AliceSPBestOutcomes G uB ∩ BobSPBestOutcomes G uA).Nonempty := fun uA uB huA huB ↦ by
    let pull : G'.digraph.arcSet ≃ G.digraph.arcSet :=
      { toFun := fun a ↦ ⟨(e.symm a.1.1, e.symm a.1.2), a.2⟩
        invFun := fun a ↦ ⟨(e a.1.1, e a.1.2), by
          change G.digraph.Adj (e.symm (e a.1.1)) (e.symm (e a.1.2))
          rw [e.symm_apply_apply, e.symm_apply_apply]; exact a.2⟩
        left_inv := fun a ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
        right_inv := fun a ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)) }
    have hcost : ∀ (u : G.digraph.arcSet → ℝ) (Q : List V),
        pathArcCost G'.digraph (u ∘ pull) (Q.map e) = pathArcCost G.digraph u Q := by
      intro u Q; let _ : Fintype ↥G'.digraph.arcSet := Subtype.fintype _
      rw [pathArcCost_eq_sum, pathArcCost_eq_sum]
      refine Fintype.sum_equiv pull _ _ fun a ↦ ?_
      simp only [Function.comp_apply, pathSupportVec_apply, mem_pathArcFinset_iff, pathArcList_map]
      have hiff : a.1 ∈ (pathArcList Q).map (Prod.map e e) ↔ (pull a).1 ∈ pathArcList Q :=
        ⟨fun hm' ↦ by rcases List.mem_map.mp hm' with ⟨⟨x, y⟩, hm, heq⟩
                      have h := Prod.mk.inj heq; simpa [pull, ← h.1, ← h.2] using hm,
        fun hm ↦ List.mem_map.mpr ⟨(pull a).1, hm, by simp [pull]⟩⟩
      by_cases hm : (pull a).1 ∈ pathArcList Q <;> simp [hiff, hm]
    obtain ⟨P', ⟨x', hPA', hminB'⟩, ⟨y', hPB', hminA'⟩⟩ :=
      hbisp (Fin (Fintype.card V)) G' (uA ∘ pull) (uB ∘ pull) (fun a ↦ huA _) (fun a ↦ huB _)
    have hadj_pull : ∀ (v : V) (w : Fin (Fintype.card V)),
        D'.Adj (e v) w → G.digraph.Adj v (e.symm w) := fun v w h ↦ by
      change G.digraph.Adj (e.symm (e v)) (e.symm w) at h; rwa [e.symm_apply_apply] at h
    let x : AliceSPStrategy G := fun v ↦
      ⟨e.symm (x' ⟨e v.1, e.injective.ne v.2.1, by simpa [G'] using v.2.2⟩).1,
        hadj_pull v.1 _ (x' ⟨e v.1, e.injective.ne v.2.1, by simpa [G'] using v.2.2⟩).2⟩
    let y : BobSPStrategy G := fun v ↦
      ⟨e.symm (y' ⟨e v.1, e.injective.ne v.2.1, by simpa [G'] using v.2.2⟩).1,
        hadj_pull v.1 _ (y' ⟨e v.1, e.injective.ne v.2.1, by simpa [G'] using v.2.2⟩).2⟩
    have hRA : ∀ a b, (G.restrictAlice x).Adj a b ↔ (G'.restrictAlice x').Adj (e a) (e b) := by
      intro a b; simp only [TwoPlayerSPGame.restrictAlice_adj_iff, G', D', e.injective.eq_iff,
        Equiv.symm_apply_apply]; split_ifs with h1 h2 <;> simp [x, e.symm_apply_eq]
    have hRB : ∀ a b, (G.restrictBob y).Adj a b ↔ (G'.restrictBob y').Adj (e a) (e b) := by
      intro a b; simp only [TwoPlayerSPGame.restrictBob_adj_iff, G', D', e.injective.eq_iff,
        Equiv.symm_apply_apply]; split_ifs with h1 h2 <;> simp [y, e.symm_apply_eq]
    let P : List V := P'.map e.symm
    have hP_map : P.map e = P' := by simp [P, List.map_map]
    refine ⟨some P, Or.inl ⟨P, rfl, x, ?_, fun Q hQ ↦ ?_⟩, Or.inl ⟨P, rfl, y, ?_, fun Q hQ ↦ ?_⟩⟩
    · simpa [G', P] using map_isDirectedPathFromTo e.symm
        (fun a b h ↦ (hRA (e.symm a) (e.symm b)).mpr (by simpa using h)) hPA'
    · rw [← hcost uB P, hP_map, ← hcost uB Q]
      exact hminB' (Q.map e) (map_isDirectedPathFromTo e (fun a b h ↦ (hRA a b).mp h) hQ)
    · simpa [G', P] using map_isDirectedPathFromTo e.symm
        (fun a b h ↦ (hRB (e.symm a) (e.symm b)).mpr (by simpa using h)) hPB'
    · rw [← hcost uA P, hP_map, ← hcost uA Q]
      exact hminA' (Q.map e) (map_isDirectedPathFromTo e (fun a b h ↦ (hRB a b).mp h) hQ)
  exact ⟨(isStrictTightVPlus_spVecForm_iff_weakBiSP G).mpr hw,
    (isNashSolvableVPlus_spVecForm_iff_weakBiSP G).mpr hw⟩

end ShortestPathGames
end Papers.arxiv_2204_10241
