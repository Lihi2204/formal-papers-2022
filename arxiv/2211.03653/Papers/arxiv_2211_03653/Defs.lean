module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianlorenzo D'Angelo, Esmaeil Delfaraz,
   "Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes
   and Graphs with Submodular Prizes", arXiv:2211.03653, https://arxiv.org/abs/2211.03653.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutTreeDecomposition
public import PaperLib.Optimization.Submodular.PolymatroidTightness
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Definitions and Linear Relaxations (`arXiv:2211.03653`)

Under standard Lean axioms, this module formalizes Section 2 (`Preliminaries.tex`) and the
flow-based linear relaxations of Sections 3–6 of Gianlorenzo D'Angelo and Esmaeil Delfaraz,
*"Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes and
Graphs with Submodular Prizes"* (`arXiv:2211.03653`):

1. **Simple directed paths and node-weighted distances (`Preliminaries.tex:9-16`)**:
   `SimpleDirPath D u v`, finite enumeration `Fintype (SimpleDirPath D u v)`, loop-erasure from
   directed reachability (`exists_simpleDirPath_of_reflTransGen`), induced subdigraphs
   `induceDigraph D U`, `ℝ≥0∞`-valued node-weighted distance `nodeEdist`, bounded root-distance
   `IsBoundedRootDist`, `B`-properness `IsBProper`, path attachment `attach_path_to_outSubtree`,
   out-tree merging `merge_outSubtrees`, and two-stage Steiner connection
   `exists_outSubtree_of_paths_and_local`.
2. **Five node-weighted Steiner optimization problems and bicriteria `(β, α)`-approximations
   (`Preliminaries.tex:30-55`)**: `DSteinerTInstance`, `BDRATInstance`, `QDRATInstance`,
   `BURSTInstance`, `QURSTInstance`, and `UndirRootedTree`.
3. **Flow-based linear relaxations (`Summary-Contribution.tex`, `DRAT+QDRAT.tex`,
   `URST+QURST.tex`)**: `IsFeasibleDSTLP` (`\eqref{lpDSteinerTree}`), `IsFeasibleConstDRAT`
   (`\eqref{lpDBudgetQuotaAdditive}`), and `IsFeasibleConstURST`
   (`\eqref{lpUndirected-SubmodularFlow}`).
-/

public section

namespace Papers.arxiv_2211_03653

open PaperLib
open scoped ENNReal

section PathsAndDistances

variable {V : Type*}

/-- Induced subdigraph `D[U]` on a vertex set `U : Finset V` (`Preliminaries.tex:16`). -/
@[expose]
def induceDigraph (D : _root_.Digraph V) (U : Finset V) : _root_.Digraph V where
  Adj x y := x ∈ U ∧ y ∈ U ∧ D.Adj x y

@[simp]
theorem induceDigraph_adj {D : _root_.Digraph V} {U : Finset V} {x y : V} :
    (induceDigraph D U).Adj x y ↔ x ∈ U ∧ y ∈ U ∧ D.Adj x y := Iff.rfl

theorem induceDigraph_le (D : _root_.Digraph V) (U : Finset V) :
    induceDigraph D U ≤ D :=
  fun _ _ h ↦ h.2.2

/-- A **simple directed path** in `D` from `u` to `v` (`Preliminaries.tex:9`): a nonempty
duplicate-free sequence of vertices starting at `u`, ending at `v`, and following arcs of `D`. -/
@[ext]
structure SimpleDirPath (D : _root_.Digraph V) (u v : V) where
  /-- Ordered list of distinct vertices visited by the path. -/
  verts : List V
  /-- Vertex list is nonempty. -/
  ne_nil : verts ≠ []
  /-- First vertex is `u`. -/
  head_eq : verts.head ne_nil = u
  /-- Last vertex is `v`. -/
  getLast_eq : verts.getLast ne_nil = v
  /-- Vertices along the path are pairwise distinct. -/
  nodup : verts.Nodup
  /-- Consecutive vertices form directed arcs of `D`. -/
  isChain : verts.IsChain D.Adj

/-- Trivial zero-arc simple directed path `(u)` from `u` to itself. -/
@[expose]
def SimpleDirPath.refl (D : _root_.Digraph V) (u : V) : SimpleDirPath D u u where
  verts := [u]
  ne_nil := List.cons_ne_nil u []
  head_eq := rfl
  getLast_eq := rfl
  nodup := List.nodup_singleton u
  isChain := List.isChain_singleton u

/-- Finite set of vertices belonging to a simple directed path `P`. -/
@[expose]
def SimpleDirPath.vertSet [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) : Finset V :=
  P.verts.toFinset

theorem SimpleDirPath.vertSet_eq_toFinset [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) :
    P.vertSet = P.verts.toFinset := rfl

/-- Node-weighted cost `∑ w ∈ V(P), c w` of a simple directed path `P` (`Preliminaries.tex:13`). -/
@[expose]
def SimpleDirPath.cost [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) (c : V → ℝ) : ℝ :=
  ∑ w ∈ P.vertSet, c w

theorem SimpleDirPath.cost_eq_sum [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) (c : V → ℝ) :
    P.cost c = ∑ w ∈ P.vertSet, c w := rfl

instance SimpleDirPath.instDecidableEq [DecidableEq V] (D : _root_.Digraph V) (u v : V) :
    DecidableEq (SimpleDirPath D u v) :=
  fun P Q ↦ decidable_of_iff (P.verts = Q.verts) SimpleDirPath.ext_iff.symm

theorem SimpleDirPath.start_mem_verts {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) : u ∈ P.verts := by
  have h := List.head_mem P.ne_nil
  rwa [P.head_eq] at h

theorem SimpleDirPath.end_mem_verts {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) : v ∈ P.verts := by
  have h := List.getLast_mem P.ne_nil
  rwa [P.getLast_eq] at h

theorem SimpleDirPath.start_mem_vertSet [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) : u ∈ P.vertSet :=
  List.mem_toFinset.mpr P.start_mem_verts

theorem SimpleDirPath.end_mem_vertSet [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) : v ∈ P.vertSet :=
  List.mem_toFinset.mpr P.end_mem_verts

@[simp]
theorem SimpleDirPath.vertSet_refl [DecidableEq V] (D : _root_.Digraph V) (u : V) :
    (SimpleDirPath.refl D u).vertSet = {u} := by
  simp [SimpleDirPath.vertSet, SimpleDirPath.refl]

@[simp]
theorem SimpleDirPath.cost_refl [DecidableEq V] (D : _root_.Digraph V) (u : V) (c : V → ℝ) :
    (SimpleDirPath.refl D u).cost c = c u := by
  simp [SimpleDirPath.cost]

theorem SimpleDirPath.cost_nonneg [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) {c : V → ℝ} (hc : ∀ w, 0 ≤ c w) :
    0 ≤ P.cost c :=
  Finset.sum_nonneg fun w _ ↦ hc w

theorem SimpleDirPath.le_cost_of_mem [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) {c : V → ℝ} (hc : ∀ z, 0 ≤ c z) {w : V} (hw : w ∈ P.vertSet) :
    c w ≤ P.cost c :=
  Finset.single_le_sum (fun z _ ↦ hc z) hw

/-- Monotonicity of `SimpleDirPath` with respect to the ambient digraph. -/
@[expose]
def SimpleDirPath.mono {D D' : _root_.Digraph V} {u v : V} (hle : D ≤ D')
    (P : SimpleDirPath D u v) : SimpleDirPath D' u v where
  verts := P.verts
  ne_nil := P.ne_nil
  head_eq := P.head_eq
  getLast_eq := P.getLast_eq
  nodup := P.nodup
  isChain := P.isChain.imp fun _ _ h ↦ hle h

@[simp]
theorem SimpleDirPath.mono_verts {D D' : _root_.Digraph V} {u v : V} (hle : D ≤ D')
    (P : SimpleDirPath D u v) : (P.mono hle).verts = P.verts := rfl

/-- On a finite vertex type `V`, the type of simple directed paths from `u` to `v` is finite. -/
noncomputable instance instFintypeSimpleDirPath [Fintype V] (D : _root_.Digraph V)
    (u v : V) : Fintype (SimpleDirPath D u v) := by
  classical
  refine Fintype.ofInjective
    (fun P : SimpleDirPath D u v ↦ fun i : Fin (Fintype.card V) ↦ P.verts[i.1]?) ?_
  intro P₁ P₂ heq
  have hlen₁ : P₁.verts.length ≤ Fintype.card V := P₁.nodup.length_le_card
  have hlen₂ : P₂.verts.length ≤ Fintype.card V := P₂.nodup.length_le_card
  have hlen : P₁.verts.length = P₂.verts.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : P₁.verts.length < Fintype.card V := lt_of_lt_of_le hlt hlen₂
      have hval := congrFun heq ⟨P₁.verts.length, hi⟩
      dsimp only at hval
      rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem hlt] at hval
      simp at hval
    · have hi : P₂.verts.length < Fintype.card V := lt_of_lt_of_le hgt hlen₁
      have hval := congrFun heq ⟨P₂.verts.length, hi⟩
      dsimp only at hval
      rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none le_rfl] at hval
      simp at hval
  ext1
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hi_card : i < Fintype.card V := lt_of_lt_of_le hi₁ hlen₁
  have hval := congrFun heq ⟨i, hi_card⟩
  dsimp only at hval
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hval
  exact Option.some.inj hval

noncomputable instance SimpleDirPath.instDecidableNonempty
    (D : _root_.Digraph V) (u v : V) : Decidable (Nonempty (SimpleDirPath D u v)) :=
  Classical.propDecidable _

/-- Every simple directed path `P : SimpleDirPath D u v` witnesses reachability from `u` to every
vertex `w ∈ P.vertSet` inside `P.vertSet`. -/
theorem SimpleDirPath.reflTransGen_in_vertSet [DecidableEq V] {D : _root_.Digraph V} {u v : V}
    (P : SimpleDirPath D u v) :
    ∀ w ∈ P.vertSet,
      Relation.ReflTransGen (fun x y ↦ x ∈ P.vertSet ∧ y ∈ P.vertSet ∧ D.Adj x y) u w := by
  intro w hw
  have hw_l : w ∈ P.verts := List.mem_toFinset.mp hw
  suffices hchain : ∀ (l : List V) (hl : l ≠ []),
      l.IsChain D.Adj →
      (∀ z ∈ l, z ∈ P.vertSet) →
      ∀ z ∈ l,
        Relation.ReflTransGen
          (fun x y ↦ x ∈ P.vertSet ∧ y ∈ P.vertSet ∧ D.Adj x y) (l.head hl) z by
    simpa only [P.head_eq] using hchain P.verts P.ne_nil P.isChain
      (fun z hz ↦ List.mem_toFinset.mpr hz) w hw_l
  intro l hl hch hsub z hz
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    rcases List.mem_cons.mp hz with rfl | hz_rest
    · exact .refl
    · rcases rest with _ | ⟨b, rest'⟩
      · simp at hz_rest
      · have hab : D.Adj a b := (List.isChain_cons_cons.mp hch).1
        have hch' : (b :: rest').IsChain D.Adj := (List.isChain_cons_cons.mp hch).2
        have hstep : Relation.ReflTransGen
            (fun x y ↦ x ∈ P.vertSet ∧ y ∈ P.vertSet ∧ D.Adj x y) a b :=
          .single ⟨hsub a List.mem_cons_self,
            hsub b (List.mem_cons_of_mem a List.mem_cons_self), hab⟩
        exact hstep.trans (ih (List.cons_ne_nil b rest') hch'
          (fun y hy ↦ hsub y (List.mem_cons_of_mem a hy)) hz_rest)

private lemma getLast_append_singleton (l : List V) (c : V)
    (hne : l ++ [c] ≠ []) : (l ++ [c]).getLast hne = c := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    have hne' : l' ++ [c] ≠ [] := List.append_ne_nil_of_right_ne_nil l' (List.cons_ne_nil c [])
    simpa only [List.cons_append, List.getLast_cons hne'] using ih hne'

/-- Loop-erasure: directed reachability `Relation.ReflTransGen D.Adj u v` yields a `SimpleDirPath`
from `u` to `v`. -/
theorem exists_simpleDirPath_of_reflTransGen {D : _root_.Digraph V} {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) :
    Nonempty (SimpleDirPath D u v) := by
  classical
  induction h with
  | refl => exact ⟨SimpleDirPath.refl D u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P⟩ := ih
    by_cases hc : c ∈ P.verts
    · obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hc
      have hne₁ : l₁ ++ [c] ≠ [] := List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil c [])
      have hrewrite : P.verts = (l₁ ++ [c]) ++ l₂ := by
        simpa [List.append_assoc] using hl_eq
      have hnd₁ : (l₁ ++ [c]).Nodup := by
        have hnd := P.nodup
        rw [hrewrite, List.nodup_append] at hnd
        exact hnd.1
      have hch₁ : (l₁ ++ [c]).IsChain D.Adj := by
        have hch := P.isChain
        rw [hrewrite] at hch
        exact hch.left_of_append
      have hhead₁ : (l₁ ++ [c]).head hne₁ = u := by
        have hh := P.head_eq
        rcases l₁ with _ | ⟨a, l₁'⟩
        · simp only [List.nil_append, List.cons_append] at hrewrite hne₁ ⊢
          rw [← hh]
          simp [hrewrite]
        · simp only [List.cons_append] at hrewrite hne₁ ⊢
          rw [← hh]
          simp [hrewrite]
      exact ⟨{
        verts := l₁ ++ [c]
        ne_nil := hne₁
        head_eq := hhead₁
        getLast_eq := getLast_append_singleton l₁ c hne₁
        nodup := hnd₁
        isChain := hch₁
      }⟩
    · have hne' : P.verts ++ [c] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil P.verts (List.cons_ne_nil c [])
      have hnd' : (P.verts ++ [c]).Nodup :=
        List.nodup_append.mpr ⟨P.nodup, List.nodup_singleton c,
          fun x hx y hy heq ↦ by
            rw [List.mem_singleton.mp hy] at heq
            exact hc (heq ▸ hx)⟩
      have hch' : (P.verts ++ [c]).IsChain D.Adj := by
        refine P.isChain.append (List.isChain_singleton c) fun x hx y hy ↦ ?_
        have hxb : x = b := by
          rw [Option.mem_def, List.getLast?_eq_some_getLast P.ne_nil, Option.some.injEq] at hx
          exact hx.symm.trans P.getLast_eq
        have hyc : y = c := by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          exact hy.symm
        exact hxb ▸ hyc ▸ hbc
      have hhead' : (P.verts ++ [c]).head hne' = u := by
        rw [List.head_append_of_ne_nil P.ne_nil]
        exact P.head_eq
      exact ⟨{
        verts := P.verts ++ [c]
        ne_nil := hne'
        head_eq := hhead'
        getLast_eq := getLast_append_singleton P.verts c hne'
        nodup := hnd'
        isChain := hch'
      }⟩

/-- Every vertex `v ∈ T.verts` of `T : Digraph.OutSubtree D r` is reached from `r` by a simple
directed path in `D` with vertices contained in `T.verts`. -/
theorem exists_simpleDirPath_in_outSubtree [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : Digraph.OutSubtree D r) {v : V} (hv : v ∈ T.verts) :
    ∃ P : SimpleDirPath D r v, P.vertSet ⊆ T.verts := by
  obtain ⟨P₀⟩ := exists_simpleDirPath_of_reflTransGen (T.reachable hv)
  refine ⟨P₀.mono T.graph_le, ?_⟩
  intro w hw
  have hw_l : w ∈ P₀.verts := List.mem_toFinset.mp hw
  by_cases hwr : w = r
  · exact hwr ▸ T.root_mem
  · have hmem : ∀ (l : List V) (hl_ne : l ≠ []), l.IsChain T.graph.Adj →
        ∀ z ∈ l, z = l.head hl_ne ∨ z ∈ T.verts := by
      intro l hl_ne hl z hz
      induction l with
      | nil => exact absurd rfl hl_ne
      | cons a rest ih =>
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Or.inl rfl
        · rcases rest with _ | ⟨b, rest'⟩
          · simp at hzr
          · have hab : T.graph.Adj a b := (List.isChain_cons_cons.mp hl).1
            have hch' := (List.isChain_cons_cons.mp hl).2
            rcases ih (List.cons_ne_nil b rest') hch' hzr with hzb | hzT
            · simp only [List.head_cons] at hzb
              exact Or.inr (hzb ▸ (T.edge_mem hab).2)
            · exact Or.inr hzT
    rcases hmem P₀.verts P₀.ne_nil P₀.isChain w hw_l with h1 | h2
    · exact absurd (h1.trans P₀.head_eq) hwr
    · exact h2

/-- Extended-real node-weighted distance `dist(u, v) ∈ ℝ≥0∞` (`⊤` when unreachable;
`Preliminaries.tex:13`). -/
noncomputable def nodeEdist [DecidableEq V] (D : _root_.Digraph V) (c : V → ℝ) (u v : V) :
    ℝ≥0∞ :=
  ⨅ P : SimpleDirPath D u v, ENNReal.ofReal (P.cost c)

/-- Every vertex in `V` is reachable from `r` via a simple directed path of cost at most `F`
(`F ≥ max_{v ∈ V} dist(r, v)` in `Preliminaries.tex:13`). -/
@[expose]
def IsBoundedRootDist [DecidableEq V] (D : _root_.Digraph V) (c : V → ℝ) (r : V) (F : ℝ) :
    Prop :=
  ∀ v : V, ∃ P : SimpleDirPath D r v, P.cost c ≤ F

/-- `D` is `B`-proper for `r` if every vertex is reachable from `r` via a simple directed path of
cost at most `B` (`DRAT+QDRAT.tex:229`, `URST+QURST.tex:170`). -/
@[expose]
def IsBProper [DecidableEq V] (D : _root_.Digraph V) (c : V → ℝ) (r : V) (B : ℝ) : Prop :=
  IsBoundedRootDist D c r B

theorem IsBoundedRootDist.cost_le [DecidableEq V] {D : _root_.Digraph V} {c : V → ℝ} {r : V}
    {F : ℝ} (hF : IsBoundedRootDist D c r F) (hc : ∀ w, 0 ≤ c w) (v : V) :
    c v ≤ F := by
  obtain ⟨P, hP⟩ := hF v
  exact (P.le_cost_of_mem hc P.end_mem_vertSet).trans hP

private lemma finset_sum_biUnion_le_of_nonneg {ι : Type*} [DecidableEq V] (X : Finset ι)
    (f : ι → Finset V) {c : V → ℝ} (hc : ∀ z, 0 ≤ c z) :
    ∑ z ∈ X.biUnion f, c z ≤ ∑ w ∈ X, ∑ z ∈ f w, c z := by
  classical
  induction X using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := c)
    have hint : 0 ≤ ∑ z ∈ f a ∩ s.biUnion f, c z := Finset.sum_nonneg fun z _ ↦ hc z
    linarith

/-- Merging two out-subtrees `T₁, T₂ : Digraph.OutSubtree D r` rooted at the same vertex `r` yields
an `OutSubtree D r` on `T₁.verts ∪ T₂.verts` of cost at most `T₁.weight c + T₂.weight c`. -/
theorem merge_outSubtrees [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T₁ T₂ : Digraph.OutSubtree D r) {c : V → ℝ} (hc : ∀ w, 0 ≤ c w) :
    ∃ T : Digraph.OutSubtree D r,
      T.verts = T₁.verts ∪ T₂.verts ∧
      T.weight c ≤ T₁.weight c + T₂.weight c := by
  let S := T₁.verts ∪ T₂.verts
  have hrS : r ∈ S := Finset.mem_union_left _ T₁.root_mem
  have hlift : ∀ {H : _root_.Digraph V}, H ≤ D →
      (∀ a b, H.Adj a b → a ∈ S ∧ b ∈ S) →
      ∀ {x y : V}, Relation.ReflTransGen H.Adj x y →
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) x y := by
    intro H hHD hmem x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨hbS, hcS⟩ := hmem _ _ hbc
      exact ih.tail ⟨hbS, hcS, hHD hbc⟩
  have hreach : ∀ v ∈ S,
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) r v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact hlift T₁.graph_le
        (fun a b hab ↦ ⟨Finset.mem_union_left _ (T₁.edge_mem hab).1,
          Finset.mem_union_left _ (T₁.edge_mem hab).2⟩) (T₁.reachable hv₁)
    · exact hlift T₂.graph_le
        (fun a b hab ↦ ⟨Finset.mem_union_right _ (T₂.edge_mem hab).1,
          Finset.mem_union_right _ (T₂.edge_mem hab).2⟩) (T₂.reachable hv₂)
  obtain ⟨T, hTverts, _⟩ := Digraph.exists_spanning_outSubtree le_rfl hrS hreach
  refine ⟨T, hTverts, ?_⟩
  rw [Digraph.OutSubtree.weight_eq_sum, Digraph.OutSubtree.weight_eq_sum,
    Digraph.OutSubtree.weight_eq_sum, hTverts]
  have hun := Finset.sum_union_inter (s₁ := T₁.verts) (s₂ := T₂.verts) (f := c)
  have hint : 0 ≤ ∑ x ∈ T₁.verts ∩ T₂.verts, c x := Finset.sum_nonneg fun x _ ↦ hc x
  linarith

/-- Attaching a simple directed path `P : SimpleDirPath D r u` to a local out-subtree
`S : Digraph.OutSubtree D u` yields a rooted `OutSubtree D r` on `P.vertSet ∪ S.verts` whose cost
is at least `max (P.cost c) (S.weight c)` and at most `P.cost c + ∑ x ∈ S.verts.erase u, c x`. -/
theorem attach_path_to_outSubtree [DecidableEq V] {D : _root_.Digraph V} {r u : V}
    (P : SimpleDirPath D r u) (S : Digraph.OutSubtree D u) {c : V → ℝ} (hc : ∀ w, 0 ≤ c w) :
    ∃ T : Digraph.OutSubtree D r,
      T.verts = P.vertSet ∪ S.verts ∧
      P.vertSet ⊆ T.verts ∧
      S.verts ⊆ T.verts ∧
      P.cost c ≤ T.weight c ∧
      S.weight c ≤ T.weight c ∧
      T.weight c ≤ P.cost c + ∑ x ∈ S.verts.erase u, c x := by
  let W := P.vertSet ∪ S.verts
  have hrW : r ∈ W := Finset.mem_union_left _ P.start_mem_vertSet
  have hmono_P : ∀ {x y : V},
      Relation.ReflTransGen (fun a b ↦ a ∈ P.vertSet ∧ b ∈ P.vertSet ∧ D.Adj a b) x y →
      Relation.ReflTransGen (fun a b ↦ a ∈ W ∧ b ∈ W ∧ D.Adj a b) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact ih.tail ⟨Finset.mem_union_left _ hbc.1, Finset.mem_union_left _ hbc.2.1, hbc.2.2⟩
  have hmono_S : ∀ {x y : V},
      Relation.ReflTransGen S.graph.Adj x y →
      Relation.ReflTransGen (fun a b ↦ a ∈ W ∧ b ∈ W ∧ D.Adj a b) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact ih.tail ⟨Finset.mem_union_right _ (S.edge_mem hbc).1,
        Finset.mem_union_right _ (S.edge_mem hbc).2, S.graph_le hbc⟩
  have hreachW : ∀ z ∈ W,
      Relation.ReflTransGen (fun a b ↦ a ∈ W ∧ b ∈ W ∧ D.Adj a b) r z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzP | hzS
    · exact hmono_P (P.reflTransGen_in_vertSet z hzP)
    · exact (hmono_P (P.reflTransGen_in_vertSet u P.end_mem_vertSet)).trans
        (hmono_S (S.reachable hzS))
  obtain ⟨T, hTverts, _⟩ := Digraph.exists_spanning_outSubtree le_rfl hrW hreachW
  have hW_eq : W = P.vertSet ∪ S.verts.erase u := by
    ext z
    simp only [W, Finset.mem_union, Finset.mem_erase]
    by_cases hzu : z = u
    · subst z
      exact ⟨fun _ ↦ Or.inl P.end_mem_vertSet, fun _ ↦ Or.inl P.end_mem_vertSet⟩
    · simp [hzu]
  have hsubP : P.vertSet ⊆ T.verts := hTverts ▸ Finset.subset_union_left
  have hsubS : S.verts ⊆ T.verts := hTverts ▸ Finset.subset_union_right
  refine ⟨T, hTverts, hsubP, hsubS,
    by
      rw [SimpleDirPath.cost_eq_sum, Digraph.OutSubtree.weight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubP fun z _ _ ↦ hc z,
    by
      rw [Digraph.OutSubtree.weight_eq_sum, Digraph.OutSubtree.weight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubS fun z _ _ ↦ hc z, ?_⟩
  rw [Digraph.OutSubtree.weight_eq_sum, hTverts, hW_eq]
  have hun := Finset.sum_union_inter (s₁ := P.vertSet) (s₂ := S.verts.erase u) (f := c)
  have hint : 0 ≤ ∑ x ∈ P.vertSet ∩ S.verts.erase u, c x :=
    Finset.sum_nonneg fun x _ ↦ hc x
  rw [SimpleDirPath.cost_eq_sum]
  linarith

/-- Connecting a finite set `X` of anchor vertices from `r` via bounded-cost simple paths and
attaching local paths inside `insert w U` produces a spanning `OutSubtree D r` containing `Tgt` of
weight at most `|X| * F + ∑ u ∈ U, c u` (or `c r` when `X = ∅` and `Tgt = ∅`). -/
theorem exists_outSubtree_of_paths_and_local [DecidableEq V] {D : _root_.Digraph V} {r : V}
    {c : V → ℝ} {F : ℝ} (hc : ∀ w, 0 ≤ c w) (hF : IsBoundedRootDist D c r F)
    (X U Tgt : Finset V) (hX_reach : ∀ t ∈ Tgt, ∃ w ∈ X,
      Nonempty (SimpleDirPath (induceDigraph D (insert w U)) w t)) :
    ∃ T : Digraph.OutSubtree D r,
      Tgt ⊆ T.verts ∧
      (X.Nonempty → T.weight c ≤ (X.card : ℝ) * F + ∑ u ∈ U, c u) ∧
      (X = ∅ → Tgt = ∅ → T.weight c = c r) := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · by_cases hTgt : Tgt = ∅
    · subst hTgt
      refine ⟨Digraph.OutSubtree.singleton D r, Finset.empty_subset _,
        fun ⟨x, hx⟩ ↦ absurd hx (Finset.notMem_empty x), fun _ _ ↦ by simp⟩
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hTgt
      obtain ⟨w, hw, _⟩ := hX_reach t ht
      exact absurd hw (Finset.notMem_empty w)
  · choose P₁ hP₁_cost using fun w : V ↦ hF w
    have hTgt_w : ∀ t ∈ Tgt, ∃ w ∈ X, ∃ P₂ : SimpleDirPath D w t, P₂.vertSet ⊆ insert w U := by
      intro t ht
      obtain ⟨w, hwX, ⟨P₂⟩⟩ := hX_reach t ht
      refine ⟨w, hwX, P₂.mono (induceDigraph_le D (insert w U)), ?_⟩
      intro z hz
      have hz_l : z ∈ P₂.verts := List.mem_toFinset.mp hz
      rcases hP₂ : P₂.verts with _ | ⟨a, rest⟩
      · exact absurd hP₂ P₂.ne_nil
      · rcases rest with _ | ⟨b, rest'⟩
        · have hzw : z = w := by
            have hh := P₂.head_eq
            simp only [hP₂, List.mem_singleton, List.head_cons] at hz_l hh
            exact hz_l.trans hh
          exact hzw ▸ Finset.mem_insert_self w U
        · have hch := P₂.isChain
          rw [hP₂] at hch hz_l
          have hall : ∀ (rl : List V) (x y : V),
              (x :: y :: rl).IsChain (induceDigraph D (insert w U)).Adj →
              ∀ q ∈ (x :: y :: rl), q ∈ insert w U := by
            intro rl
            induction rl with
            | nil =>
              intro x y h_c q hq
              obtain ⟨hxy, _⟩ := List.isChain_cons_cons.mp h_c
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hxy.1
              · rw [List.mem_singleton.mp hq']
                exact hxy.2.1
            | cons y₂ rl' ih =>
              intro x y h_c q hq
              obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp h_c
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hxy.1
              · exact ih y y₂ hrest q hq'
          exact hall rest' a b hch z hz_l
    choose wOf hwOf_mem P₂Of hP₂Of_sub using fun (t : {t // t ∈ Tgt}) ↦ hTgt_w t.1 t.2
    let S₁ : Finset V := X.biUnion fun w ↦ (P₁ w).vertSet
    let S₂ : Finset V := Tgt.attach.biUnion fun t ↦ (P₂Of t).vertSet
    let S : Finset V := S₁ ∪ S₂
    obtain ⟨w₀, hw₀X⟩ := hXne
    have hrS₁ : r ∈ S₁ :=
      Finset.mem_biUnion.mpr ⟨w₀, hw₀X, (P₁ w₀).start_mem_vertSet⟩
    have hrS : r ∈ S := Finset.mem_union_left S₂ hrS₁
    have hreachS : ∀ z ∈ S,
        Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ D.Adj x y) r z := by
      have hmono_rtg : ∀ {A : Finset V} (hAS : A ⊆ S) {x y : V},
          Relation.ReflTransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ D.Adj a b) x y →
          Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) x y := by
        intro A hAS x y hxy
        induction hxy with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail ⟨hAS hbc.1, hAS hbc.2.1, hbc.2.2⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · obtain ⟨w, hwX, hzw⟩ := Finset.mem_biUnion.mp hz₁
        have hsub : (P₁ w).vertSet ⊆ S :=
          (Finset.subset_biUnion_of_mem (fun x ↦ (P₁ x).vertSet) hwX).trans
            Finset.subset_union_left
        exact hmono_rtg hsub ((P₁ w).reflTransGen_in_vertSet z hzw)
      · obtain ⟨t, _, hzt⟩ := Finset.mem_biUnion.mp hz₂
        let w := wOf t
        have hwX : w ∈ X := hwOf_mem t
        have hsub₁ : (P₁ w).vertSet ⊆ S :=
          (Finset.subset_biUnion_of_mem (fun x ↦ (P₁ x).vertSet) hwX).trans
            Finset.subset_union_left
        have hr_w := hmono_rtg hsub₁
          ((P₁ w).reflTransGen_in_vertSet w (P₁ w).end_mem_vertSet)
        have hsub₂ : (P₂Of t).vertSet ⊆ S :=
          (Finset.subset_biUnion_of_mem (fun x : {t // t ∈ Tgt} ↦ (P₂Of x).vertSet)
            (Finset.mem_attach Tgt t)).trans Finset.subset_union_right
        have hw_z := hmono_rtg hsub₂ ((P₂Of t).reflTransGen_in_vertSet z hzt)
        exact hr_w.trans hw_z
    obtain ⟨T, hTverts, _⟩ := Digraph.exists_spanning_outSubtree le_rfl hrS hreachS
    have hTgt_sub : Tgt ⊆ T.verts := by
      rw [hTverts]
      intro t ht
      exact Finset.mem_union_right S₁
        (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach Tgt ⟨t, ht⟩,
          (P₂Of ⟨t, ht⟩).end_mem_vertSet⟩)
    have hS_sub : S ⊆ S₁ ∪ U := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · exact Finset.mem_union_left U hz₁
      · obtain ⟨t, _, hzt⟩ := Finset.mem_biUnion.mp hz₂
        have hmem_ins := hP₂Of_sub t hzt
        rcases Finset.mem_insert.mp hmem_ins with rfl | hzU
        · exact Finset.mem_union_left U
            (Finset.mem_biUnion.mpr ⟨wOf t, hwOf_mem t, (P₁ (wOf t)).end_mem_vertSet⟩)
        · exact Finset.mem_union_right S₁ hzU
    refine ⟨T, hTgt_sub, fun _ ↦ ?_,
      fun hEmpty _ ↦ absurd (hEmpty ▸ hw₀X) (Finset.notMem_empty w₀)⟩
    calc
      T.weight c = ∑ z ∈ S, c z := by rw [Digraph.OutSubtree.weight_eq_sum, hTverts]
      _ ≤ ∑ z ∈ S₁ ∪ U, c z := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun z _ _ ↦ hc z
      _ ≤ ∑ z ∈ S₁, c z + ∑ u ∈ U, c u := by
        have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := U) (f := c)
        have h_int : 0 ≤ ∑ z ∈ S₁ ∩ U, c z := Finset.sum_nonneg fun z _ ↦ hc z
        linarith
      _ ≤ (∑ w ∈ X, ∑ z ∈ (P₁ w).vertSet, c z) + ∑ u ∈ U, c u :=
        add_le_add (finset_sum_biUnion_le_of_nonneg X (fun w ↦ (P₁ w).vertSet) hc) le_rfl
      _ ≤ (∑ _w ∈ X, F) + ∑ u ∈ U, c u :=
        add_le_add (Finset.sum_le_sum fun w _ ↦ hP₁_cost w) le_rfl
      _ = (X.card : ℝ) * F + ∑ u ∈ U, c u := by simp [nsmul_eq_mul]

end PathsAndDistances

section ProblemsAndUndirectedTrees

variable {V : Type*}

/-- Finite undirected tree of `G : SimpleGraph V` containing root `r`
(`Preliminaries.tex:7, 49`). -/
structure UndirRootedTree (G : SimpleGraph V) (r : V) where
  /-- Finite vertex set of the tree. -/
  verts : Finset V
  /-- Underlying `G.Subgraph`. -/
  subgraph : G.Subgraph
  /-- Root `r` belongs to `verts`. -/
  root_mem : r ∈ verts
  /-- `subgraph.verts` equals `verts`. -/
  verts_eq : subgraph.verts = (verts : Set V)
  /-- `subgraph` is an undirected tree (`SimpleGraph.IsTree`). -/
  isTree : subgraph.coe.IsTree

/-- Cost `c(T) = ∑ v ∈ V(T), c v` of an undirected rooted tree `T`. -/
@[expose]
def UndirRootedTree.cost {G : SimpleGraph V} {r : V} (T : UndirRootedTree G r) (c : V → ℝ) : ℝ :=
  ∑ v ∈ T.verts, c v

theorem UndirRootedTree.cost_eq_sum {G : SimpleGraph V} {r : V} (T : UndirRootedTree G r)
    (c : V → ℝ) :
    T.cost c = ∑ v ∈ T.verts, c v := rfl

/-- Submodular prize `p(T) = p(V(T))` of an undirected rooted tree `T`. -/
@[expose]
def UndirRootedTree.prize {G : SimpleGraph V} {r : V} (T : UndirRootedTree G r)
    (p : Finset V → ℝ) : ℝ :=
  p T.verts

theorem UndirRootedTree.prize_eq {G : SimpleGraph V} {r : V} (T : UndirRootedTree G r)
    (p : Finset V → ℝ) :
    T.prize p = p T.verts := rfl

/-- Convert an `OutSubtree (Digraph.bidirected G) r` into an `UndirRootedTree G r`. -/
@[expose]
def outSubtreeToUndirRootedTree {G : SimpleGraph V} {r : V}
    (T : Digraph.OutSubtree (Digraph.bidirected G) r) : UndirRootedTree G r where
  verts := T.verts
  subgraph := T.toSimpleSubgraph
  root_mem := T.root_mem
  verts_eq := T.toSimpleSubgraph_verts
  isTree := T.toSimpleSubgraph_isTree

@[simp]
theorem outSubtreeToUndirRootedTree_verts {G : SimpleGraph V} {r : V}
    (T : Digraph.OutSubtree (Digraph.bidirected G) r) :
    (outSubtreeToUndirRootedTree T).verts = T.verts := rfl

theorem outSubtreeToUndirRootedTree_cost {G : SimpleGraph V} {r : V}
    (T : Digraph.OutSubtree (Digraph.bidirected G) r) (c : V → ℝ) :
    (outSubtreeToUndirRootedTree T).cost c = T.weight c := by
  rw [UndirRootedTree.cost_eq_sum, outSubtreeToUndirRootedTree_verts,
    Digraph.OutSubtree.weight_eq_sum]

/-- Orient an `UndirRootedTree G r` away from `r` into an `OutSubtree (Digraph.bidirected G) r`
preserving the exact vertex set. -/
theorem UndirRootedTree.exists_outSubtree {G : SimpleGraph V} {r : V} (T : UndirRootedTree G r) :
    ∃ T_dir : Digraph.OutSubtree (Digraph.bidirected G) r, T_dir.verts = T.verts := by
  obtain ⟨hconn, _⟩ := T.isTree
  exact Digraph.exists_outSubtree_of_connected_subgraph
    (SimpleGraph.Subgraph.connected_iff'.mpr hconn) T.verts_eq.symm T.root_mem

/-- Instance of **Node-Weighted Directed Steiner Tree (`DSteinerT`)** (`Preliminaries.tex:38`). -/
structure DSteinerTInstance (V : Type*) where
  /-- Input directed graph `D = (V, A)`. -/
  D : _root_.Digraph V
  /-- Nonnegative vertex cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Nonnegativity of vertex costs. -/
  c_nonneg : ∀ v, 0 ≤ c v
  /-- Root vertex `r ∈ V`. -/
  r : V
  /-- Set of terminal vertices `K ⊆ V`. -/
  K : Finset V

/-- `T` is a feasible `DSteinerT` solution when `K ⊆ V(T)` (`Preliminaries.tex:38`). -/
@[expose]
def DSteinerTInstance.IsFeasible (I : DSteinerTInstance V)
    (T : Digraph.OutSubtree I.D I.r) : Prop :=
  I.K ⊆ T.verts

/-- Instance of **Budgeted Directed Rooted Additive Tree (`B-DRAT`)** (`Preliminaries.tex:34`). -/
structure BDRATInstance (V : Type*) where
  /-- Input directed graph `D = (V, A)`. -/
  D : _root_.Digraph V
  /-- Nonnegative vertex cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Nonnegative additive vertex prize function `p : V → ℝ`. -/
  p : V → ℝ
  /-- Nonnegativity of costs. -/
  c_nonneg : ∀ v, 0 ≤ c v
  /-- Nonnegativity of prizes. -/
  p_nonneg : ∀ v, 0 ≤ p v
  /-- Root vertex `r ∈ V`. -/
  r : V
  /-- Positive budget `B > 0`. -/
  B : ℝ
  /-- Positivity of budget `B`. -/
  B_pos : 0 < B

/-- `T` is feasible for `B-DRAT` when `c(T) ≤ B`. -/
@[expose]
def BDRATInstance.IsFeasible (I : BDRATInstance V) (T : Digraph.OutSubtree I.D I.r) : Prop :=
  T.weight I.c ≤ I.B

/-- `T` is a bicriteria `(β, α)`-approximate solution for `B-DRAT` (`Preliminaries.tex:54`). -/
@[expose]
def BDRATInstance.IsBicriteriaApprox (I : BDRATInstance V) (β α : ℝ)
    (T : Digraph.OutSubtree I.D I.r) : Prop :=
  T.weight I.c ≤ β * I.B ∧
    ∀ T_opt : Digraph.OutSubtree I.D I.r, I.IsFeasible T_opt →
      T_opt.weight I.p / α ≤ T.weight I.p

/-- Instance of **Quota Directed Rooted Additive Tree (`Q-DRAT`)** (`Preliminaries.tex:36`). -/
structure QDRATInstance (V : Type*) where
  /-- Input directed graph `D = (V, A)`. -/
  D : _root_.Digraph V
  /-- Nonnegative vertex cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Nonnegative additive vertex prize function `p : V → ℝ`. -/
  p : V → ℝ
  /-- Nonnegativity of costs. -/
  c_nonneg : ∀ v, 0 ≤ c v
  /-- Nonnegativity of prizes. -/
  p_nonneg : ∀ v, 0 ≤ p v
  /-- Root vertex `r ∈ V`. -/
  r : V
  /-- Positive prize quota `Q > 0`. -/
  Q : ℝ
  /-- Positivity of quota `Q`. -/
  Q_pos : 0 < Q

/-- `T` is feasible for `Q-DRAT` when `p(T) ≥ Q`. -/
@[expose]
def QDRATInstance.IsFeasible (I : QDRATInstance V) (T : Digraph.OutSubtree I.D I.r) : Prop :=
  I.Q ≤ T.weight I.p

/-- `T` is a bicriteria `(β, α)`-approximate solution for `Q-DRAT` (`Preliminaries.tex:54`). -/
@[expose]
def QDRATInstance.IsBicriteriaApprox (I : QDRATInstance V) (β α : ℝ)
    (T : Digraph.OutSubtree I.D I.r) : Prop :=
  I.Q / β ≤ T.weight I.p ∧
    ∀ T_opt : Digraph.OutSubtree I.D I.r, I.IsFeasible T_opt →
      T.weight I.c ≤ α * T_opt.weight I.c

/-- Instance of **Budgeted Undirected Rooted Submodular Tree (`B-URST`)**
(`Preliminaries.tex:49`). -/
structure BURSTInstance (V : Type*) [DecidableEq V] where
  /-- Input undirected simple graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- Nonnegative vertex cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Nonnegative monotone submodular prize function `p : Finset V → ℝ`. -/
  p : Finset V → ℝ
  /-- Nonnegativity of costs. -/
  c_nonneg : ∀ v, 0 ≤ c v
  /-- Nonnegativity of prizes. -/
  p_nonneg : ∀ S, 0 ≤ p S
  /-- Monotonicity of `p`. -/
  p_mono : Monotone p
  /-- Submodularity of `p`. -/
  p_submod : TauCeti.IsSubmodular p
  /-- Root vertex `r ∈ V`. -/
  r : V
  /-- Positive budget `B > 0`. -/
  B : ℝ
  /-- Positivity of budget `B`. -/
  B_pos : 0 < B

/-- Instance of **Quota Undirected Rooted Submodular Tree (`Q-URST`)** (`Preliminaries.tex:51`). -/
structure QURSTInstance (V : Type*) [DecidableEq V] where
  /-- Input undirected simple graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- Nonnegative vertex cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Nonnegative monotone submodular prize function `p : Finset V → ℝ`. -/
  p : Finset V → ℝ
  /-- Nonnegativity of costs. -/
  c_nonneg : ∀ v, 0 ≤ c v
  /-- Nonnegativity of prizes. -/
  p_nonneg : ∀ S, 0 ≤ p S
  /-- Monotonicity of `p`. -/
  p_mono : Monotone p
  /-- Submodularity of `p`. -/
  p_submod : TauCeti.IsSubmodular p
  /-- Root vertex `r ∈ V`. -/
  r : V
  /-- Positive quota `Q > 0`. -/
  Q : ℝ
  /-- Positivity of quota `Q`. -/
  Q_pos : 0 < Q

end ProblemsAndUndirectedTrees

section LinearPrograms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility of `(x, f)` for `LP-DST` (`Summary-Contribution.tex:19-26`). -/
@[expose]
def IsFeasibleDSTLP (I : DSteinerTInstance V) (x : V → ℝ)
    (f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ t ∈ I.K, ∀ P : SimpleDirPath I.D I.r t, 0 ≤ f t P ∧ f t P ≤ 1) ∧
  (∀ t ∈ I.K, ∑ P : SimpleDirPath I.D I.r t, f t P = 1) ∧
  (∀ t ∈ I.K, ∀ v : V,
    (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath I.D I.r t ↦ v ∈ P.vertSet), f t P) ≤ x v)

/-- Feasibility of `(x, f)` for `(Const-DRAT)` (`DRAT+QDRAT.tex:40-48`). -/
@[expose]
def IsFeasibleConstDRAT (D : _root_.Digraph V) (r : V) (c p : V → ℝ) (B Q : ℝ) (x : V → ℝ)
    (f : ∀ v : V, SimpleDirPath D r v → ℝ) : Prop :=
  Q ≤ ∑ v : V, x v * p v ∧
  ∑ v : V, x v * c v ≤ B ∧
  (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ v : V, v ≠ r → ∀ P : SimpleDirPath D r v, 0 ≤ f v P ∧ f v P ≤ 1) ∧
  (∀ v : V, v ≠ r → ∑ P : SimpleDirPath D r v, f v P = x v) ∧
  (∀ v : V, v ≠ r → ∀ w : V, w ≠ v →
    (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), f v P) ≤ x w)

/-- Feasibility of `(x, f)` for `(Const-URST)` (`URST+QURST.tex:52-61`). -/
@[expose]
def IsFeasibleConstURST (G : SimpleGraph V) (r : V) (c : V → ℝ) (p : Finset V → ℝ) (B Q : ℝ)
    (x : V → ℝ) (f : ∀ v : V, SimpleDirPath (Digraph.bidirected G) r v → ℝ) : Prop :=
  (∀ S : Finset V, ∑ v ∈ S, x v * p {v} ≤ p S) ∧
  Q ≤ ∑ v : V, x v * p {v} ∧
  ∑ v : V, x v * c v ≤ B ∧
  (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ v : V, v ≠ r → ∀ P : SimpleDirPath (Digraph.bidirected G) r v, 0 ≤ f v P ∧ f v P ≤ 1) ∧
  (∀ v : V, v ≠ r → ∑ P : SimpleDirPath (Digraph.bidirected G) r v, f v P = x v) ∧
  (∀ v : V, v ≠ r → ∀ w : V, w ≠ v →
    (∑ P ∈ Finset.univ.filter
        (fun P : SimpleDirPath (Digraph.bidirected G) r v ↦ w ∈ P.vertSet), f v P) ≤
      (Fintype.card V : ℝ) * x w)

end LinearPrograms

end Papers.arxiv_2211_03653
