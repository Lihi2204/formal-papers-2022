module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Relation.Acyclic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Directed Feedback Vertex Set and Mixed Cover Problems

This module defines the foundational objects for the Lean 4 formalization of
Alex Meiburg, *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set*
(`arXiv:2208.01119`, `main.tex`).

## Main definitions

* `Papers.arxiv_2208_01119.deleteVerts`: vertex deletion in a `Digraph V`.
* `Papers.arxiv_2208_01119.induceDigraph`: induced subdigraph on a vertex set `U : Set V`.
* `Papers.arxiv_2208_01119.IsDirCycle`: simple directed cycle in a `Digraph V`
  (matching `CslibFrontier`'s `Cycle.Chain` formulation).
* `Papers.arxiv_2208_01119.HasChord`, `Papers.arxiv_2208_01119.IsChordlessCycle`:
  chordless (minimal) directed cycles (Section 2, `main.tex:76`).
* `Papers.arxiv_2208_01119.IsDFVS`, `Papers.arxiv_2208_01119.dfvsNum`:
  directed feedback vertex sets and minimum DFVS cardinality (Section 1, `main.tex:63`).
* `Papers.arxiv_2208_01119.IsMILPFeasible`, `Papers.arxiv_2208_01119.IsChordlessMILPFeasible`:
  binary integer linear programming formulations of DFVS (Section 2, `main.tex:68-76`).
* `Papers.arxiv_2208_01119.MixedCoverProblem`: combined vertex-cover (size-2 sets),
  hyperedge ("big set"), and DFVS constraint problem (Section 3.3, `main.tex:129-144`).

## Main results

* `isDFVS_iff_hits_cycles`: a set `S` is a DFVS iff it intersects every simple directed cycle.
* `exists_chordlessCycle_subset`: every simple directed cycle contains a chordless directed cycle
  on a subset of its vertices.
* `isDFVS_iff_hits_chordlessCycles`: a set `S` is a DFVS iff it hits every chordless cycle
  (Section 2, `main.tex:76`).
* `isMILPFeasible_iff_chordlessMILPFeasible`: exact equivalence between the all-cycle and
  chordless-cycle binary ILP formulations (`main.tex:68-76`).
* `cutting_plane_optimal`, `cutting_plane_progress`: correctness and strict-progress property
  of the iterative lazy-constraint MILP loop (Section 3.4, `main.tex:161`).
-/

public section

namespace Papers.arxiv_2208_01119

variable {V : Type*}

/-! ### Digraph operations and directed cycles -/

/-- Delete a set of vertices `S` from a directed graph `G` by removing all arcs incident to `S`. -/
def deleteVerts (G : Digraph V) (S : Set V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S

@[simp]
theorem deleteVerts_adj {G : Digraph V} {S : Set V} {u v : V} :
    (deleteVerts G S).Adj u v ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S :=
  Iff.rfl

/-- Delete a set of directed arcs `E` from a directed graph `G`. -/
def deleteArcs (G : Digraph V) (E : Set (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ E

@[simp]
theorem deleteArcs_adj {G : Digraph V} {E : Set (V × V)} {u v : V} :
    (deleteArcs G E).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ E :=
  Iff.rfl

/-- Induced subdigraph of `G` on vertex set `U` (retaining arcs with both endpoints in `U`). -/
def induceDigraph (G : Digraph V) (U : Set V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∈ U ∧ v ∈ U

@[simp]
theorem induceDigraph_adj {G : Digraph V} {U : Set V} {u v : V} :
    (induceDigraph G U).Adj u v ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U :=
  Iff.rfl

/-- Reversal (transpose) of a directed graph. -/
def reverseDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp]
theorem reverseDigraph_adj {G : Digraph V} {u v : V} :
    (reverseDigraph G).Adj u v ↔ G.Adj v u :=
  Iff.rfl

theorem deleteVerts_union (G : Digraph V) (S T : Set V) :
    deleteVerts (deleteVerts G S) T = deleteVerts G (S ∪ T) := by
  ext u v
  simp only [deleteVerts_adj, Set.mem_union, not_or]
  tauto

theorem deleteVerts_induce (G : Digraph V) (U S : Set V) :
    deleteVerts (induceDigraph G U) S = induceDigraph (deleteVerts G S) U := by
  ext u v
  simp only [deleteVerts_adj, induceDigraph_adj]
  tauto

/-- A simple directed cycle in `G`: a nonempty duplicate-free list whose cyclic successors are
adjacent in `G`. -/
def IsDirCycle (G : Digraph V) (c : List V) : Prop :=
  c ≠ [] ∧ c.Nodup ∧ (c : Cycle V).Chain G.Adj

theorem isDirCycle_iff {G : Digraph V} {c : List V} :
    IsDirCycle G c ↔ c ≠ [] ∧ c.Nodup ∧ (c : Cycle V).Chain G.Adj :=
  Iff.rfl

theorem IsDirCycle.mk {G : Digraph V} {c : List V} (hne : c ≠ []) (hnd : c.Nodup)
    (hch : (c : Cycle V).Chain G.Adj) : IsDirCycle G c :=
  ⟨hne, hnd, hch⟩

theorem IsDirCycle.ne_nil {G : Digraph V} {c : List V} (hc : IsDirCycle G c) : c ≠ [] :=
  hc.1

theorem IsDirCycle.nodup {G : Digraph V} {c : List V} (hc : IsDirCycle G c) : c.Nodup :=
  hc.2.1

theorem IsDirCycle.chain {G : Digraph V} {c : List V} (hc : IsDirCycle G c) :
    (c : Cycle V).Chain G.Adj :=
  hc.2.2

/-- Helper characterization of `Cycle.Chain` in terms of index arithmetic modulo `c.length`. -/
theorem cycle_chain_iff_forall_idx {r : V → V → Prop} {c : List V} (hne : c ≠ []) :
    (c : Cycle V).Chain r ↔
      ∀ i : Fin c.length,
        r c[i] c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
          Fin c.length)] := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons a l =>
    rw [Cycle.chain_coe_cons, List.isChain_iff_getElem]
    have hpos : 0 < (a :: l).length := by simp
    constructor
    · intro h i
      have hlen : (a :: (l ++ [a])).length = (a :: l).length + 1 := by simp
      have hi : i.val + 1 < (a :: (l ++ [a])).length := by
        rw [hlen]
        exact Nat.add_lt_add_right i.isLt 1
      have hstep := h i.val hi
      have hlhs : (a :: (l ++ [a]))[i.val] = (a :: l)[i.val] := by
        obtain ⟨iv, hiv⟩ := i
        cases iv with
        | zero => simp
        | succ k =>
          have hk : k < l.length := by
            simp only [List.length_cons] at hiv
            omega
          simp [List.getElem_append_left hk]
      have hrhs : (a :: (l ++ [a]))[i.val + 1] =
          (a :: l)[(⟨(i.val + 1) % (a :: l).length, Nat.mod_lt _ hpos⟩ : Fin (a :: l).length)] := by
        by_cases hlast : i.val + 1 = (a :: l).length
        · have hmod : (i.val + 1) % (a :: l).length = 0 := by rw [hlast, Nat.mod_self]
          simp only [Fin.getElem_fin, hmod, List.getElem_cons_zero]
          have hidx : i.val = l.length := by
            simp only [List.length_cons] at hlast
            omega
          simp [hidx]
        · have hlt : i.val + 1 < (a :: l).length := Nat.lt_of_le_of_ne i.isLt hlast
          have hmod : (i.val + 1) % (a :: l).length = i.val + 1 := Nat.mod_eq_of_lt hlt
          simp only [Fin.getElem_fin, hmod]
          have hlt' : i.val < l.length := by
            simp only [List.length_cons] at hlt
            omega
          simp [List.getElem_append_left hlt']
      rw [hlhs, hrhs] at hstep
      exact hstep
    · intro h k hk
      have hlen : (a :: (l ++ [a])).length = (a :: l).length + 1 := by simp
      have hk' : k < (a :: l).length := by omega
      have hstep := h ⟨k, hk'⟩
      have hlhs : (a :: (l ++ [a]))[k] = (a :: l)[k] := by
        cases k with
        | zero => simp
        | succ m =>
          have hm : m < l.length := by
            simp only [List.length_cons] at hk'
            omega
          simp [List.getElem_append_left hm]
      have hrhs : (a :: (l ++ [a]))[k + 1] =
          (a :: l)[(⟨(k + 1) % (a :: l).length, Nat.mod_lt _ hpos⟩ : Fin (a :: l).length)] := by
        by_cases hlast : k + 1 = (a :: l).length
        · have hmod : (k + 1) % (a :: l).length = 0 := by rw [hlast, Nat.mod_self]
          simp only [Fin.getElem_fin, hmod, List.getElem_cons_zero]
          have hidx : k = l.length := by
            simp only [List.length_cons] at hlast
            omega
          simp [hidx]
        · have hlt : k + 1 < (a :: l).length := Nat.lt_of_le_of_ne hk' hlast
          have hmod : (k + 1) % (a :: l).length = k + 1 := Nat.mod_eq_of_lt hlt
          simp only [Fin.getElem_fin, hmod]
          have hlt' : k < l.length := by
            simp only [List.length_cons] at hlt
            omega
          simp [List.getElem_append_left hlt']
      rw [hlhs, hrhs]
      exact hstep

/-- A directed cycle `c` has a *chord* in `G` if there is an arc from `c[i]` to `c[j]` that is
not the cycle arc `(c[i], c[(i + 1) % c.length])`. -/
def HasChord (G : Digraph V) (c : List V) : Prop :=
  ∃ i j : Fin c.length, G.Adj c[i] c[j] ∧ j.val ≠ (i.val + 1) % c.length

theorem hasChord_iff {G : Digraph V} {c : List V} :
    HasChord G c ↔ ∃ i j : Fin c.length, G.Adj c[i] c[j] ∧ j.val ≠ (i.val + 1) % c.length :=
  Iff.rfl

/-- A *chordless* (minimal) directed cycle in `G` (Section 2, `main.tex:76`). -/
def IsChordlessCycle (G : Digraph V) (c : List V) : Prop :=
  IsDirCycle G c ∧ ¬ HasChord G c

theorem isChordlessCycle_iff {G : Digraph V} {c : List V} :
    IsChordlessCycle G c ↔ IsDirCycle G c ∧ ¬ HasChord G c :=
  Iff.rfl

theorem IsChordlessCycle.mk {G : Digraph V} {c : List V} (hc : IsDirCycle G c)
    (hnc : ¬ HasChord G c) : IsChordlessCycle G c :=
  ⟨hc, hnc⟩

theorem IsChordlessCycle.isDirCycle {G : Digraph V} {c : List V} (hc : IsChordlessCycle G c) :
    IsDirCycle G c :=
  hc.1

theorem IsChordlessCycle.not_hasChord {G : Digraph V} {c : List V} (hc : IsChordlessCycle G c) :
    ¬ HasChord G c :=
  hc.2

theorem IsDirCycle.of_le {G H : Digraph V} (hGH : G ≤ H) {c : List V} (hc : IsDirCycle G c) :
    IsDirCycle H c :=
  ⟨hc.1, hc.2.1, hc.2.2.imp fun _ _ hadj ↦ hGH hadj⟩

theorem isDirCycle_deleteVerts_iff {G : Digraph V} {S : Set V} {c : List V} :
    IsDirCycle (deleteVerts G S) c ↔ IsDirCycle G c ∧ ∀ v ∈ c, v ∉ S := by
  constructor
  · rintro ⟨hne, hnd, hch⟩
    refine ⟨⟨hne, hnd, hch.imp fun _ _ h ↦ h.1⟩, fun v hv ↦ ?_⟩
    rw [cycle_chain_iff_forall_idx hne] at hch
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (hch ⟨i, hi⟩).2.1
  · rintro ⟨⟨hne, hnd, hch⟩, hdisj⟩
    refine ⟨hne, hnd, ?_⟩
    rw [cycle_chain_iff_forall_idx hne] at hch ⊢
    intro i
    exact ⟨hch i, hdisj _ (List.getElem_mem _), hdisj _ (List.getElem_mem _)⟩

theorem isDirCycle_induceDigraph_iff {G : Digraph V} {U : Set V} {c : List V} :
    IsDirCycle (induceDigraph G U) c ↔ IsDirCycle G c ∧ ∀ v ∈ c, v ∈ U := by
  have h : induceDigraph G U = deleteVerts G Uᶜ := by
    ext u v
    simp
  rw [h, isDirCycle_deleteVerts_iff]
  simp

theorem isChordlessCycle_induceDigraph_iff {G : Digraph V} {U : Set V} {c : List V} :
    IsChordlessCycle (induceDigraph G U) c ↔ IsChordlessCycle G c ∧ ∀ v ∈ c, v ∈ U := by
  constructor
  · rintro ⟨hc, hnc⟩
    rw [isDirCycle_induceDigraph_iff] at hc
    refine ⟨⟨hc.1, fun ⟨i, j, hadj, hne⟩ ↦ hnc ⟨i, j, ?_, hne⟩⟩, hc.2⟩
    exact ⟨hadj, hc.2 _ (List.getElem_mem _), hc.2 _ (List.getElem_mem _)⟩
  · rintro ⟨⟨hc, hnc⟩, hU⟩
    refine ⟨isDirCycle_induceDigraph_iff.mpr ⟨hc, hU⟩, fun ⟨i, j, hadj, hne⟩ ↦ ?_⟩
    exact hnc ⟨i, j, hadj.1, hne⟩

/-- Shortcutting a simple directed cycle along a chord produces a strictly shorter simple directed
cycle on a subset of its vertices. -/
theorem exists_shorter_dirCycle_of_hasChord {G : Digraph V} {c : List V}
    (hc : IsDirCycle G c) (hch : HasChord G c) :
    ∃ c' : List V, IsDirCycle G c' ∧ c' ⊆ c ∧ c'.length < c.length := by
  obtain ⟨hne, hnd, hchain⟩ := hc
  obtain ⟨i, j, hadj, hneq⟩ := hch
  by_cases hij : i.val = j.val
  · -- Self-loop chord `G.Adj c[i] c[i]` on a cycle of length ≥ 2 gives a 1-cycle `[c[i]]`.
    have hgt1 : 1 < c.length := by
      by_contra hle
      have hlen1 : c.length = 1 := by
        have hpos : 0 < c.length := List.length_pos_iff.mpr hne
        omega
      have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by omega
      simp [hlen1, hi0, hj0] at hneq
    have hloop : G.Adj c[i] c[i] := by
      have : c[j] = c[i] := by
        congr 1
        exact Fin.ext hij.symm
      rwa [this] at hadj
    refine ⟨[c[i]], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_⟩, ?_, by simpa using hgt1⟩
    · rw [Cycle.chain_coe_cons]
      simpa using hloop
    · intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact List.getElem_mem _
  · -- Non-loop chord from `c[i]` to `c[j]` with `j ≠ (i + 1) % n`:
    -- follow the arc `(c[i], c[j])` and then the cycle segment from `j` back to `i`.
    rw [cycle_chain_iff_forall_idx hne] at hchain
    let n := c.length
    have hn : 0 < n := List.length_pos_iff.mpr hne
    have hneq' : j.val ≠ (i.val + 1) % n := hneq
    let d := (i.val + n - j.val) % n
    have hd_pos : 0 < d := by
      change 0 < (i.val + n - j.val) % n
      by_cases hle : j.val ≤ i.val
      · have heq : (i.val + n - j.val) % n = i.val - j.val := by
          have : i.val + n - j.val = (i.val - j.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [heq]
        omega
      · have heq : (i.val + n - j.val) % n = i.val + n - j.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [heq]
        omega
    have hd_lt : d + 1 < n := by
      change (i.val + n - j.val) % n + 1 < n
      by_cases hle : j.val ≤ i.val
      · have heq : (i.val + n - j.val) % n = i.val - j.val := by
          have : i.val + n - j.val = (i.val - j.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [heq]
        by_contra hge
        have hi_last : i.val = n - 1 := by omega
        have hj_zero : j.val = 0 := by omega
        have hmod : (i.val + 1) % n = 0 := by
          have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        omega
      · have heq : (i.val + n - j.val) % n = i.val + n - j.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [heq]
        by_contra hge
        have hj_succ : j.val = i.val + 1 := by omega
        have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        omega
    let c' : List V :=
      List.ofFn fun k : Fin (d + 1) ↦ c[(⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin c.length)]
    have hc'_len : c'.length = d + 1 := List.length_ofFn
    have hc'_ne : c' ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [hc'_len] at this
    have hc'_sub : c' ⊆ c := by
      intro x hx
      simp only [c', List.mem_ofFn] at hx
      obtain ⟨k, rfl⟩ := hx
      exact List.getElem_mem _
    have hc'_nd : c'.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [c', List.getElem_ofFn] at hab
      have hidx := (List.nodup_iff_injective_getElem.mp hnd) hab
      have hmod : (j.val + a.val) % n = (j.val + b.val) % n := congrArg Fin.val hidx
      have ha : a.val < d + 1 := by simpa [hc'_len] using a.isLt
      have hb : b.val < d + 1 := by simpa [hc'_len] using b.isLt
      have ha_lt : a.val < n := by omega
      have hb_lt : b.val < n := by omega
      have hnat : a.val = b.val := by
        have h1 : (j.val + a.val) % n =
            if j.val + a.val < n then j.val + a.val else j.val + a.val - n := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (j.val + b.val) % n =
            if j.val + b.val < n then j.val + b.val else j.val + b.val - n := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hmod
        split_ifs at hmod <;> omega
      exact Fin.ext hnat
    have hc'_chain : (c' : Cycle V).Chain G.Adj := by
      rw [cycle_chain_iff_forall_idx hc'_ne]
      intro k
      have hget : ∀ m (hm : m < c'.length),
          c'[m] = c[(⟨(j.val + m) % n, Nat.mod_lt _ hn⟩ : Fin c.length)] := by
        intro m hm
        exact List.getElem_ofFn hm
      have hk : k.val < d + 1 := by simpa [hc'_len] using k.isLt
      have hk' : (k.val + 1) % c'.length < c'.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [Fin.getElem_fin, Fin.getElem_fin, hget k.val k.isLt, hget ((k.val + 1) % c'.length) hk']
      by_cases hlast : k.val = d
      · have hnext : (k.val + 1) % c'.length = 0 := by
          have h1 : k.val + 1 = c'.length := by omega
          rw [h1, Nat.mod_self]
        have hjd : (j.val + d) % n = i.val := by
          change (j.val + (i.val + n - j.val) % n) % n = i.val
          rw [Nat.add_mod_mod]
          have : j.val + (i.val + n - j.val) = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hL : c[(⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin c.length)] = c[i] := by
          congr 1
          exact Fin.ext (hlast ▸ hjd)
        have hR : c[(⟨(j.val + (k.val + 1) % c'.length) % n, Nat.mod_lt _ hn⟩ : Fin c.length)] =
            c[j] := by
          congr 1
          apply Fin.ext
          change (j.val + (k.val + 1) % c'.length) % n = j.val
          rw [hnext, add_zero, Nat.mod_eq_of_lt j.isLt]
        rw [hL, hR]
        exact hadj
      · have hnext : (k.val + 1) % c'.length = k.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hstep := hchain ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩
        have hmod : ((j.val + k.val) % n + 1) % n =
            (j.val + (k.val + 1) % c'.length) % n := by
          rw [hnext, Nat.mod_add_mod, add_assoc]
        have hR : c[(⟨((j.val + k.val) % n + 1) % c.length,
              Nat.mod_lt _ hn⟩ : Fin c.length)] =
            c[(⟨(j.val + (k.val + 1) % c'.length) % n, Nat.mod_lt _ hn⟩ : Fin c.length)] := by
          congr 1
          exact Fin.ext hmod
        rwa [← hR]
    exact ⟨c', ⟨hc'_ne, hc'_nd, hc'_chain⟩, hc'_sub, by simpa [hc'_len] using hd_lt⟩

/-- Every simple directed cycle in `G` contains a chordless directed cycle on a subset of its
vertices (`main.tex:76`). -/
theorem exists_chordlessCycle_subset {G : Digraph V} {c : List V} (hc : IsDirCycle G c) :
    ∃ c' : List V, IsChordlessCycle G c' ∧ c' ⊆ c := by
  induction hlen : c.length using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    by_cases hch : HasChord G c
    · obtain ⟨c₁, hc₁, hsub₁, hlt₁⟩ := exists_shorter_dirCycle_of_hasChord hc hch
      obtain ⟨c', hc', hsub'⟩ := ih c₁.length (hlen ▸ hlt₁) hc₁ rfl
      exact ⟨c', hc', List.Subset.trans hsub' hsub₁⟩
    · exact ⟨c, ⟨hc, hch⟩, List.Subset.refl _⟩

/-! ### Directed Feedback Vertex Sets (DFVS) -/

/-- A vertex set `S` is a *Directed Feedback Vertex Set* (DFVS) of `G` if deleting `S` leaves
an acyclic directed graph (`main.tex:63`). -/
def IsDFVS (G : Digraph V) (S : Set V) : Prop :=
  Relation.Acyclic (deleteVerts G S).Adj

theorem isDFVS_iff_acyclic {G : Digraph V} {S : Set V} :
    IsDFVS G S ↔ Relation.Acyclic (deleteVerts G S).Adj :=
  Iff.rfl

/-- `S` is a DFVS of `G` if and only if `S` hits every simple directed cycle of `G`. -/
theorem isDFVS_iff_hits_cycles {G : Digraph V} {S : Set V} :
    IsDFVS G S ↔ ∀ c : List V, IsDirCycle G c → ∃ v ∈ c, v ∈ S := by
  rw [isDFVS_iff_acyclic, Relation.acyclic_iff_forall_nodup_not_cycle_chain]
  constructor
  · intro h c hc
    by_contra hno
    push Not at hno
    have hdel : IsDirCycle (deleteVerts G S) c := isDirCycle_deleteVerts_iff.mpr ⟨hc, hno⟩
    exact h c hdel.1 hdel.2.1 hdel.2.2
  · intro h c hne hnd hch
    have hdel : IsDirCycle (deleteVerts G S) c := ⟨hne, hnd, hch⟩
    rw [isDirCycle_deleteVerts_iff] at hdel
    obtain ⟨v, hvc, hvS⟩ := h c hdel.1
    exact hdel.2 v hvc hvS

/-- **Minimal-cycle sufficiency (Section 2, `main.tex:76`)**: `S` is a DFVS of `G` if and only if
`S` hits every *chordless* (minimal) directed cycle of `G`. -/
theorem isDFVS_iff_hits_chordlessCycles {G : Digraph V} {S : Set V} :
    IsDFVS G S ↔ ∀ c : List V, IsChordlessCycle G c → ∃ v ∈ c, v ∈ S := by
  rw [isDFVS_iff_hits_cycles]
  constructor
  · intro h c hc
    exact h c hc.1
  · intro h c hc
    obtain ⟨c', hc', hsub⟩ := exists_chordlessCycle_subset hc
    obtain ⟨v, hvc', hvS⟩ := h c' hc'
    exact ⟨v, hsub hvc', hvS⟩

theorem isDFVS_univ (G : Digraph V) : IsDFVS G Set.univ := by
  rw [isDFVS_iff_hits_cycles]
  intro c hc
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c hc.1
  exact ⟨v, hv, Set.mem_univ v⟩

theorem IsDFVS.mono_set {G : Digraph V} {S T : Set V} (hST : S ⊆ T) (hS : IsDFVS G S) :
    IsDFVS G T := by
  rw [isDFVS_iff_hits_cycles] at hS ⊢
  intro c hc
  obtain ⟨v, hvc, hvS⟩ := hS c hc
  exact ⟨v, hvc, hST hvS⟩

theorem IsDFVS.mono_graph {G H : Digraph V} (hGH : G ≤ H) {S : Set V} (hH : IsDFVS H S) :
    IsDFVS G S := by
  rw [isDFVS_iff_hits_cycles] at hH ⊢
  intro c hc
  exact hH c (hc.of_le hGH)

theorem isDFVS_bot (S : Set V) : IsDFVS (⊥ : Digraph V) S := by
  rw [isDFVS_iff_hits_cycles]
  intro c ⟨hne, _, hch⟩
  rw [cycle_chain_iff_forall_idx hne] at hch
  have hpos : 0 < c.length := List.length_pos_iff.mpr hne
  exact (Digraph.bot_adj _ _).mp (hch ⟨0, hpos⟩) |>.elim

/-- The minimum cardinality of a Directed Feedback Vertex Set of `G` (in `ℕ∞`). -/
noncomputable def dfvsNum (G : Digraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : IsDFVS G S), S.encard

theorem dfvsNum_le_iff {G : Digraph V} {n : ℕ∞} :
    dfvsNum G ≤ n ↔ ∀ m : ℕ∞, (∀ S, IsDFVS G S → m ≤ S.encard) → m ≤ n := by
  simp [dfvsNum, iInf_le_iff]

theorem IsDFVS.dfvsNum_le {G : Digraph V} {S : Set V} (hS : IsDFVS G S) :
    dfvsNum G ≤ S.encard :=
  dfvsNum_le_iff.mpr fun _ hm ↦ hm S hS

/-- Every directed graph attains its minimum DFVS cardinality `dfvsNum G`. -/
theorem dfvsNum_exists (G : Digraph V) :
    ∃ S : Set V, S.encard = dfvsNum G ∧ IsDFVS G S := by
  have hne : Nonempty {S : Set V // IsDFVS G S} := ⟨⟨Set.univ, isDFVS_univ G⟩⟩
  obtain ⟨S, hS⟩ := @ENat.exists_eq_iInf _ hne (·.val.encard)
  exact ⟨S.val, hS ▸ iInf_subtype, S.property⟩

theorem dfvsNum_bot : dfvsNum (⊥ : Digraph V) = 0 :=
  nonpos_iff_eq_zero.mp (Set.encard_empty ▸ (isDFVS_bot (V := V) ∅).dfvsNum_le)

theorem dfvsNum_mono {G H : Digraph V} (hGH : G ≤ H) : dfvsNum G ≤ dfvsNum H := by
  obtain ⟨S, hcard, hS⟩ := dfvsNum_exists H
  rw [← hcard]
  exact (hS.mono_graph hGH).dfvsNum_le

theorem dfvsNum_congr {G H : Digraph V} (h : ∀ S : Set V, IsDFVS G S ↔ IsDFVS H S) :
    dfvsNum G = dfvsNum H := by
  simp only [dfvsNum, h]

/-! ### Binary MILP Formulation and Cutting-Plane Loop (Sections 2 & 3.4) -/

/-- Feasibility for the full-cycle binary ILP formulation of DFVS (Section 2, `main.tex:68-72`). -/
def IsMILPFeasible [DecidableEq V] (G : Digraph V) (x : V → ℕ) : Prop :=
  (∀ v, x v = 0 ∨ x v = 1) ∧ ∀ c : List V, IsDirCycle G c → 1 ≤ ∑ v ∈ c.toFinset, x v

/-- Feasibility for the chordless-cycle binary ILP formulation of DFVS
(Section 2, `main.tex:76`). -/
def IsChordlessMILPFeasible [DecidableEq V] (G : Digraph V) (x : V → ℕ) : Prop :=
  (∀ v, x v = 0 ∨ x v = 1) ∧ ∀ c : List V, IsChordlessCycle G c → 1 ≤ ∑ v ∈ c.toFinset, x v

/-- Support `{v | x v = 1}` of a binary assignment `x : V → ℕ`. -/
def milpSupport (x : V → ℕ) : Set V :=
  {v | x v = 1}

/-- A binary assignment `x` is MILP-feasible iff its support is a DFVS of `G` (`main.tex:68-72`). -/
theorem isMILPFeasible_iff_isDFVS [DecidableEq V] {G : Digraph V} {x : V → ℕ} :
    IsMILPFeasible G x ↔ (∀ v, x v = 0 ∨ x v = 1) ∧ IsDFVS G (milpSupport x) := by
  rw [IsMILPFeasible, isDFVS_iff_hits_cycles]
  refine and_congr_right fun hbin ↦ forall₂_congr fun c _ ↦ ?_
  constructor
  · intro hsum
    by_contra hno
    push Not at hno
    have hzero : ∑ v ∈ c.toFinset, x v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvc : v ∈ c := List.mem_toFinset.mp hv
      rcases hbin v with h0 | h1
      · exact h0
      · exact (hno v hvc h1).elim
    omega
  · rintro ⟨v, hvc, hv1⟩
    have hvmem : v ∈ c.toFinset := List.mem_toFinset.mpr hvc
    have hle : x v ≤ ∑ u ∈ c.toFinset, x u :=
      Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) hvmem
    rw [hv1] at hle
    exact hle

/-- **Chordless MILP equivalence (Section 2, `main.tex:76`)**: including only chordless directed
cycles yields the exact same feasible region as including all directed cycles. -/
theorem isMILPFeasible_iff_chordlessMILPFeasible [DecidableEq V] {G : Digraph V} {x : V → ℕ} :
    IsMILPFeasible G x ↔ IsChordlessMILPFeasible G x := by
  rw [isMILPFeasible_iff_isDFVS, isDFVS_iff_hits_chordlessCycles, IsChordlessMILPFeasible]
  refine and_congr_right fun hbin ↦ forall₂_congr fun c _ ↦ ?_
  constructor
  · rintro ⟨v, hvc, hv1⟩
    have hvmem : v ∈ c.toFinset := List.mem_toFinset.mpr hvc
    have hle : x v ≤ ∑ u ∈ c.toFinset, x u :=
      Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) hvmem
    rw [hv1] at hle
    exact hle
  · intro hsum
    by_contra hno
    push Not at hno
    have hzero : ∑ v ∈ c.toFinset, x v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvc : v ∈ c := List.mem_toFinset.mp hv
      rcases hbin v with h0 | h1
      · exact h0
      · exact (hno v hvc h1).elim
    omega

/-- On a finite vertex set, the objective `∑ v, x v` of a binary MILP solution equals the
cardinality `(milpSupport x).encard` of the corresponding DFVS. -/
theorem milp_obj_eq_encard [Fintype V] {x : V → ℕ}
    (hbin : ∀ v, x v = 0 ∨ x v = 1) :
    ((∑ v : V, x v : ℕ) : ℕ∞) = (milpSupport x).encard := by
  classical
  have hsum : ∑ v : V, x v = (Finset.univ.filter fun v ↦ x v = 1).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_of_ne (p := fun v ↦ x v = 1)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact (Finset.mem_filter.mp hv).2
    · intro v _ hne
      rcases hbin v with h0 | h1
      · exact (hne h0).elim
      · exact h1
  rw [hsum]
  have hset : milpSupport x = (Finset.univ.filter fun v ↦ x v = 1 : Set V) := by
    ext v
    simp [milpSupport]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]

/-- **Cutting-plane optimality (Section 3.4, `main.tex:161`)**: if `S` minimizes cardinality among
sets hitting a subcollection `𝒞` of directed cycles of `G`, and `deleteVerts G S` is acyclic,
then `S` is a globally minimum DFVS of `G`. -/
theorem cutting_plane_optimal {G : Digraph V} {𝒞 : Set (List V)}
    (hsub : ∀ c ∈ 𝒞, IsDirCycle G c) {S : Set V}
    (hopt : ∀ T : Set V, (∀ c ∈ 𝒞, ∃ v ∈ c, v ∈ T) → S.encard ≤ T.encard)
    (hacyc : IsDFVS G S) :
    S.encard = dfvsNum G := by
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists G
    rw [← hTcard]
    refine hopt T fun c hc ↦ ?_
    exact isDFVS_iff_hits_cycles.mp hTdfvs c (hsub c hc)
  · exact hacyc.dfvsNum_le

/-- **Cutting-plane strict progress (Section 3.4, `main.tex:161`)**: if a hitting set `S` for `𝒞`
fails to be a DFVS of `G`, then there exists a directed cycle `c` of `G` (avoiding `S`) that is
strictly new (`c ∉ 𝒞`). -/
theorem cutting_plane_progress {G : Digraph V} {𝒞 : Set (List V)} {S : Set V}
    (hhits : ∀ c ∈ 𝒞, ∃ v ∈ c, v ∈ S) (hnot : ¬ IsDFVS G S) :
    ∃ c : List V, IsChordlessCycle G c ∧ (∀ v ∈ c, v ∉ S) ∧ c ∉ 𝒞 := by
  rw [isDFVS_iff_hits_chordlessCycles] at hnot
  push Not at hnot
  obtain ⟨c, hc, hdisj⟩ := hnot
  refine ⟨c, hc, hdisj, fun hmem ↦ ?_⟩
  obtain ⟨v, hvc, hvS⟩ := hhits c hmem
  exact hdisj v hvc hvS

/-! ### Mixed Cover + DFVS Problem (Section 3.3, `main.tex:129-144`) -/

/-- A mixed minimum-cover problem combining size-2 edges (`graph : SimpleGraph V`), larger set-cover
constraints (`bigSets : Set (Set V)`), and unreduced DFVS constraints
(`dfvsGraphs : Set (Digraph V)`), as described in Section 3.3 (`main.tex:130-144`). -/
@[ext]
structure MixedCoverProblem (V : Type*) where
  /-- Size-2 cycle constraints, modeled as an undirected simple graph. -/
  graph : SimpleGraph V
  /-- Larger cycle / hyperedge cover constraints (sets of vertices, typically of size ≥ 3). -/
  bigSets : Set (Set V)
  /-- Remaining unreduced directed-graph DFVS constraints. -/
  dfvsGraphs : Set (Digraph V)

namespace MixedCoverProblem

/-- A vertex set `S` is a feasible cover for a `MixedCoverProblem` if it is a vertex cover of
`P.graph`, hits every set in `P.bigSets`, and is a DFVS of every digraph in `P.dfvsGraphs`. -/
def IsCover (P : MixedCoverProblem V) (S : Set V) : Prop :=
  P.graph.IsVertexCover S ∧
    (∀ B ∈ P.bigSets, (S ∩ B).Nonempty) ∧
    (∀ G ∈ P.dfvsGraphs, IsDFVS G S)

theorem isCover_iff {P : MixedCoverProblem V} {S : Set V} :
    P.IsCover S ↔
      P.graph.IsVertexCover S ∧
        (∀ B ∈ P.bigSets, (S ∩ B).Nonempty) ∧
        (∀ G ∈ P.dfvsGraphs, IsDFVS G S) :=
  Iff.rfl

/-- A vertex `v` belongs to no directed graph constraint of `P`. -/
def NoGraph (P : MixedCoverProblem V) (v : V) : Prop :=
  ∀ G ∈ P.dfvsGraphs, ∀ u : V, ¬ G.Adj v u ∧ ¬ G.Adj u v

theorem noGraph_iff {P : MixedCoverProblem V} {v : V} :
    P.NoGraph v ↔ ∀ G ∈ P.dfvsGraphs, ∀ u : V, ¬ G.Adj v u ∧ ¬ G.Adj u v :=
  Iff.rfl

/-- A vertex `v` is *bare* in `P` if it belongs to no big set and no graph constraint
(`main.tex:132`). -/
def IsBare (P : MixedCoverProblem V) (v : V) : Prop :=
  (∀ B ∈ P.bigSets, v ∉ B) ∧ P.NoGraph v

theorem isBare_iff {P : MixedCoverProblem V} {v : V} :
    P.IsBare v ↔ (∀ B ∈ P.bigSets, v ∉ B) ∧ P.NoGraph v :=
  Iff.rfl

/-- Minimum cardinality of a feasible cover of `P` (in `ℕ∞`). -/
noncomputable def coverNum (P : MixedCoverProblem V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : P.IsCover S), S.encard

theorem coverNum_congr {P Q : MixedCoverProblem V} (h : ∀ S : Set V, P.IsCover S ↔ Q.IsCover S) :
    P.coverNum = Q.coverNum := by
  simp only [coverNum, h]

theorem coverNum_eq_top_of_not_exists {P : MixedCoverProblem V} (h : ¬ ∃ S : Set V, P.IsCover S) :
    P.coverNum = ⊤ := by
  simp only [coverNum, iInf_eq_top]
  intro S hS
  exact (h ⟨S, hS⟩).elim

/-- Embed a pure simple-graph vertex cover instance into `MixedCoverProblem`. -/
def ofSimpleGraph (G : SimpleGraph V) : MixedCoverProblem V where
  graph := G
  bigSets := ∅
  dfvsGraphs := ∅

/-- Embed a pure DFVS instance into `MixedCoverProblem`. -/
def ofDigraph (G : Digraph V) : MixedCoverProblem V where
  graph := ⊥
  bigSets := ∅
  dfvsGraphs := {G}

theorem isCover_ofSimpleGraph_iff (G : SimpleGraph V) (S : Set V) :
    (ofSimpleGraph G).IsCover S ↔ G.IsVertexCover S := by
  simp [IsCover, ofSimpleGraph]

theorem coverNum_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).coverNum = G.vertexCoverNum := by
  simp [coverNum, SimpleGraph.vertexCoverNum, isCover_ofSimpleGraph_iff]

theorem isCover_ofDigraph_iff (G : Digraph V) (S : Set V) :
    (ofDigraph G).IsCover S ↔ IsDFVS G S := by
  simp [IsCover, ofDigraph]

theorem coverNum_ofDigraph (G : Digraph V) :
    (ofDigraph G).coverNum = dfvsNum G := by
  simp [coverNum, dfvsNum, isCover_ofDigraph_iff]

theorem IsCover.mono {P : MixedCoverProblem V} {S T : Set V} (hST : S ⊆ T) (hS : P.IsCover S) :
    P.IsCover T :=
  ⟨hS.1.subset hST,
    fun B hB ↦ let ⟨x, hxS, hxB⟩ := hS.2.1 B hB; ⟨x, hST hxS, hxB⟩,
    fun G hG ↦ (hS.2.2 G hG).mono_set hST⟩

theorem IsCover.coverNum_le {P : MixedCoverProblem V} {S : Set V} (hS : P.IsCover S) :
    P.coverNum ≤ S.encard :=
  iInf₂_le S hS

/-- If `P` has at least one feasible cover, then `P.coverNum` is attained by some cover `S`. -/
theorem coverNum_exists {P : MixedCoverProblem V} (hfeas : ∃ S : Set V, P.IsCover S) :
    ∃ S : Set V, S.encard = P.coverNum ∧ P.IsCover S := by
  have hne : Nonempty {S : Set V // P.IsCover S} :=
    let ⟨S, hS⟩ := hfeas; ⟨⟨S, hS⟩⟩
  obtain ⟨S, hS⟩ := @ENat.exists_eq_iInf _ hne (·.val.encard)
  exact ⟨S.val, hS ▸ iInf_subtype, S.property⟩

/-- Every `MixedCoverProblem` with nonempty big sets is feasible (via `Set.univ`). -/
theorem isCover_univ_of_nonempty {P : MixedCoverProblem V}
    (hB : ∀ B ∈ P.bigSets, B.Nonempty) :
    P.IsCover Set.univ := by
  refine ⟨SimpleGraph.isVertexCover_univ, fun B hmem ↦ ?_, fun G _ ↦ isDFVS_univ G⟩
  simpa using hB B hmem

/-- Restrict a `MixedCoverProblem` by removing a vertex set `K` (dropping edges incident to `K`,
big sets already hit by `K`, and vertices `K` from every digraph constraint). This models fixing
`K` into the cover. -/
def fixInCover (P : MixedCoverProblem V) (K : Set V) : MixedCoverProblem V where
  graph :=
    { Adj u v := u ∉ K ∧ v ∉ K ∧ P.graph.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ P.graph.loopless.irrefl _ hadj⟩ }
  bigSets := {B ∈ P.bigSets | Disjoint K B}
  dfvsGraphs := (fun G ↦ deleteVerts G K) '' P.dfvsGraphs

theorem fixInCover_graph_adj {P : MixedCoverProblem V} {K : Set V} {u v : V} :
    (P.fixInCover K).graph.Adj u v ↔ u ∉ K ∧ v ∉ K ∧ P.graph.Adj u v :=
  Iff.rfl

theorem isCover_fixInCover_iff {P : MixedCoverProblem V} {K S : Set V} :
    (P.fixInCover K).IsCover S ↔ P.IsCover (S ∪ K) := by
  constructor
  · rintro ⟨hG, hB, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u v hadj
      by_cases hu : u ∈ K
      · exact Or.inl (Or.inr hu)
      · by_cases hv : v ∈ K
        · exact Or.inr (Or.inr hv)
        · rcases hG (fixInCover_graph_adj.mpr ⟨hu, hv, hadj⟩) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
    · intro B hmem
      by_cases hhit : (K ∩ B).Nonempty
      · obtain ⟨x, hxK, hxB⟩ := hhit
        exact ⟨x, Or.inr hxK, hxB⟩
      · have hdisj : Disjoint K B := Set.disjoint_iff_inter_eq_empty.mpr
          (Set.not_nonempty_iff_eq_empty.mp hhit)
        obtain ⟨x, hxS, hxB⟩ := hB B ⟨hmem, hdisj⟩
        exact ⟨x, Or.inl hxS, hxB⟩
    · intro G hG
      have hDG := hD (deleteVerts G K) ⟨G, hG, rfl⟩
      rw [isDFVS_iff_acyclic] at hDG ⊢
      rwa [deleteVerts_union, Set.union_comm] at hDG
  · rintro ⟨hG, hB, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u v hadj
      obtain ⟨hu, hv, hadj'⟩ := fixInCover_graph_adj.mp hadj
      rcases hG hadj' with (h | h) | (h | h)
      · exact Or.inl h
      · exact (hu h).elim
      · exact Or.inr h
      · exact (hv h).elim
    · rintro B ⟨hmem, hdisj⟩
      obtain ⟨x, hxSK, hxB⟩ := hB B hmem
      rcases hxSK with hxS | hxK
      · exact ⟨x, hxS, hxB⟩
      · exact (Set.disjoint_left.mp hdisj hxK hxB).elim
    · rintro _ ⟨G, hG, rfl⟩
      have hDG := hD G hG
      rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm]
      exact hDG

/-- If a vertex `v` belongs to no digraph constraint of `P`, removing `v` from a cover does not
affect any DFVS constraint. -/
theorem isDFVS_sdiff_of_noGraph {P : MixedCoverProblem V} {v : V} (hv : P.NoGraph v)
    {G : Digraph V} (hG : G ∈ P.dfvsGraphs) {S : Set V} (hS : IsDFVS G S) :
    IsDFVS G (S \ {v}) := by
  rw [isDFVS_iff_hits_cycles] at hS ⊢
  intro c hc
  obtain ⟨u, huc, huS⟩ := hS c hc
  refine ⟨u, huc, huS, ?_⟩
  rintro rfl
  have hch := (cycle_chain_iff_forall_idx hc.1).mp hc.2.2
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem huc
  have hadj := hch ⟨i, hi⟩
  rw [Fin.getElem_fin, heq] at hadj
  exact (hv G hG _).1 hadj

/-- If there exists a minimum cover of `P` containing `K`, then fixing `K` in the cover shifts
`coverNum` by `K.encard`. -/
theorem coverNum_eq_fixInCover_add {P : MixedCoverProblem V} {K : Set V}
    (hex : ∃ S : Set V, P.IsCover S ∧ S.encard = P.coverNum ∧ K ⊆ S) :
    P.coverNum = (P.fixInCover K).coverNum + K.encard := by
  obtain ⟨S, hScov, hScard, hKS⟩ := hex
  apply le_antisymm
  · by_cases hfeas : ∃ T : Set V, (P.fixInCover K).IsCover T
    · obtain ⟨T, hTcard, hTcov⟩ := coverNum_exists hfeas
      rw [← hTcard]
      have hTK : P.IsCover (T ∪ K) := isCover_fixInCover_iff.mp hTcov
      exact hTK.coverNum_le.trans (Set.encard_union_le T K)
    · have htop : (P.fixInCover K).coverNum = ⊤ := by
        simp only [coverNum, iInf_eq_top]
        intro T hT
        exact (hfeas ⟨T, hT⟩).elim
      rw [htop]
      exact le_top
  · have hS' : (P.fixInCover K).IsCover (S \ K) := by
      rw [isCover_fixInCover_iff, Set.sdiff_union_of_subset hKS]
      exact hScov
    have hle : (P.fixInCover K).coverNum + K.encard ≤ (S \ K).encard + K.encard :=
      add_le_add_left hS'.coverNum_le K.encard
    have hunion : (S \ K).encard + K.encard = S.encard := by
      rw [← Set.encard_union_eq disjoint_sdiff_self_left, Set.sdiff_union_of_subset hKS]
    rw [hunion, hScard] at hle
    exact hle

end MixedCoverProblem

end Papers.arxiv_2208_01119
