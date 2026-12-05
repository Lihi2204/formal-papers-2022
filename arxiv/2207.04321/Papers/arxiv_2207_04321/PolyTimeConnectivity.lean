module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2207_04321.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Digraph Connectivity Checkers

This module provides the canonical loopless finite digraph representation `toFinDigraph` of a
`Cslib.Complexity.Graph` and polynomial-time (`ComputableInPolyTime`) reachability and
connectivity decision procedures used in both the NP-completeness proof (`NPCompleteness.lean`) and
the `17/6`-approximation algorithm (`Approx17Over6.lean`) for Raed Jaberi, *Minimum strongly
biconnected spanning directed subgraph problem* (`arXiv:2207.04321`).

## Main definitions

- `toFinDigraph`: canonical loopless `Digraph (Fin G.distinctVertices.length)` of `G`.
- `dirReachFrom`, `isStronglyConnectedBool`: directed reachability and strong connectivity.
- `undirAdjBool`, `undirReachAvoid`, `isBiconnectedBool`, `isStronglyBiconnectedBool`:
  undirected cut-vertex-avoiding reachability, biconnectedness, and strong biconnectedness.

## Main results

- `isStronglyConnectedBool_eq_true_iff`, `isStronglyBiconnectedBool_eq_true_iff`: exact
  correctness against `IsStronglyConnected` and `IsStronglyBiconnected`.
- `computableInPolyTime_dirReachFrom`, `computableInPolyTime_undirReachAvoid`,
  `computableInPolyTime_isStronglyConnectedBool`, `computableInPolyTime_isBiconnectedBool`,
  `computableInPolyTime_isStronglyBiconnectedBool`: multi-tape Turing polynomial-time bounds.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.Complexity Turing.MultiTapeTM

section GraphEncoding

/-- Canonical loopless finite digraph associated to a `Cslib.Complexity.Graph` on its
duplicate-free vertex list `G.distinctVertices`. -/
def toFinDigraph (G : Cslib.Complexity.Graph) : Digraph (Fin G.distinctVertices.length) where
  Adj i j := i ≠ j ∧ (G.distinctVertices[i], G.distinctVertices[j]) ∈ G.edges

/-- Adjacency characterization for `toFinDigraph`. -/
theorem toFinDigraph_adj {G : Cslib.Complexity.Graph}
    {i j : Fin G.distinctVertices.length} :
    (toFinDigraph G).Adj i j ↔
      i ≠ j ∧ (G.distinctVertices[i], G.distinctVertices[j]) ∈ G.edges :=
  Iff.rfl

/-- `toFinDigraph G` is always loopless. -/
theorem toFinDigraph_isLoopless (G : Cslib.Complexity.Graph) : IsLoopless (toFinDigraph G) := by
  rw [isLoopless_iff]
  intro i h
  exact h.1 rfl

/-- Boolean directed arc test `(u, v) ∈ G.edges`. -/
def arcBool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ G.edges)

/-- Exact specification of `arcBool`. -/
theorem arcBool_eq_true_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    arcBool G u v = true ↔ (u, v) ∈ G.edges :=
  decide_eq_true_iff

/-- One BFS-style reachability step along loopless directed arcs of `G`. -/
def dirReachStep (G : Cslib.Complexity.Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun y =>
    decide (y ∈ S) || S.any fun x => x != y && arcBool G x y

/-- Vertices reachable from `s` in `G` via directed walks. -/
def dirReachFrom (G : Cslib.Complexity.Graph) (s : ℕ) : List ℕ :=
  (dirReachStep G)^[G.distinctVertices.length] [s]

/-- Boolean decision procedure for strong connectivity of `toFinDigraph G`. -/
def isStronglyConnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  G.distinctVertices.all fun s =>
    G.distinctVertices.all fun t => decide (t ∈ dirReachFrom G s)

/-- Boolean undirected adjacency check in `G`. -/
def undirAdjBool (G : Cslib.Complexity.Graph) (x y : ℕ) : Bool :=
  x != y && (arcBool G x y || arcBool G y x)

/-- One undirected reachability step in `G` avoiding vertex `c`. -/
def undirReachAvoidStep (G : Cslib.Complexity.Graph) (c : ℕ) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun y =>
    y != c && (decide (y ∈ S) || S.any fun x => undirAdjBool G x y)

/-- Vertices reachable from `r` in the underlying graph of `G` avoiding `c`. -/
def undirReachAvoid (G : Cslib.Complexity.Graph) (c r : ℕ) : List ℕ :=
  (undirReachAvoidStep G c)^[G.distinctVertices.length] [r]

/-- Boolean decision procedure for biconnectedness of `underlyingGraph (toFinDigraph G)`. -/
def isBiconnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  !G.distinctVertices.isEmpty &&
    G.distinctVertices.all fun c =>
      let rest := G.distinctVertices.filter (· != c)
      rest.isEmpty ||
        let r := rest.headD 0
        rest.all fun y => decide (y ∈ undirReachAvoid G c r)

/-- Boolean decision procedure for strong biconnectedness of `toFinDigraph G`. -/
def isStronglyBiconnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  isStronglyConnectedBool G && isBiconnectedBool G

/-- Index lookup in `G.distinctVertices` for any member vertex. -/
theorem exists_fin_getElem_eq {G : Cslib.Complexity.Graph} {x : ℕ}
    (hx : x ∈ G.distinctVertices) :
    ∃ i : Fin G.distinctVertices.length, G.distinctVertices[i] = x := by
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
  exact ⟨⟨k, hk⟩, heq⟩

/-- Injectivity of indexing into `G.distinctVertices`. -/
theorem distinctVertices_inj {G : Cslib.Complexity.Graph}
    {i j : Fin G.distinctVertices.length}
    (h : G.distinctVertices[i] = G.distinctVertices[j]) : i = j := by
  have hnd := G.nodup_distinctVertices
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- Soundness of `dirReachStep` iterations. -/
theorem dirReach_sound (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    ∀ k y, y ∈ (dirReachStep G)^[k] [G.distinctVertices[i]] →
      ∃ j : Fin G.distinctVertices.length,
        G.distinctVertices[j] = y ∧ Relation.ReflTransGen (toFinDigraph G).Adj i j
  | 0, y, hy => by
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hy
    exact ⟨i, hy.symm, Relation.ReflTransGen.refl⟩
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    simp only [dirReachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hy
    rcases hy with ⟨hyV, hyPrev | ⟨x, hxS, hxy, harc⟩⟩
    · exact dirReach_sound G i k y hyPrev
    · obtain ⟨ix, hix, hreach⟩ := dirReach_sound G i k x hxS
      obtain ⟨iy, hiy⟩ := exists_fin_getElem_eq hyV
      refine ⟨iy, hiy, hreach.tail ?_⟩
      rw [toFinDigraph_adj, hix, hiy]
      refine ⟨fun heq => hxy (by rw [← hix, ← hiy, heq]), ?_⟩
      exact (arcBool_eq_true_iff G x y).mp harc

/-- Completeness of `dirReachStep` iterations. -/
theorem dirReach_complete (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    ∀ {k : ℕ} (j : Fin G.distinctVertices.length),
      Relation.ReflTransGen (toFinDigraph G).Adj i j →
      (∀ {m : ℕ}, m ≤ k →
        (∃ l : List (Fin G.distinctVertices.length),
          l.head? = some i ∧ l.getLast? = some j ∧
          l.IsChain (toFinDigraph G).Adj ∧ l.length ≤ m + 1) →
        G.distinctVertices[j] ∈ (dirReachStep G)^[k] [G.distinctVertices[i]]) := by
  intro k
  induction k with
  | zero =>
    rintro j _ m hm ⟨l, hh, hl, -, hlen⟩
    have hm0 : m = 0 := by omega
    subst hm0
    cases l with
    | nil => simp at hh
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hh; subst hl
        simp
      | cons _ _ => simp at hlen
  | succ k ih =>
    rintro j hreach m hm ⟨l, hh, hl, hch, hlen⟩
    rw [Function.iterate_succ_apply']
    simp only [dirReachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    refine ⟨List.getElem_mem j.isLt, ?_⟩
    by_cases hmk : m ≤ k
    · exact Or.inl (ih j hreach hmk ⟨l, hh, hl, hch, hlen⟩)
    · cases hdrop : l.reverse with
      | nil =>
        have hl0 : l = [] := List.reverse_eq_nil_iff.mp hdrop
        rw [hl0] at hh; simp at hh
      | cons last revInit =>
        have hlast_eq : last = j := by
          have := List.getLast?_eq_head?_reverse (xs := l)
          rw [hdrop, hl] at this
          simpa using this.symm
        subst last
        cases revInit with
        | nil =>
          have hl1 : l = [j] := by
            have := congrArg List.reverse hdrop
            simpa using this
          subst hl1
          simp only [List.head?_cons, Option.some.injEq] at hh
          rw [hh]
          exact Or.inl (ih i Relation.ReflTransGen.refl (Nat.zero_le k)
            ⟨[i], rfl, rfl, List.isChain_singleton _, by simp⟩)
        | cons prev revRest =>
          let l' := (prev :: revRest).reverse
          have hl_eq : l = l' ++ [j] := by
            have := congrArg List.reverse hdrop
            simpa [l'] using this
          have hch_split : l'.IsChain (toFinDigraph G).Adj ∧ (toFinDigraph G).Adj prev j := by
            rw [hl_eq] at hch
            have hch_app := List.isChain_append.mp hch
            refine ⟨hch_app.1, ?_⟩
            exact hch_app.2.2 prev (by simp [l']) j rfl
          have hh' : l'.head? = some i := by
            rw [hl_eq, List.head?_append_of_ne_nil _ (by simp [l'])] at hh
            exact hh
          have hl' : l'.getLast? = some prev := by simp [l']
          have hlen' : l'.length ≤ k + 1 := by
            rw [hl_eq, List.length_append] at hlen
            simp at hlen
            omega
          have hreach_prev : Relation.ReflTransGen (toFinDigraph G).Adj i prev := by
            have hch_l' : l'.IsChain (toFinDigraph G).Adj := hch_split.1
            clear ih hch_split hlen' hm hmk hdrop hl_eq
            suffices ∀ {a b : Fin G.distinctVertices.length}
                (q : List (Fin G.distinctVertices.length)),
                q.head? = some a → q.getLast? = some b → q.IsChain (toFinDigraph G).Adj →
                Relation.ReflTransGen (toFinDigraph G).Adj a b from
              this l' hh' hl' hch_l'
            intro a b q
            induction q generalizing a with
            | nil => intro h; simp at h
            | cons x rest ihq =>
              intro hx hlast hcq
              simp only [List.head?_cons, Option.some.injEq] at hx
              subst hx
              cases rest with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast; exact Relation.ReflTransGen.refl
              | cons y ys =>
                cases hcq with
                | cons_cons hxy hrest =>
                  exact Relation.ReflTransGen.head hxy (ihq rfl (by simpa using hlast) hrest)
          have hprev_mem := ih prev hreach_prev (le_refl k) ⟨l', hh', hl', hch_split.1, hlen'⟩
          right
          refine ⟨G.distinctVertices[prev], hprev_mem, ?_, ?_⟩
          · intro hEq
            exact hch_split.2.1 (distinctVertices_inj hEq)
          · exact (arcBool_eq_true_iff G _ _).mpr hch_split.2.2

/-- Every reachable pair in a finite digraph is connected by a simple chain of length `≤ n`. -/
theorem exists_short_chain_of_reflTransGen {α : Type*} [Fintype α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain R ∧
      l.length ≤ Fintype.card α := by
  classical
  have hex : ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain R := by
    induction h with
    | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton _⟩
    | @tail x y _ hxy ih =>
      obtain ⟨l, hh, hl, hch⟩ := ih
      refine ⟨l ++ [y], ?_, by simp, ?_⟩
      · cases l with
        | nil => simp at hh
        | cons _ _ => simpa using hh
      · refine List.isChain_append.mpr ⟨hch, List.isChain_singleton _, ?_⟩
        intro z hz w hw
        rw [Option.mem_def, hl, Option.some.injEq] at hz
        rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hw
        subst hz; subst hw
        exact hxy
  let P : ℕ → Prop := fun m => ∃ l : List α,
    l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain R ∧ l.length = m
  obtain ⟨l₀, hh₀, hl₀, hch₀⟩ := hex
  have hexP : ∃ m, P m := ⟨l₀.length, l₀, hh₀, hl₀, hch₀, rfl⟩
  obtain ⟨l, hh, hl, hch, hlen⟩ := Nat.find_spec hexP
  have hnd : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hget
    apply Fin.ext
    dsimp only at hget ⊢
    by_contra hne
    wlog hlt : i < j generalizing i j hi hj
    · exact this j hj i hi hget.symm (Ne.symm hne) (by omega)
    let l_short := l.take i ++ l.drop j
    have hshort_lt : l_short.length < l.length := by
      simp only [l_short, List.length_append, List.length_take, List.length_drop]
      omega
    have hdrop_ne : l.drop j ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    have hshort_head : l_short.head? = some a := by
      by_cases hi0 : i = 0
      · subst hi0
        have hhead_j : (l.drop j).head? = some l[j] := by
          rw [List.head?_drop, List.getElem?_eq_getElem hj]
        have hhead_0 : l.head? = some l[0] := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
        rw [hh] at hhead_0
        have ha : a = l[0] := Option.some.inj hhead_0
        simp [l_short, hhead_j, ← hget, ha]
      · have htake_ne : l.take i ≠ [] := by
          rw [ne_eq, List.take_eq_nil_iff]
          push Not
          exact ⟨hi0, List.ne_nil_of_length_pos (by omega)⟩
        rw [List.head?_append_of_ne_nil _ htake_ne]
        cases l with
        | nil => simp at hi
        | cons x xs =>
          cases i with
          | zero => contradiction
          | succ i' => simpa using hh
    have hshort_last : l_short.getLast? = some b := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
        ite_eq_right (by omega), hl]
    have hshort_ch : l_short.IsChain R := by
      refine List.isChain_append.mpr ⟨hch.take i, hch.drop j, ?_⟩
      intro x hx y hy
      rw [Option.mem_def] at hx hy
      have hi_pos : 0 < i := by
        by_contra h0
        have : i = 0 := by omega
        subst this; simp at hx
      have hx_eq : x = l[i - 1] := by
        have hlen_t : (l.take i).length = i := List.length_take_of_le (by omega)
        rw [List.getLast?_eq_getElem?, hlen_t, List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (by omega)] at hx
        exact (Option.some.inj hx).symm
      have hy_eq : y = l[j] := by
        rw [List.head?_drop, List.getElem?_eq_getElem hj] at hy
        exact (Option.some.inj hy).symm
      rw [hx_eq, hy_eq, ← hget]
      have hpair := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      simpa [show i - 1 + 1 = i by omega] using hpair
    exact Nat.find_min hexP (hlen ▸ hshort_lt) ⟨l_short, hshort_head, hshort_last, hshort_ch, rfl⟩
  exact ⟨l, hh, hl, hch, hnd.length_le_card⟩

/-- Exact characterization of `dirReachFrom`: vertex `j` lies in `dirReachFrom G i` iff `j` is
reachable from `i` in `toFinDigraph G`. -/
theorem mem_dirReachFrom_iff (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    G.distinctVertices[j] ∈ dirReachFrom G G.distinctVertices[i] ↔
      Relation.ReflTransGen (toFinDigraph G).Adj i j := by
  constructor
  · intro h
    obtain ⟨j', hj', hreach⟩ := dirReach_sound G i G.distinctVertices.length _ h
    rwa [distinctVertices_inj hj'] at hreach
  · intro hreach
    obtain ⟨l, hh, hl, hch, hlen⟩ := exists_short_chain_of_reflTransGen hreach
    have hlen' : l.length ≤ G.distinctVertices.length := by simpa using hlen
    exact dirReach_complete G i j hreach (le_refl _) ⟨l, hh, hl, hch, by omega⟩

/-- Exact specification of `isStronglyConnectedBool`. -/
theorem isStronglyConnectedBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isStronglyConnectedBool G = true ↔ IsStronglyConnected (toFinDigraph G) := by
  simp only [isStronglyConnectedBool, List.all_eq_true, decide_eq_true_eq, isStronglyConnected_iff]
  constructor
  · intro h i j
    have hmem := h G.distinctVertices[i] (List.getElem_mem i.isLt)
      G.distinctVertices[j] (List.getElem_mem j.isLt)
    obtain ⟨j', hj', hreach⟩ := dirReach_sound G i G.distinctVertices.length _ hmem
    rwa [distinctVertices_inj hj'] at hreach
  · intro h s hs t ht
    obtain ⟨i, rfl⟩ := exists_fin_getElem_eq hs
    obtain ⟨j, rfl⟩ := exists_fin_getElem_eq ht
    obtain ⟨l, hh, hl, hch, hlen⟩ := exists_short_chain_of_reflTransGen (h i j)
    have hlen' : l.length ≤ G.distinctVertices.length := by simpa using hlen
    exact dirReach_complete G i j (h i j) (le_refl _) ⟨l, hh, hl, hch, by omega⟩

/-- Soundness of `undirReachAvoidStep` iterations. -/
theorem undirReachAvoid_sound (G : Cslib.Complexity.Graph)
    (ic ir : Fin G.distinctVertices.length) (hrc : ir ≠ ic) :
    ∀ k y, y ∈ (undirReachAvoidStep G G.distinctVertices[ic])^[k] [G.distinctVertices[ir]] →
      ∃ j : Fin G.distinctVertices.length,
        G.distinctVertices[j] = y ∧
        ∃ p : (underlyingGraph (toFinDigraph G)).Walk ir j, ic ∉ p.support
  | 0, y, hy => by
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hy
    exact ⟨ir, hy.symm, .nil, by simp [hrc.symm]⟩
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    simp only [undirReachAvoidStep, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, undirAdjBool] at hy
    rcases hy with ⟨hyV, hyc, hyPrev | ⟨x, hxS, hxy, harc⟩⟩
    · exact undirReachAvoid_sound G ic ir hrc k y hyPrev
    · obtain ⟨ix, hix, p, hp⟩ := undirReachAvoid_sound G ic ir hrc k x hxS
      obtain ⟨iy, hiy⟩ := exists_fin_getElem_eq hyV
      have hiy_ne_ic : iy ≠ ic := fun hEq => hyc (by rw [← hiy, hEq])
      have hadj : (underlyingGraph (toFinDigraph G)).Adj ix iy := by
        rw [underlyingGraph_adj]
        refine ⟨fun hEq => hxy (by rw [← hix, ← hiy, hEq]), ?_⟩
        rcases harc with h1 | h2
        · left
          rw [toFinDigraph_adj, hix, hiy]
          exact ⟨fun hEq => hxy (by rw [← hix, ← hiy, hEq]), (arcBool_eq_true_iff G _ _).mp h1⟩
        · right
          rw [toFinDigraph_adj, hix, hiy]
          exact ⟨fun hEq => hxy (by rw [← hix, ← hiy, hEq.symm]),
            (arcBool_eq_true_iff G _ _).mp h2⟩
      refine ⟨iy, hiy, p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
      push Not
      exact ⟨hp, hiy_ne_ic.symm⟩

/-- Completeness of `undirReachAvoidStep` iterations. -/
theorem undirReachAvoid_complete (G : Cslib.Complexity.Graph)
    (ic ir : Fin G.distinctVertices.length) :
    ∀ {k : ℕ} {j : Fin G.distinctVertices.length}
      (p : (underlyingGraph (toFinDigraph G)).Walk ir j),
      p.length ≤ k → ic ∉ p.support →
      G.distinctVertices[j] ∈
        (undirReachAvoidStep G G.distinctVertices[ic])^[k] [G.distinctVertices[ir]] := by
  intro k
  induction k with
  | zero =>
    intro j p hlen _
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro j p hlen hnot
    rw [Function.iterate_succ_apply']
    simp only [undirReachAvoidStep, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, undirAdjBool]
    have hjc : j ≠ ic := fun hEq => hnot (hEq ▸ p.end_mem_support)
    refine ⟨List.getElem_mem j.isLt, fun hEq => hjc (distinctVertices_inj hEq), ?_⟩
    by_cases hpk : p.length ≤ k
    · exact Or.inl (ih p hpk hnot)
    · cases hrev : p.reverse with
      | nil =>
        have h0 : p.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hrev
          simpa using this
        omega
      | @cons _ mid _ hjm q =>
        have hp_eq : p = q.reverse.concat hjm.symm := by
          rw [← p.reverse_reverse, hrev, SimpleGraph.Walk.reverse_cons,
            SimpleGraph.Walk.concat_eq_append]
        have hq_len : q.reverse.length ≤ k := by
          have hrev_len := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hrev_len
          rw [SimpleGraph.Walk.length_reverse]
          omega
        have hq_not : ic ∉ q.reverse.support := by
          intro hmem
          apply hnot
          rw [hp_eq, SimpleGraph.Walk.support_concat]
          exact List.mem_append_left _ hmem
        have hmid_mem := ih q.reverse hq_len hq_not
        right
        refine ⟨G.distinctVertices[mid], hmid_mem, ?_, ?_⟩
        · intro hEq
          exact hjm.ne.symm (distinctVertices_inj hEq)
        · have hadj := hjm.symm
          rw [underlyingGraph_adj] at hadj
          rcases hadj.2 with h1 | h2
          · exact Or.inl ((arcBool_eq_true_iff G _ _).mpr h1.2)
          · exact Or.inr ((arcBool_eq_true_iff G _ _).mpr h2.2)

/-- Exact characterization of `undirReachAvoid`: for `ir ≠ ic`, vertex `iy` lies in
`undirReachAvoid G ic ir` iff there is a walk from `ir` to `iy` in
`underlyingGraph (toFinDigraph G)` avoiding `ic`. -/
theorem mem_undirReachAvoid_iff (G : Cslib.Complexity.Graph)
    (ic ir iy : Fin G.distinctVertices.length) (hrc : ir ≠ ic) :
    G.distinctVertices[iy] ∈ undirReachAvoid G G.distinctVertices[ic] G.distinctVertices[ir] ↔
      ∃ p : (underlyingGraph (toFinDigraph G)).Walk ir iy, ic ∉ p.support := by
  constructor
  · intro h
    obtain ⟨iy', hiy', p, hp⟩ := undirReachAvoid_sound G ic ir hrc _ _ h
    have heq : iy' = iy := distinctVertices_inj hiy'
    subst heq
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    have hp_len : p.bypass.length ≤ G.distinctVertices.length := by
      have hnd := p.bypass_isPath.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd
      omega
    have hp_not : ic ∉ p.bypass.support :=
      fun hm => hp (SimpleGraph.Walk.support_bypass_subset_support p hm)
    exact undirReachAvoid_complete G ic ir p.bypass hp_len hp_not

/-- Exact specification of `isStronglyBiconnectedBool`. -/
theorem isStronglyBiconnectedBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isStronglyBiconnectedBool G = true ↔ IsStronglyBiconnected (toFinDigraph G) := by
  simp only [isStronglyBiconnectedBool, Bool.and_eq_true, isStronglyConnectedBool_eq_true_iff,
    isStronglyBiconnected_iff]
  constructor
  · rintro ⟨hsc, hbic⟩
    refine ⟨hsc, ?_⟩
    simp only [isBiconnectedBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hbic
    obtain ⟨hneV, hcut⟩ := hbic
    have hpos : 0 < G.distinctVertices.length := List.length_pos_iff.mpr hneV
    have : Nonempty (Fin G.distinctVertices.length) := ⟨⟨0, hpos⟩⟩
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    have hvc := hcut G.distinctVertices[c] (List.getElem_mem c.isLt)
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at hvc
    set rest := G.distinctVertices.filter (· != G.distinctVertices[c])
    have hu_rest : G.distinctVertices[u] ∈ rest := by
      simp only [rest, List.mem_filter, bne_iff_ne]
      exact ⟨List.getElem_mem u.isLt, fun h => huc (distinctVertices_inj h)⟩
    have hw_rest : G.distinctVertices[w] ∈ rest := by
      simp only [rest, List.mem_filter, bne_iff_ne]
      exact ⟨List.getElem_mem w.isLt, fun h => hwc (distinctVertices_inj h)⟩
    have hrest_ne : rest ≠ [] := List.ne_nil_of_mem hu_rest
    rcases hvc with hempty | hreach_all
    · exact hrest_ne hempty
    · have hr_mem : rest.headD 0 ∈ rest := by
        cases hrest_eq : rest with
        | nil => exact (hrest_ne hrest_eq).elim
        | cons r₀ rs => simp
      have hrV : rest.headD 0 ∈ G.distinctVertices := (List.mem_filter.mp hr_mem).1
      have hrc_val : rest.headD 0 ≠ G.distinctVertices[c] := by
        simpa using (List.mem_filter.mp hr_mem).2
      obtain ⟨ir, hir⟩ := exists_fin_getElem_eq hrV
      have hrc : ir ≠ c := fun h => hrc_val (by rw [← hir, h])
      have hu_reach := hreach_all G.distinctVertices[u] hu_rest
      have hw_reach := hreach_all G.distinctVertices[w] hw_rest
      rw [← hir] at hu_reach hw_reach
      obtain ⟨iu, hiu, pu, hpu⟩ := undirReachAvoid_sound G c ir hrc _ _ hu_reach
      obtain ⟨iw, hiw, pw, hpw⟩ := undirReachAvoid_sound G c ir hrc _ _ hw_reach
      have hiu' : iu = u := distinctVertices_inj hiu
      have hiw' : iw = w := distinctVertices_inj hiw
      subst hiu'; subst hiw'
      have hmem := hall (pu.reverse.append pw)
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hmem
      rcases hmem with h1 | h2
      · exact hpu h1
      · exact hpw h2
  · rintro ⟨hsc, hbic⟩
    refine ⟨hsc, ?_⟩
    simp only [isBiconnectedBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true]
    have : Nonempty (Fin G.distinctVertices.length) := hbic.connected.nonempty
    have hneV : G.distinctVertices ≠ [] := by
      intro h0
      obtain ⟨i⟩ := ‹Nonempty (Fin G.distinctVertices.length)›
      have hlen0 : G.distinctVertices.length = 0 := by rw [h0]; rfl
      exact Nat.not_lt_zero i.val (hlen0 ▸ i.isLt)
    refine ⟨hneV, fun c hc => ?_⟩
    obtain ⟨ic, rfl⟩ := exists_fin_getElem_eq hc
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq]
    set rest := G.distinctVertices.filter (· != G.distinctVertices[ic])
    by_cases hrest : rest = []
    · exact Or.inl hrest
    · right
      have hr_mem : rest.headD 0 ∈ rest := by
        cases hrest_eq : rest with
        | nil => exact (hrest hrest_eq).elim
        | cons r₀ rs => simp
      have hrV : rest.headD 0 ∈ G.distinctVertices := (List.mem_filter.mp hr_mem).1
      have hrc_val : rest.headD 0 ≠ G.distinctVertices[ic] := by
        simpa using (List.mem_filter.mp hr_mem).2
      obtain ⟨ir, hir⟩ := exists_fin_getElem_eq hrV
      have hrc : ir ≠ ic := fun h => hrc_val (by rw [← hir, h])
      intro y hy
      have hyV : y ∈ G.distinctVertices := (List.mem_filter.mp hy).1
      have hyc_val : y ≠ G.distinctVertices[ic] := by simpa using (List.mem_filter.mp hy).2
      obtain ⟨iy, rfl⟩ := exists_fin_getElem_eq hyV
      have hyc : iy ≠ ic := fun h => hyc_val (by rw [h])
      obtain ⟨p, hp⟩ :=
        (hbic.connected ir iy).exists_walk_notMem_support_of_not_isCutVertex
          (hbic.not_isCutVertex ic) hrc hyc
      have hp'_len : p.bypass.length ≤ G.distinctVertices.length := by
        have hnd := p.bypass_isPath.support_nodup
        have hlen := hnd.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
        omega
      have hp'_not : ic ∉ p.bypass.support := fun h =>
        hp (SimpleGraph.Walk.support_bypass_subset_support p h)
      rw [← hir]
      exact undirReachAvoid_complete G ic ir p.bypass hp'_len hp'_not

/-! ### Polynomial-Time Computability -/

/-- `arcBool` is computable in polynomial time. -/
theorem computableInPolyTime_arcBool :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => arcBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold arcBool
  exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)

/-- `undirAdjBool` is computable in polynomial time. -/
theorem computableInPolyTime_undirAdjBool :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => undirAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold undirAdjBool
  have hG : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph := by fun_prop
  have hx : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
  have hy : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
  have hne : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.2 != p.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    ComputableInPolyTime.bne hx hy
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => arcBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    computableInPolyTime_arcBool
  have h2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => arcBool p.1.1 p.2 p.1.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    computableInPolyTime_arcBool.comp ((hG.prod hy).prod hx)
  exact ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' h1 h2)

/-- `dirReachStep` is computable in polynomial time. -/
theorem computableInPolyTime_dirReachStep :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => dirReachStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold dirReachStep
  refine ComputableInPolyTime.filterWithInput ?_ ?_
  · exact Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst encGraph (encList encNat))
  · have hmem : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
        (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
      ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
    have hany : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          q.1.2.any fun x => x != q.2 && arcBool q.1.1 x q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hne : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.2 != r.1.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool :=
        ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
      have harc : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => arcBool r.1.1.1 r.2 r.1.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool :=
        computableInPolyTime_arcBool.comp
          (((by fun_prop : ComputableInPolyTime
              (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.1) _ encGraph).prod
            (by fun_prop)).prod (by fun_prop))
      exact ComputableInPolyTime.bool_and' hne harc
    exact ComputableInPolyTime.bool_or' hmem hany

/-- `dirReachFrom` is computable in polynomial time. -/
theorem computableInPolyTime_dirReachFrom :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => dirReachFrom p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold dirReachFrom
  have hcount : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst encGraph encNat))
  have hinit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => [p.2])
      (encPair encGraph encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.snd encGraph encNat).prod (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => dirReachStep q.1.1 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat) :=
    computableInPolyTime_dirReachStep.comp
      (((ComputableInPolyTime.fst encGraph encNat).comp
        (ComputableInPolyTime.fst (encPair encGraph encNat) (encList encNat))).prod
        (ComputableInPolyTime.snd (encPair encGraph encNat) (encList encNat)))
  have hgrowth : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (encList encNat p.1.distinctVertices).length)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.encoding_length (encList encNat)).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst encGraph encNat))
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount hinit hstep
    ⟨hgrowth.polyBounded, fun p S => ?_⟩
  have hsub : (dirReachStep p.1 S).Sublist p.1.distinctVertices := List.filter_sublist
  exact (length_encList_sublist encNat hsub).trans (Nat.le_add_left _ _)

/-- `isStronglyConnectedBool` is computable in polynomial time. -/
theorem computableInPolyTime_isStronglyConnectedBool :
    ComputableInPolyTime isStronglyConnectedBool encGraph encBool := by
  unfold isStronglyConnectedBool
  refine ComputableInPolyTime.allWith
    (encP := encGraph) (encA := encNat)
    (test := fun p : Cslib.Complexity.Graph × ℕ =>
      p.1.distinctVertices.all fun t => decide (t ∈ dirReachFrom p.1 p.2))
    ?_ (ComputableInPolyTime.id') Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  refine ComputableInPolyTime.allWith
    (encP := encPair encGraph (encList encNat)) (encA := encNat)
    (test := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
    (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop))
    ((ComputableInPolyTime.fst encGraph encNat).prod computableInPolyTime_dirReachFrom)
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst encGraph encNat))

/-- `undirReachAvoidStep` is computable in polynomial time. -/
theorem computableInPolyTime_undirReachAvoidStep :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => undirReachAvoidStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat) := by
  unfold undirReachAvoidStep
  refine ComputableInPolyTime.filterWithInput ?_ ?_
  · exact Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      ((ComputableInPolyTime.fst encGraph encNat).comp
        (ComputableInPolyTime.fst (encPair encGraph encNat) (encList encNat)))
  · have hne : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.2 != q.1.1.2)
        (encPair (encPair (encPair encGraph encNat) (encList encNat)) encNat) encBool :=
      ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
    have hmem : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
        (encPair (encPair (encPair encGraph encNat) (encList encNat)) encNat) encBool :=
      ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
    have hany : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
          q.1.2.any fun x => undirAdjBool q.1.1.1 x q.2)
        (encPair (encPair (encPair encGraph encNat) (encList encNat)) encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      exact computableInPolyTime_undirAdjBool.comp
        (((by fun_prop : ComputableInPolyTime
            (fun r : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.1.1) _
            encGraph).prod (by fun_prop)).prod (by fun_prop))
    exact ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' hmem hany)

/-- `undirReachAvoid` is computable in polynomial time. -/
theorem computableInPolyTime_undirReachAvoid :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => undirReachAvoid p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
  unfold undirReachAvoid
  have hcount : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices.length)
      (encPair (encPair encGraph encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => [p.2])
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.2) _ encNat).prod
        (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List ℕ =>
        undirReachAvoidStep q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encGraph encNat) encNat) (encList encNat)) (encList encNat) :=
    computableInPolyTime_undirReachAvoidStep.comp
      (((by fun_prop : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List ℕ => q.1.1) _
          (encPair encGraph encNat))).prod (by fun_prop))
  have hgrowth : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => (encList encNat p.1.1.distinctVertices).length)
      (encPair (encPair encGraph encNat) encNat) encUnary :=
    (ComputableInPolyTime.encoding_length (encList encNat)).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount hinit hstep
    ⟨hgrowth.polyBounded, fun p S => ?_⟩
  have hsub : (undirReachAvoidStep p.1.1 p.1.2 S).Sublist p.1.1.distinctVertices :=
    List.filter_sublist
  exact (length_encList_sublist encNat hsub).trans (Nat.le_add_left _ _)

/-- `isBiconnectedBool` is computable in polynomial time. -/
theorem computableInPolyTime_isBiconnectedBool :
    ComputableInPolyTime isBiconnectedBool encGraph encBool := by
  unfold isBiconnectedBool
  have hnonempty :
      ComputableInPolyTime (fun G : Cslib.Complexity.Graph => !G.distinctVertices.isEmpty)
        encGraph encBool :=
    ComputableInPolyTime.bool_not.comp'
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices)
  have hall : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.all fun c =>
          let rest := G.distinctVertices.filter (· != c)
          rest.isEmpty ||
            let r := rest.headD 0
            rest.all fun y => decide (y ∈ undirReachAvoid G c r))
      encGraph encBool := by
    refine ComputableInPolyTime.allWithInput
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices ?_
    have hrest : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.filter (· != p.2))
        (encPair encGraph encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
        (ComputableInPolyTime.bne (by fun_prop) (by fun_prop))
    have hempty : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (p.1.distinctVertices.filter (· != p.2)).isEmpty)
        (encPair encGraph encNat) encBool :=
      (ComputableInPolyTime.listIsEmpty' encNat).comp hrest
    have hr : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (p.1.distinctVertices.filter (· != p.2)).headD 0)
        (encPair encGraph encNat) encNat :=
      (ComputableInPolyTime.headD (encL := encList encNat) 0).comp hrest
    have hreach : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          undirReachAvoid p.1 p.2 ((p.1.distinctVertices.filter (· != p.2)).headD 0))
        (encPair encGraph encNat) (encList encNat) :=
      computableInPolyTime_undirReachAvoid.comp (ComputableInPolyTime.id'.prod hr)
    have hcheck : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (p.1.distinctVertices.filter (· != p.2)).all fun y =>
            decide (y ∈ undirReachAvoid p.1 p.2
              ((p.1.distinctVertices.filter (· != p.2)).headD 0)))
        (encPair encGraph encNat) encBool :=
      ComputableInPolyTime.allWith
        (encP := encList encNat) (encA := encNat)
        (test := fun q : List ℕ × ℕ => decide (q.2 ∈ q.1))
        (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop))
        hreach hrest
    exact ComputableInPolyTime.bool_or' hempty hcheck
  exact ComputableInPolyTime.bool_and' hnonempty hall

/-- `isStronglyBiconnectedBool` is computable in polynomial time. -/
theorem computableInPolyTime_isStronglyBiconnectedBool :
    ComputableInPolyTime isStronglyBiconnectedBool encGraph encBool :=
  ComputableInPolyTime.bool_and' computableInPolyTime_isStronglyConnectedBool
    computableInPolyTime_isBiconnectedBool

end GraphEncoding

end Papers.arxiv_2207_04321
