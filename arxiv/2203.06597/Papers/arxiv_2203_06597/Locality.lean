module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, "Distributed Subgraph
   Finding: Progress and Challenges", arXiv:2203.06597, https://arxiv.org/abs/2203.06597.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2203_06597.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Warm-Up Locality in `LOCAL` and Naive `O(Δ)` Triangle Listing

This module formalizes:
1. The `LOCAL` warm-up observation (`main.tex:56-58`): in `t` rounds every node learns all edges
   within its `t`-neighborhood (`gatherNeighborhood_sound`, `gatherNeighborhood_complete`),
   yielding a `k`-round membership listing algorithm for any subgraph `H` of diameter at most `k`
   (`localMembershipListing_solves`).
2. The matching `Ω(k)` `LOCAL` lower bound (`main.tex:56`): any `r`-round `LOCAL` protocol depends
   only on `r`-neighborhoods (`stateCongest_eq_of_ball_eq`), so detecting `pathGraph (2 * k + 3)`
   (of diameter `2 * k + 2`) requires at least `k` rounds (`local_detection_lower_bound_pathGraph`).
3. The naive `O(Δ)`-round triangle membership listing algorithm in `BROADCAST CONGEST`, `CONGEST`,
   and `CLIQUE` (`main.tex:78`) using `Nat.clog 2 (n + 1)`-bit messages
   (`naiveTriangleListing_solves_congest`, `naiveTriangleListing_solves_clique`).
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph

/-! ### `LOCAL` `t`-Neighborhood Gathering & `O(diam H)` Membership Listing (`main.tex:56-58`) -/

/-- Full-information `LOCAL` neighborhood-gathering broadcast protocol (`main.tex:56`): each node
starts with its incident edges and in every round broadcasts all edges it has learned so far. -/
@[expose, simps]
def gatherNeighborhoodProtocol (V : Type*) [Fintype V] [DecidableEq V] :
    BroadcastNetworkProtocol V (Finset (Sym2 V)) (Finset (Sym2 V)) (Finset (Sym2 V)) where
  init u nbrs := nbrs.image fun w ↦ s(u, w)
  send _ _ s := s
  recv _ _ s incoming := s ∪ Finset.univ.biUnion fun w ↦ (incoming w).getD ∅
  output _ s := s

/-- Every edge learned by `gatherNeighborhoodProtocol` in any round is a genuine edge of `G`. -/
theorem gatherNeighborhood_sound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) {e : Sym2 V}
    (he : e ∈ (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G t u) :
    e ∈ G.edgeSet := by
  induction t generalizing u with
  | zero =>
    simp only [NetworkProtocol.stateCongest_zero,
      BroadcastNetworkProtocol.toNetworkProtocol_init, gatherNeighborhoodProtocol_init,
      Finset.mem_image] at he
    obtain ⟨w, hw, rfl⟩ := he
    exact (G.mem_neighborFinset u w).mp hw
  | succ t ih =>
    simp only [NetworkProtocol.stateCongest_succ,
      BroadcastNetworkProtocol.toNetworkProtocol_recv,
      BroadcastNetworkProtocol.toNetworkProtocol_send,
      gatherNeighborhoodProtocol_recv, gatherNeighborhoodProtocol_send,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with hself | ⟨w, hw⟩
    · exact ih u hself
    · by_cases hadj : G.Adj u w
      · simp only [hadj, ↓reduceIte, Option.getD_some] at hw
        exact ih w hw
      · simp only [hadj, ↓reduceIte, Option.getD_none, Finset.notMem_empty] at hw

/-- The edge set known to node `u` in `gatherNeighborhoodProtocol` grows monotonically in `t`. -/
theorem gatherNeighborhood_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G t u ⊆
      (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G (t + 1) u := by
  intro e he
  simp only [NetworkProtocol.stateCongest_succ,
    BroadcastNetworkProtocol.toNetworkProtocol_recv, gatherNeighborhoodProtocol_recv,
    Finset.mem_union]
  exact Or.inl he

/-- Completeness of `t`-round neighborhood gathering (`main.tex:56`): within `t` rounds, node `u`
learns every edge `s(x, y)` of `G` with `G.edist u x ≤ t`. -/
theorem gatherNeighborhood_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u x y : V)
    (hadj : G.Adj x y) (hdist : G.edist u x ≤ t) :
    s(x, y) ∈ (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G t u := by
  induction t generalizing u with
  | zero =>
    have hux : u = x := G.edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa using hdist))
    subst hux
    simp only [NetworkProtocol.stateCongest_zero,
      BroadcastNetworkProtocol.toNetworkProtocol_init, gatherNeighborhoodProtocol_init,
      Finset.mem_image]
    exact ⟨y, (G.mem_neighborFinset u y).mpr hadj, rfl⟩
  | succ t ih =>
    rcases lt_or_eq_of_le hdist with hlt | heq
    · have hle : G.edist u x ≤ t := by
        cases hd : G.edist u x with
        | top => simp [hd] at hlt
        | coe d =>
          rw [hd] at hlt
          norm_cast at hlt ⊢
          omega
      exact gatherNeighborhood_mono G t u (ih u hle)
    · have heq' : G.edist x u = t + 1 := by
        rw [SimpleGraph.edist_comm, heq]
        norm_cast
      obtain ⟨w, hwu, hxw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one heq'
      have huw : G.Adj u w := hwu.symm
      have hwx : G.edist w x ≤ t := by
        rw [SimpleGraph.edist_comm, hxw]
      have hmemw := ih w hwx
      simp only [NetworkProtocol.stateCongest_succ,
        BroadcastNetworkProtocol.toNetworkProtocol_recv,
        BroadcastNetworkProtocol.toNetworkProtocol_send,
        gatherNeighborhoodProtocol_recv, gatherNeighborhoodProtocol_send,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine Or.inr ⟨w, ?_⟩
      simp only [huw, ↓reduceIte, Option.getD_some]
      exact hmemw

/-- `LOCAL` membership-listing protocol for a finite subgraph `H` (`main.tex:56-58`): run
`gatherNeighborhoodProtocol` and locally output all embeddings of `H` containing `u` whose edges
all appear in `u`'s gathered neighborhood. -/
noncomputable def localMembershipListingProtocol {W V : Type*}
    [Fintype W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) :
    BroadcastNetworkProtocol V (Finset (Sym2 V)) (Finset (Sym2 V)) (Finset (W ↪ V)) where
  init := (gatherNeighborhoodProtocol V).init
  send := (gatherNeighborhoodProtocol V).send
  recv := (gatherNeighborhoodProtocol V).recv
  output u s := by
    classical
    exact Finset.univ.filter fun f : W ↪ V ↦
      (∀ a b, H.Adj a b → s(f a, f b) ∈ s) ∧ u ∈ Set.range f

private theorem localMembershipListing_state {W V : Type*}
    [Fintype W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    (localMembershipListingProtocol (V := V) H).toNetworkProtocol.stateCongest G t u =
      (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G t u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp only [NetworkProtocol.stateCongest_succ,
      BroadcastNetworkProtocol.toNetworkProtocol_recv,
      BroadcastNetworkProtocol.toNetworkProtocol_send]
    change (gatherNeighborhoodProtocol V).recv t u
        ((localMembershipListingProtocol (V := V) H).toNetworkProtocol.stateCongest G t u)
        (fun w ↦ if G.Adj u w then
          some ((gatherNeighborhoodProtocol V).send t w
            ((localMembershipListingProtocol (V := V) H).toNetworkProtocol.stateCongest G t w))
          else none) = _
    simp_rw [ih]

/-- Warm-up `LOCAL` upper bound (`main.tex:56-58`): if `H` has diameter at most `k`
(`∀ a b, H.edist a b ≤ k`), then `localMembershipListingProtocol H` solves membership listing of
`H` in `k` rounds. -/
theorem localMembershipListing_solves {W V : Type*}
    [Fintype W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (k : ℕ) (hdiam : ∀ a b : W, H.edist a b ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SolvesMembershipListing H G
      ((localMembershipListingProtocol (V := V) H).toNetworkProtocol.runCongest G k) := by
  classical
  constructor
  · intro u f hf
    simp only [NetworkProtocol.runCongest_eq,
      BroadcastNetworkProtocol.toNetworkProtocol_output, localMembershipListing_state] at hf
    change f ∈ Finset.univ.filter (fun f : W ↪ V ↦
        (∀ a b, H.Adj a b →
          s(f a, f b) ∈ (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G k u) ∧
        u ∈ Set.range f) at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨fun a b hab ↦ ?_, hf.2⟩
    exact gatherNeighborhood_sound G k u (hf.1 a b hab)
  · intro u c hmem
    simp only [NetworkProtocol.runCongest_eq,
      BroadcastNetworkProtocol.toNetworkProtocol_output, localMembershipListing_state]
    change c.toEmbedding ∈ Finset.univ.filter (fun f : W ↪ V ↦
        (∀ a b, H.Adj a b →
          s(f a, f b) ∈ (gatherNeighborhoodProtocol V).toNetworkProtocol.stateCongest G k u) ∧
        u ∈ Set.range f)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun a b hab ↦ ?_, hmem⟩
    obtain ⟨w₀, hw₀⟩ := hmem
    have hdist : G.edist u (c a) ≤ k := by
      calc G.edist u (c a) = G.edist (c.toHom w₀) (c.toHom a) := by rw [← hw₀]; rfl
        _ ≤ H.edist w₀ a := c.toHom.edist_le w₀ a
        _ ≤ k := hdiam w₀ a
    exact gatherNeighborhood_complete G k u (c a) (c b) (c.toHom.map_rel hab) hdist

/-! ### `LOCAL` `r`-Round Indistinguishability & `Ω(diam H)` Lower Bound (`main.tex:56`) -/

/-- `r`-round locality of `NetworkProtocol` in `CONGEST`/`LOCAL`: if two graphs `G₁` and `G₂`
agree on `neighborFinset v` for every vertex `v` at distance at most `r` from `u` in `G₁`, then
node `u` reaches the exact same state after `r` rounds on `G₁` and `G₂`. -/
theorem stateCongest_eq_of_ball_eq {V S M O : Type*} [Fintype V]
    (P : NetworkProtocol V S M O) (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (r : ℕ) (u : V)
    (hball : ∀ v, G₁.edist u v ≤ r → G₁.neighborFinset v = G₂.neighborFinset v) :
    P.stateCongest G₁ r u = P.stateCongest G₂ r u := by
  induction r generalizing u with
  | zero =>
    simp only [NetworkProtocol.stateCongest_zero]
    rw [hball u (by simp)]
  | succ r ih =>
    simp only [NetworkProtocol.stateCongest_succ]
    have hu_nb : G₁.neighborFinset u = G₂.neighborFinset u := hball u (by simp)
    have hself : P.stateCongest G₁ r u = P.stateCongest G₂ r u :=
      ih u fun v hv ↦ hball v (hv.trans (by norm_cast; omega))
    rw [hself]
    congr 1
    funext w
    have hadj_iff : G₁.Adj u w ↔ G₂.Adj u w := by
      rw [← G₁.mem_neighborFinset, ← G₂.mem_neighborFinset, hu_nb]
    by_cases hadj₁ : G₁.Adj u w
    · have hadj₂ : G₂.Adj u w := hadj_iff.mp hadj₁
      have hw : P.stateCongest G₁ r w = P.stateCongest G₂ r w := by
        apply ih w
        intro v hv
        apply hball v
        calc G₁.edist u v ≤ G₁.edist w v + 1 := hadj₁.edist_le_edist_add_one v
          _ ≤ (r : ℕ∞) + 1 := add_le_add_left hv 1
          _ = ((r + 1 : ℕ) : ℕ∞) := by norm_cast
      simp only [hadj₁, hadj₂, ↓reduceIte, hw]
    · have hadj₂ : ¬ G₂.Adj u w := fun h ↦ hadj₁ (hadj_iff.mpr h)
      simp only [hadj₁, hadj₂, ↓reduceIte]

/-- Corollary of `stateCongest_eq_of_ball_eq` for protocol outputs. -/
theorem runCongest_eq_of_ball_eq {V S M O : Type*} [Fintype V]
    (P : NetworkProtocol V S M O) (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (r : ℕ) (u : V)
    (hball : ∀ v, G₁.edist u v ≤ r → G₁.neighborFinset v = G₂.neighborFinset v) :
    P.runCongest G₁ r u = P.runCongest G₂ r u := by
  simp only [NetworkProtocol.runCongest_eq, stateCongest_eq_of_ball_eq P G₁ G₂ r u hball]

private theorem walk_pathGraph_val_le {n : ℕ} {u v : Fin n}
    (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length ∧ u.val ≤ v.val + p.length := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons a b c hab _ ih =>
    rw [SimpleGraph.pathGraph_adj] at hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem pathGraph_val_diff_le_of_edist_le {n r : ℕ} {u v : Fin n}
    (h : (pathGraph n).edist u v ≤ r) :
    v.val ≤ u.val + r ∧ u.val ≤ v.val + r := by
  have hne : (pathGraph n).edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ r := by
    rw [← hp] at h
    exact Nat.cast_le.mp h
  have hwalk := walk_pathGraph_val_le p
  omega

private theorem pathGraph_free_of_isolated {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin m)} (z : Fin m) (hiso : ∀ w, ¬ G.Adj z w) :
    (pathGraph m).Free G := by
  rintro ⟨c⟩
  have hbij : Function.Bijective c := Finite.injective_iff_bijective.mp c.injective
  obtain ⟨a, ha⟩ := hbij.2 z
  by_cases ha0 : a.val = 0
  · let b : Fin m := ⟨1, by omega⟩
    have hab : (pathGraph m).Adj a b := by
      rw [SimpleGraph.pathGraph_adj]
      left; dsimp [b]; omega
    exact hiso (c b) (ha ▸ c.toHom.map_rel hab)
  · let b : Fin m := ⟨a.val - 1, by omega⟩
    have hab : (pathGraph m).Adj a b := by
      rw [SimpleGraph.pathGraph_adj]
      right; dsimp [b]; omega
    exact hiso (c b) (ha ▸ c.toHom.map_rel hab)

/-- Warm-up `LOCAL` lower bound (`main.tex:56`): any deterministic `LOCAL` protocol (with
unrestricted state `S` and arbitrary message type `M`) that detects `pathGraph (2 * k + 3)`
(of diameter `2 * k + 2`) on all `(2 * k + 3)`-vertex graphs requires at least `k` rounds. -/
theorem local_detection_lower_bound_pathGraph {S M : Type*} (k r : ℕ)
    (P : NetworkProtocol (Fin (2 * k + 3)) S M Bool)
    (hsol : ∀ (G : SimpleGraph (Fin (2 * k + 3))) [DecidableRel G.Adj],
      SolvesDetection (pathGraph (2 * k + 3)) G (P.runCongest G r)) :
    k ≤ r := by
  by_contra hlt
  push Not at hlt
  let G := pathGraph (2 * k + 3)
  have hcont : G ⊑ G := SimpleGraph.IsContained.refl G
  obtain ⟨u, hu⟩ := (hsol G).2 hcont
  by_cases hside : u.val ≤ k + 1
  · -- Delete the rightmost edge `(2k + 1, 2k + 2)` so vertex `2k + 2` becomes isolated.
    let z : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩
    let G' : SimpleGraph (Fin (2 * k + 3)) :=
      G.deleteEdges {s(⟨2 * k + 1, by omega⟩, z)}
    classical
    have hiso : ∀ w, ¬ G'.Adj z w := by
      intro w hw
      simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hw
      have hadj : (pathGraph (2 * k + 3)).Adj z w := hw.1
      rw [SimpleGraph.pathGraph_adj] at hadj
      have hweq : w = ⟨2 * k + 1, by omega⟩ := by
        apply Fin.ext
        change w.val = 2 * k + 1
        have hwlt := w.isLt
        rcases hadj with h | h <;> dsimp only [z] at h <;> omega
      subst hweq
      exact hw.2 (Sym2.eq_swap)
    have hfree : G.Free G' := pathGraph_free_of_isolated (by omega) z hiso
    have hball : ∀ v, G.edist u v ≤ r → G.neighborFinset v = G'.neighborFinset v := by
      intro v hv
      have hdiff := (pathGraph_val_diff_le_of_edist_le hv).1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · intro hadj
        refine ⟨hadj, ?_⟩
        intro heq
        have hmem : v ∈ s(⟨2 * k + 1, by omega⟩, z) := by
          rw [← heq]
          exact Sym2.mem_mk_left v w
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with hv1 | hv2
        · have : v.val = 2 * k + 1 := congrArg Fin.val hv1
          omega
        · have : v.val = 2 * k + 2 := congrArg Fin.val hv2
          omega
      · exact And.left
    have hsame := runCongest_eq_of_ball_eq P G G' r u hball
    have hfalse := (hsol G').1 hfree u
    rw [hsame, hfalse] at hu
    exact Bool.noConfusion hu
  · -- Delete the leftmost edge `(0, 1)` so vertex `0` becomes isolated.
    let z : Fin (2 * k + 3) := ⟨0, by omega⟩
    let G' : SimpleGraph (Fin (2 * k + 3)) :=
      G.deleteEdges {s(z, ⟨1, by omega⟩)}
    classical
    have hiso : ∀ w, ¬ G'.Adj z w := by
      intro w hw
      simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hw
      have hadj : (pathGraph (2 * k + 3)).Adj z w := hw.1
      rw [SimpleGraph.pathGraph_adj] at hadj
      have hweq : w = ⟨1, by omega⟩ := by
        apply Fin.ext
        change w.val = 1
        rcases hadj with h | h <;> dsimp only [z] at h <;> omega
      subst hweq
      exact hw.2 rfl
    have hfree : G.Free G' := pathGraph_free_of_isolated (by omega) z hiso
    have hball : ∀ v, G.edist u v ≤ r → G.neighborFinset v = G'.neighborFinset v := by
      intro v hv
      have hdiff := (pathGraph_val_diff_le_of_edist_le hv).2
      ext w
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · intro hadj
        refine ⟨hadj, ?_⟩
        intro heq
        have hmem : v ∈ s(z, ⟨1, by omega⟩) := by
          rw [← heq]
          exact Sym2.mem_mk_left v w
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with hv0 | hv1
        · have : v.val = 0 := congrArg Fin.val hv0
          omega
        · have : v.val = 1 := congrArg Fin.val hv1
          omega
      · exact And.left
    have hsame := runCongest_eq_of_ball_eq P G G' r u hball
    have hfalse := (hsol G').1 hfree u
    rw [hsame, hfalse] at hu
    exact Bool.noConfusion hu

/-! ### Naive `O(Δ)` Triangle Membership Listing in `CONGEST` and `CLIQUE` (`main.tex:78`) -/

/-- Encode `Option (Fin n)` injectively into `Nat.clog 2 (n + 1)`-bit strings (`O(log n)` bits)
using `Cslib.BitString.indexBits`. -/
@[expose]
def encodeOptionFin (n : ℕ) : Option (Fin n) → Cslib.BitString (Nat.clog 2 (n + 1))
  | none => Cslib.BitString.indexBits (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
  | some v => Cslib.BitString.indexBits v.castSucc

/-- `encodeOptionFin n` is injective, so `Option (Fin n)` fits into `Nat.clog 2 (n + 1)` bits. -/
theorem encodeOptionFin_injective (n : ℕ) : Function.Injective (encodeOptionFin n) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some v =>
      have h := Cslib.BitString.indexBits_injective hab
      have hv : n = v.val := congrArg Fin.val h
      omega
  | some u =>
    cases b with
    | none =>
      have h := Cslib.BitString.indexBits_injective hab
      have hu : u.val = n := congrArg Fin.val h
      omega
    | some v =>
      have h := Cslib.BitString.indexBits_injective hab
      exact congrArg some (Fin.castSucc_injective n h)

/-- Decode an `Option (Fin n)` from a `Nat.clog 2 (n + 1)`-bit string, left-inverse to
`encodeOptionFin n`. -/
noncomputable def decodeOptionFin (n : ℕ) (bs : Cslib.BitString (Nat.clog 2 (n + 1))) :
    Option (Fin n) :=
  Function.invFun (encodeOptionFin n) bs

/-- Left-inverse property of `decodeOptionFin n`. -/
theorem decodeOptionFin_encodeOptionFin (n : ℕ) (x : Option (Fin n)) :
    decodeOptionFin n (encodeOptionFin n x) = x :=
  Function.leftInverse_invFun (encodeOptionFin_injective n) x

/-- Naive `O(Δ)`-round `BROADCAST CONGEST` protocol for triangle membership listing
(`main.tex:78`) using `Nat.clog 2 (n + 1)`-bit messages: in round `r`, each node broadcasts its
`r`-th neighbor (encoded in `Nat.clog 2 (n + 1)` bits) to all neighbors, and after `Δ` rounds
each node outputs all triangles containing it. -/
@[expose]
noncomputable def naiveTriangleListingProtocol (n : ℕ) :
    BroadcastNetworkProtocol (Fin n) (Finset (Fin n) × (Fin n → Finset (Fin n)))
      (Cslib.BitString (Nat.clog 2 (n + 1))) (Finset (Finset (Fin n))) where
  init _ nbrs := (nbrs, fun _ ↦ ∅)
  send r _ st := encodeOptionFin n ((st.1.sort (· ≤ ·))[r]?)
  recv _ _ st incoming :=
    (st.1, fun w ↦
      match incoming w with
      | none => st.2 w
      | some bs =>
        match decodeOptionFin n bs with
        | none => st.2 w
        | some x => insert x (st.2 w))
  output u st :=
    ((st.1 ×ˢ st.1).filter fun p ↦ p.1 ≠ p.2 ∧ p.2 ∈ st.2 p.1).image
      fun p ↦ ({u, p.1, p.2} : Finset (Fin n))

private theorem naiveTriangleListing_send_eq (n r : ℕ) (u : Fin n)
    (st : Finset (Fin n) × (Fin n → Finset (Fin n))) :
    (naiveTriangleListingProtocol n).send r u st =
      encodeOptionFin n ((st.1.sort (· ≤ ·))[r]?) := rfl

private theorem naiveTriangleListing_recv_eq (n r : ℕ) (u : Fin n)
    (st : Finset (Fin n) × (Fin n → Finset (Fin n)))
    (incoming : Fin n → Option (Cslib.BitString (Nat.clog 2 (n + 1)))) :
    (naiveTriangleListingProtocol n).recv r u st incoming =
      (st.1, fun w ↦
        match incoming w with
        | none => st.2 w
        | some bs =>
          match decodeOptionFin n bs with
          | none => st.2 w
          | some x => insert x (st.2 w)) := rfl

private theorem naiveTriangleListing_output_eq (n : ℕ) (u : Fin n)
    (st : Finset (Fin n) × (Fin n → Finset (Fin n))) :
    (naiveTriangleListingProtocol n).output u st =
      ((st.1 ×ˢ st.1).filter fun p ↦ p.1 ≠ p.2 ∧ p.2 ∈ st.2 p.1).image
        fun p ↦ ({u, p.1, p.2} : Finset (Fin n)) := rfl

private theorem naiveTriangleListing_state_fst (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) (u : Fin n) :
    ((naiveTriangleListingProtocol n).toNetworkProtocol.stateCongest G r u).1 =
      G.neighborFinset u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [NetworkProtocol.stateCongest_succ,
      BroadcastNetworkProtocol.toNetworkProtocol_recv, naiveTriangleListing_recv_eq]
    exact ih u

private theorem naiveTriangleListing_mem_heard (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) (u w x : Fin n) :
    x ∈ ((naiveTriangleListingProtocol n).toNetworkProtocol.stateCongest G r u).2 w ↔
      G.Adj u w ∧ ∃ j < r, ((G.neighborFinset w).sort (· ≤ ·))[j]? = some x := by
  induction r generalizing u with
  | zero =>
    change x ∈ (∅ : Finset (Fin n)) ↔ _
    simp
  | succ r ih =>
    simp only [NetworkProtocol.stateCongest_succ,
      BroadcastNetworkProtocol.toNetworkProtocol_recv,
      BroadcastNetworkProtocol.toNetworkProtocol_send,
      naiveTriangleListing_recv_eq]
    have hfst := naiveTriangleListing_state_fst n G r w
    by_cases hadj : G.Adj u w
    · simp only [hadj, ↓reduceIte, naiveTriangleListing_send_eq, hfst,
        decodeOptionFin_encodeOptionFin]
      cases hget : ((G.neighborFinset w).sort (· ≤ ·))[r]? with
      | none =>
        rw [ih u]
        simp only [hadj, true_and]
        constructor
        · rintro ⟨j, hj, hxj⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        · rintro ⟨j, hj, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ⟨j, hlt, hxj⟩
          · rw [hget] at hxj
            cases hxj
      | some y =>
        simp only [Finset.mem_insert, ih u, hadj, true_and]
        constructor
        · rintro (rfl | ⟨j, hj, hxj⟩)
          · exact ⟨r, Nat.lt_succ_self r, hget⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        · rintro ⟨j, hj, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, hxj⟩
          · rw [hget] at hxj
            exact Or.inl (Option.some.inj hxj).symm
    · simp only [hadj, ↓reduceIte, ih u, false_and]

/-- Naive `O(Δ)` triangle membership listing in `BROADCAST CONGEST` / `CONGEST` (`main.tex:78`):
if every vertex of `G : SimpleGraph (Fin n)` has degree at most `Δ`, then after `Δ` rounds with
`Nat.clog 2 (n + 1)`-bit messages, every node lists precisely all triangles to which it belongs. -/
theorem naiveTriangleListing_solves_congest (n Δ : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    SolvesCliqueMembershipListing 3 G
      ((naiveTriangleListingProtocol n).toNetworkProtocol.runCongest G Δ) := by
  intro u s
  simp only [NetworkProtocol.runCongest_eq,
    BroadcastNetworkProtocol.toNetworkProtocol_output, naiveTriangleListing_output_eq]
  have hfst := naiveTriangleListing_state_fst n G Δ u
  rw [hfst]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    SimpleGraph.mem_neighborFinset]
  have hheard : ∀ w x,
      x ∈ ((naiveTriangleListingProtocol n).toNetworkProtocol.stateCongest G Δ u).2 w ↔
        G.Adj u w ∧ ∃ j < Δ, ((G.neighborFinset w).sort (· ≤ ·))[j]? = some x :=
    fun w x ↦ naiveTriangleListing_mem_heard n G Δ u w x
  simp_rw [hheard]
  constructor
  · rintro ⟨⟨w₁, w₂⟩, ⟨⟨huw₁, huw₂⟩, hne₁₂, _, ⟨j, _, hget⟩⟩, rfl⟩
    have hw₂_mem : w₂ ∈ (G.neighborFinset w₁).sort (· ≤ ·) := List.mem_of_getElem? hget
    have hw₁w₂ : G.Adj w₁ w₂ :=
      (G.mem_neighborFinset w₁ w₂).mp ((Finset.mem_sort (· ≤ ·)).mp hw₂_mem)
    have hne_u₁ : u ≠ w₁ := G.ne_of_adj huw₁
    have hne_u₂ : u ≠ w₂ := G.ne_of_adj huw₂
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self u _⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huw₁
      · exact huw₂
      · exact huw₁.symm
      · exact absurd rfl hab
      · exact hw₁w₂
      · exact huw₂.symm
      · exact hw₁w₂.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne₁₂]
      · simp [hne_u₁, hne_u₂]
  · rintro ⟨⟨hclique, hcard⟩, hu_mem⟩
    have hcard_erase : (s.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu_mem, hcard]
    obtain ⟨w₁, w₂, hne₁₂, hs_erase⟩ := Finset.card_eq_two.mp hcard_erase
    have hw₁_s : w₁ ∈ s := Finset.mem_of_mem_erase (by rw [hs_erase]; simp)
    have hw₂_s : w₂ ∈ s := Finset.mem_of_mem_erase (by rw [hs_erase]; simp)
    have hne_u₁ : u ≠ w₁ := (Finset.mem_erase.mp (by rw [hs_erase]; simp)).1.symm
    have hne_u₂ : u ≠ w₂ := (Finset.mem_erase.mp (by rw [hs_erase]; simp)).1.symm
    have huw₁ : G.Adj u w₁ := hclique hu_mem hw₁_s hne_u₁
    have huw₂ : G.Adj u w₂ := hclique hu_mem hw₂_s hne_u₂
    have hw₁w₂ : G.Adj w₁ w₂ := hclique hw₁_s hw₂_s hne₁₂
    have hw₂_sort : w₂ ∈ (G.neighborFinset w₁).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr ((G.mem_neighborFinset w₁ w₂).mpr hw₁w₂)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw₂_sort
    have hj_Δ : j < Δ := by
      have hlen : ((G.neighborFinset w₁).sort (· ≤ ·)).length = G.degree w₁ := by
        rw [Finset.length_sort, SimpleGraph.card_neighborFinset_eq_degree]
      have hdw₁ := hdeg w₁
      omega
    refine ⟨(w₁, w₂), ⟨⟨huw₁, huw₂⟩, hne₁₂, huw₁, ⟨j, hj_Δ, ?_⟩⟩, ?_⟩
    · rw [List.getElem?_eq_getElem hj_lt, hj_eq]
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [hu_mem]
      · have : x ∈ s ↔ x ∈ s.erase u := (Finset.mem_erase.trans (and_iff_right hxu)).symm
        rw [this, hs_erase]
        simp [hxu]

/-- Naive `O(Δ)` triangle membership listing also executes in `CONGESTED CLIQUE` in `Δ` rounds
with `Nat.clog 2 (n + 1)`-bit messages (`main.tex:78`). -/
theorem naiveTriangleListing_solves_clique (n Δ : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    SolvesCliqueMembershipListing 3 G
      ((naiveTriangleListingProtocol n).toNetworkProtocol.simulateInClique.runClique G Δ) := by
  have h := naiveTriangleListing_solves_congest n Δ G hdeg
  intro u s
  rw [NetworkProtocol.simulateInClique_runClique]
  exact h u s

end Papers.arxiv_2203_06597
