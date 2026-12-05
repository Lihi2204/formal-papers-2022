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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2203_06597.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Dolev–Lenzen–Peled Routing and Subgraph Listing in `CONGESTED CLIQUE`

This module formalizes the deterministic `CONGESTED CLIQUE` (`CLIQUE`) algorithms and complexity
analyses from Sections 2.1 (`main.tex:85-87`) and 3 (`main.tex:177-178`) of Keren Censor-Hillel,
*Distributed Subgraph Finding: Progress and Challenges* (`arXiv:2203.06597`):

1. **Known-pattern 2-round and batched routing** (`main.tex:87`): using Kőnig's edge-colouring
   theorem for finite bipartite multigraphs (`TauCeti.Combinatorics.Graph.Matching.EdgeColoring`),
   any fixed routing demand in which every node sends and receives at most `k * n` messages (of
   arbitrary type `M`) executes in `2 * k` rounds in `CLIQUE` (`dlp_batched_routing`), with the
   `k = 1` specialization (`dlp_two_round_routing`) completing in `2` rounds.
2. **Deterministic `p`-vertex subgraph and `p`-clique listing** (`main.tex:85-87, 177-178`):
   partitioning `Fin n` into `c ≈ n^{1/p}` subsets and routing bit-mask chunks of `B` bits
   (`Cslib.BitString B`) via `dlp_batched_routing` lists all copies of any `p`-vertex graph `H`
   (and hence all `p`-cliques, including triangles for `p = 3`) deterministically in
   `O_p(n^{1 - 2/p} / B + 1)` rounds (`dlp_subgraphListing_solves`, `dlp_cliqueListing_solves`,
   `dlp_triangleListing_clique_bound`, `dlp_subgraphListing_clique_bound`).
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph

/-! ### Part 1: Known-Pattern Routing via Kőnig's Multigraph Edge-Colouring (`main.tex:87`) -/

section Routing

universe u v

/-- A collision-free `k`-batch relay schedule for a known routing pattern `(src, dst)` on `n`
nodes: each message `e : ι` is assigned a batch `batch e : Fin k` and a relay `relay e : Fin n`
such that no two distinct messages from the same sender (or to the same receiver) share both
batch and relay. -/
structure RelaySchedule (n k : ℕ) {ι : Type*} (src dst : ι → Fin n) where
  /-- Batch index in `Fin k` (routed during rounds `2 * batch e` and `2 * batch e + 1`). -/
  batch : ι → Fin k
  /-- Intermediate relay node in `Fin n`. -/
  relay : ι → Fin n
  /-- At most one message from a given sender uses a given `(batch, relay)`. -/
  sender_inj : ∀ ⦃e₁ e₂ : ι⦄,
    src e₁ = src e₂ → batch e₁ = batch e₂ → relay e₁ = relay e₂ → e₁ = e₂
  /-- At most one message to a given receiver uses a given `(batch, relay)`. -/
  receiver_inj : ∀ ⦃e₁ e₂ : ι⦄,
    dst e₁ = dst e₂ → batch e₁ = batch e₂ → relay e₁ = relay e₂ → e₁ = e₂

/-- Construct a bipartite demand multigraph on `Fin n ⊕ Fin n` with edge set `ι`, linking
`Sum.inl (src e)` to `Sum.inr (dst e)`. -/
private def demandMultigraph {n : ℕ} {ι : Type*} (src dst : ι → Fin n) :
    Graph (Fin n ⊕ Fin n) ι where
  vertexSet := Set.univ
  IsLink e x y :=
    (x = Sum.inl (src e) ∧ y = Sum.inr (dst e)) ∨
    (x = Sum.inr (dst e) ∧ y = Sum.inl (src e))
  edgeSet := Set.univ
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨Sum.inl (src e), Sum.inr (dst e), Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ trivial

private theorem demandMultigraph_isBipartition {n : ℕ} {ι : Type*} (src dst : ι → Fin n) :
    let G := demandMultigraph src dst
    let L : Finset G.vertexSet :=
      Finset.univ.map ⟨fun u : Fin n ↦ ⟨Sum.inl u, trivial⟩,
        fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩
    let R : Finset G.vertexSet :=
      Finset.univ.map ⟨fun v : Fin n ↦ ⟨Sum.inr v, trivial⟩,
        fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩
    G.IsBipartition L R := by
  intro G L R
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [L, R, Finset.mem_map, Finset.mem_univ, true_and] at hxL hxR
    obtain ⟨u, hu⟩ := hxL
    obtain ⟨v, hv⟩ := hxR
    have hval : (Sum.inl u : Fin n ⊕ Fin n) = Sum.inr v :=
      (congrArg Subtype.val hu).trans (congrArg Subtype.val hv).symm
    cases hval
  · intro x
    rcases hx : x.1 with u | v
    · left
      simp only [L, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨u, Subtype.ext hx.symm⟩
    · right
      simp only [R, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨v, Subtype.ext hx.symm⟩
  · intro e x y hlink
    rcases hlink with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      constructor
      · simp only [L, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨src e, Subtype.ext hx.symm⟩
      · simp only [R, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨dst e, Subtype.ext hy.symm⟩
    · right
      constructor
      · simp only [R, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨dst e, Subtype.ext hx.symm⟩
      · simp only [L, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨src e, Subtype.ext hy.symm⟩

/-- **Existence of a `k`-batch relay schedule via Kőnig's theorem** (`main.tex:87`): if every
sender has at most `k * n` outgoing demands and every receiver has at most `k * n` incoming
demands, then there exists a collision-free `RelaySchedule n k src dst`. -/
theorem exists_relaySchedule {n k : ℕ} {ι : Type*} [Fintype ι]
    (src dst : ι → Fin n)
    (hsend : ∀ u : Fin n, (Finset.univ.filter fun e : ι ↦ src e = u).card ≤ k * n)
    (hrecv : ∀ v : Fin n, (Finset.univ.filter fun e : ι ↦ dst e = v).card ≤ k * n) :
    Nonempty (RelaySchedule n k src dst) := by
  let G := demandMultigraph src dst
  have hbip := demandMultigraph_isBipartition src dst
  have hfin : Finite G.edgeSet := Set.finite_univ
  have hinc : ∀ x ∈ G.vertexSet, G.incidenceCount x ≤ k * n := by
    intro x _
    rcases x with u | v
    · have hset : G.incidenceSet (Sum.inl u) = {e : ι | src e = u} := by
        ext e
        simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hlink⟩
          rcases hlink with ⟨hu, _⟩ | ⟨hbad, _⟩
          · exact (Sum.inl.inj hu).symm
          · cases hbad
        · intro he
          exact ⟨Sum.inr (dst e), Or.inl ⟨congrArg Sum.inl he.symm, rfl⟩⟩
      rw [Graph.incidenceCount_def, hset]
      have hcard : ({e : ι | src e = u}).ncard =
          (Finset.univ.filter fun e : ι ↦ src e = u).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext e
        simp
      rw [hcard]
      exact hsend u
    · have hset : G.incidenceSet (Sum.inr v) = {e : ι | dst e = v} := by
        ext e
        simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hlink⟩
          rcases hlink with ⟨hbad, _⟩ | ⟨hv, _⟩
          · cases hbad
          · exact (Sum.inr.inj hv).symm
        · intro he
          exact ⟨Sum.inl (src e), Or.inr ⟨congrArg Sum.inr he.symm, rfl⟩⟩
      rw [Graph.incidenceCount_def, hset]
      have hcard : ({e : ι | dst e = v}).ncard =
          (Finset.univ.filter fun e : ι ↦ dst e = v).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext e
        simp
      rw [hcard]
      exact hrecv v
  obtain ⟨col⟩ := hbip.nonempty_edgeColoring_iff_forall_incidenceCount_le.mpr hinc
  let pair : ι → Fin k × Fin n := fun e ↦ finProdFinEquiv.symm (col ⟨e, trivial⟩)
  refine ⟨⟨fun e ↦ (pair e).1, fun e ↦ (pair e).2, ?_, ?_⟩⟩
  · intro e₁ e₂ hsrc hb hr
    by_contra hne
    have hpeq : pair e₁ = pair e₂ := Prod.ext hb hr
    have hceq : col ⟨e₁, trivial⟩ = col ⟨e₂, trivial⟩ :=
      finProdFinEquiv.symm.injective hpeq
    have hinc₁ : G.Inc e₁ (Sum.inl (src e₁)) :=
      ⟨Sum.inr (dst e₁), Or.inl ⟨rfl, rfl⟩⟩
    have hinc₂ : G.Inc e₂ (Sum.inl (src e₁)) :=
      ⟨Sum.inr (dst e₂), Or.inl ⟨congrArg Sum.inl hsrc, rfl⟩⟩
    have hne' : (⟨e₁, trivial⟩ : G.edgeSet) ≠ ⟨e₂, trivial⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    exact col.ne_of_inc hne' hinc₁ hinc₂ hceq
  · intro e₁ e₂ hdst hb hr
    by_contra hne
    have hpeq : pair e₁ = pair e₂ := Prod.ext hb hr
    have hceq : col ⟨e₁, trivial⟩ = col ⟨e₂, trivial⟩ :=
      finProdFinEquiv.symm.injective hpeq
    have hinc₁ : G.Inc e₁ (Sum.inr (dst e₁)) :=
      ⟨Sum.inl (src e₁), Or.inr ⟨rfl, rfl⟩⟩
    have hinc₂ : G.Inc e₂ (Sum.inr (dst e₁)) :=
      ⟨Sum.inl (src e₂), Or.inr ⟨congrArg Sum.inr hdst, rfl⟩⟩
    have hne' : (⟨e₁, trivial⟩ : G.edgeSet) ≠ ⟨e₂, trivial⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    exact col.ne_of_inc hne' hinc₁ hinc₂ hceq

/-- Turn a `RelaySchedule n k src dst` and a local payload extractor
`payload : (u : Fin n) → Finset (Fin n) → ι → M` (computing `e`'s message from `src e`'s
incident neighborhood) into a `2 * k`-round deterministic `CONGESTED CLIQUE` protocol whose
message alphabet is literally `M` (zero extra header bits, because the routing pattern is known
to all nodes). -/
noncomputable def relayRoutingProtocol {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M) :
    NetworkProtocol (Fin n) (Finset (Fin n) × (ι → Option M) × (ι → Option M)) M
      (ι → Option M) where
  init u nbrs := (nbrs, fun _ ↦ none, fun _ ↦ none)
  send r u st v := by
    classical
    exact
      if r % 2 = 0 then
        if h : ∃ e : ι, src e = u ∧ (sched.batch e).val = r / 2 ∧ sched.relay e = v then
          payload u st.1 h.choose
        else default
      else
        if h : ∃ e : ι, sched.relay e = u ∧ (sched.batch e).val = r / 2 ∧ dst e = v then
          (st.2.1 h.choose).getD default
        else default
  recv r u st incoming := by
    classical
    exact
      if r % 2 = 0 then
        -- Phase 1 of batch `r / 2`: relay `u` collects payloads for all `e` assigned to `(r/2, u)`.
        (st.1,
          fun e ↦
            if (sched.batch e).val = r / 2 ∧ sched.relay e = u then
              if src e = u then some (payload u st.1 e)
              else incoming (src e)
            else st.2.1 e,
          st.2.2)
      else
        -- Phase 2 of batch `r / 2`: destination `u` collects payloads for all `e` with `dst e = u`.
        (st.1,
          st.2.1,
          fun e ↦
            if (sched.batch e).val = r / 2 ∧ dst e = u then
              if sched.relay e = u then st.2.1 e
              else incoming (sched.relay e)
            else st.2.2 e)
  output _ st := st.2.2

private theorem relayRouting_recv_eq {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (r : ℕ) (u : Fin n) (st : Finset (Fin n) × (ι → Option M) × (ι → Option M))
    (incoming : Fin n → Option M) :
    (relayRoutingProtocol src dst sched payload).recv r u st incoming =
      if r % 2 = 0 then
        (st.1,
          fun e ↦
            if (sched.batch e).val = r / 2 ∧ sched.relay e = u then
              if src e = u then some (payload u st.1 e)
              else incoming (src e)
            else st.2.1 e,
          st.2.2)
      else
        (st.1,
          st.2.1,
          fun e ↦
            if (sched.batch e).val = r / 2 ∧ dst e = u then
              if sched.relay e = u then st.2.1 e
              else incoming (sched.relay e)
            else st.2.2 e) := by
  classical
  rfl

private theorem relayRouting_send_eq {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (r : ℕ) (u : Fin n) (st : Finset (Fin n) × (ι → Option M) × (ι → Option M)) (v : Fin n) :
    (relayRoutingProtocol src dst sched payload).send r u st v =
      if r % 2 = 0 then
        if h : ∃ e : ι, src e = u ∧ (sched.batch e).val = r / 2 ∧ sched.relay e = v then
          payload u st.1 h.choose
        else default
      else
        if h : ∃ e : ι, sched.relay e = u ∧ (sched.batch e).val = r / 2 ∧ dst e = v then
          (st.2.1 h.choose).getD default
        else default := by
  classical
  rfl

private theorem relayRouting_state_fst {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (u : Fin n) :
    ((relayRoutingProtocol src dst sched payload).stateClique G r u).1 = G.neighborFinset u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [NetworkProtocol.stateClique_succ, relayRouting_recv_eq]
    by_cases hpar : r % 2 = 0
    · simp only [hpar, ↓reduceIte]
      exact ih u
    · simp only [hpar, ↓reduceIte]
      exact ih u

private theorem relayRouting_phase1_delivered {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : ι) (b : ℕ) (hb : (sched.batch e).val = b) :
    ((relayRoutingProtocol src dst sched payload).stateClique G (2 * b + 1) (sched.relay e)).2.1
      e = some (payload (src e) (G.neighborFinset (src e)) e) := by
  classical
  simp only [NetworkProtocol.stateClique_succ, relayRouting_recv_eq]
  have hpar : (2 * b) % 2 = 0 := by omega
  have hdiv : (2 * b) / 2 = b := by omega
  simp only [hpar, ↓reduceIte, hdiv, hb, and_self]
  by_cases hself : src e = sched.relay e
  · simp only [hself, ↓reduceIte]
    have hfst := relayRouting_state_fst src dst sched payload G (2 * b) (sched.relay e)
    rw [hfst, hself]
  · have htop : (⊤ : SimpleGraph (Fin n)).Adj (sched.relay e) (src e) := Ne.symm hself
    simp only [hself, ↓reduceIte, htop, relayRouting_send_eq, hpar, hdiv]
    have hex : ∃ e' : ι, src e' = src e ∧ (sched.batch e').val = b ∧
        sched.relay e' = sched.relay e := ⟨e, rfl, hb, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hchoose : hex.choose = e := by
      obtain ⟨hs, hcb, hcr⟩ := hex.choose_spec
      exact sched.sender_inj hs (Fin.ext (by omega)) hcr
    have hfst := relayRouting_state_fst src dst sched payload G (2 * b) (src e)
    rw [hchoose, hfst]

private theorem relayRouting_phase1_preserve {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : ι) (r : ℕ) (u : Fin n) (hgt : (sched.batch e).val < r / 2) :
    ((relayRoutingProtocol src dst sched payload).stateClique G (r + 1) u).2.1 e =
      ((relayRoutingProtocol src dst sched payload).stateClique G r u).2.1 e := by
  simp only [NetworkProtocol.stateClique_succ, relayRouting_recv_eq]
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hne : ¬ ((sched.batch e).val = r / 2 ∧ sched.relay e = u) := by omega
    simp only [hne, ↓reduceIte]
  · simp only [hpar, ↓reduceIte]

private theorem relayRouting_phase2_delivered {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : ι) (b : ℕ) (hb : (sched.batch e).val = b) :
    ((relayRoutingProtocol src dst sched payload).stateClique G (2 * b + 2) (dst e)).2.2 e =
      some (payload (src e) (G.neighborFinset (src e)) e) := by
  classical
  rw [show 2 * b + 2 = (2 * b + 1) + 1 by omega,
    NetworkProtocol.stateClique_succ, relayRouting_recv_eq]
  have hpar : (2 * b + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * b + 1) / 2 = b := by omega
  simp only [hpar, ↓reduceIte, hdiv, hb, and_self]
  by_cases hself : sched.relay e = dst e
  · simp only [hself, ↓reduceIte]
    have hp1 := relayRouting_phase1_delivered src dst sched payload G e b hb
    rw [hself] at hp1
    exact hp1
  · have htop : (⊤ : SimpleGraph (Fin n)).Adj (dst e) (sched.relay e) := Ne.symm hself
    simp only [hself, ↓reduceIte, htop, relayRouting_send_eq, hpar, hdiv]
    have hex : ∃ e' : ι, sched.relay e' = sched.relay e ∧ (sched.batch e').val = b ∧
        dst e' = dst e := ⟨e, rfl, hb, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hchoose : hex.choose = e := by
      obtain ⟨hr, hcb, hd⟩ := hex.choose_spec
      exact sched.receiver_inj hd (Fin.ext (by omega)) hr
    have hp1 := relayRouting_phase1_delivered src dst sched payload G e b hb
    rw [hchoose, hp1]
    rfl

private theorem relayRouting_phase2_preserve {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : ι) (r : ℕ) (u : Fin n) (hgt : 2 * (sched.batch e).val + 2 ≤ r) :
    ((relayRoutingProtocol src dst sched payload).stateClique G (r + 1) u).2.2 e =
      ((relayRoutingProtocol src dst sched payload).stateClique G r u).2.2 e := by
  simp only [NetworkProtocol.stateClique_succ, relayRouting_recv_eq]
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte]
  · simp only [hpar, ↓reduceIte]
    have hne : ¬ ((sched.batch e).val = r / 2 ∧ dst e = u) := by omega
    simp only [hne, ↓reduceIte]

/-- Correctness of `relayRoutingProtocol`: after `2 * k` rounds in `CONGESTED CLIQUE`, every
destination node `dst e` holds the exact message `payload (src e) (G.neighborFinset (src e)) e`
for every `e : ι`. -/
theorem relayRoutingProtocol_delivered {n k : ℕ} {ι M : Type*} [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n) (sched : RelaySchedule n k src dst)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : ι) :
    (relayRoutingProtocol src dst sched payload).runClique G (2 * k) (dst e) e =
      some (payload (src e) (G.neighborFinset (src e)) e) := by
  have hb_lt : (sched.batch e).val < k := (sched.batch e).isLt
  have hle : 2 * (sched.batch e).val + 2 ≤ 2 * k := by omega
  have hstep : ∀ d,
      ((relayRoutingProtocol src dst sched payload).stateClique G
        (2 * (sched.batch e).val + 2 + d) (dst e)).2.2 e =
        some (payload (src e) (G.neighborFinset (src e)) e) := by
    intro d
    induction d with
    | zero =>
      exact relayRouting_phase2_delivered src dst sched payload G e (sched.batch e).val rfl
    | succ d ih =>
      rw [← Nat.add_assoc,
        relayRouting_phase2_preserve src dst sched payload G e _ (dst e) (by omega)]
      exact ih
  have heq : 2 * k = 2 * (sched.batch e).val + 2 + (2 * k - (2 * (sched.batch e).val + 2)) := by
    omega
  change ((relayRoutingProtocol src dst sched payload).stateClique G (2 * k) (dst e)).2.2 e = _
  rw [heq]
  exact hstep _

/-- **Dolev–Lenzen–Peled batched known-pattern routing theorem** (`main.tex:87`): for any known
routing pattern `(src, dst)` on `n` nodes in which every node sends and receives at most `k * n`
messages of type `M`, there exists a deterministic `CONGESTED CLIQUE` protocol (independent of
the input graph `G`) delivering all messages in `2 * k` rounds using message alphabet `M`. -/
theorem dlp_batched_routing {n k : ℕ} {ι : Type u} {M : Type v}
    [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (hsend : ∀ u : Fin n, (Finset.univ.filter fun e : ι ↦ src e = u).card ≤ k * n)
    (hrecv : ∀ v : Fin n, (Finset.univ.filter fun e : ι ↦ dst e = v).card ≤ k * n) :
    ∃ (S : Type (max u v)) (P : NetworkProtocol (Fin n) S M (ι → Option M)),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : ι),
        P.runClique G (2 * k) (dst e) e =
          some (payload (src e) (G.neighborFinset (src e)) e) := by
  classical
  obtain ⟨sched⟩ := exists_relaySchedule src dst hsend hrecv
  exact ⟨_, relayRoutingProtocol src dst sched payload,
    fun G _ e ↦ relayRoutingProtocol_delivered src dst sched payload G e⟩

/-- **Dolev–Lenzen–Peled 2-round known-pattern routing theorem** (`main.tex:87`): any known
routing pattern in which every node sends and receives at most `n` messages executes in `2`
rounds in `CONGESTED CLIQUE`. -/
theorem dlp_two_round_routing {n : ℕ} {ι : Type u} {M : Type v}
    [Fintype ι] [Inhabited M]
    (src dst : ι → Fin n)
    (payload : Fin n → Finset (Fin n) → ι → M)
    (hsend : ∀ u : Fin n, (Finset.univ.filter fun e : ι ↦ src e = u).card ≤ n)
    (hrecv : ∀ v : Fin n, (Finset.univ.filter fun e : ι ↦ dst e = v).card ≤ n) :
    ∃ (S : Type (max u v)) (P : NetworkProtocol (Fin n) S M (ι → Option M)),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : ι),
        P.runClique G 2 (dst e) e =
          some (payload (src e) (G.neighborFinset (src e)) e) := by
  simpa using dlp_batched_routing (k := 1) src dst payload
    (fun u ↦ by simpa using hsend u) (fun v ↦ by simpa using hrecv v)

end Routing

/-! ### Part 2: Deterministic `p`-Vertex Subgraph & Clique Listing (`main.tex:85-87, 177-178`) -/

section SubgraphListing

/-- Vertex partition bucket `v.val % c` for the DLP partition of `Fin n` into `c` subsets. -/
@[expose]
def dlpBucket (c : ℕ) (hc : 0 < c) {n : ℕ} (v : Fin n) : Fin c :=
  ⟨v.val % c, Nat.mod_lt v.val hc⟩

/-- Ceiling bucket size `s = ⌈n / c⌉ = (n + c - 1) / c`. -/
@[expose]
def dlpBucketSize (n c : ℕ) : ℕ :=
  (n + c - 1) / c

/-- Number of `B`-bit mask chunks per bucket `q = ⌈s / B⌉ = (s + B - 1) / B`. -/
@[expose]
def dlpChunkCount (n c B : ℕ) : ℕ :=
  (dlpBucketSize n c + B - 1) / B

/-- Number of routing batches for `p`-vertex subgraph listing with `c` buckets and `B`-bit
messages: `k = ⌈p² · s · q / n⌉`. -/
@[expose]
def dlpBatchCount (n p c B : ℕ) : ℕ :=
  (p * p * dlpBucketSize n c * dlpChunkCount n c B + n - 1) / n

private theorem dlp_div_lt_bucketSize {n c : ℕ} (hc : 0 < c) (v : Fin n) :
    v.val / c < dlpBucketSize n c := by
  unfold dlpBucketSize
  rw [Nat.lt_div_iff_mul_lt hc]
  have h1 : (v.val / c) * c ≤ v.val := Nat.div_mul_le_self v.val c
  have h2 : v.val < n := v.isLt
  have h3 : (v.val / c + 1) * c = (v.val / c) * c + c := by ring
  omega

private theorem dlp_div_lt_chunkCount {n c B : ℕ} (hB : 0 < B) {m : ℕ}
    (hm : m < dlpBucketSize n c) :
    m / B < dlpChunkCount n c B := by
  unfold dlpChunkCount
  rw [Nat.lt_div_iff_mul_lt hB]
  have h1 : (m / B) * B ≤ m := Nat.div_mul_le_self m B
  have h3 : (m / B + 1) * B = (m / B) * B + B := by ring
  omega

/-- Demand index type for DLP bit-mask edge routing: each demand specifies a `p`-tuple
`t : Fin p → Fin c` of buckets, pair indices `a, b : Fin p`, a sender offset `m : Fin s` such
that `m * c + t a < n`, and a chunk index `chk : Fin q`. -/
private abbrev DLPDemand (n p c B : ℕ) : Type :=
  { x : (Fin p → Fin c) × Fin p × Fin p × Fin (dlpBucketSize n c) × Fin (dlpChunkCount n c B) //
    x.2.2.2.1.val * c + (x.1 x.2.1).val < n }

/-- Sender node of a DLP demand: vertex `m * c + t a ∈ bucket (t a)`. -/
private def dlpSrc {n p c B : ℕ} (e : DLPDemand n p c B) : Fin n :=
  ⟨e.1.2.2.2.1.val * c + (e.1.1 e.1.2.1).val, e.2⟩

/-- Bit-mask payload for a DLP demand: the `chk`-th block of `B` adjacency bits from node `u` to
vertices in bucket `t b`. -/
private def dlpPayload (n p c B : ℕ) (_u : Fin n) (nbrs : Finset (Fin n))
    (e : DLPDemand n p c B) : Cslib.BitString B :=
  fun off ↦
    let targetBucket := (e.1.1 e.1.2.2.1).val
    let idx := (e.1.2.2.2.2.val * B + off.val) * c + targetBucket
    if h : idx < n then decide (⟨idx, h⟩ ∈ nbrs) else false

private theorem card_dlpDemand_src_le {n p c B : ℕ} (hc : 0 < c) (hp : 1 ≤ p)
    (hcp : c ^ p ≤ n) (u : Fin n) :
    (Finset.univ.filter fun e : DLPDemand n p c B ↦ dlpSrc e = u).card ≤
      p * p * dlpBucketSize n c * dlpChunkCount n c B := by
  classical
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  let erasePos (a : Fin (p' + 1)) (t : Fin (p' + 1) → Fin c) : Fin p' → Fin c :=
    fun i ↦ t (a.succAbove i)
  let φ : DLPDemand n (p' + 1) c B →
      Fin (p' + 1) × Fin (p' + 1) × (Fin p' → Fin c) × Fin (dlpChunkCount n c B) :=
    fun e ↦ (e.1.2.1, e.1.2.2.1, erasePos e.1.2.1 e.1.1, e.1.2.2.2.2)
  have hinj : Set.InjOn φ (Finset.univ.filter fun e : DLPDemand n (p' + 1) c B ↦ dlpSrc e = u) := by
    intro e₁ he₁ e₂ he₂ hφ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he₁ he₂
    have hsrc₁ : e₁.1.2.2.2.1.val * c + (e₁.1.1 e₁.1.2.1).val = u.val := congrArg Fin.val he₁
    have hsrc₂ : e₂.1.2.2.2.1.val * c + (e₂.1.1 e₂.1.2.1).val = u.val := congrArg Fin.val he₂
    have ha : e₁.1.2.1 = e₂.1.2.1 := congrArg (fun z ↦ z.1) hφ
    have hb : e₁.1.2.2.1 = e₂.1.2.2.1 := congrArg (fun z ↦ z.2.1) hφ
    have hchk : e₁.1.2.2.2.2 = e₂.1.2.2.2.2 := congrArg (fun z ↦ z.2.2.2) hφ
    have hmod₁ : (e₁.1.1 e₁.1.2.1).val = u.val % c := by
      rw [← hsrc₁, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e₁.1.1 e₁.1.2.1).isLt]
    have hmod₂ : (e₂.1.1 e₂.1.2.1).val = u.val % c := by
      rw [← hsrc₂, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e₂.1.1 e₂.1.2.1).isLt]
    have hdiv₁ : e₁.1.2.2.2.1.val = u.val / c := by
      have hdm : u.val / c * c + u.val % c = u.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.val c
      have hmul : e₁.1.2.2.2.1.val * c = u.val / c * c := by omega
      exact Nat.eq_of_mul_eq_mul_right hc hmul
    have hdiv₂ : e₂.1.2.2.2.1.val = u.val / c := by
      have hdm : u.val / c * c + u.val % c = u.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.val c
      have hmul : e₂.1.2.2.2.1.val * c = u.val / c * c := by omega
      exact Nat.eq_of_mul_eq_mul_right hc hmul
    have hm : e₁.1.2.2.2.1 = e₂.1.2.2.2.1 := Fin.ext (hdiv₁.trans hdiv₂.symm)
    have ht : e₁.1.1 = e₂.1.1 := by
      funext i
      by_cases hi : i = e₁.1.2.1
      · subst hi
        apply Fin.ext
        rw [hmod₁, ha, ← hmod₂]
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        have herase : erasePos e₁.1.2.1 e₁.1.1 = erasePos e₂.1.2.1 e₂.1.1 :=
          congrArg (fun z ↦ z.2.2.1) hφ
        have hval := congrFun herase j
        dsimp only [erasePos] at hval
        rw [← ha, hj] at hval
        exact hval
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext ha (Prod.ext hb (Prod.ext hm hchk)))
  have hle_card := Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const] at hle_card
  have hcp_le_s : c ^ p' ≤ dlpBucketSize n c := by
    unfold dlpBucketSize
    have hmul : c ^ p' * c = c ^ (p' + 1) := (pow_succ c p').symm
    have hcp' : c ^ (p' + 1) ≤ n := hcp
    have hle1 : c ^ p' * c ≤ n + c - 1 := by omega
    exact (Nat.le_div_iff_mul_le hc).mpr hle1
  calc
    (Finset.univ.filter fun e : DLPDemand n (p' + 1) c B ↦ dlpSrc e = u).card
      ≤ (p' + 1) * ((p' + 1) * (c ^ p' * dlpChunkCount n c B)) := hle_card
    _ = (p' + 1) * (p' + 1) * c ^ p' * dlpChunkCount n c B := by ring
    _ ≤ (p' + 1) * (p' + 1) * dlpBucketSize n c * dlpChunkCount n c B := by
      gcongr

private theorem card_dlpDemand_dst_le {n p c B : ℕ}
    (assign : (Fin p → Fin c) ↪ Fin n) (v : Fin n) :
    (Finset.univ.filter fun e : DLPDemand n p c B ↦ assign e.1.1 = v).card ≤
      p * p * dlpBucketSize n c * dlpChunkCount n c B := by
  let ψ : DLPDemand n p c B →
      Fin p × Fin p × Fin (dlpBucketSize n c) × Fin (dlpChunkCount n c B) :=
    fun e ↦ (e.1.2.1, e.1.2.2.1, e.1.2.2.2.1, e.1.2.2.2.2)
  have hinj : Set.InjOn ψ (Finset.univ.filter fun e : DLPDemand n p c B ↦ assign e.1.1 = v) := by
    intro e₁ he₁ e₂ he₂ hψ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he₁ he₂
    have ht : e₁.1.1 = e₂.1.1 := assign.injective (he₁.trans he₂.symm)
    have ha : e₁.1.2.1 = e₂.1.2.1 := congrArg Prod.fst hψ
    have hb : e₁.1.2.2.1 = e₂.1.2.2.1 := congrArg (fun z ↦ z.2.1) hψ
    have hm : e₁.1.2.2.2.1 = e₂.1.2.2.2.1 := congrArg (fun z ↦ z.2.2.1) hψ
    have hchk : e₁.1.2.2.2.2 = e₂.1.2.2.2.2 := congrArg (fun z ↦ z.2.2.2) hψ
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext ha (Prod.ext hb (Prod.ext hm hchk)))
  have hle_card := Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle_card
  calc
    (Finset.univ.filter fun e : DLPDemand n p c B ↦ assign e.1.1 = v).card
      ≤ p * (p * (dlpBucketSize n c * dlpChunkCount n c B)) := hle_card
    _ = p * p * dlpBucketSize n c * dlpChunkCount n c B := by ring

/-- **Dolev–Lenzen–Peled deterministic `p`-vertex subgraph listing in `CONGESTED CLIQUE`**
(`main.tex:85-87, 177-178`): given `1 ≤ n`, `1 ≤ p`, `1 ≤ c` with `c ^ p ≤ n`, `1 ≤ B`, and any
`p`-vertex target graph `H : SimpleGraph (Fin p)`, there exists a single deterministic `CLIQUE`
protocol with `B`-bit messages (`Cslib.BitString B`) that solves `H`-listing on EVERY graph
`G : SimpleGraph (Fin n)` in `2 * dlpBatchCount n p c B` rounds. -/
theorem dlp_subgraphListing_solves {n p c B : ℕ}
    (hn : 0 < n) (hp : 1 ≤ p) (hc : 0 < c) (hcp : c ^ p ≤ n) (hB : 0 < B)
    (H : SimpleGraph (Fin p)) :
    ∃ (S : Type) (P : NetworkProtocol (Fin n) S (Cslib.BitString B) (Finset (Fin p ↪ Fin n))),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesListing H G (P.runClique G (2 * dlpBatchCount n p c B)) := by
  classical
  have hcard_le : Fintype.card (Fin p → Fin c) ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_pi] using hcp
  obtain ⟨assign⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let src : DLPDemand n p c B → Fin n := dlpSrc
  let dst : DLPDemand n p c B → Fin n := fun e ↦ assign e.1.1
  let k := dlpBatchCount n p c B
  have hkn : p * p * dlpBucketSize n c * dlpChunkCount n c B ≤ k * n := by
    unfold k dlpBatchCount
    set M := p * p * dlpBucketSize n c * dlpChunkCount n c B
    have hrem : n * ((M + n - 1) / n) + (M + n - 1) % n = M + n - 1 :=
      Nat.div_add_mod (M + n - 1) n
    have hlt := Nat.mod_lt (M + n - 1) hn
    rw [Nat.mul_comm] at hrem
    omega
  have hsend : ∀ u : Fin n, (Finset.univ.filter fun e ↦ src e = u).card ≤ k * n :=
    fun u ↦ (card_dlpDemand_src_le hc hp hcp u).trans hkn
  have hrecv : ∀ v : Fin n, (Finset.univ.filter fun e ↦ dst e = v).card ≤ k * n :=
    fun v ↦ (card_dlpDemand_dst_le assign v).trans hkn
  obtain ⟨sched⟩ := exists_relaySchedule src dst hsend hrecv
  let R := relayRoutingProtocol src dst sched (dlpPayload n p c B)
  let P : NetworkProtocol (Fin n) _ (Cslib.BitString B) (Finset (Fin p ↪ Fin n)) :=
    { init := R.init
      send := R.send
      recv := R.recv
      output := fun u st ↦
        if ht : ∃ t : Fin p → Fin c, assign t = u then
          let t := ht.choose
          Finset.univ.filter fun f : Fin p ↪ Fin n ↦
            (∀ a : Fin p, dlpBucket c hc (f a) = t a) ∧
            (∀ a b : Fin p, H.Adj a b →
              let m : Fin (dlpBucketSize n c) := ⟨(f a).val / c, dlp_div_lt_bucketSize hc (f a)⟩
              let mb : ℕ := (f b).val / c
              let chk : Fin (dlpChunkCount n c B) :=
                ⟨mb / B, dlp_div_lt_chunkCount hB (dlp_div_lt_bucketSize hc (f b))⟩
              let off : Fin B := ⟨mb % B, Nat.mod_lt mb hB⟩
              if hlt : m.val * c + (t a).val < n then
                match R.output u st ⟨(t, a, b, m, chk), hlt⟩ with
                | some bs => bs off = true
                | none => False
              else False)
        else ∅ }
  have hP_state : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (u : Fin n),
      P.stateClique G r u = R.stateClique G r u := by
    intro G _ r u
    induction r generalizing u with
    | zero => rfl
    | succ r ih =>
      simp only [NetworkProtocol.stateOn_succ]
      change R.recv r u (P.stateClique G r u)
        (fun w ↦ if (⊤ : SimpleGraph (Fin n)).Adj u w then
          some (R.send r w (P.stateClique G r w) u) else none) = _
      simp_rw [ih]
  refine ⟨_, P, ?_⟩
  intro G _
  constructor
  · -- Soundness: every embedding `f` output by `u` preserves adjacency of `H`.
    intro u f hf a b hab
    simp only [NetworkProtocol.runOn_eq, hP_state] at hf
    change f ∈ (if ht : ∃ t, assign t = u then _ else ∅) at hf
    split_ifs at hf with ht
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      set t := ht.choose
      have htu : assign t = u := ht.choose_spec
      have hba := hf.1 a
      have hbb := hf.1 b
      have hbit := hf.2 a b hab
      set m : Fin (dlpBucketSize n c) := ⟨(f a).val / c, dlp_div_lt_bucketSize hc (f a)⟩
      set mb : ℕ := (f b).val / c
      set chk : Fin (dlpChunkCount n c B) :=
        ⟨mb / B, dlp_div_lt_chunkCount hB (dlp_div_lt_bucketSize hc (f b))⟩
      set off : Fin B := ⟨mb % B, Nat.mod_lt mb hB⟩
      have hlt : (f a).val / c * c + (t a).val < n := by
        rw [← hba]
        change (f a).val / c * c + (f a).val % c < n
        rw [Nat.mul_comm, Nat.div_add_mod]
        exact (f a).isLt
      simp only [hlt, ↓reduceDIte] at hbit
      let e : DLPDemand n p c B := ⟨(t, a, b, m, chk), hlt⟩
      have hsrc_eq : src e = f a := by
        apply Fin.ext
        change (f a).val / c * c + (t a).val = (f a).val
        rw [← hba]
        change (f a).val / c * c + (f a).val % c = (f a).val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (f a).val c
      have hdst_eq : dst e = u := htu
      have hdel := relayRoutingProtocol_delivered src dst sched (dlpPayload n p c B) G e
      rw [hdst_eq, hsrc_eq] at hdel
      change R.output u (R.stateClique G (2 * k) u) e = _ at hdel
      rw [hdel] at hbit
      dsimp only [dlpPayload] at hbit
      have hidx : (chk.val * B + off.val) * c + (t b).val = (f b).val := by
        rw [← hbb]
        change (mb / B * B + mb % B) * c + (f b).val % c = (f b).val
        rw [Nat.mul_comm (mb / B) B, Nat.div_add_mod mb B, Nat.mul_comm mb c]
        exact Nat.div_add_mod (f b).val c
      have hidx_lt : (chk.val * B + off.val) * c + (t b).val < n := hidx ▸ (f b).isLt
      change (if h : (chk.val * B + off.val) * c + (t b).val < n then
        decide (⟨(chk.val * B + off.val) * c + (t b).val, h⟩ ∈ G.neighborFinset (f a))
        else false) = true at hbit
      simp only [hidx_lt, ↓reduceDIte, decide_eq_true_eq] at hbit
      have hfin : (⟨(chk.val * B + off.val) * c + (t b).val, hidx_lt⟩ : Fin n) = f b :=
        Fin.ext hidx
      rw [hfin] at hbit
      exact (G.mem_neighborFinset (f a) (f b)).mp hbit
    · exact absurd hf (Finset.notMem_empty f)
  · -- Completeness: every copy `f : H.Copy G` is listed by node `assign (dlpBucket c hc ∘ f)`.
    intro f
    let t : Fin p → Fin c := fun a ↦ dlpBucket c hc (f a)
    refine ⟨assign t, ?_⟩
    simp only [NetworkProtocol.runOn_eq, hP_state]
    change f.toEmbedding ∈ (if ht : ∃ t', assign t' = assign t then _ else ∅)
    have ht : ∃ t', assign t' = assign t := ⟨t, rfl⟩
    simp only [ht, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    have hteq : ht.choose = t := assign.injective ht.choose_spec
    rw [hteq]
    refine ⟨fun a ↦ rfl, fun a b hab ↦ ?_⟩
    set m : Fin (dlpBucketSize n c) := ⟨(f a).val / c, dlp_div_lt_bucketSize hc (f a)⟩
    set mb : ℕ := (f b).val / c
    set chk : Fin (dlpChunkCount n c B) :=
      ⟨mb / B, dlp_div_lt_chunkCount hB (dlp_div_lt_bucketSize hc (f b))⟩
    set off : Fin B := ⟨mb % B, Nat.mod_lt mb hB⟩
    have hlt : (f a).val / c * c + (t a).val < n := by
      change (f a).val / c * c + (f a).val % c < n
      rw [Nat.mul_comm, Nat.div_add_mod]
      exact (f a).isLt
    split_ifs with hlt'
    · let e : DLPDemand n p c B := ⟨(t, a, b, m, chk), hlt'⟩
      have hsrc_eq : src e = f a := by
        apply Fin.ext
        change (f a).val / c * c + (f a).val % c = (f a).val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (f a).val c
      have hdel := relayRoutingProtocol_delivered src dst sched (dlpPayload n p c B) G e
      rw [hsrc_eq] at hdel
      change R.output (assign t) (R.stateClique G (2 * k) (assign t)) e = _ at hdel
      change match R.output (assign t) (R.stateClique G (2 * k) (assign t)) e with
        | some bs => bs off = true
        | none => False
      rw [hdel]
      dsimp only [dlpPayload]
      have hidx : (chk.val * B + off.val) * c + (t b).val = (f b).val := by
        change (mb / B * B + mb % B) * c + (f b).val % c = (f b).val
        rw [Nat.mul_comm (mb / B) B, Nat.div_add_mod mb B, Nat.mul_comm mb c]
        exact Nat.div_add_mod (f b).val c
      have hidx_lt : (chk.val * B + off.val) * c + (t b).val < n := hidx ▸ (f b).isLt
      change (if h : (chk.val * B + off.val) * c + (t b).val < n then
        decide (⟨(chk.val * B + off.val) * c + (t b).val, h⟩ ∈ G.neighborFinset (f a))
        else false) = true
      simp only [hidx_lt, ↓reduceDIte, decide_eq_true_eq]
      have hfin : (⟨(chk.val * B + off.val) * c + (t b).val, hidx_lt⟩ : Fin n) = f b :=
        Fin.ext hidx
      rw [hfin]
      exact (G.mem_neighborFinset (f a) (f b)).mpr (f.toHom.map_rel hab)
    · exact absurd hlt hlt'

/-- **Dolev–Lenzen–Peled deterministic `p`-clique listing in `CONGESTED CLIQUE`**
(`main.tex:85-87, 177`): specialization of `dlp_subgraphListing_solves` to `H = ⊤` on `Fin p`. -/
theorem dlp_cliqueListing_solves {n p c B : ℕ}
    (hn : 0 < n) (hp : 1 ≤ p) (hc : 0 < c) (hcp : c ^ p ≤ n) (hB : 0 < B) :
    ∃ (S : Type) (P : NetworkProtocol (Fin n) S (Cslib.BitString B) (Finset (Finset (Fin n)))),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesCliqueListing p G (P.runClique G (2 * dlpBatchCount n p c B)) := by
  obtain ⟨S, P, hP⟩ := dlp_subgraphListing_solves hn hp hc hcp hB (⊤ : SimpleGraph (Fin p))
  refine ⟨S, P.mapOutput (fun s ↦ s.image fun f ↦ Finset.univ.map f), fun G _ ↦ ?_⟩
  have hrun : (P.mapOutput (fun s ↦ s.image fun f ↦ Finset.univ.map f)).runClique G
      (2 * dlpBatchCount n p c B) =
      fun u ↦ (P.runClique G (2 * dlpBatchCount n p c B) u).image fun f ↦ Finset.univ.map f := by
    funext u
    exact P.mapOutput_runOn _ ⊤ G _ u
  rw [hrun]
  exact (hP G).toSolvesCliqueListing

/-! ### Part 3: Explicit Asymptotic Round Bounds `O_p(n^{1 - 2/p} / B)` (`main.tex:87, 178`) -/

/-- Existence of the integer `p`-th root partition parameter `c = ⌊n^{1/p}⌋` satisfying
`1 ≤ c`, `c ^ p ≤ n`, and `n < (c + 1) ^ p`. -/
theorem exists_dlpPartitionParam {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∃ c : ℕ, 1 ≤ c ∧ c ^ p ≤ n ∧ n < (c + 1) ^ p := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun c ↦ c ^ p ≤ n
  have h1 : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, one_pow]
    omega
  have hne : S.Nonempty := ⟨1, h1⟩
  let c := S.max' hne
  have hc_mem : c ∈ S := Finset.max'_mem S hne
  have hc_ge : 1 ≤ c := Finset.le_max' S 1 h1
  have hcp : c ^ p ≤ n := (Finset.mem_filter.mp hc_mem).2
  have hnext : n < (c + 1) ^ p := by
    by_contra hle
    push Not at hle
    have hc1_le : c + 1 ≤ n := by
      have hpow : c + 1 ≤ (c + 1) ^ p := Nat.le_self_pow (by omega) (c + 1)
      omega
    have hc1_mem : c + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have hmax := Finset.le_max' S (c + 1) hc1_mem
    omega
  exact ⟨c, hc_ge, hcp, hnext⟩

/-- Explicit non-asymptotic round bound for DLP `p`-vertex subgraph listing (`main.tex:87, 178`):
choosing `c = ⌊n^{1/p}⌋` with `B`-bit messages (`B ≥ 1`, `n ≥ 1`, `p ≥ 2`) gives
`2 * dlpBatchCount n p c B ≤ 18 * p² * (n^{1 - 2/p} / B + n^{-1/p}) + 2`.
For `B = Θ(log n)` this is `O_p(n^{1 - 2/p} / log n + 1)` rounds, and for `p = 3` (triangles) it
is `O(n^{1/3} / log n + 1)` rounds. -/
theorem dlp_rounds_le_rpow {n p c B : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hc : 1 ≤ c)
    (hnext : n < (c + 1) ^ p) (hB : 1 ≤ B) :
    ((2 * dlpBatchCount n p c B : ℕ) : ℝ) ≤
      18 * (p : ℝ) ^ 2 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1) + 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : (0 : ℝ) < p := by positivity
  have hc_pos : (0 : ℝ) < c := by positivity
  have hB_pos : (0 : ℝ) < B := by positivity
  -- Step 1: Bound `n^{1/p} ≤ 2 * c`, hence `n / c ≤ 2 * n^{1 - 1/p}`.
  have hnext_r : (n : ℝ) < ((c + 1 : ℕ) : ℝ) ^ p := by exact_mod_cast hnext
  have h2c : ((c + 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) := by
    have : c + 1 ≤ 2 * c := by omega
    exact_mod_cast this
  have hn_le_2c : (n : ℝ) ≤ (2 * (c : ℝ)) ^ p :=
    hnext_r.le.trans (pow_le_pow_left₀ (by positivity) h2c p)
  have hrpow_le : (n : ℝ) ^ ((p : ℝ)⁻¹) ≤ 2 * (c : ℝ) := by
    calc (n : ℝ) ^ ((p : ℝ)⁻¹)
        ≤ ((2 * (c : ℝ)) ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hn_le_2c (by positivity)
      _ = ((2 * (c : ℝ)) ^ (p : ℝ)) ^ ((p : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = (2 * (c : ℝ)) ^ ((p : ℝ) * (p : ℝ)⁻¹) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = 2 * (c : ℝ) := by
          rw [mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]
  -- Step 2: Bound `s = dlpBucketSize n c ≤ 3 * n^{1 - 1/p}`.
  have hs_nat : dlpBucketSize n c ≤ n / c + 1 := by
    unfold dlpBucketSize
    have h1 : n + c - 1 ≤ n + c := by omega
    calc (n + c - 1) / c ≤ (n + c) / c := Nat.div_le_div_right h1
      _ = n / c + 1 := Nat.add_div_right n (by omega)
  have hs_real : (dlpBucketSize n c : ℝ) ≤ (n : ℝ) / (c : ℝ) + 1 := by
    have hdiv : ((n / c : ℕ) : ℝ) ≤ (n : ℝ) / (c : ℝ) := Nat.cast_div_le
    have hcast : (dlpBucketSize n c : ℝ) ≤ ((n / c : ℕ) : ℝ) + 1 := by exact_mod_cast hs_nat
    linarith
  have hnc_le : (n : ℝ) / (c : ℝ) ≤ 2 * (n : ℝ) ^ (1 - (p : ℝ)⁻¹) := by
    rw [div_le_iff₀ hc_pos]
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - (p : ℝ)⁻¹) * (n : ℝ) ^ ((p : ℝ)⁻¹) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    calc (n : ℝ) = (n : ℝ) ^ (1 - (p : ℝ)⁻¹) * (n : ℝ) ^ ((p : ℝ)⁻¹) := hsplit
      _ ≤ (n : ℝ) ^ (1 - (p : ℝ)⁻¹) * (2 * (c : ℝ)) := by gcongr
      _ = 2 * (n : ℝ) ^ (1 - (p : ℝ)⁻¹) * (c : ℝ) := by ring
  have hone_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (p : ℝ)⁻¹) := by
    apply Real.one_le_rpow (by exact_mod_cast hn)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    linarith
  have hs_bound : (dlpBucketSize n c : ℝ) ≤ 3 * (n : ℝ) ^ (1 - (p : ℝ)⁻¹) := by linarith
  -- Step 3: Bound `q = dlpChunkCount n c B ≤ s / B + 1`.
  have hq_nat : dlpChunkCount n c B ≤ dlpBucketSize n c / B + 1 := by
    unfold dlpChunkCount
    have h1 : dlpBucketSize n c + B - 1 ≤ dlpBucketSize n c + B := by omega
    calc (dlpBucketSize n c + B - 1) / B ≤ (dlpBucketSize n c + B) / B := Nat.div_le_div_right h1
      _ = dlpBucketSize n c / B + 1 := Nat.add_div_right _ (by omega)
  have hq_real : (dlpChunkCount n c B : ℝ) ≤ (dlpBucketSize n c : ℝ) / (B : ℝ) + 1 := by
    have hdiv : ((dlpBucketSize n c / B : ℕ) : ℝ) ≤ (dlpBucketSize n c : ℝ) / (B : ℝ) :=
      Nat.cast_div_le
    have hcast : (dlpChunkCount n c B : ℝ) ≤ ((dlpBucketSize n c / B : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq_nat
    linarith
  -- Step 4: Bound `s * q / n ≤ 9 * (n^{1 - 2/p} / B + 1)`.
  have hs_le_n : (dlpBucketSize n c : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ (n : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
            have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
            linarith
        _ = (n : ℝ) := Real.rpow_one _
    linarith
  have hsq_bound :
      (dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) / (n : ℝ) ≤
        9 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1) := by
    have hsq1 : (dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) ≤
        (dlpBucketSize n c : ℝ) ^ 2 / (B : ℝ) + (dlpBucketSize n c : ℝ) := by
      have : (dlpBucketSize n c : ℝ) * ((dlpBucketSize n c : ℝ) / (B : ℝ) + 1) =
          (dlpBucketSize n c : ℝ) ^ 2 / (B : ℝ) + (dlpBucketSize n c : ℝ) := by ring
      rw [← this]
      gcongr
    have hs2 : (dlpBucketSize n c : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ (2 - 2 / (p : ℝ)) := by
      have hsq_eq : ((n : ℝ) ^ (1 - (p : ℝ)⁻¹)) ^ 2 = (n : ℝ) ^ (2 - 2 / (p : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring
      calc (dlpBucketSize n c : ℝ) ^ 2
          ≤ (3 * (n : ℝ) ^ (1 - (p : ℝ)⁻¹)) ^ 2 := by gcongr
        _ = 9 * ((n : ℝ) ^ (1 - (p : ℝ)⁻¹)) ^ 2 := by ring
        _ = 9 * (n : ℝ) ^ (2 - 2 / (p : ℝ)) := by rw [hsq_eq]
    have hdiv_pow : (n : ℝ) ^ (2 - 2 / (p : ℝ)) / (n : ℝ) = (n : ℝ) ^ (1 - 2 / (p : ℝ)) := by
      conv_lhs =>
        rhs
        rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_sub hn_pos]
      congr 1; ring
    calc (dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) / (n : ℝ)
        ≤ ((dlpBucketSize n c : ℝ) ^ 2 / (B : ℝ) + (dlpBucketSize n c : ℝ)) / (n : ℝ) := by
          gcongr
      _ = (dlpBucketSize n c : ℝ) ^ 2 / (n : ℝ) / (B : ℝ) + (dlpBucketSize n c : ℝ) / (n : ℝ) := by
          ring
      _ ≤ (9 * (n : ℝ) ^ (2 - 2 / (p : ℝ))) / (n : ℝ) / (B : ℝ) + (3 * (n : ℝ)) / (n : ℝ) := by
          gcongr
      _ = 9 * ((n : ℝ) ^ (2 - 2 / (p : ℝ)) / (n : ℝ)) / (B : ℝ) + 3 := by
          field_simp [ne_of_gt hn_pos]
      _ = 9 * (n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 3 := by rw [hdiv_pow]
      _ ≤ 9 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1) := by
          have : 9 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1) =
              9 * (n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 9 := by ring
          linarith
  -- Step 5: Combine with `dlpBatchCount n p c B ≤ p² * s * q / n + 1`.
  have hk_nat : dlpBatchCount n p c B ≤
      (p * p * dlpBucketSize n c * dlpChunkCount n c B) / n + 1 := by
    unfold dlpBatchCount
    have h1 : p * p * dlpBucketSize n c * dlpChunkCount n c B + n - 1 ≤
        p * p * dlpBucketSize n c * dlpChunkCount n c B + n := by omega
    calc (p * p * dlpBucketSize n c * dlpChunkCount n c B + n - 1) / n
        ≤ (p * p * dlpBucketSize n c * dlpChunkCount n c B + n) / n := Nat.div_le_div_right h1
      _ = (p * p * dlpBucketSize n c * dlpChunkCount n c B) / n + 1 :=
          Nat.add_div_right _ (by omega)
  have hk_real : (dlpBatchCount n p c B : ℝ) ≤
      (p : ℝ) ^ 2 * ((dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) / (n : ℝ)) + 1 := by
    have hdiv : (((p * p * dlpBucketSize n c * dlpChunkCount n c B) / n : ℕ) : ℝ) ≤
        ((p * p * dlpBucketSize n c * dlpChunkCount n c B : ℕ) : ℝ) / (n : ℝ) :=
      Nat.cast_div_le
    have hcast : (dlpBatchCount n p c B : ℝ) ≤
        (((p * p * dlpBucketSize n c * dlpChunkCount n c B) / n : ℕ) : ℝ) + 1 := by
      exact_mod_cast hk_nat
    have hmul : ((p * p * dlpBucketSize n c * dlpChunkCount n c B : ℕ) : ℝ) / (n : ℝ) =
        (p : ℝ) ^ 2 * ((dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) / (n : ℝ)) := by
      push_cast; ring
    linarith
  have h2k : ((2 * dlpBatchCount n p c B : ℕ) : ℝ) = 2 * (dlpBatchCount n p c B : ℝ) := by
    push_cast; ring
  rw [h2k]
  have hfinal : (p : ℝ) ^ 2 * ((dlpBucketSize n c : ℝ) * (dlpChunkCount n c B : ℝ) / (n : ℝ)) ≤
      (p : ℝ) ^ 2 * (9 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1)) := by
    gcongr
  linarith

/-- **Dolev–Lenzen–Peled deterministic triangle listing in `O(n^{1/3} / log n)` rounds**
(`main.tex:85-87`): for every `n ≥ 2` and bandwidth `B = max 1 (Nat.log 2 n)` (`O(log n)` bits),
there exists a deterministic `CONGESTED CLIQUE` protocol solving triangle listing on all `n`-node
graphs in at most `162 * (n^{1/3} / B + 1) + 2` rounds. -/
theorem dlp_triangleListing_clique_bound {n : ℕ} (hn : 2 ≤ n) :
    let B := max 1 (Nat.log 2 n)
    ∃ (R : ℕ) (S : Type)
      (P : NetworkProtocol (Fin n) S (Cslib.BitString B) (Finset (Finset (Fin n)))),
      ((R : ℝ) ≤ 162 * ((n : ℝ) ^ ((1 : ℝ) / 3) / (B : ℝ) + 1) + 2) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesCliqueListing 3 G (P.runClique G R) := by
  intro B
  obtain ⟨c, hc, hcp, hnext⟩ := exists_dlpPartitionParam (n := n) (p := 3) (by omega) (by omega)
  have hB : 1 ≤ B := le_max_left 1 _
  obtain ⟨S, P, hP⟩ := dlp_cliqueListing_solves (n := n) (p := 3) (c := c) (B := B)
    (by omega) (by omega) (by omega) hcp hB
  refine ⟨2 * dlpBatchCount n 3 c B, S, P, ?_, hP⟩
  have hbd := dlp_rounds_le_rpow (n := n) (p := 3) (c := c) (B := B)
    (by omega) (by omega) hc hnext hB
  have hexp : (1 : ℝ) - 2 / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
  have hcoef : (18 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = 162 := by norm_num
  rw [hexp, hcoef] at hbd
  exact hbd

/-- **Generalized Dolev–Lenzen–Peled deterministic `p`-vertex subgraph listing in
`O_p(n^{1 - 2/p} / log n)` rounds** (`main.tex:177-178`): for every `p ≥ 2`, `n ≥ 2`, and
`H : SimpleGraph (Fin p)`, there exists a deterministic `CONGESTED CLIQUE` protocol with
`B = max 1 (Nat.log 2 n)`-bit messages solving `H`-listing on all `n`-node graphs in at most
`18 * p² * (n^{1 - 2/p} / B + 1) + 2` rounds. -/
theorem dlp_subgraphListing_clique_bound {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (H : SimpleGraph (Fin p)) :
    let B := max 1 (Nat.log 2 n)
    ∃ (R : ℕ) (S : Type)
      (P : NetworkProtocol (Fin n) S (Cslib.BitString B) (Finset (Fin p ↪ Fin n))),
      ((R : ℝ) ≤ 18 * (p : ℝ) ^ 2 * ((n : ℝ) ^ (1 - 2 / (p : ℝ)) / (B : ℝ) + 1) + 2) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesListing H G (P.runClique G R) := by
  intro B
  obtain ⟨c, hc, hcp, hnext⟩ := exists_dlpPartitionParam (n := n) (p := p) (by omega) (by omega)
  have hB : 1 ≤ B := le_max_left 1 _
  obtain ⟨S, P, hP⟩ := dlp_subgraphListing_solves (n := n) (p := p) (c := c) (B := B)
    (by omega) (by omega) (by omega) hcp hB H
  exact ⟨2 * dlpBatchCount n p c B, S, P,
    dlp_rounds_le_rpow (by omega) hp hc hnext hB, hP⟩

end SubgraphListing

end Papers.arxiv_2203_06597
