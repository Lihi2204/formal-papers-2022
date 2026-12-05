module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v1),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.Network

/-!
# Computable Finite Digraph and Flow Network Builders

Computable builders `finDigraph`, `mkFinWalk`, and `mkFinFlowNetwork` for constructing concrete
`FlowNetwork (Fin n)` instances and explicit `TauCeti.ArrowWalk` decompositions from boolean
adjacency matrices with decidable verification.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

/-- Directed graph on `Fin n` induced by a boolean adjacency table `adj`. -/
@[expose, reducible]
def finDigraph {n : ℕ} (adj : Fin n → Fin n → Bool) : Digraph (Fin n) where
  Adj u v := adj u v = true

/-- Decidable adjacency instance for `finDigraph adj`. -/
instance instDecidableRelFinDigraphAdj {n : ℕ} (adj : Fin n → Fin n → Bool) :
    DecidableRel (finDigraph adj).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj u v = true))

/-- Finite arrow-hom instance for `finDigraph adj`. -/
instance instFintypeFinDigraphAdjHom {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    Fintype ((finDigraph adj).AdjHom u v) where
  elems := if h : adj u v = true then {⟨h⟩} else ∅
  complete := fun ⟨h⟩ ↦ by
    dsimp only
    rw [dite_eq_left h]
    exact Finset.mem_singleton_self _

/-- Decidable equality on arrows of `finDigraph adj`. -/
instance instDecidableEqFinDigraphAdjHom {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    DecidableEq ((finDigraph adj).AdjHom u v) :=
  fun ⟨_⟩ ⟨_⟩ ↦ isTrue rfl

/-- Boolean check that a list of vertices forms a valid directed walk from `u` to `v` in
`finDigraph adj`. -/
@[expose]
def isFinWalkVertices {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : List (Fin n) → Bool
  | [] => false
  | [x] => decide (x = u ∧ x = v)
  | x :: y :: rest => decide (x = u) && adj x y && isFinWalkVertices adj y v (y :: rest)

/-- Constructs an `ArrowWalk (finDigraph adj).AdjHom u v` from a verified vertex list. -/
@[expose]
def mkFinWalk {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ {u v : Fin n} (L : List (Fin n)),
      isFinWalkVertices adj u v L = true → ArrowWalk (finDigraph adj).AdjHom u v
  | _, _, [], h => Bool.noConfusion h
  | _, _, [x], h => by
    simp only [isFinWalkVertices, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ArrowWalk.nil x
  | _, _, x :: y :: rest, h => by
    simp only [isFinWalkVertices, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hxy⟩, hrest⟩
    exact ((ArrowWalk.nil x).cons ⟨hxy⟩).comp (mkFinWalk adj (y :: rest) hrest)

/-- Constructs a `FlowNetwork (Fin n)` from a boolean adjacency matrix `adj`, terminal vertices
`src` and `snk`, an undirected spanning-tree parent map `parent`, and an integer flow table
`flowVal`, discharged by decidable checks. -/
@[expose]
def mkFinFlowNetwork {n : ℕ} (adj : Fin n → Fin n → Bool) (src snk : Fin n)
    (parent : Fin n → Fin n) (flowVal : Fin n → Fin n → ℕ)
    (hparent_src : parent src = src)
    (hparent_adj : decide (∀ v : Fin n,
      v = src ∨ adj (parent v) v = true ∨ adj v (parent v) = true) = true)
    (hparent_root : decide (∀ v : Fin n, Nat.iterate parent n v = src) = true)
    (hsrc : decide (∀ v : Fin n, (∀ u : Fin n, adj u v = false) ↔ v = src) = true)
    (hsnk : decide (∀ v : Fin n, (∀ w : Fin n, adj v w = false) ↔ v = snk) = true)
    (hpos : decide (∀ u v : Fin n, adj u v = true → 0 < flowVal u v) = true)
    (hcons : decide (∀ v : Fin n, v ≠ src → v ≠ snk →
      (∑ u : Fin n, if adj u v then (flowVal u v : ℤ) else 0) =
      (∑ w : Fin n, if adj v w then (flowVal v w : ℤ) else 0)) = true) :
    FlowNetwork (Fin n) where
  digraph := finDigraph adj
  source := src
  sink := snk
  weaklyConnected := by
    let G := (finDigraph adj).toSimpleGraphInclusive
    have hp_adj := of_decide_eq_true hparent_adj
    have hp_root := of_decide_eq_true hparent_root
    have hstep : ∀ x : Fin n, G.Reachable (parent x) x := by
      intro x
      rcases hp_adj x with rfl | h1 | h2
      · rw [hparent_src]
      · by_cases heq : parent x = x
        · rw [heq]
        · exact SimpleGraph.Walk.reachable (.cons ⟨heq, .inl h1⟩ .nil)
      · by_cases heq : parent x = x
        · rw [heq]
        · exact SimpleGraph.Walk.reachable (.cons ⟨heq, .inr h2⟩ .nil)
    have hiter : ∀ (k : ℕ) (x : Fin n), G.Reachable (Nat.iterate parent k x) x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply']
        exact (hstep (Nat.iterate parent k x)).trans (ih x)
    have hreach : ∀ x : Fin n, G.Reachable src x := by
      intro x
      have hx := hiter n x
      rwa [hp_root x] at hx
    exact fun u v ↦ (hreach u).symm.trans (hreach v)
  source_unique := fun v ↦ by
    have hv := of_decide_eq_true hsrc v
    rw [Digraph.isSource_iff]
    simpa [finDigraph] using hv
  sink_unique := fun v ↦ by
    have hv := of_decide_eq_true hsnk v
    rw [Digraph.isSink_iff]
    simpa [finDigraph] using hv
  flow := fun ⦃u v⦄ _ ↦ flowVal u v
  flow_pos := fun {u v} ⟨e⟩ ↦ of_decide_eq_true hpos u v e
  conserve := fun v hv1 hv2 ↦ by
    have hv := of_decide_eq_true hcons v hv1 hv2
    have hcard : ∀ u w : Fin n, adj u w = true →
        Fintype.card ((finDigraph adj).AdjHom u w) = 1 := fun u w h ↦ by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨h⟩, fun ⟨_⟩ ↦ rfl⟩
    have hin : (∑ u : Fin n, ∑ _ : (finDigraph adj).AdjHom u v, (flowVal u v : ℤ)) =
        ∑ u : Fin n, if adj u v = true then (flowVal u v : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : adj u v = true
      · simp [h, hcard u v h]
      · have hemp : IsEmpty ((finDigraph adj).AdjHom u v) := ⟨fun ⟨he⟩ ↦ h he⟩
        simp [h]
    have hout : (∑ w : Fin n, ∑ _ : (finDigraph adj).AdjHom v w, (flowVal v w : ℤ)) =
        ∑ w : Fin n, if adj v w = true then (flowVal v w : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : adj v w = true
      · simp [h, hcard v w h]
      · have hemp : IsEmpty ((finDigraph adj).AdjHom v w) := ⟨fun ⟨he⟩ ↦ h he⟩
        simp [h]
    rw [excessAt_def, hin, hout]
    exact sub_eq_zero.mpr hv

end Papers.arxiv_2209_00042
