module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Peng, Xuemin Lin, Michael Yu, Wenjie
   Zhang, Lu Qin, "TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs",
   arXiv:2209.05909, https://arxiv.org/abs/2209.05909. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05909.NPHardness
import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Repaired Approximation-Preserving Reductions for Hop-Constrained Cycle Cover

This module formalizes the repaired **Theorem 3 (`main.tex:825-887`)** reduction of Peng, Lin,
Yu, Zhang, and Qin, *"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs"*
(`arXiv:2209.05909`), reducing `(2, k)`- and `(1, k)`-bounded-cycle feedback vertex set to
`(3, k)`-hop-constrained cycle cover for every `k ≥ 4`:

## Main definitions

* `Papers.arxiv_2209_05909.twoCycleGraph`: undirected graph of bidirectional 2-cycles of `G`.
* `Papers.arxiv_2209_05909.twoCycleMatchingCover`: polynomial-time 2-cycle cover built from
  `Cslib.Complexity.VertexCover.approxCover` (greedy maximal matching endpoints).
* `Papers.arxiv_2209_05909.selfLoopVerts`: declared vertices carrying self-loops.
* `Papers.arxiv_2209_05909.amplifyWithTriangle`: disjoint-copy + triangle amplification gadget
  used for exact gap-problem boundary cases.

## Main results

* `Papers.arxiv_2209_05909.twoCycleMatchingCover_partition_bounds`: exact matching-partition
  inequalities `|S₂| ≤ 2 · |O ∩ S₂|` and feasibility of `O \ S₂` on `G - S₂`.
* `Papers.arxiv_2209_05909.approxPreservingReducible_boundedCycleFVS_hopConstrained` and
  `Papers.arxiv_2209_05909.approxPreservingReducible_allBoundedCycleFVS_hopConstrained`:
  polynomial-time approximation-preserving reductions with ratio transformer `ρ ↦ max 2 ρ`.
* `Papers.arxiv_2209_05909.exists_boundedCycleFVS_approx_of_hopConstrained_approx`: for `k ≥ 4`
  and `ε ≤ k - 3`, any polytime `(k - 1 - ε)`-approximation for `(3, k)`-hop-constrained cycle
  cover yields a polytime `(k - 1 - ε)`-approximation for `(2, k)`-bounded-cycle FVS.
* `Papers.arxiv_2209_05909.polyTimeReducible_gapBoundedCycleFVS_gapHopConstrained`: exact gap
  promise problem reduction `GapBoundedCycleFVS k r ≤_p GapHopConstrainedCycleCover k r` for all
  `k ≥ 4` and `r > 2`.
* `Papers.arxiv_2209_05909.theorem_inapprox_V23_counterexample`: counterexample to the paper's
  intermediate claim `|V₂₃| ≤ 2 · |Opt|` (`main.tex:872`).
-/

public section

namespace Papers.arxiv_2209_05909

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Greedy maximal 2-cycle matching cover -/

/-- The undirected graph of bidirectional 2-cycles of `G`: keeps edges `(u, v) ∈ G.edges` with
`u ≠ v` and `(v, u) ∈ G.edges`. -/
@[expose]
def twoCycleGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨G.vertices, G.edges.filter fun e => decide (e.1 ≠ e.2) && decide ((e.2, e.1) ∈ G.edges)⟩

/-- Polynomial-time 2-cycle cover obtained via `Cslib.Complexity.VertexCover.approxCover` (both
endpoints of a greedy maximal matching of the bidirectional 2-cycles of `G`). -/
def twoCycleMatchingCover (G : Cslib.Complexity.Graph) : List ℕ :=
  _root_.Cslib.Complexity.VertexCover.approxCover (twoCycleGraph G)

/-- Declared vertices of `G` with a self-loop `(v, v) ∈ G.edges`. -/
@[expose]
def selfLoopVerts (G : Cslib.Complexity.Graph) : List ℕ :=
  G.distinctVertices.filter fun v => decide ((v, v) ∈ G.edges)

private theorem computableInPolyTime_twoCycleGraph :
    ComputableInPolyTime twoCycleGraph encGraph encGraph := by
  have hedges : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (twoCycleGraph G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    unfold twoCycleGraph
    refine filterWithInput (encGraph_edges_polyTime id') ?_
    have hne : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2))
        (encPair encGraph (encPair encNat encNat)) encBool := by fun_prop
    have hrev : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => decide ((p.2.2, p.2.1) ∈ p.1.edges))
        (encPair encGraph (encPair encNat encNat)) encBool := by fun_prop
    exact bool_and.comp (hne.prod hrev)
  exact encGraph_mk_polyTime (encGraph_vertices_polyTime id') hedges

private theorem computableInPolyTime_twoCycleMatchingCover :
    ComputableInPolyTime twoCycleMatchingCover encGraph (encList encNat) :=
  _root_.Cslib.Complexity.VertexCover.computableInPolyTime_approxCover.comp
    computableInPolyTime_twoCycleGraph

private theorem computableInPolyTime_selfLoopVerts :
    ComputableInPolyTime selfLoopVerts encGraph (encList encNat) := by
  unfold selfLoopVerts
  exact filterWithInput Graph.computableInPolyTime_distinctVertices (by fun_prop)

private theorem twoCycleGraph_adj_iff {G : Cslib.Complexity.Graph} {u v : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    (twoCycleGraph G).toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.DirAdj u v ∧ G.DirAdj v u := by
  simp only [twoCycleGraph, toSimpleGraph_adj, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, DirAdj, hu, hv, true_and]
  tauto

/-- Key structural inequality for the repaired Theorem 3 reduction: the greedy maximal matching
`M` of 2-cycles in `G` has `2 * |M| = |S₂|`, covers every 2-cycle of `G`, and satisfies
`|S₂| ≤ 2 · |O ∩ S₂|` with `O \ S₂` covering every `(3, k)`-cycle in `G - S₂`. -/
theorem twoCycleMatchingCover_partition_bounds {k : ℕ} (hk : 2 ≤ k) (G : Cslib.Complexity.Graph)
    {O : Finset ℕ} (hO : IsBoundedCycleCover G 2 k O) :
    let S₂ := (twoCycleMatchingCover G).toFinset
    S₂.card ≤ 2 * (O ∩ S₂).card ∧
      IsBoundedCycleCover (G.deleteVerts S₂) 3 k (O \ S₂) ∧
      (∀ v ∈ S₂, v ∈ G.vertices) ∧
      (∀ c, G.IsDirCycle c → c.length = 2 → ∃ v ∈ c, v ∈ S₂) := by
  intro S₂
  have hS₂V : ∀ v ∈ S₂, v ∈ G.vertices := fun v hv =>
    _root_.Cslib.Complexity.VertexCover.mem_vertices_of_mem_approxCover
      (G := twoCycleGraph G) (List.mem_toFinset.1 hv)
  have hS₂_hit2 : ∀ c, G.IsDirCycle c → c.length = 2 → ∃ v ∈ c, v ∈ S₂ := by
    intro c hc hlen2
    match c with
    | [u, v] =>
      obtain ⟨_, hnd, hch⟩ := isDirCycle_iff.1 hc
      rw [Cycle.chain_coe_cons] at hch
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at hch
      have hne : u ≠ v := by simpa using hnd
      have hadj : (twoCycleGraph G).toSimpleGraph.Adj u v :=
        (twoCycleGraph_adj_iff hch.1.1 hch.1.2.1).2 ⟨hne, hch.1, hch.2⟩
      rcases _root_.Cslib.Complexity.VertexCover.isCover_approxCover (twoCycleGraph G)
          u hch.1.1 v hch.1.2.1 hadj with hu | hv
      · exact ⟨u, by simp, List.mem_toFinset.2 hu⟩
      · exact ⟨v, by simp, List.mem_toFinset.2 hv⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen2
  have hmatch : S₂.card ≤ 2 * (O ∩ S₂).card := by
    let es := _root_.Cslib.Complexity.VertexCover.declaredEdges (twoCycleGraph G)
    let M := Cslib.Algorithms.Lean.VertexCover.greedyMatching es
    have hS₂_eq : twoCycleMatchingCover G = Cslib.Algorithms.Lean.VertexCover.endpoints M := rfl
    have hndM : (Cslib.Algorithms.Lean.VertexCover.endpoints M).Nodup :=
      Cslib.Algorithms.Lean.VertexCover.nodup_matchingCover es
    have hcard_S₂ : S₂.card = 2 * M.length := by
      rw [List.toFinset_card_of_nodup (hS₂_eq ▸ hndM), hS₂_eq,
        Cslib.Algorithms.Lean.VertexCover.length_endpoints]
    let GM : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => (a, b) ∈ M
    have hM_adj : ∀ e ∈ M, GM.Adj e.1 e.2 := fun e he =>
      (SimpleGraph.fromRel_adj _ _ _).2
        ⟨(Cslib.Algorithms.Lean.VertexCover.mem_greedyMatching he).2, Or.inl he⟩
    have hOM_vc : GM.IsVertexCover ((O ∩ S₂ : Finset ℕ) : Set ℕ) := by
      intro u v huv
      obtain ⟨hne, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
      · have he_decl := (Cslib.Algorithms.Lean.VertexCover.mem_greedyMatching he).1
        obtain ⟨he_edges, hu, hv⟩ :=
          _root_.Cslib.Complexity.VertexCover.mem_declaredEdges.1 he_decl
        have hadj2 := (twoCycleGraph_adj_iff (G := G) hu hv).1
          (toSimpleGraph_adj.2 ⟨hne, Or.inl he_edges⟩)
        have hcyc2 : G.IsDirCycle [u, v] := by
          refine isDirCycle_iff.2 ⟨by simp, by simpa using hne, ?_⟩
          rw [Cycle.chain_coe_cons]
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨hadj2.2.1, hadj2.2.2⟩
        obtain ⟨x, hxc, hxO⟩ := (isBoundedCycleCover_iff.1 hO).2 [u, v] hcyc2 (by simp) hk
        have huS₂ : u ∈ S₂ := List.mem_toFinset.2 (hS₂_eq ▸
          Cslib.Algorithms.Lean.VertexCover.mem_endpoints.2 ⟨(u, v), he, Or.inl rfl⟩)
        have hvS₂ : v ∈ S₂ := List.mem_toFinset.2 (hS₂_eq ▸
          Cslib.Algorithms.Lean.VertexCover.mem_endpoints.2 ⟨(u, v), he, Or.inr rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with rfl | rfl
        · exact Or.inl (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hxO, huS₂⟩))
        · exact Or.inr (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hxO, hvS₂⟩))
      · have he_decl := (Cslib.Algorithms.Lean.VertexCover.mem_greedyMatching he).1
        obtain ⟨he_edges, hv, hu⟩ :=
          _root_.Cslib.Complexity.VertexCover.mem_declaredEdges.1 he_decl
        have hadj2 := (twoCycleGraph_adj_iff (G := G) hv hu).1
          (toSimpleGraph_adj.2 ⟨hne.symm, Or.inl he_edges⟩)
        have hcyc2 : G.IsDirCycle [v, u] := by
          refine isDirCycle_iff.2 ⟨by simp, by simpa using hne.symm, ?_⟩
          rw [Cycle.chain_coe_cons]
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨hadj2.2.1, hadj2.2.2⟩
        obtain ⟨x, hxc, hxO⟩ := (isBoundedCycleCover_iff.1 hO).2 [v, u] hcyc2 (by simp) hk
        have hvS₂ : v ∈ S₂ := List.mem_toFinset.2 (hS₂_eq ▸
          Cslib.Algorithms.Lean.VertexCover.mem_endpoints.2 ⟨(v, u), he, Or.inl rfl⟩)
        have huS₂ : u ∈ S₂ := List.mem_toFinset.2 (hS₂_eq ▸
          Cslib.Algorithms.Lean.VertexCover.mem_endpoints.2 ⟨(v, u), he, Or.inr rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with rfl | rfl
        · exact Or.inr (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hxO, hvS₂⟩))
        · exact Or.inl (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hxO, huS₂⟩))
    have hM_le : (M.length : ℕ∞) ≤ ((O ∩ S₂ : Finset ℕ) : Set ℕ).encard :=
      Cslib.Algorithms.Lean.VertexCover.length_le_encard_of_isVertexCover hndM hM_adj hOM_vc
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hM_le
    omega
  have hO₂ : IsBoundedCycleCover (G.deleteVerts S₂) 3 k (O \ S₂) := by
    refine isBoundedCycleCover_iff.2 ⟨fun v hv => ?_, fun c hc h3 hk' => ?_⟩
    · obtain ⟨hvO, hvS₂⟩ := Finset.mem_sdiff.1 hv
      exact mem_deleteVerts_vertices.2 ⟨(isBoundedCycleCover_iff.1 hO).1 v hvO, hvS₂⟩
    · have hcG : G.IsDirCycle c :=
        ⟨hc.1, hc.2.1, fun v hv => (mem_deleteVerts_vertices.1 (hc.2.2.1 v hv)).1, hc.2.2.2⟩
      obtain ⟨v, hvc, hvO⟩ := (isBoundedCycleCover_iff.1 hO).2 c hcG (by omega) hk'
      have hvS₂ : v ∉ S₂ := (mem_deleteVerts_vertices.1 (hc.2.2.1 v hvc)).2
      exact ⟨v, hvc, Finset.mem_sdiff.2 ⟨hvO, hvS₂⟩⟩
  exact ⟨hmatch, hO₂, hS₂V, hS₂_hit2⟩

private theorem deleteVerts_list_polyTime (L : Cslib.Complexity.Graph → List ℕ)
    (hL : ComputableInPolyTime L encGraph (encList encNat)) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.deleteVerts (L G).toFinset)
      encGraph encGraph := by
  have heq : (fun G : Cslib.Complexity.Graph => G.deleteVerts (L G).toFinset) =
      fun G => ⟨G.vertices.filter fun v => !decide (v ∈ L G), G.edges⟩ := by
    funext G
    simp only [Graph.deleteVerts, List.mem_toFinset, _root_.decide_not]
  rw [heq]
  have hverts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.filter fun v => !decide (v ∈ L G))
      encGraph (encList encNat) :=
    filterWithInput (encGraph_vertices_polyTime id')
      (bool_not.comp (decide_mem (hL.comp (fst encGraph encNat)) (snd encGraph encNat)))
  exact encGraph_mk_polyTime hverts (encGraph_edges_polyTime id')

/-! ### Approximation-preserving reductions (`k ≥ 4`) -/

/-- **Repaired Theorem 3 (`main.tex:825-887`), `(2, k)`-version**: for every `k ≥ 4`, there is a
polynomial-time approximation-preserving reduction from `(2, k)`-bounded-cycle FVS to
`(3, k)`-hop-constrained cycle cover with ratio transformer `ρ ↦ max 2 ρ`. -/
theorem approxPreservingReducible_boundedCycleFVS_hopConstrained {k : ℕ} (hk : 4 ≤ k) :
    ApproxPreservingReducible (minBoundedCycleFVS k) (minHopConstrainedCycleCover k)
      encGraph encGraph (encList encNat) (encList encNat) (fun _ ρ => max 2 ρ) := by
  let toInst : Cslib.Complexity.Graph → Cslib.Complexity.Graph :=
    fun G => G.deleteVerts (twoCycleMatchingCover G).toFinset
  let liftSol : Cslib.Complexity.Graph → List ℕ → List ℕ :=
    fun G C => twoCycleMatchingCover G ++ C
  refine ⟨toInst, liftSol,
    deleteVerts_list_polyTime twoCycleMatchingCover computableInPolyTime_twoCycleMatchingCover,
    (listAppend encNat).comp
      ((computableInPolyTime_twoCycleMatchingCover.comp (fst encGraph (encList encNat))).prod
        (snd encGraph (encList encNat))),
    fun _ _ => trivial, ?_, ?_⟩
  · intro G C _ hC
    let S₂ := (twoCycleMatchingCover G).toFinset
    let S₃ := (C.filter fun v => decide (v ∈ (toInst G).vertices)).toFinset
    obtain ⟨O, hO, _⟩ := exists_optCycleCoverSize 2 k G
    obtain ⟨_, _, hS₂V, hS₂_hit2⟩ := twoCycleMatchingCover_partition_bounds (by omega) G hO
    have hfilt_sub :
        S₂ ∪ S₃ ⊆ ((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset := by
      intro v hv
      simp only [Finset.mem_union] at hv
      simp only [List.mem_toFinset, List.mem_filter, liftSol, List.mem_append, decide_eq_true_eq]
      rcases hv with hv₂ | hv₃
      · exact ⟨Or.inl (List.mem_toFinset.1 hv₂), hS₂V v hv₂⟩
      · have h3 := List.mem_filter.1 (List.mem_toFinset.1 hv₃)
        exact ⟨Or.inr h3.1, (mem_deleteVerts_vertices.1 (of_decide_eq_true h3.2)).1⟩
    refine isBoundedCycleCover_iff.2
      ⟨fun v hv => of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hv)).2,
        fun c hc h2 hk' => ?_⟩
    by_cases hlen2 : c.length = 2
    · obtain ⟨v, hvc, hvS₂⟩ := hS₂_hit2 c hc hlen2
      exact ⟨v, hvc, hfilt_sub (Finset.mem_union_left S₃ hvS₂)⟩
    · by_cases hhit : ∃ v ∈ c, v ∈ S₂
      · obtain ⟨v, hvc, hvS₂⟩ := hhit
        exact ⟨v, hvc, hfilt_sub (Finset.mem_union_left S₃ hvS₂)⟩
      · push Not at hhit
        have hc' : (toInst G).IsDirCycle c :=
          ⟨hc.1, hc.2.1, fun v hv => mem_deleteVerts_vertices.2 ⟨hc.2.2.1 v hv, hhit v hv⟩,
            hc.2.2.2⟩
        obtain ⟨v, hvc, hvS₃⟩ := (isBoundedCycleCover_iff.1 hC).2 c hc' (by omega) hk'
        exact ⟨v, hvc, hfilt_sub (Finset.mem_union_right S₂ hvS₃)⟩
  · intro G ρ C _ hC hcost
    let S₂ := (twoCycleMatchingCover G).toFinset
    let S₃ := (C.filter fun v => decide (v ∈ (toInst G).vertices)).toFinset
    obtain ⟨O, hO, hO_card⟩ := exists_optCycleCoverSize 2 k G
    obtain ⟨hmatch, hO₂, _, _⟩ := twoCycleMatchingCover_partition_bounds (by omega) G hO
    have hopt3_le : (optCycleCoverSize 3 k (toInst G) : ℝ) ≤ ((O \ S₂).card : ℝ) := by
      exact_mod_cast optCycleCoverSize_le hO₂
    have hS_sub : ((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset ⊆ S₂ ∪ S₃ := by
      intro v hv
      obtain ⟨hv_app, hvG⟩ := List.mem_filter.1 (List.mem_toFinset.1 hv)
      rw [Finset.mem_union]
      rcases List.mem_append.1 hv_app with hv₂ | hvC
      · exact Or.inl (List.mem_toFinset.2 hv₂)
      · by_cases hvS₂ : v ∈ S₂
        · exact Or.inl hvS₂
        · exact Or.inr (List.mem_toFinset.2 (List.mem_filter.2
            ⟨hvC, decide_eq_true (mem_deleteVerts_vertices.2 ⟨of_decide_eq_true hvG, hvS₂⟩)⟩))
    have hcard_le : (((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ) ≤
        (S₂.card : ℝ) + (S₃.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le S₂ S₃)
    have hcost' : (S₃.card : ℝ) ≤ ρ * (optCycleCoverSize 3 k (toInst G) : ℝ) := hcost
    have hρ_nonneg : 0 ≤ max 2 ρ := le_trans (by norm_num) (le_max_left 2 ρ)
    have hpart : (O ∩ S₂).card + (O \ S₂).card = O.card := Finset.card_inter_add_card_sdiff O S₂
    have hmatchR : (S₂.card : ℝ) ≤ 2 * ((O ∩ S₂).card : ℝ) := by exact_mod_cast hmatch
    have hS₃_bound : (S₃.card : ℝ) ≤ max 2 ρ * ((O \ S₂).card : ℝ) :=
      calc (S₃.card : ℝ) ≤ ρ * (optCycleCoverSize 3 k (toInst G) : ℝ) := hcost'
        _ ≤ max 2 ρ * (optCycleCoverSize 3 k (toInst G) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right 2 ρ) (Nat.cast_nonneg _)
        _ ≤ max 2 ρ * ((O \ S₂).card : ℝ) :=
            mul_le_mul_of_nonneg_left hopt3_le hρ_nonneg
    have hS₂_bound : (S₂.card : ℝ) ≤ max 2 ρ * ((O ∩ S₂).card : ℝ) :=
      calc (S₂.card : ℝ) ≤ 2 * ((O ∩ S₂).card : ℝ) := hmatchR
        _ ≤ max 2 ρ * ((O ∩ S₂).card : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left 2 ρ) (Nat.cast_nonneg _)
    change (((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ) ≤
      max 2 ρ * (optCycleCoverSize 2 k G : ℝ)
    rw [← hO_card, ← hpart]
    push_cast
    linarith

/-- **Repaired Theorem 3 (`main.tex:825-887`), `(1, k)`-version (including self-loops)**: stripping
self-loops first and then applying the `(2, k)`-to-`(3, k)` reduction gives a polynomial-time
approximation-preserving reduction from `(1, k)`-bounded-cycle FVS to `(3, k)`-hop-constrained
cycle cover with ratio transformer `ρ ↦ max 2 ρ`. -/
theorem approxPreservingReducible_allBoundedCycleFVS_hopConstrained {k : ℕ} (hk : 4 ≤ k) :
    ApproxPreservingReducible (minAllBoundedCycleFVS k) (minHopConstrainedCycleCover k)
      encGraph encGraph (encList encNat) (encList encNat) (fun _ ρ => max 2 ρ) := by
  have h12 : ApproxPreservingReducible (minAllBoundedCycleFVS k) (minBoundedCycleFVS k)
      encGraph encGraph (encList encNat) (encList encNat) (fun _ ρ => max 1 ρ) := by
    let toInst : Cslib.Complexity.Graph → Cslib.Complexity.Graph :=
      fun G => G.deleteVerts (selfLoopVerts G).toFinset
    let liftSol : Cslib.Complexity.Graph → List ℕ → List ℕ :=
      fun G C => selfLoopVerts G ++ C
    refine ⟨toInst, liftSol,
      deleteVerts_list_polyTime selfLoopVerts computableInPolyTime_selfLoopVerts,
      (listAppend encNat).comp
        ((computableInPolyTime_selfLoopVerts.comp (fst encGraph (encList encNat))).prod
          (snd encGraph (encList encNat))),
      fun _ _ => trivial, ?_, ?_⟩
    · intro G C _ hC
      let S₁ := (selfLoopVerts G).toFinset
      let S₂ := (C.filter fun v => decide (v ∈ (toInst G).vertices)).toFinset
      have hS₁V : ∀ v ∈ S₁, v ∈ G.vertices := fun v hv =>
        mem_distinctVertices.1 (List.mem_filter.1 (List.mem_toFinset.1 hv)).1
      have hsub :
          S₁ ∪ S₂ ⊆ ((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset := by
        intro v hv
        simp only [Finset.mem_union] at hv
        simp only [List.mem_toFinset, List.mem_filter, liftSol, List.mem_append, decide_eq_true_eq]
        rcases hv with hv₁ | hv₂
        · exact ⟨Or.inl (List.mem_toFinset.1 hv₁), hS₁V v hv₁⟩
        · have h2 := List.mem_filter.1 (List.mem_toFinset.1 hv₂)
          exact ⟨Or.inr h2.1, (mem_deleteVerts_vertices.1 (of_decide_eq_true h2.2)).1⟩
      refine isBoundedCycleCover_iff.2
        ⟨fun v hv => of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hv)).2,
          fun c hc h1 hk' => ?_⟩
      by_cases hlen1 : c.length = 1
      · match c with
        | [v] =>
          have hloop : (v, v) ∈ G.edges := (Cycle.chain_singleton _ v).1 hc.2.2.2
          have hvG : v ∈ G.vertices := hc.2.2.1 v (by simp)
          have hvS₁ : v ∈ S₁ := List.mem_toFinset.2 (List.mem_filter.2
            ⟨mem_distinctVertices.2 hvG, decide_eq_true hloop⟩)
          exact ⟨v, by simp, hsub (Finset.mem_union_left S₂ hvS₁)⟩
        | [] | _ :: _ :: _ => simp at hlen1
      · by_cases hhit : ∃ v ∈ c, v ∈ S₁
        · obtain ⟨v, hvc, hvS₁⟩ := hhit
          exact ⟨v, hvc, hsub (Finset.mem_union_left S₂ hvS₁)⟩
        · push Not at hhit
          have hc' : (toInst G).IsDirCycle c :=
            ⟨hc.1, hc.2.1, fun v hv => mem_deleteVerts_vertices.2 ⟨hc.2.2.1 v hv, hhit v hv⟩,
              hc.2.2.2⟩
          obtain ⟨v, hvc, hvS₂⟩ := (isBoundedCycleCover_iff.1 hC).2 c hc' (by omega) hk'
          exact ⟨v, hvc, hsub (Finset.mem_union_right S₁ hvS₂)⟩
    · intro G ρ C _ hC hcost
      let S₁ := (selfLoopVerts G).toFinset
      let S₂ := (C.filter fun v => decide (v ∈ (toInst G).vertices)).toFinset
      obtain ⟨O, hO, hO_card⟩ := exists_optCycleCoverSize 1 k G
      have hS₁_sub_O : S₁ ⊆ O := by
        intro v hv
        have hv1 := List.mem_filter.1 (List.mem_toFinset.1 hv)
        have hcyc1 : G.IsDirCycle [v] :=
          ⟨by simp, List.nodup_singleton v, fun _ hx => by
              simp only [List.mem_singleton] at hx
              exact hx ▸ mem_distinctVertices.1 hv1.1,
            (Cycle.chain_singleton _ v).2 (of_decide_eq_true hv1.2)⟩
        obtain ⟨x, hxc, hxO⟩ := (isBoundedCycleCover_iff.1 hO).2 [v] hcyc1 (by simp)
          (by simp; omega)
        simp only [List.mem_singleton] at hxc
        exact hxc ▸ hxO
      have hO₂ : IsBoundedCycleCover (toInst G) 2 k (O \ S₁) := by
        refine isBoundedCycleCover_iff.2 ⟨fun v hv => ?_, fun c hc h2 hk' => ?_⟩
        · obtain ⟨hvO, hvS₁⟩ := Finset.mem_sdiff.1 hv
          exact mem_deleteVerts_vertices.2 ⟨(isBoundedCycleCover_iff.1 hO).1 v hvO, hvS₁⟩
        · have hcG : G.IsDirCycle c :=
            ⟨hc.1, hc.2.1, fun v hv => (mem_deleteVerts_vertices.1 (hc.2.2.1 v hv)).1, hc.2.2.2⟩
          obtain ⟨v, hvc, hvO⟩ := (isBoundedCycleCover_iff.1 hO).2 c hcG (by omega) hk'
          exact ⟨v, hvc, Finset.mem_sdiff.2
            ⟨hvO, (mem_deleteVerts_vertices.1 (hc.2.2.1 v hvc)).2⟩⟩
      have hopt2_le : (optCycleCoverSize 2 k (toInst G) : ℝ) ≤ ((O \ S₁).card : ℝ) := by
        exact_mod_cast optCycleCoverSize_le hO₂
      have hS_sub : ((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset ⊆ S₁ ∪ S₂ := by
        intro v hv
        obtain ⟨hv_app, hvG⟩ := List.mem_filter.1 (List.mem_toFinset.1 hv)
        rw [Finset.mem_union]
        rcases List.mem_append.1 hv_app with hv₁ | hvC
        · exact Or.inl (List.mem_toFinset.2 hv₁)
        · by_cases hvS₁ : v ∈ S₁
          · exact Or.inl hvS₁
          · exact Or.inr (List.mem_toFinset.2 (List.mem_filter.2
              ⟨hvC, decide_eq_true (mem_deleteVerts_vertices.2 ⟨of_decide_eq_true hvG, hvS₁⟩)⟩))
      have hcard_le :
          (((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ) ≤
          (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le S₁ S₂)
      have hpart : S₁.card + (O \ S₁).card = O.card := by
        rw [← Finset.card_sdiff_add_card_eq_card hS₁_sub_O, add_comm]
      have hcost' : (S₂.card : ℝ) ≤ ρ * (optCycleCoverSize 2 k (toInst G) : ℝ) := hcost
      have hm_nonneg : 0 ≤ max 1 ρ := le_trans zero_le_one (le_max_left 1 ρ)
      have hS₂_bound : (S₂.card : ℝ) ≤ max 1 ρ * ((O \ S₁).card : ℝ) :=
        calc (S₂.card : ℝ) ≤ ρ * (optCycleCoverSize 2 k (toInst G) : ℝ) := hcost'
          _ ≤ max 1 ρ * (optCycleCoverSize 2 k (toInst G) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 ρ) (Nat.cast_nonneg _)
          _ ≤ max 1 ρ * ((O \ S₁).card : ℝ) :=
              mul_le_mul_of_nonneg_left hopt2_le hm_nonneg
      have hS₁_bound : (S₁.card : ℝ) ≤ max 1 ρ * (S₁.card : ℝ) := by
        have h1 : (1 : ℝ) ≤ max 1 ρ := le_max_left 1 ρ
        nlinarith [Nat.cast_nonneg (α := ℝ) S₁.card]
      change (((liftSol G C).filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ) ≤
        max 1 ρ * (optCycleCoverSize 1 k G : ℝ)
      rw [← hO_card, ← hpart]
      push_cast
      linarith
  have hcomp := h12.trans (approxPreservingReducible_boundedCycleFVS_hopConstrained hk)
  have hmax : (fun (_ : Cslib.Complexity.Graph) (ρ : ℝ) => max 1 (max 2 ρ)) =
      fun _ ρ => max 2 ρ := by
    funext _ ρ
    rw [← max_assoc]
    congr 1
    exact max_eq_right (by norm_num)
  rwa [hmax] at hcomp

/-- **Consequence for `(k - 1 - ε)`-approximation (`main.tex:825-887`)**: for every `k ≥ 4` and
`ε ≤ k - 3`, any polynomial-time `(k - 1 - ε)`-approximation algorithm for Hop-Constrained Cycle
Cover (`3 ≤ |c| ≤ k`) yields a polynomial-time `(k - 1 - ε)`-approximation algorithm for
Bounded-Cycle FVS (`2 ≤ |c| ≤ k`). -/
theorem exists_boundedCycleFVS_approx_of_hopConstrained_approx {k : ℕ} (hk : 4 ≤ k) {ε : ℝ}
    (hε : ε ≤ (k : ℝ) - 3) {A : Cslib.Complexity.Graph → List ℕ}
    (hA : ComputableInPolyTime A encGraph (encList encNat))
    (happrox : (minHopConstrainedCycleCover k).IsApprox (fun _ => (k : ℝ) - 1 - ε) A) :
    ∃ B : Cslib.Complexity.Graph → List ℕ,
      ComputableInPolyTime B encGraph (encList encNat) ∧
        (minBoundedCycleFVS k).IsApprox (fun _ => (k : ℝ) - 1 - ε) B := by
  obtain ⟨B, hB, hBapprox⟩ :=
    (approxPreservingReducible_boundedCycleFVS_hopConstrained hk).comp_isApprox hA happrox
  have hge : (2 : ℝ) ≤ (k : ℝ) - 1 - ε := by linarith
  refine ⟨B, hB, fun x hx => ?_⟩
  simpa [max_eq_right hge] using hBapprox x hx

/-! ### Gap Promise Problem Reduction `GapBoundedCycleFVS k r ≤_p GapHopConstrainedCycleCover` -/

/-- Disjoint union of `c` copies of `G` plus one disjoint directed 3-cycle, using injective residue
encoding `v ↦ (c + 1) * v + j`. -/
@[expose]
def amplifyWithTriangle (c : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let m := c + 1
  let copyVerts := (List.range c).flatMap fun j => G.vertices.map fun v => m * v + j
  let copyEdges := (List.range c).flatMap fun j =>
    G.edges.map fun e => (m * e.1 + j, m * e.2 + j)
  let triVerts := [m * 0 + c, m * 1 + c, m * 2 + c]
  let triEdges := [(m * 0 + c, m * 1 + c), (m * 1 + c, m * 2 + c), (m * 2 + c, m * 0 + c)]
  ⟨copyVerts ++ triVerts, copyEdges ++ triEdges⟩

private theorem residue_div_eq {c v j : ℕ} (hj : j < c + 1) :
    ((c + 1) * v + j) / (c + 1) = v := by
  rw [Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem residue_mod_eq {c v j : ℕ} (hj : j < c + 1) :
    ((c + 1) * v + j) % (c + 1) = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private theorem optCycleCoverSize_amplifyWithTriangle_zero {k c : ℕ}
    {G : Cslib.Complexity.Graph} (h0 : optCycleCoverSize 3 k G = 0) :
    optCycleCoverSize 3 k (amplifyWithTriangle c G) ≤ 1 := by
  let m := c + 1
  refine optCycleCoverSize_le (R := {m * 0 + c}) (isBoundedCycleCover_iff.2 ⟨?_, ?_⟩)
  · intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    simp [amplifyWithTriangle, m]
  · intro cyc hcyc h3 hk'
    have hnoG : ∀ d, G.IsDirCycle d → 3 ≤ d.length → d.length ≤ k → False := by
      intro d hd h3' hk''
      obtain ⟨R0, hR0, hR0card⟩ := exists_optCycleCoverSize 3 k G
      rw [h0] at hR0card
      obtain rfl := Finset.card_eq_zero.1 hR0card
      obtain ⟨v, _, hv⟩ := (isBoundedCycleCover_iff.1 hR0).2 d hd h3' hk''
      exact Finset.notMem_empty v hv
    obtain ⟨hne, hnd, hch⟩ := isDirCycle_iff.1 hcyc
    cases cyc with
    | nil => exact (hne rfl).elim
    | cons a l =>
      rw [Cycle.chain_coe_cons] at hch
      have hfirst_edge : (a, (l ++ [a])[0]'(by simp)) ∈ (amplifyWithTriangle c G).edges := by
        have hstep := List.isChain_iff_getElem.1 hch 0 (by simp)
        exact hstep.2.2
      simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hfirst_edge
      have hall_mod : ∀ x ∈ a :: l, x % m = a % m := by
        have hstep_mod : ∀ u v, (amplifyWithTriangle c G).DirAdj u v → u % m = v % m := by
          intro u v huv
          have he := huv.2.2
          simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
          rcases he with ⟨j, hj, e, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [residue_mod_eq (Nat.lt_succ_of_lt hj), residue_mod_eq (Nat.lt_succ_of_lt hj)]
          · simp [m]
          · simp [m]
          · simp [m]
        have hcons_ind := List.IsChain.cons_induction (p := fun x => x % m = a % m) (l ++ [a]) hch
          (fun _ _ hxy hx => (hstep_mod _ _ hxy).symm.trans hx) rfl
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hxl
        · rfl
        · exact hcons_ind x (List.mem_append_left _ hxl)
      rcases hfirst_edge with ⟨j, hj, e, _, ha_eq, _⟩ | htri
      · have ha_mod : a % m = j := by
          rw [← ha_eq]
          exact residue_mod_eq (Nat.lt_succ_of_lt hj)
        let proj := (a :: l).map (· / m)
        have hproj_cyc : G.IsDirCycle proj := by
          refine isDirCycle_iff.2 ⟨by simp [proj], ?_, ?_⟩
          · refine List.Nodup.map_on ?_ hnd
            intro x hx y hy hdiv
            have hxmod := (hall_mod x hx).trans ha_mod
            have hymod := (hall_mod y hy).trans ha_mod
            have hx_eq := Nat.div_add_mod x m
            have hy_eq := Nat.div_add_mod y m
            rw [hdiv, hxmod] at hx_eq
            rw [hymod] at hy_eq
            exact hx_eq.symm.trans hy_eq
          · rw [show (proj : Cycle ℕ) = ((a :: l : Cycle ℕ).map (· / m)) from rfl,
              Cycle.chain_map, Cycle.chain_coe_cons]
            rw [List.IsChain.iff_mem] at hch
            refine hch.imp fun u v ⟨hu_mem, hv_mem, huv⟩ => ?_
            have hu_in : u ∈ a :: l := by
              simp only [List.mem_cons, List.mem_append] at hu_mem ⊢
              tauto
            have hv_in : v ∈ a :: l := by
              simp only [List.mem_cons, List.mem_append] at hv_mem ⊢
              tauto
            have hum : u % m = j := (hall_mod u hu_in).trans ha_mod
            have hvm : v % m = j := (hall_mod v hv_in).trans ha_mod
            have he := huv.2.2
            simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
            rcases he with ⟨j', hj', e', he', hu_eq, hv_eq⟩ | hbad
            · have hudiv : u / m = e'.1 := by
                rw [← hu_eq]
                exact residue_div_eq (Nat.lt_succ_of_lt hj')
              have hvdiv : v / m = e'.2 := by
                rw [← hv_eq]
                exact residue_div_eq (Nat.lt_succ_of_lt hj')
              have huV : e'.1 ∈ G.vertices := by
                have h1 := huv.1
                simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
                  List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with ⟨j₁, hj₁, v₁, hv₁, heq₁⟩ | htri1
                · have hv1_eq : v₁ = e'.1 := by
                    have hdiv1 := residue_div_eq (v := v₁) (Nat.lt_succ_of_lt hj₁)
                    rw [← hdiv1, heq₁, hudiv]
                  rwa [← hv1_eq]
                · rcases htri1 with h | h | h
                  · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
                  · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
                  · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
              have hvV : e'.2 ∈ G.vertices := by
                have h2 := huv.2.1
                simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
                  List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with ⟨j₂, hj₂, v₂, hv₂, heq₂⟩ | htri2
                · have hv2_eq : v₂ = e'.2 := by
                    have hdiv2 := residue_div_eq (v := v₂) (Nat.lt_succ_of_lt hj₂)
                    rw [← hdiv2, heq₂, hvdiv]
                  rwa [← hv2_eq]
                · rcases htri2 with h | h | h
                  · have : v % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
                  · have : v % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
                  · have : v % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                    omega
              rw [hudiv, hvdiv]
              exact ⟨huV, hvV, he'⟩
            · rcases hbad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                omega
              · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                omega
              · have : u % m = c := by rw [h]; exact residue_mod_eq (Nat.lt_succ_self c)
                omega
        exact (hnoG proj hproj_cyc (by simpa [proj] using h3) (by simpa [proj] using hk')).elim
      · have ha_mod : a % m = c := by
          rcases htri with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (rw [h]; exact residue_mod_eq (Nat.lt_succ_self c))
        have hsub : (a :: l).toFinset ⊆ ({m * 0 + c, m * 1 + c, m * 2 + c} : Finset ℕ) := by
          intro x hx
          have hxV := hcyc.2.2.1 x (List.mem_toFinset.1 hx)
          have hxmod := (hall_mod x (List.mem_toFinset.1 hx)).trans ha_mod
          simp only [amplifyWithTriangle, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hxV
          rcases hxV with ⟨j, hj, v, _, rfl⟩ | hmem
          · have hmod : ((c + 1) * v + j) % (c + 1) = j := residue_mod_eq (Nat.lt_succ_of_lt hj)
            dsimp only [m] at hxmod
            omega
          · simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
        have hcard3 : ({m * 0 + c, m * 1 + c, m * 2 + c} : Finset ℕ).card ≤ 3 :=
          Finset.card_le_three
        have heq_set : (a :: l).toFinset = {m * 0 + c, m * 1 + c, m * 2 + c} := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [List.toFinset_card_of_nodup hnd]
          exact hcard3.trans h3
        have h0in : m * 0 + c ∈ (a :: l).toFinset := by rw [heq_set]; simp
        exact ⟨m * 0 + c, List.mem_toFinset.1 h0in, Finset.mem_singleton_self _⟩

private theorem optCycleCoverSize_amplifyWithTriangle_pos {k c : ℕ} (hk : 3 ≤ k)
    {G : Cslib.Complexity.Graph} (hpos : 1 ≤ optCycleCoverSize 3 k G) :
    c + 1 ≤ optCycleCoverSize 3 k (amplifyWithTriangle c G) := by
  let m := c + 1
  obtain ⟨R, hR, hRcard⟩ := exists_optCycleCoverSize 3 k (amplifyWithTriangle c G)
  rw [← hRcard]
  have hex_cyc : ∃ d, G.IsDirCycle d ∧ 3 ≤ d.length ∧ d.length ≤ k := by
    by_contra h
    push Not at h
    have h0 : optCycleCoverSize 3 k G ≤ 0 :=
      optCycleCoverSize_le (R := ∅) (isBoundedCycleCover_iff.2
        ⟨by simp, fun d hd h3 hk' => by have := h d hd h3; omega⟩)
    omega
  obtain ⟨d, hd, hd3, hdk⟩ := hex_cyc
  have hhit_residue : ∀ j ∈ Finset.range (c + 1), ∃ x ∈ R, x % m = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjc : j < c
    · let dj := d.map fun v => m * v + j
      have hdj_cyc : (amplifyWithTriangle c G).IsDirCycle dj := by
        refine isDirCycle_iff.2 ⟨by simp [dj, hd.1], ?_, ?_⟩
        · refine List.Nodup.map ?_ hd.2.1
          intro u v heq
          dsimp only [m] at heq
          have h1 := residue_div_eq (c := c) (v := u) (Nat.lt_succ_of_lt hjc)
          have h2 := residue_div_eq (c := c) (v := v) (Nat.lt_succ_of_lt hjc)
          rw [← h1, heq, h2]
        · rw [show (dj : Cycle ℕ) = ((d : Cycle ℕ).map fun v => m * v + j) from rfl,
            Cycle.chain_map]
          refine (isDirCycle_iff.1 hd).2.2.imp fun u v huv => ?_
          refine ⟨?_, ?_, ?_⟩
          · exact List.mem_append_left _ (List.mem_flatMap.2
              ⟨j, List.mem_range.2 hjc, List.mem_map.2 ⟨u, huv.1, rfl⟩⟩)
          · exact List.mem_append_left _ (List.mem_flatMap.2
              ⟨j, List.mem_range.2 hjc, List.mem_map.2 ⟨v, huv.2.1, rfl⟩⟩)
          · exact List.mem_append_left _ (List.mem_flatMap.2
              ⟨j, List.mem_range.2 hjc, List.mem_map.2 ⟨(u, v), huv.2.2, rfl⟩⟩)
      obtain ⟨x, hxdj, hxR⟩ := (isBoundedCycleCover_iff.1 hR).2 dj hdj_cyc
        (by simpa [dj] using hd3) (by simpa [dj] using hdk)
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hxdj
      exact ⟨m * v + j, hxR, residue_mod_eq (Nat.lt_succ_of_lt hjc)⟩
    · have hj_eq : j = c := by omega
      subst hj_eq
      let tri := [m * 0 + j, m * 1 + j, m * 2 + j]
      have htri_cyc : (amplifyWithTriangle j G).IsDirCycle tri := by
        refine isDirCycle_iff.2 ⟨by simp [tri], ?_, ?_⟩
        · simp only [tri, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
            List.nodup_nil, not_false_eq_true, and_true, not_or]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rw [Cycle.chain_coe_cons]
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [amplifyWithTriangle, m]
      obtain ⟨x, hxtri, hxR⟩ := (isBoundedCycleCover_iff.1 hR).2 tri htri_cyc
        (by simp [tri]) (by simpa [tri] using hk)
      simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hxtri
      rcases hxtri with rfl | rfl | rfl <;>
        exact ⟨_, hxR, residue_mod_eq (Nat.lt_succ_self j)⟩
  have hsub : Finset.range (c + 1) ⊆ R.image (· % m) := by
    intro j hj
    obtain ⟨x, hxR, hxm⟩ := hhit_residue j hj
    exact Finset.mem_image.2 ⟨x, hxR, hxm⟩
  calc c + 1 = (Finset.range (c + 1)).card := (Finset.card_range _).symm
    _ ≤ (R.image (· % m)).card := Finset.card_le_card hsub
    _ ≤ R.card := Finset.card_image_le

private theorem computableInPolyTime_amplifyWithTriangle (c : ℕ) :
    ComputableInPolyTime (amplifyWithTriangle c) encGraph encGraph := by
  let m := c + 1
  have hmulm : ComputableInPolyTime (fun n : ℕ => m * n) encNat encNat :=
    binary_mul.comp ((const m).prod id')
  have hcopyV : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range c).flatMap fun j => G.vertices.map fun v => m * v + j)
      encGraph (encList encNat) :=
    flatMapConst (List.range c) fun j _ =>
      mapWithInput (encGraph_vertices_polyTime id')
        (binary_add' (hmulm.comp (snd encGraph encNat)) (const j))
  have hcopyE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range c).flatMap fun j => G.edges.map fun e => (m * e.1 + j, m * e.2 + j))
      encGraph (encList (encPair encNat encNat)) :=
    flatMapConst (List.range c) fun j _ =>
      mapWithInput (encGraph_edges_polyTime id')
        ((binary_add' (hmulm.comp ((fst encNat encNat).comp (snd encGraph _))) (const j)).prod
          (binary_add' (hmulm.comp ((snd encNat encNat).comp (snd encGraph _))) (const j)))
  have hV := (listAppend encNat).comp (hcopyV.prod (const [m * 0 + c, m * 1 + c, m * 2 + c]))
  have hE := (listAppend (encPair encNat encNat)).comp
    (hcopyE.prod (const [(m * 0 + c, m * 1 + c), (m * 1 + c, m * 2 + c), (m * 2 + c, m * 0 + c)]))
  exact encGraph_mk_polyTime hV hE

/-- **Exact gap promise reduction (`GapBoundedCycleFVS k r ≤_p GapHopConstrainedCycleCover k r`)**
for every `k ≥ 4` and gap ratio `r > 2` (in particular `r = k - 1 - ε` with `0 < ε < k - 3`). -/
theorem polyTimeReducible_gapBoundedCycleFVS_gapHopConstrained {k : ℕ} (hk : 4 ≤ k)
    {r : ℝ} (hr : 2 < r) :
    PromiseProblem.PolyTimeReducible encFeedbackVertexSet encFeedbackVertexSet
      (GapBoundedCycleFVS k r) (GapHopConstrainedCycleCover k r) := by
  let c : ℕ := Nat.ceil r
  let noGraph : Cslib.Complexity.Graph :=
    amplifyWithTriangle c ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
  let toInst : FeedbackVertexSetInstance → FeedbackVertexSetInstance := fun x =>
    let S₂ := twoCycleMatchingCover x.graph
    let m := S₂.length / 2
    if decide (m < x.bound) then
      ⟨x.graph.deleteVerts S₂.toFinset, x.bound - m⟩
    else if decide (m = x.bound) then
      ⟨amplifyWithTriangle c (x.graph.deleteVerts S₂.toFinset), 1⟩
    else
      ⟨noGraph, 1⟩
  have hm_poly : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance => (twoCycleMatchingCover x.graph).length / 2)
      encFeedbackVertexSet encNat := by
    have hlen : ComputableInPolyTime
        (fun x : FeedbackVertexSetInstance => (twoCycleMatchingCover x.graph).length)
        encFeedbackVertexSet encNat :=
      unary_to_binary.comp ((length_list encNat).comp
        (computableInPolyTime_twoCycleMatchingCover.comp (by fun_prop)))
    exact binary_div' hlen (const 2)
  have hdel_poly : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance =>
        x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset)
      encFeedbackVertexSet encGraph :=
    (deleteVerts_list_polyTime twoCycleMatchingCover
      computableInPolyTime_twoCycleMatchingCover).comp (by fun_prop)
  have hpoly : ComputableInPolyTime toInst encFeedbackVertexSet encFeedbackVertexSet := by
    have hlt := binary_lt' hm_poly (encFeedbackVertexSet_bound_polyTime id')
    have heq_cond : ComputableInPolyTime
        (fun x : FeedbackVertexSetInstance =>
          decide ((twoCycleMatchingCover x.graph).length / 2 = x.bound))
        encFeedbackVertexSet encBool := by
      have heq' : (fun x : FeedbackVertexSetInstance =>
          decide ((twoCycleMatchingCover x.graph).length / 2 = x.bound)) =
          fun x => decide ((twoCycleMatchingCover x.graph).length / 2 ≤ x.bound) &&
            decide (x.bound ≤ (twoCycleMatchingCover x.graph).length / 2) := by
        funext x
        by_cases h : (twoCycleMatchingCover x.graph).length / 2 = x.bound
        · simp [h]
        · simp [h]; omega
      rw [heq']
      exact bool_and.comp ((binary_le' hm_poly (by fun_prop)).prod
        (binary_le' (by fun_prop) hm_poly))
    have hbranch1 : ComputableInPolyTime
        (fun x : FeedbackVertexSetInstance =>
          (⟨x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset,
            x.bound - (twoCycleMatchingCover x.graph).length / 2⟩ : FeedbackVertexSetInstance))
        encFeedbackVertexSet encFeedbackVertexSet :=
      encFeedbackVertexSet_mk_polyTime hdel_poly (binary_sub' (by fun_prop) hm_poly)
    have hbranch2 : ComputableInPolyTime
        (fun x : FeedbackVertexSetInstance =>
          (⟨amplifyWithTriangle c
              (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset), 1⟩ :
            FeedbackVertexSetInstance))
        encFeedbackVertexSet encFeedbackVertexSet :=
      encFeedbackVertexSet_mk_polyTime
        ((computableInPolyTime_amplifyWithTriangle c).comp hdel_poly) (const 1)
    have hbranch3 : ComputableInPolyTime
        (fun _ : FeedbackVertexSetInstance => (⟨noGraph, 1⟩ : FeedbackVertexSetInstance))
        encFeedbackVertexSet encFeedbackVertexSet :=
      const (⟨noGraph, 1⟩ : FeedbackVertexSetInstance)
    exact ite' hlt hbranch1 (ite' heq_cond hbranch2 hbranch3)
  have htwo_mul_m : ∀ G : Cslib.Complexity.Graph,
      2 * ((twoCycleMatchingCover G).length / 2) = (twoCycleMatchingCover G).toFinset.card := by
    intro G
    let es := _root_.Cslib.Complexity.VertexCover.declaredEdges (twoCycleGraph G)
    let M := Cslib.Algorithms.Lean.VertexCover.greedyMatching es
    have hlen : (twoCycleMatchingCover G).length = 2 * M.length :=
      Cslib.Algorithms.Lean.VertexCover.length_endpoints M
    have hnd : (twoCycleMatchingCover G).Nodup :=
      Cslib.Algorithms.Lean.VertexCover.nodup_matchingCover es
    rw [List.toFinset_card_of_nodup hnd, hlen]
    omega
  have hbounds : ∀ G : Cslib.Complexity.Graph,
      let S₂ := (twoCycleMatchingCover G).toFinset
      let m := (twoCycleMatchingCover G).length / 2
      m + optCycleCoverSize 3 k (G.deleteVerts S₂) ≤ optCycleCoverSize 2 k G ∧
        optCycleCoverSize 2 k G ≤ 2 * m + optCycleCoverSize 3 k (G.deleteVerts S₂) := by
    intro G S₂ m
    have h2m : 2 * m = S₂.card := htwo_mul_m G
    constructor
    · obtain ⟨O, hO, hOcard⟩ := exists_optCycleCoverSize 2 k G
      obtain ⟨hmatch, hO₂, _, _⟩ := twoCycleMatchingCover_partition_bounds (by omega) G hO
      have h1 : optCycleCoverSize 3 k (G.deleteVerts S₂) ≤ (O \ S₂).card :=
        optCycleCoverSize_le hO₂
      have h2 : (O ∩ S₂).card + (O \ S₂).card = O.card := Finset.card_inter_add_card_sdiff O S₂
      dsimp only [S₂, m] at h2m h1 h2 ⊢
      omega
    · obtain ⟨O, hO, _⟩ := exists_optCycleCoverSize 2 k G
      obtain ⟨_, _, hS₂V, hS₂_hit2⟩ := twoCycleMatchingCover_partition_bounds (by omega) G hO
      obtain ⟨R₃, hR₃, hR₃card⟩ := exists_optCycleCoverSize 3 k (G.deleteVerts S₂)
      have hcov : IsBoundedCycleCover G 2 k (S₂ ∪ R₃) := by
        refine isBoundedCycleCover_iff.2 ⟨fun v hv => ?_, fun cyc hcyc h2 hk' => ?_⟩
        · rcases Finset.mem_union.1 hv with hv₂ | hv₃
          · exact hS₂V v hv₂
          · exact (mem_deleteVerts_vertices.1 ((isBoundedCycleCover_iff.1 hR₃).1 v hv₃)).1
        · by_cases hlen2 : cyc.length = 2
          · obtain ⟨v, hvc, hvS₂⟩ := hS₂_hit2 cyc hcyc hlen2
            exact ⟨v, hvc, Finset.mem_union_left R₃ hvS₂⟩
          · by_cases hhit : ∃ v ∈ cyc, v ∈ S₂
            · obtain ⟨v, hvc, hvS₂⟩ := hhit
              exact ⟨v, hvc, Finset.mem_union_left R₃ hvS₂⟩
            · push Not at hhit
              have hcyc' : (G.deleteVerts S₂).IsDirCycle cyc :=
                ⟨hcyc.1, hcyc.2.1,
                  fun v hv => mem_deleteVerts_vertices.2 ⟨hcyc.2.2.1 v hv, hhit v hv⟩,
                  hcyc.2.2.2⟩
              obtain ⟨v, hvc, hvR₃⟩ := (isBoundedCycleCover_iff.1 hR₃).2 cyc hcyc' (by omega) hk'
              exact ⟨v, hvc, Finset.mem_union_right S₂ hvR₃⟩
      have hle := (optCycleCoverSize_le hcov).trans (Finset.card_union_le S₂ R₃)
      omega
  have hnoGraph : r * 1 ≤ (optCycleCoverSize 3 k noGraph : ℝ) := by
    have htri1 : 1 ≤ optCycleCoverSize 3 k ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩ := by
      by_contra h
      have h0 : optCycleCoverSize 3 k ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩ = 0 := by omega
      obtain ⟨R0, hR0, hR0c⟩ :=
        exists_optCycleCoverSize 3 k ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
      obtain rfl := Finset.card_eq_zero.1 (hR0c.trans h0)
      have hcyc : ({ vertices := [0, 1, 2], edges := [(0, 1), (1, 2), (2, 0)] } :
          Cslib.Complexity.Graph).IsDirCycle [0, 1, 2] := by
        refine isDirCycle_iff.2 ⟨by decide, by decide, ?_⟩
        rw [Cycle.chain_coe_cons]
        simp [DirAdj]
      obtain ⟨v, _, hv⟩ := (isBoundedCycleCover_iff.1 hR0).2 [0, 1, 2] hcyc (by decide)
        (by simp; omega)
      exact Finset.notMem_empty v hv
    have hge : (c + 1 : ℕ) ≤ optCycleCoverSize 3 k noGraph :=
      optCycleCoverSize_amplifyWithTriangle_pos (by omega) htri1
    have hc : r ≤ (c : ℝ) := Nat.le_ceil r
    have hgeR : (c : ℝ) + 1 ≤ (optCycleCoverSize 3 k noGraph : ℝ) := by exact_mod_cast hge
    linarith
  refine ⟨toInst, hpoly, ?_, ?_⟩
  · intro x hx
    rw [mem_yes_gapBoundedCycleFVS_iff, Nat.cast_le] at hx
    obtain ⟨hlow, _⟩ := hbounds x.graph
    set m := (twoCycleMatchingCover x.graph).length / 2
    have htoInst : toInst x =
        if m < x.bound then
          ⟨x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset, x.bound - m⟩
        else if m = x.bound then
          ⟨amplifyWithTriangle c
            (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset), 1⟩
        else ⟨noGraph, 1⟩ := by
      simp [toInst, m]
    rw [mem_yes_gapHopConstrainedCycleCover_iff, htoInst]
    by_cases hlt : m < x.bound
    · simp only [hlt, ↓reduceIte]
      exact_mod_cast (show optCycleCoverSize 3 k
        (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset) ≤ x.bound - m by omega)
    · have hm_eq : m = x.bound := by omega
      rw [ite_eq_right hlt, ite_eq_left hm_eq]
      have h0 : optCycleCoverSize 3 k
          (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset) = 0 := by omega
      exact_mod_cast optCycleCoverSize_amplifyWithTriangle_zero (c := c) h0
  · intro x hx
    rw [mem_no_gapBoundedCycleFVS_iff] at hx
    obtain ⟨hge, hlt_r⟩ := hx
    have hbound_pos : 0 < x.bound := by
      by_contra h
      have h0 : x.bound = 0 := by omega
      simp [h0] at hlt_r
    obtain ⟨_, hhigh⟩ := hbounds x.graph
    set m := (twoCycleMatchingCover x.graph).length / 2
    have htoInst : toInst x =
        if m < x.bound then
          ⟨x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset, x.bound - m⟩
        else if m = x.bound then
          ⟨amplifyWithTriangle c
            (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset), 1⟩
        else ⟨noGraph, 1⟩ := by
      simp [toInst, m]
    rw [mem_no_gapHopConstrainedCycleCover_iff, htoInst]
    by_cases hlt : m < x.bound
    · simp only [hlt, ↓reduceIte]
      have hhighR : (optCycleCoverSize 2 k x.graph : ℝ) ≤
          2 * (m : ℝ) + (optCycleCoverSize 3 k
            (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset) : ℝ) := by
        exact_mod_cast hhigh
      have hsub : ((x.bound - m : ℕ) : ℝ) = (x.bound : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      have hsub_pos : (0 : ℝ) < (x.bound : ℝ) - (m : ℝ) := by
        have : (m : ℝ) < (x.bound : ℝ) := by exact_mod_cast hlt
        linarith
      rw [hsub]
      refine ⟨?_, ?_⟩ <;> nlinarith
    · by_cases heq : m = x.bound
      · rw [ite_eq_right hlt, ite_eq_left heq]
        simp only [Nat.cast_one, mul_one]
        have hpos3 : 1 ≤ optCycleCoverSize 3 k
            (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset) := by
          by_contra h
          have h0 : optCycleCoverSize 3 k
              (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset) = 0 := by omega
          have h2 : (optCycleCoverSize 2 k x.graph : ℝ) ≤ 2 * (x.bound : ℝ) := by
            have : optCycleCoverSize 2 k x.graph ≤ 2 * x.bound := by omega
            exact_mod_cast this
          have hxb : (0 : ℝ) < (x.bound : ℝ) := by exact_mod_cast hbound_pos
          nlinarith
        have hge' : (c + 1 : ℕ) ≤ optCycleCoverSize 3 k
            (amplifyWithTriangle c
              (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset)) :=
          optCycleCoverSize_amplifyWithTriangle_pos (by omega) hpos3
        have hc : r ≤ (c : ℝ) := Nat.le_ceil r
        have hgeR : (c : ℝ) + 1 ≤ (optCycleCoverSize 3 k
            (amplifyWithTriangle c
              (x.graph.deleteVerts (twoCycleMatchingCover x.graph).toFinset)) : ℝ) := by
          exact_mod_cast hge'
        exact ⟨by linarith, by linarith⟩
      · simp only [hlt, heq, ↓reduceIte, Nat.cast_one, mul_one]
        exact ⟨by linarith, by linarith⟩

/-! ### Counterexample to the `$V_{23} \le 2 Opt$` claim in Theorem 3's proof (`main.tex:872`) -/

/-- **Counterexample to the proof claim `|V₂₃| ≤ 2 · |Opt|` (`main.tex:872`)**: on the 5-vertex
digraph with center `0`, three leaves `1, 2, 3` having bidirectional 2-cycles `0 ↔ i`, and a
collector vertex `4` with arcs `i → 4` (`i = 1, 2, 3`) and `4 → 0`, all four vertices `{0, 1, 2, 3}`
simultaneously lie on a 2-cycle and a 3-cycle (`|V₂₃| = 4`), whereas `{0}` covers every cycle of
length `2` or `3` (`optCycleCoverSize 2 3 G = 1`), giving `|V₂₃| = 4 > 2 · 1`. -/
theorem theorem_inapprox_V23_counterexample :
    ∃ (G : Cslib.Complexity.Graph) (V23 : Finset ℕ),
      (∀ v ∈ V23,
        (∃ c₂, G.IsDirCycle c₂ ∧ c₂.length = 2 ∧ v ∈ c₂) ∧
        (∃ c₃, G.IsDirCycle c₃ ∧ c₃.length = 3 ∧ v ∈ c₃)) ∧
      optCycleCoverSize 2 3 G = 1 ∧
      2 * optCycleCoverSize 2 3 G < V23.card := by
  let G : Cslib.Complexity.Graph :=
    ⟨[0, 1, 2, 3, 4],
      [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (1, 4), (2, 4), (3, 4), (4, 0)]⟩
  have hcyc2 : ∀ i ∈ ({1, 2, 3} : Finset ℕ), G.IsDirCycle [0, i] := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      · refine isDirCycle_iff.2 ⟨by decide, by decide, ?_⟩
        rw [Cycle.chain_coe_cons]
        simp [G, DirAdj]
  have hcyc3 : ∀ i ∈ ({1, 2, 3} : Finset ℕ), G.IsDirCycle [0, i, 4] := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      · refine isDirCycle_iff.2 ⟨by decide, by decide, ?_⟩
        rw [Cycle.chain_coe_cons]
        simp [G, DirAdj]
  have hopt_le : optCycleCoverSize 2 3 G ≤ 1 := by
    refine optCycleCoverSize_le (R := {0})
      (isBoundedCycleCover_iff.2 ⟨by simp [G], fun c hc _ _ => ?_⟩)
    by_contra h0
    push Not at h0
    have hnot0 : ∀ v ∈ c, v ≠ 0 := fun v hv heq => h0 v hv (by simp [heq])
    have hrank : ∀ u v, G.DirAdj u v → u ≠ 0 → v ≠ 0 → u < v := by
      intro u v huv hu0 hv0
      have he := huv.2.2
      simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hacyc : (G.deleteVerts {0}).IsDirAcyclic :=
      isDirAcyclic_of_rank (f := id) fun u v huv => by
        obtain ⟨huvG, hu0, hv0⟩ := dirAdj_deleteVerts.1 huv
        exact hrank u v huvG (by simpa using hu0) (by simpa using hv0)
    exact hacyc c ⟨hc.1, hc.2.1,
      fun v hv => mem_deleteVerts_vertices.2 ⟨hc.2.2.1 v hv, by simpa using hnot0 v hv⟩, hc.2.2.2⟩
  have hopt_ge : 1 ≤ optCycleCoverSize 2 3 G := by
    by_contra h
    have h0 : optCycleCoverSize 2 3 G = 0 := by omega
    obtain ⟨R, hR, hRc⟩ := exists_optCycleCoverSize 2 3 G
    obtain rfl := Finset.card_eq_zero.1 (hRc.trans h0)
    obtain ⟨v, _, hv⟩ := (isBoundedCycleCover_iff.1 hR).2 [0, 1] (hcyc2 1 (by simp))
      (by simp) (by simp)
    exact Finset.notMem_empty v hv
  have hopt : optCycleCoverSize 2 3 G = 1 := le_antisymm hopt_le hopt_ge
  refine ⟨G, {0, 1, 2, 3}, ?_, hopt, by rw [hopt]; decide⟩
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨⟨[0, 1], hcyc2 1 (by simp), rfl, by simp⟩, ⟨[0, 1, 4], hcyc3 1 (by simp), rfl, by simp⟩⟩
  · exact ⟨⟨[0, 1], hcyc2 1 (by simp), rfl, by simp⟩, ⟨[0, 1, 4], hcyc3 1 (by simp), rfl, by simp⟩⟩
  · exact ⟨⟨[0, 2], hcyc2 2 (by simp), rfl, by simp⟩, ⟨[0, 2, 4], hcyc3 2 (by simp), rfl, by simp⟩⟩
  · exact ⟨⟨[0, 3], hcyc2 3 (by simp), rfl, by simp⟩, ⟨[0, 3, 4], hcyc3 3 (by simp), rfl, by simp⟩⟩

end Papers.arxiv_2209_05909
