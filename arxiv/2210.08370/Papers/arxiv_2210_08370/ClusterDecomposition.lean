module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.Basic

/-!
# Cluster-Graph Component Structure and $K_t$-Free Subgraphs

Component characterizations, independence-number identity (`\label{indnumcomponents}`), small/large
component decomposition $\Gamma \cong A_\Gamma \oplus_g B_\Gamma$, and largest $K_t$-free induced
subgraph formulas (`\label{l.nktrelation}`) for Baumann and Briggs, *A Proof of the $(n,k,t)$
Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Cluster-graph characterizations and component invariants**:
  `isClusterGraph_iff_forall_reachable`, `isClusterGraph_iff_forall_connectedComponent`,
  `isClusterGraph_iff_exists_iso_compl_completeMultipartiteGraph`,
  `isClusterGraph_compl_turanGraph`, `isClusterGraph_deleteIncidenceSet`,
  `natCard_connectedComponent_le_indepNum`, `indepNum_eq_natCard_connectedComponent`,
  `indepNum_eq_card_connectedComponent`, `card_edgeFinset_eq_sum_choose_two`,
  `natCard_connectedComponent_deleteIncidenceSet`, `isClusterGraph_top_fin_three`,
  `not_isClusterGraph_cycleGraph_five`.
- **Small/large component decomposition ($A_\Gamma$ and $B_\Gamma$) and $K_t$-free bound**:
  `clusterSmallSet`, `clusterLargeSet`, `clusterSmallSubgraph`, `clusterLargeSubgraph`,
  `clusterSmallLargeSumIso`, `clusterSmallVertCount`, `clusterLargeCompCount`,
  `natCard_clusterSmallSet`, `natCard_connectedComponent_clusterLargeSubgraph`,
  `card_le_of_cliqueFree_induce`, `exists_cliqueFree_card_eq`,
  `isGreatest_card_cliqueFree_induce`,
  `isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le`,
  `largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph`,
  `largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred`.

## Source correspondence

Corresponds to `main.tex`:
- `indepNum_eq_natCard_connectedComponent` ↔ `\label{indnumcomponents}` (`main.tex` lines 258--260).
- `clusterSmallSubgraph`, `clusterLargeSubgraph`, `clusterSmallLargeSumIso`,
  `card_le_of_cliqueFree_induce`, `exists_cliqueFree_card_eq`,
  `isGreatest_card_cliqueFree_induce`,
  `largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph`, and
  `largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred` ↔ `\label{l.nktrelation}`
  (`main.tex` lines 390--404).
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

universe u

/-! ### 1. Cluster Graphs (Disjoint Unions of Cliques) -/

section ClusterGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A graph is a cluster graph if and only if any two distinct reachable vertices are adjacent. -/
theorem isClusterGraph_iff_forall_reachable :
    G.IsClusterGraph ↔ ∀ ⦃u v : V⦄, G.Reachable u v → u ≠ v → G.Adj u v := by
  rw [SimpleGraph.isClusterGraph_iff]
  refine ⟨fun htrans u v huv hne ↦ ?_, fun h u v w huv hvw hne ↦
    h (huv.reachable.trans hvw.reachable) hne⟩
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact absurd rfl hne
  | @cons u x v hux q ih =>
    by_cases hxv : x = v
    · exact hxv ▸ hux
    · exact htrans hux (ih hxv) hne

/-- A graph is a cluster graph if and only if every connected component induces a clique
(that is, `G` is a vertex-disjoint union of cliques). -/
theorem isClusterGraph_iff_forall_connectedComponent :
    G.IsClusterGraph ↔ ∀ c : G.ConnectedComponent, G.IsClique c.supp := by
  rw [isClusterGraph_iff_forall_reachable]
  refine ⟨fun h c u hu v hv hne ↦ h (c.reachable_of_mem_supp hu hv) hne, fun h u v huv hne ↦ ?_⟩
  exact h (G.connectedComponentMk u) rfl
    ((ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound huv.symm)) hne

/-- A graph on `V : Type u` is a cluster graph if and only if it is isomorphic to the complement of
a complete multipartite graph with nonempty parts indexed in `Type u`. -/
theorem isClusterGraph_iff_exists_iso_compl_completeMultipartiteGraph {V : Type u}
    (G : SimpleGraph V) :
    G.IsClusterGraph ↔
      ∃ (ι : Type u) (W : ι → Type u) (_ : ∀ i, Nonempty (W i)),
        Nonempty (G ≃g (completeMultipartiteGraph W)ᶜ) := by
  rw [isClusterGraph_iff_compl_isCompleteMultipartite, isCompleteMultipartite_iff]
  constructor <;> rintro ⟨ι, W, hW, ⟨e⟩⟩ <;> refine ⟨ι, W, hW, ⟨e.toEquiv, fun {u v} ↦ ?_⟩⟩ <;>
    obtain rfl | huv := eq_or_ne u v <;>
    [simp; simpa [compl_adj, huv, not_iff_not] using e.map_adj_iff (v := u) (w := v);
     simp; simpa [compl_adj, huv, not_iff_not] using e.map_adj_iff (v := u) (w := v)]

/-- The complement of any Turán graph `turanGraph n r` is a cluster graph. -/
theorem isClusterGraph_compl_turanGraph (n r : ℕ) : (turanGraph n r)ᶜ.IsClusterGraph := by
  rw [SimpleGraph.isClusterGraph_iff]
  intro u v w huv hvw hne
  simp only [compl_adj, turanGraph_adj, not_not] at huv hvw ⊢
  exact ⟨hne, huv.2.trans hvw.2⟩

/-- Isolating a vertex `x` in a cluster graph preserves being a cluster graph. -/
theorem isClusterGraph_deleteIncidenceSet (hG : G.IsClusterGraph) (x : V) :
    (G.deleteIncidenceSet x).IsClusterGraph := by
  rw [SimpleGraph.isClusterGraph_iff] at hG ⊢
  intro u v w huv hvw hne
  rw [deleteIncidenceSet_adj] at huv hvw ⊢
  exact ⟨hG huv.1 hvw.1 hne, huv.2.1, hvw.2.2⟩

/-- For any finite graph, the number of connected components is at most the independence number. -/
theorem natCard_connectedComponent_le_indepNum [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ G.indepNum := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  let rep (c : G.ConnectedComponent) : V := Classical.choose c.exists_rep
  have hrep : ∀ c, G.connectedComponentMk (rep c) = c := fun c ↦ Classical.choose_spec c.exists_rep
  have hinj : Function.Injective rep := fun c₁ c₂ h ↦ by rw [← hrep c₁, ← hrep c₂, h]
  let s : Finset V := Finset.univ.image rep
  have hind : G.IsIndepSet s := by
    intro u hu v hv hne hadj
    rcases Finset.mem_image.mp hu with ⟨c₁, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨c₂, -, rfl⟩
    have hc : c₁ = c₂ := by
      rw [← hrep c₁, ← hrep c₂]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hne (congrArg rep hc)
  have hcard : #s = Nat.card G.ConnectedComponent := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  exact hcard ▸ hind.card_le_indepNum

/-- For a finite cluster graph, the independence number equals the number of connected components
`Nat.card G.ConnectedComponent`. -/
theorem indepNum_eq_natCard_connectedComponent [Finite V] (hG : G.IsClusterGraph) :
    G.indepNum = Nat.card G.ConnectedComponent := by
  refine le_antisymm ?_ (natCard_connectedComponent_le_indepNum G)
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hinj : Set.InjOn G.connectedComponentMk s := by
    intro u hu v hv heq
    by_contra hne
    exact hs.isIndepSet hu hv hne
      ((isClusterGraph_iff_forall_reachable.mp hG) (ConnectedComponent.exact heq) hne)
  have hcard : Nat.card s ≤ Nat.card G.ConnectedComponent :=
    Nat.card_le_card_of_injective (fun x : s ↦ G.connectedComponentMk x.1)
      (fun x y h ↦ Subtype.ext (hinj x.2 y.2 h))
  simpa [hs.card_eq] using hcard

/-- For a finite cluster graph with `[Fintype G.ConnectedComponent]`, `G.indepNum` equals
`Fintype.card G.ConnectedComponent`. -/
theorem indepNum_eq_card_connectedComponent [Finite V] [Fintype G.ConnectedComponent]
    (hG : G.IsClusterGraph) : G.indepNum = Fintype.card G.ConnectedComponent :=
  (indepNum_eq_natCard_connectedComponent hG).trans Nat.card_eq_fintype_card

/-- In a finite cluster graph, `#G.edgeFinset = ∑ c : G.ConnectedComponent, (Nat.card c).choose 2`.
-/
theorem card_edgeFinset_eq_sum_choose_two [Finite V] [Fintype G.edgeSet]
    [Fintype G.ConnectedComponent] (hG : G.IsClusterGraph) :
    #G.edgeFinset = ∑ c : G.ConnectedComponent, (Nat.card c).choose 2 := by
  classical
  have := Fintype.ofFinite V
  have hcomp := isClusterGraph_iff_forall_connectedComponent.mp hG
  rw [edgeFinset_card, Fintype.card_eq_nat_card,
    Nat.card_congr G.edgeSetEquivSigmaConnectedComponent, Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have htop : c.toSimpleGraph = ⊤ := induce_eq_top.mpr (hcomp c)
  rw [htop, ← Fintype.card_eq_nat_card, ← edgeFinset_card,
    card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]

private lemma reachable_deleteIncidenceSet_iff {x u v : V} (hu : u ≠ x) (hv : v ≠ x)
    (hG : G.IsClusterGraph) :
    (G.deleteIncidenceSet x).Reachable u v ↔ G.Reachable u v := by
  refine ⟨fun h ↦ h.mono (G.deleteIncidenceSet_le x), fun h ↦ ?_⟩
  obtain rfl | huv := eq_or_ne u v
  · exact Reachable.rfl
  · exact (deleteIncidenceSet_adj.mpr
      ⟨(isClusterGraph_iff_forall_reachable.mp hG) h huv, hu, hv⟩).reachable

private lemma reachable_deleteIncidenceSet_self_iff (G : SimpleGraph V) {x v : V} :
    (G.deleteIncidenceSet x).Reachable x v ↔ x = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Reachable.rfl⟩
  by_contra hne
  obtain ⟨w, hw⟩ := h.nonempty_neighborSet_left hne
  exact (deleteIncidenceSet_adj.mp hw).2.1 rfl

/-- Isolating a non-isolated vertex in a finite cluster graph increases the number of connected
components by `1`. -/
theorem natCard_connectedComponent_deleteIncidenceSet [Finite V] (hG : G.IsClusterGraph)
    {x : V} (hx : ¬ G.IsIsolated x) :
    Nat.card (G.deleteIncidenceSet x).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  classical
  obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hx
  have hyne : y ≠ x := hxy.ne.symm
  let G' := G.deleteIncidenceSet x
  let toFun : G'.ConnectedComponent → Option G.ConnectedComponent :=
    Quot.lift (fun v ↦ if v = x then none else some (G.connectedComponentMk v)) (by
      intro u v huv
      by_cases hu : u = x
      · subst hu; obtain rfl := (reachable_deleteIncidenceSet_self_iff G).mp huv; rfl
      · have hv : v ≠ x := by
          intro h; subst h; exact hu ((reachable_deleteIncidenceSet_self_iff G).mp huv.symm).symm
        simp only [hu, hv, ite_false]
        exact congrArg some (ConnectedComponent.sound (huv.mono (G.deleteIncidenceSet_le x))))
  have toFun_mk : ∀ v : V,
      toFun (G'.connectedComponentMk v) = if v = x then none else some (G.connectedComponentMk v) :=
    fun _ ↦ rfl
  let invFun : Option G.ConnectedComponent → G'.ConnectedComponent
    | none => G'.connectedComponentMk x
    | some c => if c = G.connectedComponentMk x then G'.connectedComponentMk y
      else G'.connectedComponentMk (Classical.choose c.exists_rep)
  have e : G'.ConnectedComponent ≃ Option G.ConnectedComponent :=
    { toFun := toFun
      invFun := invFun
      left_inv := ConnectedComponent.ind fun v ↦ by
        rw [toFun_mk]
        split_ifs with hv
        · subst hv; rfl
        · dsimp only [invFun]
          split_ifs with hc
          · apply ConnectedComponent.sound
            rw [reachable_deleteIncidenceSet_iff hyne hv hG]
            exact hxy.symm.reachable.trans (ConnectedComponent.exact hc.symm)
          · let w := Classical.choose (G.connectedComponentMk v).exists_rep
            have hw : G.connectedComponentMk w = G.connectedComponentMk v :=
              Classical.choose_spec (G.connectedComponentMk v).exists_rep
            have hne : w ≠ x := fun h ↦ hc (by rw [← hw, h])
            apply ConnectedComponent.sound
            rw [reachable_deleteIncidenceSet_iff hne hv hG]
            exact ConnectedComponent.exact hw
      right_inv := by
        rintro (_ | c)
        · simp only [invFun, toFun_mk, ite_true]
        · dsimp only [invFun]
          split_ifs with hc
          · rw [toFun_mk]
            split_ifs with hy
            · exact absurd hy hyne
            · rw [hc]
              exact congrArg some (ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm)
          · let w := Classical.choose c.exists_rep
            have hw : G.connectedComponentMk w = c := Classical.choose_spec c.exists_rep
            have hne : w ≠ x := fun h ↦ hc (by rw [← hw, h])
            change toFun (G'.connectedComponentMk w) = some c
            rw [toFun_mk]; split_ifs
            · contradiction
            · exact congrArg some hw }
  rw [Nat.card_congr e]
  have := Fintype.ofFinite G.ConnectedComponent
  simp [Nat.card_eq_fintype_card]

/-- The complete graph on `Fin 3` is a cluster graph. -/
theorem isClusterGraph_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsClusterGraph :=
  isClusterGraph_top

/-- The 5-cycle `cycleGraph 5` is not a cluster graph. -/
theorem not_isClusterGraph_cycleGraph_five : ¬ (cycleGraph 5).IsClusterGraph := by
  rw [SimpleGraph.isClusterGraph_iff]
  intro h
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  exact absurd (h h01 h12 (by decide)) (by decide)

end ClusterGraph

/-! ### 2. Small/Large Component Decomposition and $K_t$-Free Subgraphs -/

section ClusterDecomposition

variable {V W : Type*}

/-- Vertex set of connected components of a finite graph `G` having size strictly less than `t`. -/
noncomputable def clusterSmallSet [Finite V] (G : SimpleGraph V) (t : ℕ) : Set V :=
  {v : V | @Fintype.card (G.connectedComponentMk v) (Fintype.ofFinite _) < t}

/-- Vertex set of connected components of a finite graph `G` having size at least `t`. -/
noncomputable def clusterLargeSet [Finite V] (G : SimpleGraph V) (t : ℕ) : Set V :=
  {v : V | t ≤ @Fintype.card (G.connectedComponentMk v) (Fintype.ofFinite _)}

/-- Definitional characterization of `clusterSmallSet` in terms of `Nat.card`. -/
theorem clusterSmallSet_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterSmallSet G t = {v : V | Nat.card (G.connectedComponentMk v) < t} := by
  ext v; simp [clusterSmallSet, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]

/-- Definitional characterization of `clusterLargeSet` in terms of `Nat.card`. -/
theorem clusterLargeSet_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterLargeSet G t = {v : V | t ≤ Nat.card (G.connectedComponentMk v)} := by
  ext v; simp [clusterLargeSet, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]

/-- Membership characterization for `clusterSmallSet`. -/
@[simp]
theorem mem_clusterSmallSet [Finite V] {G : SimpleGraph V} {t : ℕ} {v : V} :
    v ∈ clusterSmallSet G t ↔ Nat.card (G.connectedComponentMk v) < t := by
  simp [clusterSmallSet, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]

/-- Membership characterization for `clusterLargeSet`. -/
@[simp]
theorem mem_clusterLargeSet [Finite V] {G : SimpleGraph V} {t : ℕ} {v : V} :
    v ∈ clusterLargeSet G t ↔ t ≤ Nat.card (G.connectedComponentMk v) := by
  simp [clusterLargeSet, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]

/-- Subgraph $A_G$ induced on the union of connected components of `G` with `< t` vertices. -/
noncomputable def clusterSmallSubgraph [Finite V] (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph (clusterSmallSet G t) :=
  G.induce (clusterSmallSet G t)

/-- Subgraph $B_G$ induced on the union of connected components of `G` with `≥ t` vertices. -/
noncomputable def clusterLargeSubgraph [Finite V] (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph (clusterLargeSet G t) :=
  G.induce (clusterLargeSet G t)

/-- Definitional equality for `clusterSmallSubgraph`. -/
theorem clusterSmallSubgraph_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterSmallSubgraph G t = G.induce (clusterSmallSet G t) := by rfl

/-- Definitional equality for `clusterLargeSubgraph`. -/
theorem clusterLargeSubgraph_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterLargeSubgraph G t = G.induce (clusterLargeSet G t) := by rfl

/-- Canonical decomposition isomorphism $A_G \oplus_g B_G \simeq_g G$ splitting a finite graph `G`
into components of size `< t` and components of size `≥ t`. -/
noncomputable def clusterSmallLargeSumIso [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterSmallSubgraph G t ⊕g clusterLargeSubgraph G t ≃g G := by
  classical
  exact
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if h : Nat.card (G.connectedComponentMk v) < t then
          .inl ⟨v, mem_clusterSmallSet.mpr h⟩
        else
          .inr ⟨v, mem_clusterLargeSet.mpr (not_lt.mp h)⟩
      left_inv := fun
        | .inl v => by
          have hv : Nat.card (G.connectedComponentMk v.1) < t := mem_clusterSmallSet.mp v.2
          simp [hv]
        | .inr v => by
          have hv : ¬ Nat.card (G.connectedComponentMk v.1) < t :=
            not_lt.mpr (mem_clusterLargeSet.mp v.2)
          simp [hv]
      right_inv := fun v ↦ by
        dsimp
        split_ifs <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        rcases a with a | a <;> rcases b with b | b
        · rfl
        · refine ⟨fun hadj ↦ ?_, fun h ↦ (not_adj_sum_inl_inr a b h).elim⟩
          change G.Adj a.1 b.1 at hadj
          have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          have ha : Nat.card (G.connectedComponentMk a.1) < t := mem_clusterSmallSet.mp a.2
          have hb : t ≤ Nat.card (G.connectedComponentMk b.1) := mem_clusterLargeSet.mp b.2
          rw [hcomp] at ha
          exact absurd hb (not_le_of_gt ha)
        · refine ⟨fun hadj ↦ ?_, fun h ↦ (not_adj_sum_inl_inr b a h.symm).elim⟩
          change G.Adj a.1 b.1 at hadj
          have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          have ha : t ≤ Nat.card (G.connectedComponentMk a.1) := mem_clusterLargeSet.mp a.2
          have hb : Nat.card (G.connectedComponentMk b.1) < t := mem_clusterSmallSet.mp b.2
          rw [← hcomp] at hb
          exact absurd ha (not_le_of_gt hb)
        · rfl }

/-- Number of vertices of a finite graph `G` lying in connected components of size strictly less
than `t` ($|V(A_G)|$). -/
noncomputable def clusterSmallVertCount [Finite V] (G : SimpleGraph V) (t : ℕ) : ℕ :=
  @Fintype.card (clusterSmallSet G t) (Fintype.ofFinite _)

/-- Number of connected components of a finite graph `G` having size at least `t` ($c(B_G)$). -/
noncomputable def clusterLargeCompCount [Finite V] (G : SimpleGraph V) (t : ℕ) : ℕ :=
  @Fintype.card {c : G.ConnectedComponent // t ≤ @Fintype.card c (Fintype.ofFinite _)}
    (Fintype.ofFinite _)

/-- Characterization of `clusterSmallVertCount` in terms of `Nat.card`. -/
theorem clusterSmallVertCount_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterSmallVertCount G t = Nat.card {v : V // Nat.card (G.connectedComponentMk v) < t} := by
  rw [clusterSmallVertCount, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_clusterSmallSet)

/-- Characterization of `clusterLargeCompCount` in terms of `Nat.card`. -/
theorem clusterLargeCompCount_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    clusterLargeCompCount G t = Nat.card {c : G.ConnectedComponent // t ≤ Nat.card c} := by
  rw [clusterLargeCompCount, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by
    rw [← @Nat.card_eq_fintype_card c (Fintype.ofFinite _)])

/-- The vertex count of `clusterSmallSubgraph G t` equals `clusterSmallVertCount G t`. -/
theorem natCard_clusterSmallSet [Finite V] (G : SimpleGraph V) (t : ℕ) :
    Nat.card (clusterSmallSet G t) = clusterSmallVertCount G t := by
  rw [clusterSmallVertCount, @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]

/-- The number of connected components of `clusterLargeSubgraph G t` equals
`clusterLargeCompCount G t`. -/
theorem natCard_connectedComponent_clusterLargeSubgraph [Finite V] (G : SimpleGraph V) (t : ℕ) :
    Nat.card (clusterLargeSubgraph G t).ConnectedComponent = clusterLargeCompCount G t := by
  let L := clusterLargeSubgraph G t
  have hreach : ∀ u v : clusterLargeSet G t, L.Reachable u v ↔ G.Reachable u.1 v.1 := by
    intro u v
    refine ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce _).toHom⟩, fun ⟨p⟩ ↦ ?_⟩
    have hmem : ∀ w ∈ p.support, w ∈ clusterLargeSet G t := fun w hw ↦ by
      have hcomp : G.connectedComponentMk w = G.connectedComponentMk u.1 :=
        ConnectedComponent.sound (Walk.reachable_of_mem_support hw p.start_mem_support)
      rw [mem_clusterLargeSet, hcomp]
      exact mem_clusterLargeSet.mp u.2
    exact ⟨p.induce (clusterLargeSet G t) hmem⟩
  let toFun : L.ConnectedComponent → {c : G.ConnectedComponent // t ≤ Nat.card c} :=
    Quot.lift (fun u ↦ ⟨G.connectedComponentMk u.1, mem_clusterLargeSet.mp u.2⟩) (fun u v huv ↦
      Subtype.ext (ConnectedComponent.sound ((hreach u v).mp huv)))
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro d₁ d₂ heq
      obtain ⟨u, rfl⟩ := d₁.exists_rep
      obtain ⟨v, rfl⟩ := d₂.exists_rep
      exact ConnectedComponent.sound
        ((hreach u v).mpr (ConnectedComponent.exact (congrArg Subtype.val heq)))
    · intro ⟨c, hc⟩
      obtain ⟨v, hv⟩ := c.exists_rep
      have hv' : G.connectedComponentMk v = c := hv
      have hv_mem : v ∈ clusterLargeSet G t := by
        rw [mem_clusterLargeSet, hv']; exact hc
      exact ⟨L.connectedComponentMk ⟨v, hv_mem⟩, Subtype.ext hv'⟩
  rw [clusterLargeCompCount_def]
  exact Nat.card_congr (Equiv.ofBijective toFun hbij)

private lemma iso_natCard_connectedComponent {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    Nat.card (e.connectedComponentEquiv c) = Nat.card c :=
  (Nat.card_congr (ConnectedComponent.isoEquivSupp e c)).symm

/-- `clusterSmallVertCount` is invariant under graph isomorphisms. -/
theorem Iso.clusterSmallVertCount_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) : clusterSmallVertCount G t = clusterSmallVertCount H t := by
  have hcard : ∀ v : V,
      Nat.card (H.connectedComponentMk (e v)) = Nat.card (G.connectedComponentMk v) := fun v ↦
    iso_natCard_connectedComponent e (G.connectedComponentMk v)
  have hcard' : ∀ w : W,
      Nat.card (G.connectedComponentMk (e.symm w)) = Nat.card (H.connectedComponentMk w) := by
    intro w; simpa only [RelIso.apply_symm_apply] using (hcard (e.symm w)).symm
  rw [clusterSmallVertCount_def, clusterSmallVertCount_def]
  exact Nat.card_congr
    { toFun := fun v ↦ ⟨e v.1, (hcard v.1).symm ▸ v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, (hcard' w.1).symm ▸ w.2⟩
      left_inv := fun v ↦ Subtype.ext (e.left_inv v.1)
      right_inv := fun w ↦ Subtype.ext (e.right_inv w.1) }

/-- `clusterLargeCompCount` is invariant under graph isomorphisms. -/
theorem Iso.clusterLargeCompCount_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) : clusterLargeCompCount G t = clusterLargeCompCount H t := by
  rw [clusterLargeCompCount_def, clusterLargeCompCount_def]
  exact Nat.card_congr
    { toFun := fun c ↦ ⟨e.connectedComponentEquiv c.1,
        (iso_natCard_connectedComponent e c.1).symm ▸ c.2⟩
      invFun := fun d ↦ ⟨e.connectedComponentEquiv.symm d.1,
        (iso_natCard_connectedComponent e.symm d.1).symm ▸ d.2⟩
      left_inv := fun c ↦ Subtype.ext (e.connectedComponentEquiv.left_inv c.1)
      right_inv := fun d ↦ Subtype.ext (e.connectedComponentEquiv.right_inv d.1) }

private lemma reachable_deleteIncidenceSet_of_not_reachable {G : SimpleGraph V} {x u v : V}
    (hx : ¬ G.Reachable u x) :
    (G.deleteIncidenceSet x).Reachable u v ↔ G.Reachable u v := by
  refine ⟨fun h ↦ h.mono (G.deleteIncidenceSet_le x), fun ⟨p⟩ ↦ ⟨p.transfer _ fun e he ↦ ?_⟩⟩
  rw [edgeSet_deleteIncidenceSet]
  refine ⟨p.edges_subset_edgeSet he, fun hinc ↦ hx ?_⟩
  rcases e with ⟨a, b⟩
  rcases Sym2.mem_iff.mp hinc.2 with rfl | rfl
  · exact Walk.reachable_of_mem_support p.start_mem_support (p.fst_mem_support_of_mem_edges he)
  · exact Walk.reachable_of_mem_support p.start_mem_support (p.snd_mem_support_of_mem_edges he)

private lemma supp_deleteIncidenceSet_eq_of_not_reachable {G : SimpleGraph V} {x v : V}
    (hx : ¬ G.Reachable v x) :
    ((G.deleteIncidenceSet x).connectedComponentMk v).supp = (G.connectedComponentMk v).supp := by
  ext w
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  exact reachable_deleteIncidenceSet_of_not_reachable hx

/-- Deleting the edges incident to a vertex in a component of size `< t` preserves
`clusterSmallVertCount`. -/
theorem clusterSmallVertCount_deleteIncidenceSet [Finite V] (G : SimpleGraph V) {t : ℕ} {x : V}
    (hx : Nat.card (G.connectedComponentMk x) < t) :
    (clusterSmallVertCount (G.deleteIncidenceSet x)) t = clusterSmallVertCount G t := by
  classical
  have := Fintype.ofFinite V
  rw [clusterSmallVertCount_def, clusterSmallVertCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
  by_cases hreach : G.Reachable v x
  · have heq : G.connectedComponentMk v = G.connectedComponentMk x :=
      ConnectedComponent.sound hreach
    have hsub : ((G.deleteIncidenceSet x).connectedComponentMk v).supp ⊆
        (G.connectedComponentMk v).supp := fun _ hw ↦
      ConnectedComponent.sound ((ConnectedComponent.exact hw).mono (G.deleteIncidenceSet_le x))
    have hle : Nat.card ((G.deleteIncidenceSet x).connectedComponentMk v) ≤
        Nat.card (G.connectedComponentMk v) := by
      simpa only [← ConnectedComponent.ncard_supp] using Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [heq] at hle ⊢
    exact ⟨fun _ ↦ hx, fun _ ↦ hle.trans_lt hx⟩
  · have hsupp := supp_deleteIncidenceSet_eq_of_not_reachable hreach
    have hcard : Nat.card ((G.deleteIncidenceSet x).connectedComponentMk v) =
        Nat.card (G.connectedComponentMk v) := by
      simp only [← ConnectedComponent.ncard_supp, hsupp]
    rw [hcard]

/-- Deleting the edges incident to a vertex in a component of size `< t` preserves
`clusterLargeCompCount`. -/
theorem clusterLargeCompCount_deleteIncidenceSet [Finite V] (G : SimpleGraph V) {t : ℕ} {x : V}
    (hx : Nat.card (G.connectedComponentMk x) < t) :
    (clusterLargeCompCount (G.deleteIncidenceSet x)) t = clusterLargeCompCount G t := by
  classical
  have := Fintype.ofFinite V
  let G' := G.deleteIncidenceSet x
  let f : G'.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (G.deleteIncidenceSet_le x))
  have hnot_reach : ∀ {d : G'.ConnectedComponent}, t ≤ Nat.card d →
      ∀ v, G'.connectedComponentMk v = d → ¬ G.Reachable v x := by
    intro d hd v hv hreach
    rw [← hv] at hd
    have hsub : (G'.connectedComponentMk v).supp ⊆ (G.connectedComponentMk v).supp := fun _ hw ↦
      ConnectedComponent.sound ((ConnectedComponent.exact hw).mono (G.deleteIncidenceSet_le x))
    have hle : Nat.card (G'.connectedComponentMk v) ≤ Nat.card (G.connectedComponentMk v) := by
      simpa only [← ConnectedComponent.ncard_supp] using Set.ncard_le_ncard hsub (Set.toFinite _)
    have heq : G.connectedComponentMk v = G.connectedComponentMk x :=
      ConnectedComponent.sound hreach
    rw [heq] at hle
    exact absurd (hd.trans hle) (not_le_of_gt hx)
  rw [clusterLargeCompCount_def, clusterLargeCompCount_def]
  refine Nat.card_congr (Equiv.ofBijective (fun d ↦ ⟨f d.1, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨v, hv⟩ := d.1.exists_rep
    have hv' : G'.connectedComponentMk v = d.1 := hv
    have hsupp := supp_deleteIncidenceSet_eq_of_not_reachable (hnot_reach d.2 v hv')
    have hfm : f (G'.connectedComponentMk v) = G.connectedComponentMk v := rfl
    have hcard : Nat.card (f d.1) = Nat.card d.1 := by
      rw [← hv', hfm, ← ConnectedComponent.ncard_supp, ← ConnectedComponent.ncard_supp, hsupp]
    exact hcard ▸ d.2
  · intro d₁ d₂ heq
    obtain ⟨v₁, hv₁⟩ := d₁.1.exists_rep
    obtain ⟨v₂, hv₂⟩ := d₂.1.exists_rep
    have hv₁' : G'.connectedComponentMk v₁ = d₁.1 := hv₁
    have hv₂' : G'.connectedComponentMk v₂ = d₂.1 := hv₂
    have hnr₁ := hnot_reach d₁.2 v₁ hv₁'
    have hfeq : G.connectedComponentMk v₁ = G.connectedComponentMk v₂ := by
      have hf₁ : f (G'.connectedComponentMk v₁) = G.connectedComponentMk v₁ := rfl
      have hf₂ : f (G'.connectedComponentMk v₂) = G.connectedComponentMk v₂ := rfl
      simpa only [← hv₁', ← hv₂', hf₁, hf₂] using congrArg Subtype.val heq
    apply Subtype.ext; rw [← hv₁', ← hv₂']
    exact ConnectedComponent.sound
      ((reachable_deleteIncidenceSet_of_not_reachable hnr₁).mpr (ConnectedComponent.exact hfeq))
  · intro c
    obtain ⟨v, hv⟩ := c.1.exists_rep
    have hv' : G.connectedComponentMk v = c.1 := hv
    have hnr : ¬ G.Reachable v x := fun hreach ↦ absurd
      (c.2.trans_eq (congrArg (fun a : G.ConnectedComponent ↦ Nat.card a)
        (hv'.symm.trans (ConnectedComponent.sound hreach)))) (not_le_of_gt hx)
    have hsupp := supp_deleteIncidenceSet_eq_of_not_reachable hnr
    have hcard : Nat.card (G'.connectedComponentMk v) = Nat.card c.1 := by
      rw [← ConnectedComponent.ncard_supp, hsupp, ConnectedComponent.ncard_supp, hv']
    exact ⟨⟨G'.connectedComponentMk v, hcard.symm ▸ c.2⟩, Subtype.ext hv'⟩

private lemma sum_natCard_lt_eq_clusterSmallVertCount [Finite V]
    (G : SimpleGraph V) (t : ℕ) [Fintype G.ConnectedComponent]
    [DecidablePred (fun c : G.ConnectedComponent ↦ Nat.card c < t)] :
    ∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ Nat.card c < t), Nat.card c =
      clusterSmallVertCount G t := by
  classical
  have := Fintype.ofFinite V
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun v : V ↦ Nat.card (G.connectedComponentMk v) < t))
    (t := Finset.univ.filter (fun c : G.ConnectedComponent ↦ Nat.card c < t))
    (f := G.connectedComponentMk) (fun v hv ↦ by simpa using hv)
  rw [clusterSmallVertCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hfib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcard : Nat.card c = #{v : V | G.connectedComponentMk v = c} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hcard]; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨fun h ↦ ⟨h ▸ hc, h⟩, fun h ↦ h.2⟩

/-- In a finite cluster graph, any `t`-clique-free induced vertex subset has size at most
`(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t`. -/
theorem card_le_of_cliqueFree_induce [Finite V] {G : SimpleGraph V}
    (hG : G.IsClusterGraph) {t : ℕ} {s : Finset V}
    (hs : (G.induce (s : Set V)).CliqueFree t) :
    #s ≤ (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.ConnectedComponent
  have hcomp := isClusterGraph_iff_forall_connectedComponent.mp hG
  have hfib : #s = ∑ c : G.ConnectedComponent, #{v ∈ s | G.connectedComponentMk v = c} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset G.ConnectedComponent) (fun c ↦ t ≤ Nat.card c)]
  have hlarge : (∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ t ≤ Nat.card c),
      #{v ∈ s | G.connectedComponentMk v = c}) ≤ (t - 1) * clusterLargeCompCount G t := by
    have hterm : ∀ c : G.ConnectedComponent, #{v ∈ s | G.connectedComponentMk v = c} ≤ t - 1 := by
      intro c
      by_contra! hgt
      have hle : t ≤ #{v ∈ s | G.connectedComponentMk v = c} := by lia
      obtain ⟨kset, hksub, hkcard⟩ := Finset.exists_subset_card_eq hle
      have hksub_s : (kset : Set V) ⊆ s := fun v hv ↦ (Finset.mem_filter.mp (hksub hv)).1
      have hkcliq : G.IsClique kset :=
        (hcomp c).subset fun v hv ↦ (Finset.mem_filter.mp (hksub hv)).2
      exact (cliqueFree_induce_iff G (s : Set V) t).mp hs hksub_s ⟨hkcliq, hkcard⟩
    calc ∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ t ≤ Nat.card c),
          #{v ∈ s | G.connectedComponentMk v = c}
      _ ≤ ∑ _ ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ t ≤ Nat.card c), (t - 1) :=
          Finset.sum_le_sum fun c _ ↦ hterm c
      _ = (t - 1) * clusterLargeCompCount G t := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, clusterLargeCompCount_def,
            Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsmall : (∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ ¬ t ≤ Nat.card c),
      #{v ∈ s | G.connectedComponentMk v = c}) ≤ clusterSmallVertCount G t := by
    rw [← sum_natCard_lt_eq_clusterSmallVertCount G t]
    have hflt : Finset.univ.filter (fun c : G.ConnectedComponent ↦ ¬ t ≤ Nat.card c) =
        Finset.univ.filter (fun c : G.ConnectedComponent ↦ Nat.card c < t) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hflt]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hle : #{v ∈ s | G.connectedComponentMk v = c} ≤ #{v : V | G.connectedComponentMk v = c} :=
      Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
    have hcard : Nat.card c = #{v : V | G.connectedComponentMk v = c} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    exact hcard ▸ hle
  exact add_le_add hlarge hsmall

/-- In any finite graph with `1 ≤ t`, there exists an induced `t`-clique-free vertex subset of size
`(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t`. -/
theorem exists_cliqueFree_card_eq [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ∃ s : Finset V, (G.induce (s : Set V)).CliqueFree t ∧
      #s = (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.ConnectedComponent
  let compFin (c : G.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v : V ↦ G.connectedComponentMk v = c)
  have hcomp_card : ∀ c : G.ConnectedComponent, #(compFin c) = Nat.card c := fun c ↦ by
    simp only [compFin, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hchoose : ∀ c : G.ConnectedComponent,
      ∃ sub ⊆ compFin c, #sub = if t ≤ Nat.card c then t - 1 else Nat.card c := by
    intro c
    by_cases hc : t ≤ Nat.card c
    · obtain ⟨sub, hsub, hcard⟩ :=
        (compFin c).exists_subset_card_eq ((Nat.sub_le t 1).trans (hc.trans_eq (hcomp_card c).symm))
      exact ⟨sub, hsub, by split_ifs; exact hcard⟩
    · exact ⟨compFin c, Subset.rfl, by split_ifs; exact hcomp_card c⟩
  choose f hfsub hfcard using hchoose
  let s : Finset V := Finset.univ.biUnion f
  have hdisj : (Set.univ : Set G.ConnectedComponent).PairwiseDisjoint f := by
    intro c₁ _ c₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp (hfsub c₁ hv₁)).2.symm.trans
      (Finset.mem_filter.mp (hfsub c₂ hv₂)).2)
  have hcard_s : #s = (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t := by
    rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ hdisj (Set.mem_univ c₁) (Set.mem_univ c₂) hne)]
    simp_rw [hfcard, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset G.ConnectedComponent) (fun c ↦ t ≤ Nat.card c)]
    congr 1
    · calc ∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ t ≤ Nat.card c),
            (if t ≤ Nat.card c then t - 1 else Nat.card c)
        _ = ∑ _ ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ t ≤ Nat.card c), (t - 1) :=
            Finset.sum_congr rfl fun c hc ↦ by
              have hle : t ≤ Nat.card c := (Finset.mem_filter.mp hc).2; split_ifs; rfl
        _ = (t - 1) * clusterLargeCompCount G t := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, clusterLargeCompCount_def,
              Nat.card_eq_fintype_card, Fintype.card_subtype]
    · rw [← sum_natCard_lt_eq_clusterSmallVertCount G t]
      refine Finset.sum_congr (by ext c; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and, not_le]) fun c hc ↦ ?_
      have hlt : ¬ t ≤ Nat.card c := not_le.mpr (Finset.mem_filter.mp hc).2
      split_ifs; rfl
  refine ⟨s, (cliqueFree_induce_iff G (s : Set V) t).mpr fun K hKs hK ↦ ?_, hcard_s⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hK.card_eq.symm ▸ ht)
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have hK_sub_f : K ⊆ f c₀ := by
    intro v hv
    have hvc₀ : G.connectedComponentMk v = c₀ := by
      obtain rfl | hne := eq_or_ne v v₀
      · rfl
      · exact ConnectedComponent.connectedComponentMk_eq_of_adj (hK.isClique hv hv₀ hne)
    obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp (hKs hv)
    exact ((Finset.mem_filter.mp (hfsub c hvc)).2.symm.trans hvc₀) ▸ hvc
  have hle_t : t ≤ #(f c₀) := hK.card_eq ▸ Finset.card_le_card hK_sub_f
  rw [hfcard c₀] at hle_t
  split_ifs at hle_t with hc₀
  · lia
  · exact hc₀ hle_t

/-- In a finite cluster graph (`1 ≤ t`), the maximum vertex count of an induced `t`-clique-free
subgraph equals `(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t`. -/
theorem isGreatest_card_cliqueFree_induce [Finite V] {G : SimpleGraph V}
    (hG : G.IsClusterGraph) {t : ℕ} (ht : 1 ≤ t) :
    IsGreatest ((fun s : Finset V ↦ #s) '' {s : Finset V | (G.induce (s : Set V)).CliqueFree t})
      ((t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hcf, hcard⟩ := exists_cliqueFree_card_eq G ht
    exact ⟨s, hcf, hcard⟩
  · rintro _ ⟨s, hcf, rfl⟩
    exact card_le_of_cliqueFree_induce hG hcf

/-- A `Fintype` cluster graph (`1 ≤ t`, `1 ≤ k`, `Fintype.card V = n`) is an `(n, k, t)`-graph
if and only if `(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t ≤ k - 1`. -/
theorem isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le [Fintype V]
    {G : SimpleGraph V} (hG : G.IsClusterGraph) {n k t : ℕ} (hn : Fintype.card V = n)
    (ht : 1 ≤ t) (hk : 1 ≤ k) :
    IsNKTGraph G n k t ↔
      (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t ≤ k - 1 := by
  classical
  refine ⟨fun hNKT ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨s, hcf, hcard⟩ := exists_cliqueFree_card_eq G ht
    by_contra! hgt
    obtain ⟨s', hs's, hs'card⟩ := s.exists_subset_card_eq (by lia : k ≤ #s)
    obtain ⟨c, hcs', hc⟩ := (isNKTGraph_iff.mp hNKT).2 s' hs'card
    exact (cliqueFree_induce_iff G (s : Set V) t).mp hcf
      (Finset.coe_subset.mpr (hcs'.trans hs's)) hc
  · refine isNKTGraph_iff_induce_not_cliqueFree.mpr ⟨hn, fun s hs hcf ↦ ?_⟩
    have hbound := card_le_of_cliqueFree_induce hG hcf
    lia

/-- If a `Fintype` cluster graph is an `(n, k, t)`-graph (`1 ≤ t`, `1 ≤ k`), then
`(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t ≤ k - 1`. -/
theorem largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph [Fintype V]
    {G : SimpleGraph V} (hG : G.IsClusterGraph) {n k t : ℕ} (hNKT : IsNKTGraph G n k t)
    (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t ≤ k - 1 :=
  (isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le hG hNKT.card_eq ht hk).mp hNKT

/-- If a `Fintype` cluster graph is an `(n, k, t)`-graph (`1 ≤ t`, `1 ≤ k`) and is not an
`(n, k - 1, t)`-graph, then
`(t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t = k - 1`. -/
theorem largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred [Fintype V]
    {G : SimpleGraph V} (hG : G.IsClusterGraph) {n k t : ℕ} (hNKT : IsNKTGraph G n k t)
    (hnot : ¬ IsNKTGraph G n (k - 1) t) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (t - 1) * clusterLargeCompCount G t + clusterSmallVertCount G t = k - 1 := by
  refine le_antisymm (largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph hG hNKT ht hk) ?_
  rw [isNKTGraph_iff_induce_not_cliqueFree] at hnot
  push Not at hnot
  obtain ⟨s, hscard, hcf⟩ := hnot hNKT.card_eq
  exact hscard ▸ card_le_of_cliqueFree_induce hG hcf

end ClusterDecomposition

end Papers.arxiv_2210_08370
