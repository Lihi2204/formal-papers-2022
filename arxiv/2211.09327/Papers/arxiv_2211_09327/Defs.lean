module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.VertexEdgeDomination
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Floor

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Foundational Bounds for Vertex-Edge Dominant Edge Metric Dimension

This module defines the graph-theoretic invariants, auxiliary carriers, and foundational bounds
for `arXiv:2211.09327v1` under standard Lean axioms, built on canonical `SimpleGraph` carriers:
- **Vertex-edge domination**: `VEDominatesEdge`, `veDomNum` ($\gamma_{ve}$), `IsVEDomBasis`,
  characterization of $\gamma_{ve} = 1$, Peters' lower/upper bounds, and $\gamma_{ve} \le \gamma$.
- **Dominant metric dimension**: `IsDomMetricGenerator`, `domMetricDim` ($\gamma_{md}$),
  `IsDomMetricBasis`, and Brigham–Chartrand–Dutton–Zhang bounds.
- **Vertex-edge dominant edge metric dimension**: `IsVEDomEdgeGenerator`, `veDomEdgeMetricDim`
  ($\gamma_{emd}$), `IsVEDomEdgeBasis`, false-twin exclusion in $\gamma_{ve}$-bases, downward
  non-existence below a missing generator size, and $\max\{\gamma_{ve}, \beta_e\} \le \gamma_{emd}
  \le \gamma_{ve} + \beta_e$.
- **Fan graphs, tree bridges/legs, and introductory witness**: `fanGraph`, `treeBridgeRel` ($R_v$),
  `IsTreeLeg`, `legCount` ($l_v$), and `fig1Graph` ($\gamma_{emd} = 3$).

## Source correspondence

- Section 1: `max_metricDim_dominationNumber_le_domMetricDim`,
  `domMetricDim_le_metricDim_add_dominationNumber`.
- Section 2 (`\label{prelim}`): `IsDomMetricGenerator`, `domMetricDim`, `treeBridgeRel`,
  `legCount`, `VEDominatesEdge`, `veDomNum`, `veDomNum_eq_one_iff` (`\label{thm:propo1}`),
  `ceil_card_edgeFinset_div_maxDegree_sq_le_veDomNum` (`\label{thm:propo2}`),
  `veDomNum_le_rat_card_edgeFinset_sub` (`\label{thm:propo3}`), `veDomNum_le_dominationNumber`
  (`\label{prop0}`).
- Section 3 (`\label{sec3}`): `IsVEDomEdgeGenerator`, `veDomEdgeMetricDim`, `fanGraph`,
  `fig1Graph`, `isVEDomEdgeGenerator_fig1Graph_witness`, `edgeDist_fig1Graph_pendant`,
  `veDomEdgeMetricDim_fig1Graph`.
- Section 5 (`\label{sec5}`): `exists_isVEDomBasis_no_falseTwin`,
  `not_isVEDomEdgeGenerator_of_card_lt`, `max_veDomNum_edgeMetricDim_le_veDomEdgeMetricDim`,
  `veDomEdgeMetricDim_le_veDomNum_add_edgeMetricDim`.

## Formalization notes

In Table 1 (`\label{tab:MRS}`), edge $g = v_1 v_7$ has edge-distance vector $(0, 3, 2)$ to
$W = \{v_1, v_4, v_5\}$ rather than $(0, 3, 1)$ (`edgeDist_fig1Graph_pendant`); all eight codes
remain distinct and $\gamma_{emd}(\Gamma) = 3$ holds.
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

section SInfHelpers

variable {V W : Type*}

private lemma exists_finset_sInf [Finite V] {P : Set V → Prop} (huniv : P Set.univ) :
    ∃ S : Finset V, S.card = sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)} ∧
      P (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using huniv⟩

private lemma sInf_le_ncard {P : Set V → Prop} {S : Set V} (hfin : S.Finite) (hS : P S) :
    sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)} ≤ S.ncard := by
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact Nat.sInf_le ⟨hfin.toFinset, rfl, by rwa [hfin.coe_toFinset]⟩

private lemma iso_sInf_eq {P : Set V → Prop} {Q : Set W → Prop} (f : V ≃ W)
    (hiff : ∀ S : Set V, Q (f '' S) ↔ P S) :
    sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)} =
      sInf {k : ℕ | ∃ T : Finset W, T.card = k ∧ Q (T : Set W)} := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact (hiff S).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective, ?_⟩
    rw [Finset.coe_image, ← hiff, ← Set.image_comp]; simpa using hT

private lemma iso_basis_iff {P : Set V → Prop} {Q : Set W → Prop} (f : V ≃ W)
    (hiff : ∀ S : Set V, Q (f '' S) ↔ P S) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (S : Set V) :
    ((f '' S).Finite ∧ Q (f '' S) ∧ (f '' S).ncard = d₂) ↔ (S.Finite ∧ P S ∧ S.ncard = d₁) := by
  simp [Set.finite_image_iff f.injective.injOn, hiff,
    Set.ncard_image_of_injective S f.injective, hd]

end SInfHelpers

/-! ### 1. Vertex-Edge Domination and Peters–Lewis Bounds -/

section VEDomination

variable {V W : Type*}

/-- A vertex `w` vertex-edge dominates `e = s(x, y)` in `G` if at least one member of `e` belongs
to `G.closedNeighborSet w`. -/
abbrev VEDominatesEdge (G : SimpleGraph V) (w : V) (e : Sym2 V) : Prop :=
  G.VertexEdgeDominatesEdge w e

theorem veDominatesEdge_def (G : SimpleGraph V) (w : V) (e : Sym2 V) :
    VEDominatesEdge G w e ↔ ∃ u ∈ e, u ∈ G.closedNeighborSet w := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [VEDominatesEdge, vertexEdgeDominatesEdge_mk, vertexEdgeDominates_iff]
    simp only [Sym2.mem_iff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨x, Or.inl rfl, hx⟩) (fun hy ↦ ⟨y, Or.inr rfl, hy⟩),
      fun ⟨u, hu, hmem⟩ ↦ hu.elim (fun h ↦ Or.inl (h ▸ hmem)) (fun h ↦ Or.inr (h ▸ hmem))⟩

theorem veDominatesEdge_mk (G : SimpleGraph V) (w x y : V) :
    VEDominatesEdge G w s(x, y) ↔ (w = x ∨ w = y) ∨ (G.Adj w x ∨ G.Adj w y) := by
  rw [VEDominatesEdge, vertexEdgeDominatesEdge_mk, vertexEdgeDominates_iff,
    mem_closedNeighborSet, mem_closedNeighborSet]
  tauto

scoped grind_pattern veDominatesEdge_mk => VEDominatesEdge G w s(x, y)

/-- Scoped decidable instance for `VEDominatesEdge G w e`. -/
scoped instance instDecidableVEDominatesEdge [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) (e : Sym2 V) : Decidable (VEDominatesEdge G w e) :=
  decidable_of_iff
    (e.lift ⟨fun x y ↦ decide ((w = x ∨ w = y) ∨ (G.Adj w x ∨ G.Adj w y)),
      fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ = true) <| by
    induction e using Sym2.ind with | _ x y => rw [veDominatesEdge_mk]; simp

theorem veDominatesEdge_iff_edgeEDist_le_one (G : SimpleGraph V) (w : V) (e : Sym2 V) :
    VEDominatesEdge G w e ↔ G.edgeEDist w e ≤ 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [veDominatesEdge_mk, edgeEDist_mk, min_le_iff,
      edist_le_one_iff_adj_or_eq, edist_le_one_iff_adj_or_eq]; tauto

theorem veDominatesEdge_iff_edgeDist_le_one {G : SimpleGraph V} (hconn : G.Connected)
    (w : V) (e : Sym2 V) : VEDominatesEdge G w e ↔ G.edgeDist w e ≤ 1 := by
  rw [veDominatesEdge_iff_edgeEDist_le_one, ← hconn.coe_edgeDist_eq_edgeEDist, ← Nat.cast_one,
    Nat.cast_le]

theorem veDominatesEdge_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (w : V)
    (e : Sym2 V) : VEDominatesEdge H (f w) (e.map f) ↔ VEDominatesEdge G w e := by
  rw [veDominatesEdge_iff_edgeEDist_le_one, veDominatesEdge_iff_edgeEDist_le_one, f.edgeEDist_map]

theorem isIsolatingSet_iff_forall_edgeSet_veDominatesEdge (G : SimpleGraph V) (S : Set V) :
    G.IsIsolatingSet S ↔ ∀ e : G.edgeSet, ∃ w ∈ S, VEDominatesEdge G w e.1 := by
  rw [G.isIsolatingSet_iff_forall_mem_edgeSet S]
  simp only [Subtype.forall, veDominatesEdge_def,
    G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion, exists_prop]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨u, hue, w, hwS, huw⟩ ↦ ⟨w, hwS, u, hue, huw⟩,
    fun ⟨w, hwS, u, hue, huw⟩ ↦ ⟨u, hue, w, hwS, huw⟩⟩

theorem isIsolatingSet_iff_isVertexEdgeDominatingSet (G : SimpleGraph V) (S : Set V) :
    G.IsIsolatingSet S ↔ G.IsVertexEdgeDominatingSet S := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge, G.isVertexEdgeDominatingSet_iff_edgeSet]
  exact Subtype.forall

/-- The **vertex-edge domination number** $\gamma_{ve}(G)$ of a finite simple graph `G`. -/
noncomputable abbrev veDomNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.vertexEdgeDominationNumber

theorem veDomNum_def [Fintype V] (G : SimpleGraph V) :
    veDomNum G = sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsIsolatingSet (S : Set V)} := by
  rw [veDomNum, vertexEdgeDominationNumber_def]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, isIsolatingSet_iff_isVertexEdgeDominatingSet, and_comm]

/-- A vertex subset `S` is a **vertex-edge dominating basis** ($\gamma_{ve}$-set) of `G`. -/
def IsVEDomBasis [Fintype V] (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsIsolatingSet S ∧ S.ncard = veDomNum G
theorem isVEDomBasis_def [Fintype V] (G : SimpleGraph V) (S : Set V) :
    IsVEDomBasis G S ↔ S.Finite ∧ G.IsIsolatingSet S ∧ S.ncard = veDomNum G := Iff.rfl
@[grind =] theorem isVEDomBasis_iff [Fintype V] (G : SimpleGraph V) (S : Set V) :
    IsVEDomBasis G S ↔ S.Finite ∧ G.IsIsolatingSet S ∧ S.ncard = veDomNum G := Iff.rfl
theorem isVEDomBasis_coe_finset_iff [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    IsVEDomBasis G (S : Set V) ↔ G.IsIsolatingSet (S : Set V) ∧ S.card = veDomNum G := by
  simp [isVEDomBasis_def, S.finite_toSet]
theorem exists_finset_card_eq_veDomNum [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = veDomNum G ∧ G.IsIsolatingSet (S : Set V) := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
  exact ⟨S, hcard, (isIsolatingSet_iff_isVertexEdgeDominatingSet G _).mpr hS⟩
theorem exists_isVEDomBasis [Fintype V] (G : SimpleGraph V) : ∃ S : Set V, IsVEDomBasis G S :=
  let ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum G
  ⟨S, isVEDomBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩
theorem veDomNum_le_of_isIsolatingSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIsolatingSet (S : Set V)) : veDomNum G ≤ S.card :=
  G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
    ((isIsolatingSet_iff_isVertexEdgeDominatingSet G _).mp hS)
theorem veDomNum_le_ncard_of_isIsolatingSet [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hfin : S.Finite) (hS : G.IsIsolatingSet S) : veDomNum G ≤ S.ncard := by
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact veDomNum_le_of_isIsolatingSet (by rwa [hfin.coe_toFinset])
theorem veDomNum_le_card [Fintype V] (G : SimpleGraph V) : veDomNum G ≤ Fintype.card V :=
  G.vertexEdgeDominationNumber_le_card
theorem veDomNum_bot [Fintype V] : veDomNum (⊥ : SimpleGraph V) = 0 :=
  vertexEdgeDominationNumber_bot
theorem veDomNum_eq_zero_iff [Fintype V] (G : SimpleGraph V) : veDomNum G = 0 ↔ G = ⊥ :=
  G.vertexEdgeDominationNumber_eq_zero_iff
theorem one_le_veDomNum_of_ne_bot [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ≤ veDomNum G := (G.one_le_vertexEdgeDominationNumber_iff).mpr hG
theorem veDomNum_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : veDomNum G = veDomNum H :=
  e.vertexEdgeDominationNumber_eq
theorem isVEDomBasis_image_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} : IsVEDomBasis H (e '' S) ↔ IsVEDomBasis G S :=
  iso_basis_iff e.toEquiv (fun T ↦ e.isIsolatingSet_image_iff T) (veDomNum_iso e) S

private lemma neighborSet_nonempty_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) : (G.neighborSet v).Nonempty := by
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn v u
  exact ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne huv.symm)⟩

/-- Peters' characterization: on a finite nontrivial connected graph `G`, `veDomNum G = 1` iff
some vertex `x` lies within distance `2` of all vertices and `{y | G.dist x y = 2}` is
independent. -/
theorem veDomNum_eq_one_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) :
    veDomNum G = 1 ↔
      ∃ x : V, (∀ v : V, G.dist x v ≤ 2) ∧ G.IsIndepSet {y : V | G.dist x y = 2} := by
  constructor
  · intro h1
    obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum G
    rw [h1, Finset.card_eq_one] at hcard; obtain ⟨x, rfl⟩ := hcard
    simp only [Finset.coe_singleton] at hS
    have hdist2 := hS.isDistDominatingSet_two (neighborSet_nonempty_of_connected hconn)
    have hind := (G.isIsolatingSet_iff_isIndepSet_compl {x}).mp hS
    rw [G.setClosedNeighborSet_singleton] at hind
    have hsub : {y : V | G.dist x y = 2} ⊆ (G.closedNeighborSet x)ᶜ := fun y hy hmem ↦ by
      rw [Set.mem_ofPred_eq] at hy
      rcases (G.mem_closedNeighborSet x y).mp hmem with rfl | hadj
      · simp at hy
      · rw [dist_eq_one_iff_adj.mpr hadj] at hy; omega
    refine ⟨x, fun v ↦ ?_, fun a ha b hb hne ↦ hind (hsub ha) (hsub hb) hne⟩
    obtain ⟨u, hu, hle⟩ := hdist2 v; rw [Set.mem_singleton_iff.mp hu] at hle
    exact Nat.cast_le.mp (by rw [(hconn x v).coe_dist_eq_edist, edist_comm]; exact hle)
  · rintro ⟨x, hdist, hind⟩
    have hne_bot : G ≠ ⊥ := by
      obtain ⟨u, _, _⟩ := exists_pair_ne V
      obtain ⟨w, hwu⟩ := neighborSet_nonempty_of_connected hconn u
      exact fun hbot ↦ by rw [hbot] at hwu; exact hwu
    refine le_antisymm ?_ (one_le_veDomNum_of_ne_bot hne_bot)
    have hsub : (G.closedNeighborSet x)ᶜ ⊆ {y : V | G.dist x y = 2} := fun y hy ↦ by
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
      have hle := hdist y
      have hne0 : G.dist x y ≠ 0 := ((hconn x y).pos_dist_of_ne (Ne.symm hy.1)).ne'
      have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hy.2 (dist_eq_one_iff_adj.mp h1)
      rw [Set.mem_ofPred_eq]; omega
    have hiso : G.IsIsolatingSet (({x} : Finset V) : Set V) := by
      rw [Finset.coe_singleton, G.isIsolatingSet_iff_isIndepSet_compl,
        G.setClosedNeighborSet_singleton]
      exact fun a ha b hb hne ↦ hind (hsub ha) (hsub hb) hne
    exact (veDomNum_le_of_isIsolatingSet hiso).trans_eq (Finset.card_singleton x)

/-- Boundary counterexample to unguarded Proposition 3 (`\label{thm:propo1}`) at order `n = 1`:
`completeGraph (Fin 1)` is connected and its unique vertex satisfies the distance-`2` condition
vacuously, yet `veDomNum (completeGraph (Fin 1)) = 0 ≠ 1` (`[Nontrivial V]` is necessary). -/
theorem veDomNum_completeGraph_fin_one_ne_one :
    (completeGraph (Fin 1)).Connected ∧
      (∃ x : Fin 1, (∀ v : Fin 1, (completeGraph (Fin 1)).dist x v ≤ 2) ∧
        (completeGraph (Fin 1)).IsIndepSet {y : Fin 1 | (completeGraph (Fin 1)).dist x y = 2}) ∧
      veDomNum (completeGraph (Fin 1)) = 0 ∧
      veDomNum (completeGraph (Fin 1)) ≠ 1 := by
  have htop : (completeGraph (Fin 1)) = ⊥ := Subsingleton.elim _ _
  refine ⟨connected_top, ⟨0, fun v ↦ by rw [Subsingleton.elim v 0]; simp,
    fun a _ b _ hab ↦ (hab (Subsingleton.elim a b)).elim⟩, ?_⟩
  rw [htop, veDomNum_bot]
  decide

theorem filter_veDominatesEdge_eq_biUnion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    G.edgeFinset.filter (VEDominatesEdge G w) =
      (G.neighborFinset w).biUnion (fun u ↦ (G.neighborFinset u).image (fun v ↦ s(u, v))) := by
  ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_biUnion, mem_neighborFinset,
    Finset.mem_image]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, veDominatesEdge_mk]; refine ⟨?_, ?_⟩
    · rintro ⟨hxy, (rfl | rfl) | (hwx | hwy)⟩
      · exact ⟨y, hxy, w, hxy.symm, Sym2.eq_swap⟩
      · exact ⟨x, hxy.symm, w, hxy, rfl⟩
      · exact ⟨x, hwx, y, hxy, rfl⟩
      · exact ⟨y, hwy, x, hxy.symm, Sym2.eq_swap⟩
    · rintro ⟨u, hwu, v, huv, heq⟩
      have hadj : G.Adj x y := by
        have hmem : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv; rwa [heq, G.mem_edgeSet] at hmem
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inr (Or.inl hwu)⟩
      · exact ⟨hadj, Or.inr (Or.inr hwu)⟩

theorem card_veDominated_edges_le_degree_mul_maxDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (G.edgeFinset.filter (VEDominatesEdge G w)).card ≤ G.degree w * G.maxDegree := by
  rw [filter_veDominatesEdge_eq_biUnion]
  exact Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun u _ ↦
    Finset.card_image_le.trans (G.degree_le_maxDegree u)).trans_eq (by simp)

theorem card_veDominated_edges_le_maxDegree_sq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) :
    (G.edgeFinset.filter (VEDominatesEdge G w)).card ≤ G.maxDegree ^ 2 := by
  rw [sq]; exact (card_veDominated_edges_le_degree_mul_maxDegree G w).trans
    (Nat.mul_le_mul_right G.maxDegree (G.degree_le_maxDegree w))

theorem card_edgeFinset_le_veDomNum_mul_maxDegree_sq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ veDomNum G * G.maxDegree ^ 2 := by
  classical
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum G
  have hcov : G.edgeFinset ⊆ S.biUnion (fun w ↦ G.edgeFinset.filter (VEDominatesEdge G w)) := by
    intro e he; rw [mem_edgeFinset] at he
    obtain ⟨w, hwS, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge G S).mp hS ⟨e, he⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, hdom⟩⟩
  exact (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun w _ ↦ card_veDominated_edges_le_maxDegree_sq G w).trans_eq
      (by simp [hcard])

/-- Peters' ceiling lower bound: $\lceil m / \Delta(G)^2 \rceil \le \gamma_{ve}(G)$ when
$0 < \Delta(G)$. -/
theorem ceil_card_edgeFinset_div_maxDegree_sq_le_veDomNum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree) :
    Nat.ceil ((G.edgeFinset.card : ℚ) / (G.maxDegree : ℚ) ^ 2) ≤ veDomNum G := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast card_edgeFinset_le_veDomNum_mul_maxDegree_sq G

theorem nat_ceil_div_maxDegree_sq_le_veDomNum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree) :
    (G.edgeFinset.card + G.maxDegree ^ 2 - 1) / G.maxDegree ^ 2 ≤ veDomNum G := by
  have hmul : G.edgeFinset.card ≤ G.maxDegree ^ 2 * veDomNum G := by
    rw [Nat.mul_comm]; exact card_edgeFinset_le_veDomNum_mul_maxDegree_sq G
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos hΔ)]; omega

private lemma veDom_maxDegree_vertex_edge_count [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V} (hw : G.degree w = G.maxDegree) :
    2 * G.maxDegree + G.maxDegree * (G.minDegree - 1) ≤
      2 * (G.edgeFinset.filter (VEDominatesEdge G w)).card := by
  let E_inc : Finset (Sym2 V) := (G.neighborFinset w).image (fun u ↦ s(w, u))
  let E_adj : Finset (Sym2 V) :=
    (G.edgeFinset.filter (VEDominatesEdge G w)).filter (fun e ↦ w ∉ e)
  have hsub : E_inc ∪ E_adj ⊆ G.edgeFinset.filter (VEDominatesEdge G w) := by
    refine Finset.union_subset (fun e he ↦ ?_) (Finset.filter_subset _ _)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset w u).mp hu),
      (veDominatesEdge_mk G w w u).mpr (Or.inl (Or.inl rfl))⟩
  have hdisj : Disjoint E_inc E_adj := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he₁
    exact (Finset.mem_filter.mp he₂).2 (Sym2.mem_mk_left w u)
  have hcard_inc : E_inc.card = G.maxDegree := by
    rw [Finset.card_image_of_injOn]; · exact hw
    intro u₁ hu₁ u₂ _ heq
    have hadj₁ : G.Adj w u₁ := (G.mem_neighborFinset w u₁).mp (Finset.mem_coe.mp hu₁)
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h₂⟩
    · exact h
    · exact (G.loopless.irrefl w (h₂ ▸ hadj₁)).elim
  let P : Finset (Σ _ : V, V) :=
    (G.neighborFinset w).sigma (fun u ↦ (G.neighborFinset u).erase w)
  have hP_card : G.maxDegree * (G.minDegree - 1) ≤ P.card := by
    rw [Finset.card_sigma]
    have hconst : ∑ _u ∈ G.neighborFinset w, (G.minDegree - 1) =
        G.maxDegree * (G.minDegree - 1) := by simp [hw]
    rw [← hconst]; refine Finset.sum_le_sum fun u hu ↦ ?_
    have hmem : w ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hu).symm
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (G.minDegree_le_degree u) 1
  let φ : (Σ _ : V, V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hφ_maps : P.image φ ⊆ E_adj := fun e he ↦ by
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp he
    simp only [P, Finset.mem_sigma, mem_neighborFinset, Finset.mem_erase, ne_eq] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hp.2.2,
      (veDominatesEdge_mk G w u v).mpr (Or.inr (Or.inl hp.1))⟩, ?_⟩
    rw [Sym2.mem_iff]; push Not; exact ⟨hp.1.ne, Ne.symm hp.2.1⟩
  have hP_le : P.card ≤ 2 * (P.image φ).card := by
    rw [Finset.card_eq_sum_card_image φ P, Nat.mul_comm]
    have hconst : ∑ _e ∈ P.image φ, 2 = (P.image φ).card * 2 := by simp
    rw [← hconst]; refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨u₀, v₀⟩, _, rfl⟩ := Finset.mem_image.mp he
    refine (Finset.card_le_card (t := {⟨u₀, v₀⟩, ⟨v₀, u₀⟩}) fun ⟨_, _⟩ hab ↦ ?_).trans
      Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
    exact Sym2.eq_iff.mp (Finset.mem_filter.mp hab).2
  have hadj_le : P.card ≤ 2 * E_adj.card :=
    hP_le.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hφ_maps))
  have hunion : E_inc.card + E_adj.card ≤ (G.edgeFinset.filter (VEDominatesEdge G w)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  omega

theorem maxDegree_add_half_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree + G.maxDegree * (G.minDegree - 1) / 2 ≤ G.edgeFinset.card := by
  classical
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have hcnt := veDom_maxDegree_vertex_edge_count hw.symm
    have hle := Finset.card_filter_le G.edgeFinset (VEDominatesEdge G w); omega

theorem two_mul_veDomNum_le_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * veDomNum G + 2 * G.maxDegree + G.maxDegree * (G.minDegree - 1) ≤
      2 * G.edgeFinset.card + 2 := by
  classical
  by_cases hbot : G = ⊥
  · rw [(veDomNum_eq_zero_iff G).mpr hbot, G.maxDegree_eq_zero_iff.mpr hbot, zero_mul]; omega
  · have : Nonempty V := by
      by_contra hempty; rw [not_nonempty_iff] at hempty; exact hbot (Subsingleton.elim _ _)
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    let E_w := G.edgeFinset.filter (VEDominatesEdge G w)
    let E_rem := G.edgeFinset.filter (fun e ↦ ¬ VEDominatesEdge G w e)
    have hpart : E_w.card + E_rem.card = G.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hex_end : ∀ e : Sym2 V, ∃ x : V, x ∈ e := Sym2.ind fun x y ↦ ⟨x, Sym2.mem_mk_left x y⟩
    let pick : Sym2 V → V := fun e ↦ Classical.choose (hex_end e)
    let S : Finset V := insert w (E_rem.image pick)
    have hiso : G.IsIsolatingSet (S : Set V) := by
      rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]; rintro ⟨e, he⟩
      by_cases hdom : VEDominatesEdge G w e
      · exact ⟨w, Finset.mem_insert_self w _, hdom⟩
      · have hmem : e ∈ E_rem := Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, hdom⟩
        exact ⟨pick e, Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick hmem),
          (veDominatesEdge_def G (pick e) e).mpr
            ⟨pick e, Classical.choose_spec (hex_end e), G.self_mem_closedNeighborSet (pick e)⟩⟩
    have hve_le : veDomNum G ≤ E_rem.card + 1 := (veDomNum_le_of_isIsolatingSet hiso).trans <|
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have hcnt : 2 * G.maxDegree + G.maxDegree * (G.minDegree - 1) ≤ 2 * E_w.card :=
      veDom_maxDegree_vertex_edge_count hw.symm
    omega

/-- Peters' upper bound in `ℚ`:
$\gamma_{ve}(G) \le m - \Delta(G) - \Delta(G)(\delta(G) - 1)/2 + 1$. -/
theorem veDomNum_le_rat_card_edgeFinset_sub [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (veDomNum G : ℚ) ≤ (G.edgeFinset.card : ℚ) - G.maxDegree -
      (G.maxDegree : ℚ) * ((G.minDegree : ℚ) - 1) / 2 + 1 := by
  have h2 := two_mul_veDomNum_le_two_mul_card_edgeFinset G
  rcases Nat.eq_zero_or_pos G.minDegree with hδ | hδ
  · rw [hδ] at h2 ⊢
    simp only [Nat.zero_sub, mul_zero, add_zero, Nat.cast_zero, zero_sub, mul_neg_one] at h2 ⊢
    have hcast : (2 : ℚ) * veDomNum G + 2 * G.maxDegree ≤ 2 * G.edgeFinset.card + 2 := by
      exact_mod_cast h2
    have hΔ0 : (0 : ℚ) ≤ G.maxDegree := Nat.cast_nonneg _; linarith
  · have hcast : (2 : ℚ) * veDomNum G + 2 * G.maxDegree +
        (G.maxDegree : ℚ) * ((G.minDegree : ℚ) - 1) ≤ 2 * G.edgeFinset.card + 2 := by
      have hsub : ((G.minDegree - 1 : ℕ) : ℚ) = (G.minDegree : ℚ) - 1 := Nat.cast_sub hδ
      rw [← hsub]; exact_mod_cast h2
    linarith

theorem veDomNum_le_card_edgeFinset_sub [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    veDomNum G ≤ G.edgeFinset.card - G.maxDegree - G.maxDegree * (G.minDegree - 1) / 2 + 1 := by
  have := two_mul_veDomNum_le_two_mul_card_edgeFinset G
  have := maxDegree_add_half_le_card_edgeFinset G; omega

/-- Lewis's inequality: $\gamma_{ve}(G) \le \gamma(G)$ on any finite graph. -/
theorem veDomNum_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    veDomNum G ≤ G.dominationNumber :=
  G.vertexEdgeDominationNumber_le_dominationNumber

end VEDomination

/-! ### 2. Dominant Metric Dimension and Brigham Bounds -/

section DomMetricDim

variable {V W : Type*}

/-- A vertex subset `S` is a **dominant resolving set** (or **dominant metric generator**) of `G`
if `S` is simultaneously a dominating set and a metric generator of `G`. -/
def IsDomMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ G.IsMetricGenerator S
theorem isDomMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    IsDomMetricGenerator G S ↔ G.IsDominatingSet S ∧ G.IsMetricGenerator S := Iff.rfl
@[simp, grind =] theorem isDomMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    IsDomMetricGenerator G S ↔ G.IsDominatingSet S ∧ G.IsMetricGenerator S := Iff.rfl
theorem IsDomMetricGenerator.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsDomMetricGenerator G S) : G.IsDominatingSet S := hS.1
theorem IsDomMetricGenerator.isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : IsDomMetricGenerator G S) : G.IsMetricGenerator S := hS.2
theorem IsDomMetricGenerator.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsDomMetricGenerator G S) (hST : S ⊆ T) : IsDomMetricGenerator G T :=
  ⟨hS.1.mono hST, hS.2.mono hST⟩
theorem isDomMetricGenerator_univ (G : SimpleGraph V) : IsDomMetricGenerator G Set.univ :=
  ⟨G.isDominatingSet_univ, G.isMetricGenerator_univ⟩
theorem isDomMetricGenerator_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : IsDomMetricGenerator H (e '' S) ↔ IsDomMetricGenerator G S :=
  and_congr (e.isDominatingSet_image_iff S) e.isMetricGenerator_iff

/-- The **dominant metric dimension** $\gamma_{md}(G)$ of a simple graph `G`. -/
noncomputable def domMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsDomMetricGenerator G (S : Set V)}
theorem domMetricDim_def (G : SimpleGraph V) :
    domMetricDim G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsDomMetricGenerator G (S : Set V)} := rfl

/-- A vertex subset `S` is a **dominant metric basis** of `G`. -/
def IsDomMetricBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ IsDomMetricGenerator G S ∧ S.ncard = domMetricDim G
theorem isDomMetricBasis_def (G : SimpleGraph V) (S : Set V) :
    IsDomMetricBasis G S ↔ S.Finite ∧ IsDomMetricGenerator G S ∧ S.ncard = domMetricDim G :=
  Iff.rfl
@[grind =] theorem isDomMetricBasis_iff (G : SimpleGraph V) (S : Set V) :
    IsDomMetricBasis G S ↔ S.Finite ∧ IsDomMetricGenerator G S ∧ S.ncard = domMetricDim G :=
  Iff.rfl
theorem isDomMetricBasis_coe_finset_iff {G : SimpleGraph V} {S : Finset V} :
    IsDomMetricBasis G (S : Set V) ↔
      IsDomMetricGenerator G (S : Set V) ∧ S.card = domMetricDim G := by
  simp [isDomMetricBasis_def, S.finite_toSet, -isDomMetricGenerator_iff]
theorem exists_finset_card_eq_domMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = domMetricDim G ∧ IsDomMetricGenerator G (S : Set V) :=
  exists_finset_sInf (isDomMetricGenerator_univ G)
theorem exists_isDomMetricBasis [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsDomMetricBasis G S :=
  let ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim G
  ⟨S, isDomMetricBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩
theorem domMetricDim_le_of_isDomMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsDomMetricGenerator G (S : Set V)) : domMetricDim G ≤ S.card := Nat.sInf_le ⟨S, rfl, hS⟩
theorem domMetricDim_le_ncard_of_isDomMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hfin : S.Finite) (hS : IsDomMetricGenerator G S) : domMetricDim G ≤ S.ncard :=
  sInf_le_ncard hfin hS
theorem domMetricDim_le_card [Fintype V] (G : SimpleGraph V) : domMetricDim G ≤ Fintype.card V :=
  (domMetricDim_le_of_isDomMetricGenerator (S := Finset.univ)
    (by simpa [-isDomMetricGenerator_iff] using isDomMetricGenerator_univ G)).trans_eq
    Finset.card_univ
theorem domMetricDim_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    domMetricDim G = domMetricDim H :=
  iso_sInf_eq e.toEquiv (fun _ ↦ isDomMetricGenerator_image_iff e)
theorem isDomMetricBasis_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : IsDomMetricBasis H (e '' S) ↔ IsDomMetricBasis G S :=
  iso_basis_iff e.toEquiv (fun _ ↦ isDomMetricGenerator_image_iff e) (domMetricDim_iso e) S
theorem metricDim_le_domMetricDim [Finite V] (G : SimpleGraph V) :
    G.metricDim ≤ domMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim G
  exact (G.metricDim_le_of_isMetricGenerator hS.2).trans_eq hcard
theorem dominationNumber_le_domMetricDim [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ domMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim G
  exact (G.dominationNumber_le_of_isDominatingSet hS.1).trans_eq hcard

/-- Lower bound of Brigham, Chartrand, Dutton, and Zhang:
$\max\{\beta(G), \gamma(G)\} \le \gamma_{md}(G)$. -/
theorem max_metricDim_dominationNumber_le_domMetricDim [Fintype V] (G : SimpleGraph V) :
    max G.metricDim G.dominationNumber ≤ domMetricDim G :=
  max_le (metricDim_le_domMetricDim G) (dominationNumber_le_domMetricDim G)

/-- Upper bound of Brigham, Chartrand, Dutton, and Zhang:
$\gamma_{md}(G) \le \beta(G) + \gamma(G)$. -/
theorem domMetricDim_le_metricDim_add_dominationNumber [Fintype V] (G : SimpleGraph V) :
    domMetricDim G ≤ G.metricDim + G.dominationNumber := by
  classical
  obtain ⟨B, hBcard, hB⟩ := G.exists_finset_card_eq_metricDim
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hdom : IsDomMetricGenerator G ((B ∪ D : Finset V) : Set V) := by
    rw [Finset.coe_union]; exact ⟨hD.mono Set.subset_union_right, hB.mono Set.subset_union_left⟩
  exact (domMetricDim_le_of_isDomMetricGenerator hdom).trans
    ((Finset.card_union_le B D).trans_eq (by rw [hBcard, hDcard]))

end DomMetricDim

/-! ### 3. Vertex-Edge Dominant Edge Metric Dimension and General Lemmas -/

section VEDomEdgeMetricDim

variable {V W : Type*}

/-- A vertex subset `S` is a **vertex-edge dominant edge resolving set** (or **ve-dominant edge
generator**) of `G` if `S` is simultaneously an isolating set and an edge metric generator. -/
def IsVEDomEdgeGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIsolatingSet S ∧ G.IsEdgeMetricGenerator S
theorem isVEDomEdgeGenerator_def (G : SimpleGraph V) (S : Set V) :
    IsVEDomEdgeGenerator G S ↔ G.IsIsolatingSet S ∧ G.IsEdgeMetricGenerator S := Iff.rfl
@[simp, grind =] theorem isVEDomEdgeGenerator_iff (G : SimpleGraph V) (S : Set V) :
    IsVEDomEdgeGenerator G S ↔ G.IsIsolatingSet S ∧ G.IsEdgeMetricGenerator S := Iff.rfl
theorem isVEDomEdgeGenerator_iff_isVertexEdgeDominatingSet (G : SimpleGraph V) (S : Set V) :
    IsVEDomEdgeGenerator G S ↔ G.IsVertexEdgeDominatingSet S ∧ G.IsEdgeMetricGenerator S := by
  rw [isVEDomEdgeGenerator_iff, isIsolatingSet_iff_isVertexEdgeDominatingSet]
theorem IsVEDomEdgeGenerator.isIsolatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsVEDomEdgeGenerator G S) : G.IsIsolatingSet S := hS.1
theorem IsVEDomEdgeGenerator.isEdgeMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : IsVEDomEdgeGenerator G S) : G.IsEdgeMetricGenerator S := hS.2
theorem IsVEDomEdgeGenerator.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsVEDomEdgeGenerator G S) (hST : S ⊆ T) : IsVEDomEdgeGenerator G T :=
  ⟨hS.1.mono hST, hS.2.mono hST⟩
theorem isVEDomEdgeGenerator_univ (G : SimpleGraph V) : IsVEDomEdgeGenerator G Set.univ :=
  ⟨G.isIsolatingSet_univ, G.isEdgeMetricGenerator_univ⟩
theorem isVEDomEdgeGenerator_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : IsVEDomEdgeGenerator H (e '' S) ↔ IsVEDomEdgeGenerator G S :=
  and_congr (e.isIsolatingSet_image_iff S) e.isEdgeMetricGenerator_iff

/-- The **vertex-edge dominant edge metric dimension** $\gamma_{emd}(G)$ of a simple graph `G`. -/
noncomputable def veDomEdgeMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsVEDomEdgeGenerator G (S : Set V)}
theorem veDomEdgeMetricDim_def (G : SimpleGraph V) :
    veDomEdgeMetricDim G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsVEDomEdgeGenerator G (S : Set V)} := rfl

/-- A vertex subset `S` is a **vertex-edge dominant edge metric basis** of `G`. -/
def IsVEDomEdgeBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ IsVEDomEdgeGenerator G S ∧ S.ncard = veDomEdgeMetricDim G
theorem isVEDomEdgeBasis_def (G : SimpleGraph V) (S : Set V) :
    IsVEDomEdgeBasis G S ↔
      S.Finite ∧ IsVEDomEdgeGenerator G S ∧ S.ncard = veDomEdgeMetricDim G := Iff.rfl
@[grind =] theorem isVEDomEdgeBasis_iff (G : SimpleGraph V) (S : Set V) :
    IsVEDomEdgeBasis G S ↔
      S.Finite ∧ IsVEDomEdgeGenerator G S ∧ S.ncard = veDomEdgeMetricDim G := Iff.rfl
theorem isVEDomEdgeBasis_coe_finset_iff {G : SimpleGraph V} {S : Finset V} :
    IsVEDomEdgeBasis G (S : Set V) ↔
      IsVEDomEdgeGenerator G (S : Set V) ∧ S.card = veDomEdgeMetricDim G := by
  simp [isVEDomEdgeBasis_def, S.finite_toSet, -isVEDomEdgeGenerator_iff]
theorem exists_finset_card_eq_veDomEdgeMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = veDomEdgeMetricDim G ∧ IsVEDomEdgeGenerator G (S : Set V) :=
  exists_finset_sInf (isVEDomEdgeGenerator_univ G)
theorem exists_isVEDomEdgeBasis [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsVEDomEdgeBasis G S :=
  let ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim G
  ⟨S, isVEDomEdgeBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩
theorem veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsVEDomEdgeGenerator G (S : Set V)) : veDomEdgeMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩
theorem veDomEdgeMetricDim_le_ncard_of_isVEDomEdgeGenerator {G : SimpleGraph V} {S : Set V}
    (hfin : S.Finite) (hS : IsVEDomEdgeGenerator G S) : veDomEdgeMetricDim G ≤ S.ncard :=
  sInf_le_ncard hfin hS
theorem veDomEdgeMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    veDomEdgeMetricDim G ≤ Fintype.card V :=
  (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator (S := Finset.univ)
    (by simpa [-isVEDomEdgeGenerator_iff] using isVEDomEdgeGenerator_univ G)).trans_eq
    Finset.card_univ
theorem veDomEdgeMetricDim_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    veDomEdgeMetricDim G = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim G
    rw [h0, Finset.card_eq_zero] at hcard; subst hcard; simpa using hS.1
  · subst hbot; refine Nat.eq_zero_of_le_zero ?_
    have hgen : IsVEDomEdgeGenerator (⊥ : SimpleGraph V) ((∅ : Finset V) : Set V) :=
      ⟨by simp, fun e₁ _ _ ↦ False.elim (by simpa using e₁.2)⟩
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq Finset.card_empty
theorem veDomEdgeMetricDim_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    veDomEdgeMetricDim G = veDomEdgeMetricDim H :=
  iso_sInf_eq e.toEquiv (fun _ ↦ isVEDomEdgeGenerator_image_iff e)
theorem isVEDomEdgeBasis_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : IsVEDomEdgeBasis H (e '' S) ↔ IsVEDomEdgeBasis G S :=
  iso_basis_iff e.toEquiv (fun _ ↦ isVEDomEdgeGenerator_image_iff e) (veDomEdgeMetricDim_iso e) S

theorem isIsolatingSet_diff_singleton_of_isFalseTwin {G : SimpleGraph V} {T : Set V}
    (hT : G.IsIsolatingSet T) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (htwin : G.IsFalseTwin u v) :
    G.IsIsolatingSet (T \ {u}) := by
  have hv_mem : v ∈ T \ {u} := ⟨hv, htwin.ne.symm⟩
  have hshift : ∀ {a b : V}, G.Adj a b → a ∈ G.setClosedNeighborSet T →
      a ∈ G.setClosedNeighborSet (T \ {u}) ∨ b ∈ G.setClosedNeighborSet (T \ {u}) := by
    intro a b hab ha
    rcases (G.mem_setClosedNeighborSet T a).mp ha with haT | ⟨w, hwT, hwa⟩
    · by_cases hau : a = u
      · subst hau; have hvb : G.Adj v b := (Set.ext_iff.mp htwin.2 b).mp hab
        exact Or.inr ((G.mem_setClosedNeighborSet _ b).mpr (Or.inr ⟨v, hv_mem, hvb⟩))
      · exact Or.inl ((G.mem_setClosedNeighborSet _ a).mpr (Or.inl ⟨haT, hau⟩))
    · by_cases hwu : w = u
      · subst hwu; have hva : G.Adj v a := (Set.ext_iff.mp htwin.2 a).mp hwa
        exact Or.inl ((G.mem_setClosedNeighborSet _ a).mpr (Or.inr ⟨v, hv_mem, hva⟩))
      · exact Or.inl ((G.mem_setClosedNeighborSet _ a).mpr (Or.inr ⟨w, ⟨hwT, hwu⟩, hwa⟩))
  exact fun _ _ hxy ↦ (hT hxy).elim (hshift hxy) (fun hy ↦ (hshift hxy.symm hy).symm)

/-- No minimum vertex-edge dominating set contains a pair of false twin vertices. -/
theorem IsVEDomBasis.not_isFalseTwin [Fintype V] {G : SimpleGraph V} {T : Set V}
    (hT : IsVEDomBasis G T) {u v : V} (hu : u ∈ T) (hv : v ∈ T) : ¬ G.IsFalseTwin u v :=
  fun htwin ↦ by
    have hle := veDomNum_le_ncard_of_isIsolatingSet hT.1.sdiff
      (isIsolatingSet_diff_singleton_of_isFalseTwin hT.2.1 hu hv htwin)
    have hcard := (Set.ncard_sdiff_singleton_add_one hu hT.1).trans hT.2.2; omega

/-- Every finite graph admits a minimum vertex-edge dominating finset containing no pair of false
twin vertices. -/
theorem exists_isVEDomBasis_no_falseTwin [Fintype V] (G : SimpleGraph V) :
    ∃ T : Finset V, T.card = veDomNum G ∧ G.IsIsolatingSet (T : Set V) ∧
      ∀ u ∈ T, ∀ v ∈ T, ¬ G.IsFalseTwin u v := by
  obtain ⟨T, hcard, hT⟩ := exists_finset_card_eq_veDomNum G
  exact ⟨T, hcard, hT, fun u hu v hv ↦
    (isVEDomBasis_coe_finset_iff.mpr ⟨hT, hcard⟩).not_isFalseTwin hu hv⟩

/-- If `G` has no ve-dominant edge generator of cardinality `l ≤ Fintype.card V`, then no subset
`K` with `K.card < l` is a ve-dominant edge generator. -/
theorem not_isVEDomEdgeGenerator_of_card_lt [Fintype V] {G : SimpleGraph V} {l : ℕ}
    (hl : l ≤ Fintype.card V)
    (hno : ¬ ∃ S : Finset V, S.card = l ∧ IsVEDomEdgeGenerator G (S : Set V))
    {K : Finset V} (hK : K.card < l) : ¬ IsVEDomEdgeGenerator G (K : Set V) := by
  classical
  intro hgen
  obtain ⟨S, hKS, _, hScard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ K) hK.le
    (by simpa using hl)
  exact hno ⟨S, hScard, hgen.mono (Finset.coe_subset.mpr hKS)⟩

theorem veDomNum_le_veDomEdgeMetricDim [Fintype V] (G : SimpleGraph V) :
    veDomNum G ≤ veDomEdgeMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim G
  exact (veDomNum_le_of_isIsolatingSet hS.1).trans_eq hcard
theorem edgeMetricDim_le_veDomEdgeMetricDim [Finite V] (G : SimpleGraph V) :
    G.edgeMetricDim ≤ veDomEdgeMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim G
  exact (G.edgeMetricDim_le_of_isEdgeMetricGenerator hS.2).trans_eq hcard

/-- Lower bound $\max\{\gamma_{ve}(G), \beta_e(G)\} \le \gamma_{emd}(G)$ on any finite graph. -/
theorem max_veDomNum_edgeMetricDim_le_veDomEdgeMetricDim [Fintype V] (G : SimpleGraph V) :
    max (veDomNum G) G.edgeMetricDim ≤ veDomEdgeMetricDim G :=
  max_le (veDomNum_le_veDomEdgeMetricDim G) (edgeMetricDim_le_veDomEdgeMetricDim G)

/-- Upper bound $\gamma_{emd}(G) \le \gamma_{ve}(G) + \beta_e(G)$ on any finite graph. -/
theorem veDomEdgeMetricDim_le_veDomNum_add_edgeMetricDim [Fintype V] (G : SimpleGraph V) :
    veDomEdgeMetricDim G ≤ veDomNum G + G.edgeMetricDim := by
  classical
  obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_veDomNum G
  obtain ⟨A, hAcard, hA⟩ := G.exists_finset_card_eq_edgeMetricDim
  have hgen : IsVEDomEdgeGenerator G ((T ∪ A : Finset V) : Set V) := by
    rw [Finset.coe_union]; exact ⟨hT.mono Set.subset_union_left, hA.mono Set.subset_union_right⟩
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans
    ((Finset.card_union_le T A).trans_eq (by rw [hTcard, hAcard]))

end VEDomEdgeMetricDim

/-! ### 4. Fan Graphs -/

section FanGraph

/-- The **fan graph** `fanGraph n` ($F_{1,n}$) on `Option (Fin n)` (`n + 1` vertices): a central
hub `none` joined to every spine vertex `some i`, with spine vertices forming `pathGraph n`.

Note: `PaperLib.Combinatorics.SimpleGraph.FanGraph` defines `SimpleGraph.fanGraph` with the
identical `Option (Fin n)` representation, but publicly imports
`PaperLib.Combinatorics.VertexSpan.Metric` (defining `SimpleGraph.wheelGraph`), which collides
in the Lean kernel with `SimpleGraph.wheelGraph` from
`PaperLib.Combinatorics.FailedZeroForcing.Products` (imported for `SimpleGraph.corona`). -/
def fanGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some _ | some _, none => True
    | some i, some j => (pathGraph n).Adj i j
  symm.symm
    | none, none | none, some _ | some _, none => id
    | some _, some _ => (pathGraph n).adj_symm
  loopless.irrefl
    | none => id
    | some i => (pathGraph n).loopless.irrefl i

theorem fanGraph_def (n : ℕ) :
    (fanGraph n).Adj = fun x y ↦ match x, y with
      | none, none => False
      | none, some _ | some _, none => True
      | some i, some j => (pathGraph n).Adj i j := rfl
@[simp, grind .] theorem fanGraph_adj_none_some (n : ℕ) (i : Fin n) :
    (fanGraph n).Adj none (some i) := trivial
@[simp, grind .] theorem fanGraph_adj_some_none (n : ℕ) (i : Fin n) :
    (fanGraph n).Adj (some i) none := trivial
@[simp, grind =] theorem fanGraph_adj_some_some (n : ℕ) (i j : Fin n) :
    (fanGraph n).Adj (some i) (some j) ↔ (pathGraph n).Adj i j := Iff.rfl
theorem fanGraph_adj_none_none (n : ℕ) : ¬ (fanGraph n).Adj none none := id

instance instDecidableRelFanGraphAdj (n : ℕ) : DecidableRel (fanGraph n).Adj
  | none, none => isFalse id
  | none, some _ | some _, none => isTrue trivial
  | some i, some j => inferInstanceAs <| Decidable ((pathGraph n).Adj i j)

/-- Canonical induced graph embedding of the path spine `pathGraph n` into `fanGraph n`. -/
def fanGraphSpineEmbedding (n : ℕ) : pathGraph n ↪g fanGraph n :=
  ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩
@[simp] theorem fanGraphSpineEmbedding_apply (n : ℕ) (i : Fin n) :
    fanGraphSpineEmbedding n i = some i := rfl

theorem connected_fanGraph (n : ℕ) : (fanGraph n).Connected :=
  have hnone : ∀ x : Option (Fin n), (fanGraph n).Reachable x none
    | none => Reachable.refl none
    | some i => Adj.reachable (fanGraph_adj_some_none n i)
  ⟨fun x y ↦ (hnone x).trans (hnone y).symm⟩

theorem not_isIsolated_fanGraph {n : ℕ} (hn : 1 ≤ n) :
    ∀ x : Option (Fin n), ¬ (fanGraph n).IsIsolated x
  | none, h => h (some ⟨0, hn⟩) (fanGraph_adj_none_some n _)
  | some i, h => h none (fanGraph_adj_some_none n i)

end FanGraph

/-! ### 5. Tree Bridges and Legs -/

section TreeBridgesAndLegs

variable {V : Type*}

/-- Kelenc–Tratnik–Yero bridge relation $R_v$ relative to `v` in `G`: `e` and `f` are related if
some simple path in `G` contains both `e` and `f` without `v` as an internal vertex. -/
def treeBridgeRel (G : SimpleGraph V) (v : V) (e f : G.edgeSet) : Prop :=
  ∃ (a b : V) (p : G.Walk a b),
    p.IsPath ∧ e.1 ∈ p.edges ∧ f.1 ∈ p.edges ∧ v ∉ p.support.tail.dropLast
theorem treeBridgeRel_def (G : SimpleGraph V) (v : V) (e f : G.edgeSet) :
    treeBridgeRel G v e f ↔
      ∃ (a b : V) (p : G.Walk a b),
        p.IsPath ∧ e.1 ∈ p.edges ∧ f.1 ∈ p.edges ∧ v ∉ p.support.tail.dropLast := Iff.rfl

private lemma mem_walk_support_iff_dropLast {G : SimpleGraph V} {b x : V} :
    ∀ {c : V} (q : G.Walk c b), x ∈ q.support ↔ x ∈ q.support.dropLast ∨ x = b
  | _, Walk.nil => by simp
  | _, Walk.cons _ r => by simp [List.dropLast_cons_of_ne_nil r.support_ne_nil,
      mem_walk_support_iff_dropLast r, or_assoc]

private lemma notMem_tail_dropLast_iff {a b v : V} {G : SimpleGraph V} {p : G.Walk a b}
    (hp : p.IsPath) : v ∉ p.support.tail.dropLast ↔ (v ∈ p.support → v = a ∨ v = b) := by
  cases p with
  | nil => simp
  | @cons _ c _ _ q =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons, mem_walk_support_iff_dropLast q]
    have hnd := hp.support_nodup; rw [Walk.support_cons] at hnd
    refine ⟨fun hnot hmem ↦ hmem.elim Or.inl fun hq ↦ hq.elim (fun hv ↦ (hnot hv).elim) Or.inr,
      fun himp hv ↦ ?_⟩
    rcases himp (Or.inr (Or.inl hv)) with rfl | rfl
    · exact (List.nodup_cons.mp hnd).1 ((mem_walk_support_iff_dropLast q).mpr (Or.inl hv))
    · have hne : q.support ≠ [] := Walk.support_ne_nil q
      have hnd' : (q.support.dropLast ++ [q.support.getLast hne]).Nodup := by
        rw [List.dropLast_append_getLast hne]; exact (List.nodup_cons.mp hnd).2
      rw [Walk.getLast_support q, List.nodup_append] at hnd'
      exact hnd'.2.2 v hv v (by simp) rfl

theorem treeBridgeRel_iff_end_of_mem_support (G : SimpleGraph V) (v : V) (e f : G.edgeSet) :
    treeBridgeRel G v e f ↔
      ∃ (a b : V) (p : G.Walk a b),
        p.IsPath ∧ e.1 ∈ p.edges ∧ f.1 ∈ p.edges ∧ (v ∈ p.support → v = a ∨ v = b) := by
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun p ↦
    and_congr_right fun hp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      notMem_tail_dropLast_iff hp

theorem treeBridgeRel_refl (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    treeBridgeRel G v e e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeSet.mp hs
    exact ⟨x, y, Walk.cons hxy Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]),
      by simp, by simp, by simp⟩

theorem treeBridgeRel_symm {G : SimpleGraph V} {v : V} {e f : G.edgeSet}
    (h : treeBridgeRel G v e f) : treeBridgeRel G v f e :=
  let ⟨a, b, p, hp, he, hf, hv⟩ := h; ⟨a, b, p, hp, hf, he, hv⟩

/-- The set of bridge edge-classes of `G` relative to `v`. -/
def treeBridgeClasses (G : SimpleGraph V) (v : V) : Set (Set G.edgeSet) :=
  {C : Set G.edgeSet | ∃ e : G.edgeSet, C = {f : G.edgeSet | treeBridgeRel G v e f}}

/-- A bridge class `C` relative to `v` is a **leg at `v`** if `C ∈ treeBridgeClasses G v` and its
edges are the edge set of a simple path in `G`. -/
def IsTreeLeg (G : SimpleGraph V) (v : V) (C : Set G.edgeSet) : Prop :=
  C ∈ treeBridgeClasses G v ∧
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ C = {e : G.edgeSet | e.1 ∈ p.edges}

/-- The **number of legs** $l_v$ at a vertex `v` in `G`. -/
noncomputable def legCount (G : SimpleGraph V) (v : V) : ℕ :=
  {C : Set G.edgeSet | IsTreeLeg G v C}.ncard
theorem legCount_def (G : SimpleGraph V) (v : V) :
    legCount G v = {C : Set G.edgeSet | IsTreeLeg G v C}.ncard := rfl

/-- The edge subset of the branch at `v` in the direction of `u`: edges having an endpoint closer
to `u` than to `v`. -/
def treeBridgeEdges (G : SimpleGraph V) (v u : V) : Set G.edgeSet :=
  {e : G.edgeSet | ∃ w ∈ e.1, G.dist u w < G.dist v w}

private lemma isTree_length_eq_dist {G : SimpleGraph V} (hT : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a b
  exact Subtype.mk.inj ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩
    ⟨q, q.isPath_of_length_eq_dist hq⟩) ▸ hq

private lemma isTree_dist_lt_iff_mem_support {G : SimpleGraph V} (hT : G.IsTree) {v u w : V}
    (huv : G.Adj v u) {p : G.Walk v w} (hp : p.IsPath) :
    G.dist u w < G.dist v w ↔ u ∈ p.support := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · have hlen1 := isTree_length_eq_dist hT (hp.cons (u := u) (h := huv.symm) hnot)
    have hlen2 := isTree_length_eq_dist hT hp; simp only [Walk.length_cons] at hlen1; omega
  · have hsnd : u = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp huv hmem
    cases p with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hmem; exact (huv.ne hmem.symm).elim
    | cons _ _ =>
      simp only [Walk.snd_cons] at hsnd; subst hsnd
      have hlen1 := isTree_length_eq_dist hT hp
      have hlen2 := isTree_length_eq_dist hT hp.of_cons
      simp only [Walk.length_cons] at hlen1; omega

private lemma isTree_existsUnique_neighbor_dist_lt {G : SimpleGraph V} (hT : G.IsTree) {v w : V}
    (hwv : w ≠ v) : ∃! u : V, G.Adj v u ∧ G.dist u w < G.dist v w := by
  obtain ⟨p, hp, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 v w
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hwv.symm
  refine ⟨p.snd, ⟨p.adj_snd hnil, (isTree_dist_lt_iff_mem_support hT (p.adj_snd hnil) hp).mpr
    (List.mem_of_mem_tail (p.snd_mem_tail_support hnil))⟩, fun u ⟨huv, hlt⟩ ↦
    hT.isAcyclic.eq_snd_of_adj_start hp huv ((isTree_dist_lt_iff_mem_support hT huv hp).mp hlt)⟩

private lemma isTree_orient_edge {G : SimpleGraph V} (hT : G.IsTree) (v : V) (e : G.edgeSet) :
    ∃ (x y : V) (hxy : G.Adj x y) (px : G.Walk v x),
      e.1 = s(x, y) ∧ px.IsPath ∧ (px.concat hxy).IsPath := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeSet.mp hs
    obtain ⟨px, hpx, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 v x
    obtain ⟨py, hpy, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 v y
    by_cases hxsupp : x ∈ py.support
    · exact ⟨x, y, hxy, px, rfl, hpx, hT.isAcyclic.path_concat hpx hpy hxy hxsupp ▸ hpy⟩
    · have hysupp := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpx hpy hxy hxsupp
      exact ⟨y, x, hxy.symm, py, Sym2.eq_swap, hpy,
        hT.isAcyclic.path_concat hpy hpx hxy.symm hysupp ▸ hpx⟩

private lemma isTree_neighbor_const_of_concat {G : SimpleGraph V} (hT : G.IsTree) {v u x y : V}
    (huv : G.Adj v u) (hx : x ≠ v) (hxy : G.Adj x y) {px : G.Walk v x} (hpx : px.IsPath)
    (hpy : (px.concat hxy).IsPath) :
    (G.dist u x < G.dist v x) ↔ (G.dist u y < G.dist v y) := by
  rw [isTree_dist_lt_iff_mem_support hT huv hpx, isTree_dist_lt_iff_mem_support hT huv hpy,
    Walk.support_concat, List.mem_append, List.mem_singleton]
  refine ⟨Or.inl, fun h ↦ h.elim id fun huy ↦ ?_⟩; subst huy
  have heq : Walk.cons huv Walk.nil = px.concat hxy := Subtype.mk.inj <|
    (hT.isAcyclic.subsingleton_path v u).elim
      ⟨Walk.cons huv Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])⟩ ⟨_, hpy⟩
  have hlen : 1 = px.length + 1 := by simpa using congrArg Walk.length heq
  have h0 : px.length = 0 := by omega
  exact (hx (Walk.Nil.eq (Walk.length_eq_zero_iff.mp h0)).symm).elim

private lemma isTree_neighbor_const_of_adj {G : SimpleGraph V} (hT : G.IsTree) {v u x y : V}
    (huv : G.Adj v u) (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Adj x y) :
    (G.dist u x < G.dist v x) ↔ (G.dist u y < G.dist v y) := by
  obtain ⟨a, b, hab, pa, heq, hpa, hpb⟩ := isTree_orient_edge hT v ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isTree_neighbor_const_of_concat hT huv hx hab hpa hpb
  · exact (isTree_neighbor_const_of_concat hT huv hy hab hpa hpb).symm

private lemma isTree_neighbor_const_of_walk {G : SimpleGraph V} (hT : G.IsTree) {v u x y : V}
    (huv : G.Adj v u) (r : G.Walk x y) (hvr : v ∉ r.support) :
    (G.dist u x < G.dist v x) ↔ (G.dist u y < G.dist v y) := by
  induction r with
  | nil => exact Iff.rfl
  | @cons a c _ hadj r' ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hvr
    exact (isTree_neighbor_const_of_adj hT huv (Ne.symm hvr.1)
      (fun hcv ↦ hvr.2 (hcv ▸ Walk.start_mem_support r')) hadj).trans (ih hvr.2)

private lemma mem_treeBridgeEdges_orient {G : SimpleGraph V} (hT : G.IsTree) {v u x y : V}
    (huv : G.Adj v u) {e : G.edgeSet} {hxy : G.Adj x y} {px : G.Walk v x} (he_eq : e.1 = s(x, y))
    (hpx : px.IsPath) (hpy : (px.concat hxy).IsPath) :
    e ∈ treeBridgeEdges G v u ↔ G.dist u y < G.dist v y := by
  refine ⟨fun ⟨w, hwe, hwlt⟩ ↦ ?_, fun hy ↦ ⟨y, he_eq ▸ Sym2.mem_mk_right x y, hy⟩⟩
  have hwv : w ≠ v := fun h ↦ by subst h; simp at hwlt
  rcases Sym2.mem_iff.mp (he_eq ▸ hwe) with rfl | rfl
  · exact (isTree_neighbor_const_of_concat hT huv hwv hxy hpx hpy).mp hwlt
  · exact hwlt

private lemma isTree_exists_mem_treeBridgeEdges {G : SimpleGraph V} (hT : G.IsTree) (v : V)
    (e : G.edgeSet) : ∃ u ∈ G.neighborSet v, e ∈ treeBridgeEdges G v u := by
  obtain ⟨x, y, hxy, px, he_eq, _, hpy⟩ := isTree_orient_edge hT v e
  have hyv : y ≠ v := fun h ↦ by
    subst h; have hlen := congrArg Walk.length <| Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path y y).elim ⟨px.concat hxy, hpy⟩ ⟨Walk.nil, Walk.IsPath.nil⟩)
    simp at hlen
  obtain ⟨u, ⟨huv, hlt⟩, _⟩ := isTree_existsUnique_neighbor_dist_lt hT hyv
  exact ⟨u, huv, y, he_eq ▸ Sym2.mem_mk_right x y, hlt⟩

private lemma isTree_treeBridgeEdges_unique {G : SimpleGraph V} (hT : G.IsTree) {v u₁ u₂ : V}
    (hu₁ : u₁ ∈ G.neighborSet v) (hu₂ : u₂ ∈ G.neighborSet v) {e : G.edgeSet}
    (he₁ : e ∈ treeBridgeEdges G v u₁) (he₂ : e ∈ treeBridgeEdges G v u₂) : u₁ = u₂ := by
  obtain ⟨x, y, hxy, px, he_eq, hpx, hpy⟩ := isTree_orient_edge hT v e
  have hy₁ := (mem_treeBridgeEdges_orient hT hu₁ he_eq hpx hpy).mp he₁
  have hy₂ := (mem_treeBridgeEdges_orient hT hu₂ he_eq hpx hpy).mp he₂
  obtain ⟨_, _, huniq⟩ := isTree_existsUnique_neighbor_dist_lt hT
    (fun h : y = v ↦ by subst h; simp at hy₁)
  exact (huniq u₁ ⟨hu₁, hy₁⟩).trans (huniq u₂ ⟨hu₂, hy₂⟩).symm

private lemma isTree_all_edges_mem_bridge_of_cons {G : SimpleGraph V} (hT : G.IsTree)
    {v c b : V} (hadj : G.Adj v c) (q : G.Walk c b) (hq : (Walk.cons hadj q).IsPath)
    {g : G.edgeSet} (hg : g.1 ∈ (Walk.cons hadj q).edges) : g ∈ treeBridgeEdges G v c := by
  have hv_not_q : v ∉ q.support := (List.nodup_cons.mp hq.support_nodup).1
  have hcc : G.dist c c < G.dist v c := by simp [dist_eq_one_iff_adj.mpr hadj]
  rcases List.mem_cons.mp hg with hge | hgq
  · exact ⟨c, hge ▸ Sym2.mem_mk_right v c, hcc⟩
  · rcases g with ⟨s, _⟩; induction s using Sym2.ind with | _ x y =>
      have hx_mem : x ∈ q.support := Walk.fst_mem_support_of_mem_edges q hgq
      classical
      exact ⟨x, Sym2.mem_mk_left x y, (isTree_neighbor_const_of_walk hT hadj
        (q.takeUntil x hx_mem)
        (fun hv ↦ hv_not_q (Walk.support_takeUntil_subset_support q hx_mem hv))).mp hcc⟩

private lemma isTree_path_notMem_support_v {G : SimpleGraph V} (hT : G.IsTree) {v u w₁ w₂ : V}
    (hw₁ : G.dist u w₁ < G.dist v w₁) (hw₂ : G.dist u w₂ < G.dist v w₂)
    {r : G.Walk w₁ w₂} (hr : r.IsPath) : v ∉ r.support := by
  classical
  have havoid : ∀ {w : V}, G.dist u w < G.dist v w → ∀ {q : G.Walk u w},
      q.length = G.dist u w → v ∉ q.support := fun {w} hlt {q} hq hv ↦ by
    have hle := G.dist_le (q.dropUntil v hv)
    have hlen : (q.takeUntil v hv).length + (q.dropUntil v hv).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    omega
  obtain ⟨q₁, hq₁⟩ := hT.connected.exists_walk_length_eq_dist u w₁
  obtain ⟨q₂, hq₂⟩ := hT.connected.exists_walk_length_eq_dist u w₂
  let p := (q₁.reverse.append q₂).toPath
  rw [Subtype.mk.inj ((hT.isAcyclic.subsingleton_path w₁ w₂).elim ⟨r, hr⟩ p)]; intro hv
  rcases (Walk.mem_support_append_iff q₁.reverse q₂).mp
      (Walk.support_toPath_subset_support (q₁.reverse.append q₂) hv) with h1 | h2
  · rw [Walk.support_reverse, List.mem_reverse] at h1; exact havoid hw₁ hq₁ h1
  · exact havoid hw₂ hq₂ h2

private lemma isTree_both_mem_branch_of_ne_inc {G : SimpleGraph V} (hT : G.IsTree) {v u : V}
    (huv : G.Adj v u) {e : G.edgeSet} (he : e ∈ treeBridgeEdges G v u) (hne : e.1 ≠ s(v, u)) :
    ∀ z ∈ e.1, G.dist u z < G.dist v z := by
  obtain ⟨x, y, hxy, px, he_eq, hpx, hpy⟩ := isTree_orient_edge hT v e
  have hy_lt := (mem_treeBridgeEdges_orient hT huv he_eq hpx hpy).mp he
  have hxv : x ≠ v := by
    rintro rfl; rw [dist_eq_one_iff_adj.mpr hxy] at hy_lt
    have hu : u = y := (hT.connected u y).dist_eq_zero_iff.mp (by omega)
    exact hne (he_eq.trans (hu ▸ rfl))
  have hx_lt := (isTree_neighbor_const_of_concat hT huv hxv hxy hpx hpy).mpr hy_lt
  intro z hz; rcases Sym2.mem_iff.mp (he_eq ▸ hz) with rfl | rfl <;> assumption

private lemma isTree_bridgeRel_of_inc {G : SimpleGraph V} (hT : G.IsTree) {v u : V}
    (huv : G.Adj v u) {e f : G.edgeSet} (he : e.1 = s(v, u)) (hf : f ∈ treeBridgeEdges G v u) :
    treeBridgeRel G v e f := by
  obtain ⟨x, y, hxy, px, hf_eq, hpx, hpy⟩ := isTree_orient_edge hT v f
  let py := px.concat hxy
  have hy_lt := (mem_treeBridgeEdges_orient hT huv hf_eq hpx hpy).mp hf
  have hsnd : u = py.snd := hT.isAcyclic.eq_snd_of_adj_start hpy huv
    ((isTree_dist_lt_iff_mem_support hT huv hpy).mp hy_lt)
  have he_mem : e.1 ∈ py.edges := by
    rw [he, hsnd]; cases hpy_eq : py with
    | nil => have hlen := congrArg Walk.length hpy_eq; simp [py] at hlen
    | cons _ _ => simp
  exact (treeBridgeRel_iff_end_of_mem_support G v e f).mpr
    ⟨v, y, py, hpy, he_mem, by rw [hf_eq]; simp [py], fun _ ↦ Or.inl rfl⟩

private lemma isTree_extend_path_start {G : SimpleGraph V} (hT : G.IsTree) {v x₁ x₂ z : V}
    (hx : G.Adj x₁ x₂) (hx₂v : x₂ ≠ v) {r : G.Walk x₁ z} (hr : r.IsPath) (hvr : v ∉ r.support) :
    ∃ (a : V) (r' : G.Walk a z),
      r'.IsPath ∧ s(x₁, x₂) ∈ r'.edges ∧ r.edges ⊆ r'.edges ∧ v ∉ r'.support := by
  by_cases hx₂ : x₂ ∈ r.support
  · have hsnd : x₂ = r.snd := hT.isAcyclic.eq_snd_of_adj_start hr hx hx₂
    cases r with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hx₂; exact (hx.ne hx₂.symm).elim
    | cons _ _ => exact ⟨x₁, _, hr, by rw [hsnd]; simp, List.Subset.refl _, hvr⟩
  · exact ⟨x₂, Walk.cons hx.symm r, hr.cons hx₂, by simp [Sym2.eq_swap],
      List.subset_cons_self _ _, by simp [hx₂v.symm, hvr]⟩

/-- On any tree `G`, `treeBridgeRel G v e f` holds iff `e` and `f` lie in the same neighbor branch
`treeBridgeEdges G v u` for some `u ∈ G.neighborSet v`. -/
theorem isTree_treeBridgeRel_iff {G : SimpleGraph V} (hT : G.IsTree) (v : V)
    (e f : G.edgeSet) :
    treeBridgeRel G v e f ↔
      ∃ u ∈ G.neighborSet v, e ∈ treeBridgeEdges G v u ∧ f ∈ treeBridgeEdges G v u := by
  constructor
  · intro hrel
    obtain ⟨a, b, p, hp, he, hf, hvend⟩ :=
      (treeBridgeRel_iff_end_of_mem_support G v e f).mp hrel
    by_cases hv : v ∈ p.support
    · rcases hvend hv with rfl | rfl
      · cases p with
        | nil => simp at he
        | @cons _ c _ hadj q =>
          exact ⟨c, hadj, isTree_all_edges_mem_bridge_of_cons hT hadj q hp he,
            isTree_all_edges_mem_bridge_of_cons hT hadj q hp hf⟩
      · have hp_rev : p.reverse.IsPath := hp.reverse
        have he_rev : e.1 ∈ p.reverse.edges := by simpa using he
        have hf_rev : f.1 ∈ p.reverse.edges := by simpa using hf
        cases hr : p.reverse with
        | nil => rw [hr] at he_rev; simp at he_rev
        | @cons _ c _ hadj q =>
          rw [hr] at hp_rev he_rev hf_rev
          exact ⟨c, hadj, isTree_all_edges_mem_bridge_of_cons hT hadj q hp_rev he_rev,
            isTree_all_edges_mem_bridge_of_cons hT hadj q hp_rev hf_rev⟩
    · obtain ⟨u, hu, heu⟩ := isTree_exists_mem_treeBridgeEdges hT v e
      have ⟨w₁, hw₁e, hw₁lt⟩ := heu
      rcases e with ⟨se, _⟩; rcases f with ⟨sf, _⟩
      induction se using Sym2.ind with | _ x₁ x₂ => induction sf using Sym2.ind with | _ y₁ y₂ =>
        have hw₁p : w₁ ∈ p.support := (Sym2.mem_iff.mp hw₁e).elim
          (fun h ↦ h ▸ Walk.fst_mem_support_of_mem_edges p he)
          (fun h ↦ h ▸ Walk.snd_mem_support_of_mem_edges p he)
        have hy₁p : y₁ ∈ p.support := Walk.fst_mem_support_of_mem_edges p hf
        classical
        let r := (p.takeUntil w₁ hw₁p).reverse.append (p.takeUntil y₁ hy₁p)
        have hvr : v ∉ r.support := fun hmem ↦ by
          rcases (Walk.mem_support_append_iff (p.takeUntil w₁ hw₁p).reverse
            (p.takeUntil y₁ hy₁p)).mp hmem with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1
            exact hv (Walk.support_takeUntil_subset_support p hw₁p h1)
          · exact hv (Walk.support_takeUntil_subset_support p hy₁p h2)
        exact ⟨u, hu, heu, y₁, Sym2.mem_mk_left y₁ y₂,
          (isTree_neighbor_const_of_walk hT hu r hvr).mp hw₁lt⟩
  · rintro ⟨u, huv, he, hf⟩
    by_cases he_inc : e.1 = s(v, u)
    · exact isTree_bridgeRel_of_inc hT huv he_inc hf
    by_cases hf_inc : f.1 = s(v, u)
    · exact treeBridgeRel_symm (isTree_bridgeRel_of_inc hT huv hf_inc he)
    have he_all := isTree_both_mem_branch_of_ne_inc hT huv he he_inc
    have hf_all := isTree_both_mem_branch_of_ne_inc hT huv hf hf_inc
    rcases e with ⟨se, hse⟩; rcases f with ⟨sf, hsf⟩
    induction se using Sym2.ind with | _ x₁ x₂ => induction sf using Sym2.ind with | _ y₁ y₂ =>
      have hx : G.Adj x₁ x₂ := G.mem_edgeSet.mp hse
      have hy : G.Adj y₁ y₂ := G.mem_edgeSet.mp hsf
      obtain ⟨r₀, hr₀, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 x₁ y₁
      have hvr₀ := isTree_path_notMem_support_v hT
        (he_all x₁ (Sym2.mem_mk_left x₁ x₂)) (hf_all y₁ (Sym2.mem_mk_left y₁ y₂)) hr₀
      have hx₂v : x₂ ≠ v := fun h ↦ by
        have := he_all x₂ (Sym2.mem_mk_right x₁ x₂); subst h; simp at this
      have hy₂v : y₂ ≠ v := fun h ↦ by
        have := hf_all y₂ (Sym2.mem_mk_right y₁ y₂); subst h; simp at this
      obtain ⟨a, r₁, hr₁, he_r₁, _, hvr₁⟩ := isTree_extend_path_start hT hx hx₂v hr₀ hvr₀
      obtain ⟨b, r₂, hr₂, hf_r₂, hsub₂, hvr₂⟩ :=
        isTree_extend_path_start hT hy hy₂v hr₁.reverse (by simpa using hvr₁)
      exact (treeBridgeRel_iff_end_of_mem_support G v ⟨s(x₁, x₂), hse⟩ ⟨s(y₁, y₂), hsf⟩).mpr
        ⟨b, a, r₂, hr₂, hsub₂ (by simpa using he_r₁), hf_r₂, fun hv ↦ (hvr₂ hv).elim⟩

/-- On any tree `G`, `treeBridgeRel G v` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_treeBridgeRel_of_isTree {G : SimpleGraph V} (hT : G.IsTree) (v : V) :
    Equivalence (treeBridgeRel G v) where
  refl := treeBridgeRel_refl G v
  symm := treeBridgeRel_symm
  trans {e₁ e₂ e₃} h₁₂ h₂₃ := by
    obtain ⟨u₁, hu₁, he₁, he₂⟩ := (isTree_treeBridgeRel_iff hT v e₁ e₂).mp h₁₂
    obtain ⟨u₂, hu₂, he₂', he₃⟩ := (isTree_treeBridgeRel_iff hT v e₂ e₃).mp h₂₃
    exact (isTree_treeBridgeRel_iff hT v e₁ e₃).mpr
      ⟨u₁, hu₁, he₁, (isTree_treeBridgeEdges_unique hT hu₁ hu₂ he₂ he₂') ▸ he₃⟩

private lemma isTree_bridgeClass_eq {G : SimpleGraph V} (hT : G.IsTree) {v u : V}
    (huv : u ∈ G.neighborSet v) {e : G.edgeSet} (heu : e ∈ treeBridgeEdges G v u) :
    {f : G.edgeSet | treeBridgeRel G v e f} = treeBridgeEdges G v u := by
  ext f; rw [Set.mem_ofPred_eq, isTree_treeBridgeRel_iff hT v e f]
  exact ⟨fun ⟨u', huv', heu', hfu'⟩ ↦
    (isTree_treeBridgeEdges_unique hT huv' huv heu' heu) ▸ hfu', fun hf ↦ ⟨u, huv, heu, hf⟩⟩

private lemma isTree_treeBridgeClasses_eq_image {G : SimpleGraph V} (hT : G.IsTree) (v : V) :
    treeBridgeClasses G v = (treeBridgeEdges G v) '' G.neighborSet v := by
  ext C; simp only [treeBridgeClasses, Set.mem_ofPred_eq, Set.mem_image]; constructor
  · rintro ⟨e, rfl⟩; obtain ⟨u, huv, heu⟩ := isTree_exists_mem_treeBridgeEdges hT v e
    exact ⟨u, huv, (isTree_bridgeClass_eq hT huv heu).symm⟩
  · rintro ⟨u, huv, rfl⟩
    exact ⟨⟨s(v, u), G.mem_edgeSet.mpr huv⟩, (isTree_bridgeClass_eq hT huv
      ⟨u, Sym2.mem_mk_right v u, by simp [dist_eq_one_iff_adj.mpr huv]⟩).symm⟩

private lemma isTree_injOn_treeBridgeEdges {G : SimpleGraph V} (hT : G.IsTree) (v : V) :
    Set.InjOn (treeBridgeEdges G v) (G.neighborSet v) := fun u₁ hu₁ u₂ hu₂ heq ↦
  have he₁ : (⟨s(v, u₁), G.mem_edgeSet.mpr hu₁⟩ : G.edgeSet) ∈ treeBridgeEdges G v u₁ :=
    ⟨u₁, Sym2.mem_mk_right v u₁, by simp [dist_eq_one_iff_adj.mpr hu₁]⟩
  isTree_treeBridgeEdges_unique hT hu₁ hu₂ he₁ (heq ▸ he₁)

private lemma ncard_toSubgraph_neighborSet_le_two {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (w : V) : (p.toSubgraph.neighborSet w).ncard ≤ 2 := by
  cases p with
  | nil =>
    have hempty : (Walk.nil : G.Walk a a).toSubgraph.neighborSet w = ∅ := by ext; simp
    rw [hempty]; simp
  | @cons _ c _ hadj q =>
    have hnil : ¬ (Walk.cons hadj q).Nil := by simp
    by_cases hw : w ∈ (Walk.cons hadj q).support
    · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw; subst hi_eq
      by_cases hi0 : i = 0
      · subst hi0; rw [Walk.getVert_zero, hp.neighborSet_toSubgraph_startpoint hnil]; simp
      · by_cases hil : i = (Walk.cons hadj q).length
        · subst hil; rw [Walk.getVert_length, hp.neighborSet_toSubgraph_endpoint hnil]; simp
        · rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (lt_of_le_of_ne hi_le hil)]
    · have hempty : (Walk.cons hadj q).toSubgraph.neighborSet w = ∅ := by
        ext z; simp only [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges,
          Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hw (Walk.fst_mem_support_of_mem_edges _ hmem)
      rw [hempty]; simp

private lemma isTree_branch_isPath_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {v u : V} (huv : G.Adj v u) :
    (∃ (a b : V) (p : G.Walk a b),
        p.IsPath ∧ treeBridgeEdges G v u = {e : G.edgeSet | e.1 ∈ p.edges}) ↔
      ∀ w : V, G.dist u w < G.dist v w → G.degree w ≤ 2 := by
  classical
  constructor
  · rintro ⟨a, b, p, hp, hC⟩ w hw
    have hsub : G.neighborSet w ⊆ p.toSubgraph.neighborSet w := fun z hzw ↦ by
      have hmem : (⟨s(w, z), G.mem_edgeSet.mpr hzw⟩ : G.edgeSet) ∈ treeBridgeEdges G v u :=
        ⟨w, Sym2.mem_mk_left w z, hw⟩
      rw [hC, Set.mem_ofPred_eq] at hmem; exact Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
    rw [← G.ncard_neighborSet w]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_toSubgraph_neighborSet_le_two hp w)
  · intro hdeg
    let B : Finset V := Finset.univ.filter (fun w : V ↦ G.dist u w < G.dist v w)
    have huB : u ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, by simp [dist_eq_one_iff_adj.mpr huv]⟩
    obtain ⟨b, hbB, hbmax⟩ := Finset.exists_max_image B (G.dist v) ⟨u, huB⟩
    have hb_lt : G.dist u b < G.dist v b := (Finset.mem_filter.mp hbB).2
    obtain ⟨p, hp, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 v b
    have hu_supp : u ∈ p.support := (isTree_dist_lt_iff_mem_support hT huv hp).mp hb_lt
    have hall_supp : ∀ w ∈ B, w ∈ p.support := by
      by_contra hnot; push Not at hnot; obtain ⟨w₀, hw₀B, hw₀_not⟩ := hnot
      let B_bad : Finset V := B.filter (fun w ↦ w ∉ p.support)
      obtain ⟨w, hw_bad, hw_min⟩ := Finset.exists_min_image B_bad (G.dist v)
        ⟨w₀, Finset.mem_filter.mpr ⟨hw₀B, hw₀_not⟩⟩
      have hwB : w ∈ B := (Finset.mem_filter.mp hw_bad).1
      have hw_not : w ∉ p.support := (Finset.mem_filter.mp hw_bad).2
      have hw_lt : G.dist u w < G.dist v w := (Finset.mem_filter.mp hwB).2
      have hwu : w ≠ u := fun h ↦ hw_not (h ▸ hu_supp)
      obtain ⟨q, hq, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 v w
      have hu_q : u ∈ q.support := (isTree_dist_lt_iff_mem_support hT huv hq).mp hw_lt
      cases hqrev : q.reverse with
      | nil => simp at hw_lt
      | @cons _ z _ hwz r_rev =>
        let r : G.Walk v z := r_rev.reverse
        have hq_cat : q = r.concat hwz.symm := by
          rw [← Walk.reverse_reverse q, hqrev, Walk.reverse_cons, ← Walk.concat_eq_append]
        have hr : r.IsPath := (Walk.isPath_reverse_iff r_rev).mpr ((hqrev ▸ hq.reverse).of_cons)
        have hu_r : u ∈ r.support := by
          rw [hq_cat, Walk.support_concat, List.mem_append, List.mem_singleton] at hu_q
          exact hu_q.resolve_right hwu.symm
        have hz_lt : G.dist u z < G.dist v z :=
          (isTree_dist_lt_iff_mem_support hT huv hr).mpr hu_r
        have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_lt⟩
        have hlen_w : G.dist v w = G.dist v z + 1 := by
          rw [← isTree_length_eq_dist hT hq, ← isTree_length_eq_dist hT hr, hq_cat,
            Walk.length_concat]
        have hz_supp : z ∈ p.support := by
          by_contra hz_not; have := hw_min z (Finset.mem_filter.mpr ⟨hzB, hz_not⟩); omega
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
        have hi0 : i ≠ 0 := fun h0 ↦ by
          have hzv : v = z := by rw [← hi_eq, h0, Walk.getVert_zero]
          rw [← hzv] at hz_lt; simp at hz_lt
        have hilt : i < p.length := lt_of_le_of_ne hi_le fun hlen ↦ by
          have hzb : z = b := by rw [← hi_eq, hlen, Walk.getVert_length]
          rw [hzb] at hlen_w; have := hbmax w hwB; omega
        have hncard2 : (p.toSubgraph.neighborSet z).ncard = 2 :=
          hi_eq ▸ hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
        have hw_not_sub : w ∉ p.toSubgraph.neighborSet z := fun hmem ↦
          hw_not (Walk.snd_mem_support_of_mem_edges p (Walk.adj_toSubgraph_iff_mem_edges.mp hmem))
        have hins_sub : insert w (p.toSubgraph.neighborSet z) ⊆ G.neighborSet z := fun y hy ↦
          (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ hwz.symm) p.toSubgraph.adj_sub
        have hdeg3 : 3 ≤ G.degree z := by
          rw [← G.ncard_neighborSet z]
          have h3 : (insert w (p.toSubgraph.neighborSet z)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem hw_not_sub (Set.toFinite _), hncard2]
          exact h3 ▸ Set.ncard_le_ncard hins_sub (Set.toFinite _)
        have := hdeg z hz_lt; omega
    refine ⟨v, b, p, hp, Set.ext fun e ↦ ?_⟩
    change e ∈ treeBridgeEdges G v u ↔ e.1 ∈ p.edges; constructor
    · intro he
      obtain ⟨x, y, hxy, px₀, he_eq, hpx₀, hpy₀⟩ := isTree_orient_edge hT v e
      have hy_p : y ∈ p.support := hall_supp y (Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, (mem_treeBridgeEdges_orient hT huv he_eq hpx₀ hpy₀).mp he⟩)
      have heq_py : px₀.concat hxy = p.takeUntil y hy_p := Subtype.mk.inj <|
        (hT.isAcyclic.subsingleton_path v y).elim ⟨_, hpy₀⟩ ⟨_, hp.takeUntil hy_p⟩
      have hmem_py : e.1 ∈ (p.takeUntil y hy_p).edges := by rw [← heq_py, he_eq]; simp
      rw [← Walk.take_spec p hy_p, Walk.edges_append]; exact List.mem_append_left _ hmem_py
    · intro he_p
      have hsnd : u = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp huv hu_supp
      cases p with
      | nil => simp at hb_lt
      | @cons _ c _ hadj q =>
        simp only [Walk.snd_cons] at hsnd; subst hsnd
        exact isTree_all_edges_mem_bridge_of_cons hT hadj q hp he_p

/-- On any finite tree `G`, `legCount G v` ($l_v$) equals the number of neighbors
`u ∈ G.neighborFinset v` whose branch `{w | G.dist u w < G.dist v w}` contains only vertices of
degree at most `2` in `G`. -/
theorem legCount_eq_card_filter_neighborFinset_of_isTree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (v : V) :
    legCount G v =
      ((G.neighborFinset v).filter
        (fun u ↦ ∀ w : V, G.dist u w < G.dist v w → G.degree w ≤ 2)).card := by
  let L : Set V := {u ∈ G.neighborSet v | ∀ w : V, G.dist u w < G.dist v w → G.degree w ≤ 2}
  have himg : {C : Set G.edgeSet | IsTreeLeg G v C} = (treeBridgeEdges G v) '' L := by
    ext C; rw [Set.mem_ofPred_eq, IsTreeLeg, isTree_treeBridgeClasses_eq_image hT v]
    simp only [Set.mem_image, L]; constructor
    · rintro ⟨⟨u, huv, hC⟩, hpath⟩; subst hC
      exact ⟨u, ⟨huv, (isTree_branch_isPath_iff hT huv).mp hpath⟩, rfl⟩
    · rintro ⟨u, ⟨huv, hdeg⟩, hC⟩; subst hC
      exact ⟨⟨u, huv, rfl⟩, (isTree_branch_isPath_iff hT huv).mpr hdeg⟩
  have hinj : Set.InjOn (treeBridgeEdges G v) L :=
    (isTree_injOn_treeBridgeEdges hT v).mono (fun _ h ↦ h.1)
  rw [legCount_def, himg, hinj.ncard_image]
  have hcoe : (((G.neighborFinset v).filter
      (fun u ↦ ∀ w : V, G.dist u w < G.dist v w → G.degree w ≤ 2) : Finset V) : Set V) = L := by
    ext u; simp [L, mem_neighborFinset, mem_neighborSet]
  rw [← hcoe, Set.ncard_coe_finset]

end TreeBridgesAndLegs

/-! ### 6. Distance Specification Helper and Introductory 8-Vertex Graph -/

section IntroductoryExample

/-- Reusable finite-graph distance evaluator: if `d : V → V → ℕ` vanishes iff `u = v`, admits a
decreasing neighbor step whenever `0 < d u v`, and satisfies the 1-Lipschitz inequality along
edges of `G`, then `G` is connected (on `[Nonempty V]`) and `G.dist = d`. -/
theorem connected_and_dist_eq_of_spec {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (d : V → V → ℕ)
    (hzero : ∀ u v : V, d u v = 0 ↔ u = v)
    (hstep : ∀ u v : V, 0 < d u v → ∃ w : V, G.Adj u w ∧ d w v + 1 = d u v)
    (hlip : ∀ u w v : V, G.Adj u w → d u v ≤ d w v + 1) :
    G.Connected ∧ ∀ u v : V, G.dist u v = d u v := by
  have hex_walk : ∀ k : ℕ, ∀ u v : V, d u v = k → ∃ p : G.Walk u v, p.length = k := by
    intro k; induction k with
    | zero => intro u v h0; rw [(hzero u v).mp h0]; exact ⟨Walk.nil, rfl⟩
    | succ n ih =>
      intro u v _; obtain ⟨w, hadj, _⟩ := hstep u v (by omega)
      obtain ⟨p, hp⟩ := ih w v (by omega); exact ⟨Walk.cons hadj p, by simp [hp]⟩
  have hconn : G.Connected := ⟨fun u v ↦ let ⟨p, _⟩ := hex_walk (d u v) u v rfl; p.reachable⟩
  have hwalk_lb : ∀ {u v : V} (p : G.Walk u v), d u v ≤ p.length := by
    intro u v p; induction p with
    | nil => simp [(hzero _ _).mpr rfl]
    | @cons a w _ hadj q ih => exact (hlip a w _ hadj).trans (Nat.add_le_add_right ih 1)
  refine ⟨hconn, fun u v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hex_walk (d u v) u v rfl; exact (G.dist_le p).trans_eq hp
  · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u v; exact (hwalk_lb q).trans_eq hq

/-- The 8-vertex introductory graph $\Gamma$ (`Fin 8` indexing $v_1, \dots, v_8$):
a 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` together with pendant edges `0 - 6` and `3 - 7`. -/
def fig1Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (0, 6), (3, 7)] :
      List (Fin 8 × Fin 8)).any
      (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

private def fig1DistVec : Vector (Vector ℕ 8) 8 :=
  #v[#v[0, 1, 2, 3, 2, 1, 1, 4], #v[1, 0, 1, 2, 3, 2, 2, 3],
     #v[2, 1, 0, 1, 2, 3, 3, 2], #v[3, 2, 1, 0, 1, 2, 4, 1],
     #v[2, 3, 2, 1, 0, 1, 3, 2], #v[1, 2, 3, 2, 1, 0, 2, 3],
     #v[1, 2, 3, 4, 3, 2, 0, 5], #v[4, 3, 2, 1, 2, 3, 5, 0]]

private def fig1Dist (u v : Fin 8) : ℕ := (fig1DistVec.get u).get v

private lemma fig1Graph_connected_and_dist :
    fig1Graph.Connected ∧ ∀ u v : Fin 8, fig1Graph.dist u v = fig1Dist u v :=
  connected_and_dist_eq_of_spec fig1Dist (by decide) (by decide) (by decide)

theorem connected_fig1Graph : fig1Graph.Connected := fig1Graph_connected_and_dist.1

private def fig1EdgeDist (v : Fin 8) (e : Sym2 (Fin 8)) : ℕ :=
  e.lift ⟨fun x y ↦ min (fig1Dist v x) (fig1Dist v y), fun _ _ ↦ min_comm _ _⟩

private lemma fig1Graph_edgeDist_eq (v : Fin 8) (e : Sym2 (Fin 8)) :
    fig1Graph.edgeDist v e = fig1EdgeDist v e := by
  induction e using Sym2.ind with | _ x y => simp [fig1EdgeDist, fig1Graph_connected_and_dist.2]

private def fig1Edges : List (Sym2 (Fin 8)) :=
  [s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(0, 5), s(0, 6), s(3, 7)]

private lemma mem_fig1Graph_edgeSet_iff (e : Sym2 (Fin 8)) :
    e ∈ fig1Graph.edgeSet ↔ e ∈ fig1Edges := by
  induction e using Sym2.ind with
  | _ x y => change fig1Graph.Adj x y ↔ s(x, y) ∈ fig1Edges; revert x y; decide

private def fig1CheckList (L : List (Fin 8)) : Bool :=
  (fig1Edges.all fun e ↦ L.any fun w ↦ decide (VEDominatesEdge fig1Graph w e)) &&
    (fig1Edges.all fun e₁ ↦ fig1Edges.all fun e₂ ↦
      (e₁ == e₂) || L.any fun v ↦ fig1EdgeDist v e₁ != fig1EdgeDist v e₂)

private lemma isVEDomEdgeGenerator_fig1Graph_of_list_iff (L : List (Fin 8)) :
    IsVEDomEdgeGenerator fig1Graph {x : Fin 8 | x ∈ L} ↔ fig1CheckList L = true := by
  rw [isVEDomEdgeGenerator_def, isIsolatingSet_iff_forall_edgeSet_veDominatesEdge,
    connected_fig1Graph.isEdgeMetricGenerator_iff_dist]
  simp only [fig1CheckList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Subtype.forall,
    mem_fig1Graph_edgeSet_iff, Set.mem_ofPred_eq, fig1Graph_edgeDist_eq]
  refine and_congr Iff.rfl (forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦ ?_)
  refine ⟨fun h ↦ ?_, fun h hne ↦ h.resolve_left fun heq ↦ hne (Subtype.ext heq)⟩
  by_cases heq : e₁ = e₂
  · exact Or.inl heq
  · exact Or.inr (h fun hsub ↦ heq (congrArg Subtype.val hsub))

/-- The vertex set `{0, 3, 4}` (representing $\{v_1, v_4, v_5\}$) is a vertex-edge dominant edge
resolving set of `fig1Graph`. -/
theorem isVEDomEdgeGenerator_fig1Graph_witness :
    IsVEDomEdgeGenerator fig1Graph ({0, 3, 4} : Set (Fin 8)) := by
  have hset : ({0, 3, 4} : Set (Fin 8)) = {x : Fin 8 | x ∈ ([0, 3, 4] : List (Fin 8))} := by
    ext x; simp
  rw [hset, isVEDomEdgeGenerator_fig1Graph_of_list_iff]; decide

/-- On `fig1Graph`, the pendant edge `s(0, 6)` ($g = v_1 v_7$) has edge-distance vector `(0, 3, 2)`
with respect to `{0, 3, 4}` ($\{v_1, v_4, v_5\}$). -/
theorem edgeDist_fig1Graph_pendant :
    (fig1Graph.edgeDist 0 s(0, 6), fig1Graph.edgeDist 3 s(0, 6),
      fig1Graph.edgeDist 4 s(0, 6)) = (0, 3, 2) := by
  simp only [fig1Graph_edgeDist_eq]; decide

/-- The 8-vertex introductory graph `fig1Graph` has $\gamma_{emd}(\Gamma) = 3$. -/
theorem veDomEdgeMetricDim_fig1Graph : veDomEdgeMetricDim fig1Graph = 3 := by
  refine le_antisymm ?_ ?_
  · have hgen : IsVEDomEdgeGenerator fig1Graph (({0, 3, 4} : Finset (Fin 8)) : Set (Fin 8)) := by
      simpa [-isVEDomEdgeGenerator_iff] using isVEDomEdgeGenerator_fig1Graph_witness
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim fig1Graph
    by_contra hlt
    have hno2 : ¬ ∃ T : Finset (Fin 8),
        T.card = 2 ∧ IsVEDomEdgeGenerator fig1Graph (T : Set (Fin 8)) := by
      have hall : ∀ a b : Fin 8, fig1CheckList [a, b] = false := by decide
      rintro ⟨T, hTcard, hTgen⟩; obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hTcard
      have hset : (({a, b} : Finset (Fin 8)) : Set (Fin 8)) =
          {x : Fin 8 | x ∈ ([a, b] : List (Fin 8))} := by ext x; simp
      rw [hset, isVEDomEdgeGenerator_fig1Graph_of_list_iff, hall a b] at hTgen
      exact Bool.false_ne_true hTgen
    rcases Nat.lt_or_eq_of_le (show S.card ≤ 2 by omega) with hlt2 | heq2
    · exact not_isVEDomEdgeGenerator_of_card_lt (by decide : 2 ≤ Fintype.card (Fin 8)) hno2 hlt2 hS
    · exact hno2 ⟨S, heq2, hS⟩

end IntroductoryExample

end Papers.arxiv_2211_09327
