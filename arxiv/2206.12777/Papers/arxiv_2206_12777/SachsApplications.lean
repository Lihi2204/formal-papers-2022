module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Bipartite
public import Papers.arxiv_2206_12777.CospectralClasses
public import Papers.arxiv_2206_12777.SachsTheorem
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Trace

/-!
# Applications of the Sachs Coefficient Theorem

Applications of Theorem 2.1 to antispectrality and cospectrality of mixed
multigraphs relative to their underlying graphs, bridge orientation invariance, mixed forests, and
a non-bipartite antispectral witness on $C_3$, adapted from Section 2.2 (lines 246–307) of
Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of mixed multigraphs*
(`arXiv:2206.12777v1`).

## Main declarations

* `MixedMultigraph.areAntispectral_ofGraph_iff`: Theorem 2.3, characterizing when a mixed
  multigraph is antispectral to its underlying
  graph (`Even` cycles have weight `1` and `Odd` cycles have weight `-1`).
* `MixedMultigraph.areCospectral_ofGraph_iff`: Remark 2.4, characterizing when a mixed
  multigraph is cospectral with its underlying
  graph (`M.IsPositive`).
* `Papers.arxiv_2206_12777.MixedMultigraph.areCospectral_of_isBridge_edgeWeight_eq`,
  `MixedMultigraph.areCospectral_of_isBridge_change`: Corollary 2.5, spectrum invariance when
  changing the orientation of a bridge.
* `Papers.arxiv_2206_12777.MixedMultigraph.IsForest.areCospectral_of_underlyingGraph_eq`:
  Proposition 2.6, all mixed forests with the same underlying graph are cospectral.
* `Papers.arxiv_2206_12777.cycleThreeGraph_not_isBipartite`,
  `Papers.arxiv_2206_12777.cycleThreeThreeArc_areAntispectral_ofGraph`: non-bipartite $C_3$
  witness antispectral to its underlying graph.

## Source correspondence

* Section 2.2, Theorem 2.3 `\label{antisun0}` (lines 266–291):
  `MixedMultigraph.areAntispectral_ofGraph_iff`,
  `MixedMultigraph.ofGraph_areAntispectral_iff`.
* Section 2.2, Remark 2.4 `\label{cospecu}` (lines 294–296):
  `MixedMultigraph.areCospectral_ofGraph_iff`.
* Section 2.2, Corollary 2.5 `\label{cut}` (lines 298–302):
  `MixedMultigraph.areCospectral_of_isBridge_edgeWeight_eq`,
  `MixedMultigraph.areCospectral_of_isBridge_change`.
* Section 2.2, Proposition 2.6 `\label{for}` (lines 304–306):
  `MixedMultigraph.IsForest.areCospectral_of_underlyingGraph_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph Matrix

universe u v

namespace MixedMultigraph

section SachsAppsHelpers

variable {α : Type u} {β : Type v}

/-- Finiteness of `(ofGraph M.underlyingGraph).vertexSet` inherited from `M.vertexSet`. -/
scoped instance instFiniteOfGraphVertexSet (M : MixedMultigraph α β) [Finite M.vertexSet] :
    Finite (ofGraph M.underlyingGraph).vertexSet :=
  ((vertexSet_def (ofGraph M.underlyingGraph)).trans
    (congrArg Graph.vertexSet (ofGraph_underlyingGraph M.underlyingGraph))).symm ▸
    (M.vertexSet_def ▸ ‹Finite M.vertexSet›)

private lemma finite_ofGraph_edgeSet (M : MixedMultigraph α β) [Finite M.edgeSet] :
    Finite (ofGraph M.underlyingGraph).edgeSet :=
  ((edgeSet_def (ofGraph M.underlyingGraph)).trans
    (congrArg Graph.edgeSet (ofGraph_underlyingGraph M.underlyingGraph))).symm ▸
    (M.edgeSet_def ▸ ‹Finite M.edgeSet›)

private lemma order_ofGraph (M : MixedMultigraph α β) :
    (ofGraph M.underlyingGraph).order = M.order := by
  rw [order_def, order_def, vertexSet_def, vertexSet_def, ofGraph_underlyingGraph]

private lemma sachsSubgraphs_congr {G₁ G₂ : Graph α β} (hg : G₁ = G₂)
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)] (i : ℕ) :
    sachsSubgraphs G₁ i = sachsSubgraphs G₂ i := by
  subst hg; rfl

private lemma areCospectral_of_forall_charpolyCoeff_eq {M₁ M₂ : MixedMultigraph α β}
    [Finite M₁.vertexSet] [Finite M₂.vertexSet] (hord : M₁.order = M₂.order)
    (hcoeff : ∀ i ≤ M₁.order, M₁.charpolyCoeff i = M₂.charpolyCoeff i) :
    M₁.AreCospectral M₂ := by
  rw [areCospectral_iff_charpoly_eq, M₁.charpoly_eq_sum_charpolyCoeff,
    M₂.charpoly_eq_sum_charpolyCoeff, ← hord]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma exists_walk_sub_of_edges {G H : Graph α β} (hHG : H ≤ G) {u v : α}
    (p : G.Walk u v) (hp : ∀ ⦃e x y⦄, G.IsLink e x y → e ∈ p.edges → H.IsLink e x y) :
    ∃ q : H.Walk u v, q.mapLe hHG = p := by
  induction p with
  | nil => exact ⟨.nil, Graph.Walk.mapLe_nil hHG⟩
  | @cons x y z e h r ih =>
    have hH : H.IsLink e x y := hp h (by simp)
    obtain ⟨q, hq⟩ := ih fun f a b hl hf ↦ hp hl (by simp [hf])
    exact ⟨.cons e hH q, by rw [Graph.Walk.mapLe_cons, hq]⟩

private lemma cycleGraphValue_of_cycle_rules {M : MixedMultigraph α β}
    {C : Graph α β} (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C)
    (heven : ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v),
      c.IsCycle → c.length = V(C).ncard → Even c.length → M.walkWeight c = 1)
    (hodd : ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v),
      c.IsCycle → c.length = V(C).ncard → Odd c.length → M.walkWeight c = -1) :
    (Even V(C).ncard → M.cycleGraphValue C = 2) ∧
    (Odd V(C).ncard → M.cycleGraphValue C = -2) := by
  obtain ⟨v, _, p, hp, _, _, _, hlen, _⟩ := hC.exists_walk_isCycle
  have hq_cyc : (p.mapLe hCM).IsCycle := (Graph.Walk.isCycle_mapLe hCM p).mpr hp
  have hq_len : (p.mapLe hCM).length = V(C).ncard := by simpa using hlen
  rw [M.cycleGraphValue_eq_cycleValue hCM hC hp]
  exact ⟨fun hev ↦ (M.cycleValue_eq_two_iff_walkWeight _).mpr
      (heven (p.mapLe hCM) hq_cyc hq_len (hq_len ▸ hev)),
    fun hod ↦ (M.cycleValue_eq_neg_two_iff_walkWeight _).mpr
      (hodd (p.mapLe hCM) hq_cyc hq_len (hq_len ▸ hod))⟩

private lemma sachsWeight_eq_of_cycleGraphValue_parity {M : MixedMultigraph α β}
    {S : Graph α β} (hS : IsSachsSubgraph M.underlyingGraph S)
    (hcyc : ∀ C : S.ConnectedComponent, IsCycleGraph C.1 →
      (Even V(C.1).ncard → M.cycleGraphValue C.1 = 2) ∧
      (Odd V(C.1).ncard → M.cycleGraphValue C.1 = -2)) :
    (Even V(S).ncard → M.sachsWeight S = (ofGraph M.underlyingGraph).sachsWeight S) ∧
    (Odd V(S).ncard → M.sachsWeight S = -(ofGraph M.underlyingGraph).sachsWeight S) := by
  have := hS.finite_vertexSet.to_subtype
  let _instFC : Fintype S.ConnectedComponent := Fintype.ofFinite S.ConnectedComponent
  classical
  let cycles := Finset.univ.filter (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1)
  have hprod :
      ∏ C ∈ cycles, (M.cycleGraphValue C.1 : ℂ) =
        (-1 : ℂ) ^ (Finset.univ.filter
          (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard)).card *
          (2 : ℂ) ^ cycles.card := by
    have hfac : ∀ C ∈ cycles, (M.cycleGraphValue C.1 : ℂ) =
        (if Odd V(C.1).ncard then (-1 : ℂ) else 1) * (2 : ℂ) := by
      intro C hC
      have hC' := hcyc C (Finset.mem_filter.mp hC).2
      by_cases hod : Odd V(C.1).ncard
      · simp only [hod, ↓reduceIte, hC'.2 hod]; norm_num
      · simp only [hod, ↓reduceIte, hC'.1 (Nat.not_odd_iff_even.mp hod)]; norm_num
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    congr 2
    rw [Finset.filter_filter]
  have hswM : M.sachsWeight S =
      (-1 : ℂ) ^ S.componentCount *
        ((-1 : ℂ) ^ (Finset.univ.filter
          (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard)).card *
          (2 : ℂ) ^ cycles.card) := by
    rw [M.sachsWeight_eq_prod, hprod]
  have hswG : (ofGraph M.underlyingGraph).sachsWeight S =
      (-1 : ℂ) ^ S.componentCount * (2 : ℂ) ^ cycles.card :=
    sachsWeight_ofGraph M.underlyingGraph hS
  refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
  · have hev_c := even_card_oddCycles_of_even_order hS hev
    rw [hswM, hswG, hev_c.neg_one_pow, one_mul]
  · have hod_c := odd_card_oddCycles_of_odd_order hS hod
    rw [hswM, hswG, hod_c.neg_one_pow]; ring

private lemma sachsWeight_eq_of_cycleGraphValue_eq_two {M : MixedMultigraph α β}
    {S : Graph α β} (hS : IsSachsSubgraph M.underlyingGraph S)
    (hcyc : ∀ C : S.ConnectedComponent, IsCycleGraph C.1 → M.cycleGraphValue C.1 = 2) :
    M.sachsWeight S = (ofGraph M.underlyingGraph).sachsWeight S := by
  have := hS.finite_vertexSet.to_subtype
  let _instFC : Fintype S.ConnectedComponent := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [M.sachsWeight_eq_prod, sachsWeight_ofGraph M.underlyingGraph hS, ← Finset.prod_const]
  refine congrArg ((-1 : ℂ) ^ S.componentCount * ·) (Finset.prod_congr rfl fun C hC ↦ ?_)
  rw [hcyc C (Finset.mem_filter.mp hC).2]; norm_num

private lemma length_le_order_of_isCycle {M : MixedMultigraph α β} [Finite M.vertexSet]
    {v : α} {c : M.underlyingGraph.Walk v v} (hc : c.IsCycle) : c.length ≤ M.order := by
  classical
  have hpos : 0 < c.length := by have := isCycle_two_le_length hc; omega
  have hnd : c.support.tail.Nodup := ((Graph.Walk.isCycle_def _).mp hc).2.2
  have hlen : c.support.tail.length = c.length := by simp
  have hfinV : V(M.underlyingGraph).Finite := M.vertexSet_def ▸ Set.toFinite M.vertexSet
  have hsub : c.support.tail.toFinset ⊆ hfinV.toFinset := by
    intro x hx
    rw [hfinV.mem_toFinset]
    exact c.support_subset_vertexSet_of_pos hpos x
      (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
  have hle := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, hlen, ← Set.ncard_coe_finset, hfinV.coe_toFinset,
    ← M.vertexSet_def, ← M.order_def] at hle

private lemma walkGraph_isSachs_and_value {M : MixedMultigraph α β} {v : α}
    {c : M.underlyingGraph.Walk v v} (hc : c.IsCycle) :
    IsSachsSubgraph M.underlyingGraph (M.underlyingGraph.walkGraph c) ∧
      IsCycleGraph (M.underlyingGraph.walkGraph c) ∧
      V(M.underlyingGraph.walkGraph c).ncard = c.length ∧
      M.cycleGraphValue (M.underlyingGraph.walkGraph c) = M.cycleValue c := by
  let C := M.underlyingGraph.walkGraph c
  have hpos : 0 < c.length := by have := isCycle_two_le_length hc; omega
  have hCle : C ≤ M.underlyingGraph := Graph.Walk.walkGraph_le_of_pos c hpos
  have hCcyc : IsCycleGraph C := isCycleGraph_walkGraph hc
  obtain ⟨q, hq⟩ := exists_walk_sub_of_edges hCle c
    fun e a b h he ↦ (Graph.Walk.walkGraph_isLink c e a b).mpr ⟨h, he⟩
  have hqcyc : q.IsCycle := (Graph.Walk.isCycle_mapLe hCle q).mp (hq ▸ hc)
  have hord : V(C).ncard = c.length := by
    rw [← hCcyc.length_eq_ncard_vertexSet_of_isCycle hqcyc, ← hq, Graph.Walk.length_mapLe]
  have hval : M.cycleGraphValue C = M.cycleValue c := by
    rw [M.cycleGraphValue_eq_cycleValue hCle hCcyc hqcyc, hq]
  exact ⟨IsSachsSubgraph.of_isCycleGraph hCle hCcyc, hCcyc, hord, hval⟩

private lemma not_isCycleGraph_of_component_lt {S : Graph α β}
    (hlt : ∃ K : S.ConnectedComponent, IsCycleGraph K.1 ∧ V(K.1).ncard < V(S).ncard) :
    ¬ IsCycleGraph S := by
  intro hS
  obtain ⟨K, _, hKV⟩ := hlt
  rw [hS.connected.ext_of_isClosedSubgraph K.property.isClosedSubgraph K.property.nonempty] at hKV
  exact lt_irrefl _ hKV

private lemma even_ncard_of_all_isolatedEdges {S : Graph α β} (hV : V(S).Finite)
    (hall : ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1) : Even V(S).ncard := by
  have := hV.to_subtype
  let _instFC : Fintype S.ConnectedComponent := Fintype.ofFinite S.ConnectedComponent
  refine ⟨S.componentCount, ?_⟩
  rw [ncard_vertexSet_eq_sum_components S,
    Finset.sum_congr rfl fun K _ ↦ (hall K).ncard_vertexSet, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, mul_comm, Graph.componentCount_def, Nat.card_eq_fintype_card, two_mul]

end SachsAppsHelpers

/-! ### Antispectrality and Cospectrality with Underlying Graph -/

section AntispectralAndCospectral

variable {α : Type u} {β : Type v}

/-- Theorem 2.3: A finite mixed multigraph `M` is antispectral to its
underlying graph `ofGraph M.underlyingGraph` if and only if every even mixed cycle of `M` has
weight `1` and every odd mixed cycle of `M` has weight `-1`. -/
theorem areAntispectral_ofGraph_iff (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] :
    M.AreAntispectral (ofGraph M.underlyingGraph) ↔
      (∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → Even c.length →
        M.walkWeight c = 1) ∧
      (∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → Odd c.length →
        M.walkWeight c = -1) := by
  classical
  let _instFE : Finite (ofGraph M.underlyingGraph).edgeSet := finite_ofGraph_edgeSet M
  let _instFV : Finite V(M.underlyingGraph) := M.vertexSet_def ▸ ‹Finite M.vertexSet›
  let _instFEd : Finite E(M.underlyingGraph) := M.edgeSet_def ▸ ‹Finite M.edgeSet›
  let _instFVg : Finite V((ofGraph M.underlyingGraph).underlyingGraph) :=
    (ofGraph_underlyingGraph M.underlyingGraph).symm ▸ _instFV
  let _instFEg : Finite E((ofGraph M.underlyingGraph).underlyingGraph) :=
    (ofGraph_underlyingGraph M.underlyingGraph).symm ▸ _instFEd
  rw [areAntispectral_iff_charpolyCoeff_even_odd M (ofGraph M.underlyingGraph)
    (M.order_ofGraph).symm]
  constructor
  · intro ⟨hcoeff_ev, hcoeff_od⟩
    by_contra hbad
    have hbad_ex : ∃ n : ℕ, ∃ v : α, ∃ c : M.underlyingGraph.Walk v v,
        c.IsCycle ∧ c.length = n ∧
          ((Even c.length ∧ M.walkWeight c ≠ 1) ∨ (Odd c.length ∧ M.walkWeight c ≠ -1)) := by
      by_contra hnone
      push Not at hnone
      refine hbad ⟨fun v c hc hev ↦ ?_, fun v c hc hod ↦ ?_⟩
      · exact (hnone c.length v c hc rfl).1 hev
      · exact (hnone c.length v c hc rfl).2 hod
    let k := Nat.find hbad_ex
    obtain ⟨v₀, c₀, hc₀, hk_len, hc₀_bad⟩ := Nat.find_spec hbad_ex
    have hk_le : k ≤ M.order := by
      rw [show k = c₀.length from hk_len.symm]
      exact length_le_order_of_isCycle hc₀
    have hmin_ev : ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v),
        c.IsCycle → c.length < k → Even c.length → M.walkWeight c = 1 := by
      intro v c hc hlt hev
      by_contra hne
      exact Nat.find_min hbad_ex hlt ⟨v, c, hc, rfl, Or.inl ⟨hev, hne⟩⟩
    have hmin_od : ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v),
        c.IsCycle → c.length < k → Odd c.length → M.walkWeight c = -1 := by
      intro v c hc hlt hod
      by_contra hne
      exact Nat.find_min hbad_ex hlt ⟨v, c, hc, rfl, Or.inr ⟨hod, hne⟩⟩
    obtain ⟨hC₀_sachs, hC₀_cyc, hC₀_ord, hC₀_val⟩ := walkGraph_isSachs_and_value hc₀
    have hC₀_mem : M.underlyingGraph.walkGraph c₀ ∈ sachsSubgraphs M.underlyingGraph k :=
      mem_sachsSubgraphs.mpr ⟨hC₀_sachs, hC₀_ord.trans hk_len⟩
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · have hceq := (hcoeff_ev k hk_le hk_ev).symm
      rw [M.charpolyCoeff_eq_sum_sachsWeight k,
        (ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight k,
        sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) k] at hceq
      have hsum0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
          (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re = 0 := by
        have hsub0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
            (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact hceq
        have hre := congrArg Complex.re hsub0
        simpa using hre
      have hterm : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
          (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re =
            if IsCycleGraph S then 2 - M.cycleGraphValue S else 0 := by
        intro S hS
        obtain ⟨hS_sachs, hS_ord⟩ := mem_sachsSubgraphs.mp hS
        rcases hS_sachs.trichotomy with hall | hcyc | ⟨⟨K₀, hK₀⟩, hlt⟩
        · have hnot : ¬ IsCycleGraph S := fun hc ↦ hc.not_isIsolatedEdgeGraph
            (hall ⟨S, (Graph.connected_iff_isConnectedComponentOf_self (G := S)).mp hc.connected⟩)
          simp only [hnot, ↓reduceIte,
            (M.sachsWeight_of_all_isolatedEdges hS_sachs.finite_vertexSet hall).1,
            ((ofGraph M.underlyingGraph).sachsWeight_of_all_isolatedEdges
              hS_sachs.finite_vertexSet hall).1,
            sub_self, Complex.zero_re]
        · simp only [hcyc, ↓reduceIte, M.sachsWeight_of_isCycleGraph hcyc,
            (ofGraph M.underlyingGraph).sachsWeight_of_isCycleGraph hcyc,
            ofGraph_cycleGraphValue M.underlyingGraph hS_sachs.le hcyc,
            sub_eq_add_neg, add_comm]
          simp
        · have hnot := not_isCycleGraph_of_component_lt ⟨K₀, hK₀, hlt K₀ hK₀⟩
          have hpar := sachsWeight_eq_of_cycleGraphValue_parity hS_sachs fun K hKc ↦
            cycleGraphValue_of_cycle_rules (K.property.le.trans hS_sachs.le) hKc
              (fun _ _ hc hl hev ↦ hmin_ev _ hc (hl ▸ hS_ord ▸ hlt K hKc) hev)
              (fun _ _ hc hl hod ↦ hmin_od _ hc (hl ▸ hS_ord ▸ hlt K hKc) hod)
          simp only [hnot, ↓reduceIte, hpar.1 (hS_ord ▸ hk_ev), sub_self, Complex.zero_re]
      have hnn : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
          0 ≤ (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re := by
        intro S hS
        rw [hterm S hS]
        split_ifs with hcyc
        · exact sub_nonneg.mpr
            (M.cycleGraphValue_bounds (mem_sachsSubgraphs.mp hS).1.le hcyc).2
        · exact le_rfl
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
      have hC₀_zero := hsum0 _ hC₀_mem
      simp only [hterm _ hC₀_mem, hC₀_cyc, ↓reduceIte, hC₀_val] at hC₀_zero
      have hevc : Even c₀.length := hk_len ▸ hk_ev
      rcases hc₀_bad with ⟨_, hne1⟩ | ⟨hodc, _⟩
      · have hcv : M.cycleValue c₀ = 2 := by linarith
        exact hne1 ((M.cycleValue_eq_two_iff_walkWeight c₀).mp hcv)
      · exact (Nat.not_odd_iff_even.mpr hevc) hodc
    · have hcadd := congrArg (· + M.charpolyCoeff k) (hcoeff_od k hk_le hk_od)
      rw [neg_add_cancel] at hcadd
      rw [M.charpolyCoeff_eq_sum_sachsWeight k,
        (ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight k,
        sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) k] at hcadd
      have hsum0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
          (-(M.sachsWeight S + (ofGraph M.underlyingGraph).sachsWeight S).re) = 0 := by
        have hadd0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
            (-(M.sachsWeight S + (ofGraph M.underlyingGraph).sachsWeight S)) = 0 := by
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, add_comm, hcadd, neg_zero]
        have hre := congrArg Complex.re hadd0
        simpa using hre
      have hterm : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
          -(M.sachsWeight S + (ofGraph M.underlyingGraph).sachsWeight S).re =
            if IsCycleGraph S then 2 + M.cycleGraphValue S else 0 := by
        intro S hS
        obtain ⟨hS_sachs, hS_ord⟩ := mem_sachsSubgraphs.mp hS
        rcases hS_sachs.trichotomy with hall | hcyc | ⟨⟨K₀, hK₀⟩, hlt⟩
        · exact absurd (even_ncard_of_all_isolatedEdges hS_sachs.finite_vertexSet hall)
            (Nat.not_even_iff_odd.mpr (hS_ord ▸ hk_od))
        · simp only [hcyc, ↓reduceIte, M.sachsWeight_of_isCycleGraph hcyc,
            (ofGraph M.underlyingGraph).sachsWeight_of_isCycleGraph hcyc,
            ofGraph_cycleGraphValue M.underlyingGraph hS_sachs.le hcyc]
          simp
        · have hnot := not_isCycleGraph_of_component_lt ⟨K₀, hK₀, hlt K₀ hK₀⟩
          have hpar := sachsWeight_eq_of_cycleGraphValue_parity hS_sachs fun K hKc ↦
            cycleGraphValue_of_cycle_rules (K.property.le.trans hS_sachs.le) hKc
              (fun _ _ hc hl hev ↦ hmin_ev _ hc (hl ▸ hS_ord ▸ hlt K hKc) hev)
              (fun _ _ hc hl hod ↦ hmin_od _ hc (hl ▸ hS_ord ▸ hlt K hKc) hod)
          simp only [hnot, ↓reduceIte, hpar.2 (hS_ord ▸ hk_od), neg_add_cancel, Complex.zero_re,
            neg_zero]
      have hnn : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
          0 ≤ -(M.sachsWeight S + (ofGraph M.underlyingGraph).sachsWeight S).re := by
        intro S hS
        rw [hterm S hS]
        split_ifs with hcyc
        · have := (M.cycleGraphValue_bounds (mem_sachsSubgraphs.mp hS).1.le hcyc).1
          linarith
        · exact le_rfl
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
      have hC₀_zero := hsum0 _ hC₀_mem
      simp only [hterm _ hC₀_mem, hC₀_cyc, ↓reduceIte, hC₀_val] at hC₀_zero
      have hodc : Odd c₀.length := hk_len ▸ hk_od
      rcases hc₀_bad with ⟨hevc, _⟩ | ⟨_, hne1⟩
      · exact (Nat.not_even_iff_odd.mpr hodc) hevc
      · have hcv : M.cycleValue c₀ = -2 := by linarith
        exact hne1 ((M.cycleValue_eq_neg_two_iff_walkWeight c₀).mp hcv)
  · intro ⟨heven, hodd⟩
    have hsw : ∀ (j : ℕ) (S : Graph α β), S ∈ sachsSubgraphs M.underlyingGraph j →
        (Even j → M.sachsWeight S = (ofGraph M.underlyingGraph).sachsWeight S) ∧
        (Odd j → M.sachsWeight S = -(ofGraph M.underlyingGraph).sachsWeight S) := by
      intro j S hS
      obtain ⟨hS_sachs, hj_ord⟩ := mem_sachsSubgraphs.mp hS
      have hpar := sachsWeight_eq_of_cycleGraphValue_parity hS_sachs fun K hKc ↦
        cycleGraphValue_of_cycle_rules (K.property.le.trans hS_sachs.le) hKc
          (fun _ _ hc _ hev ↦ heven _ hc hev) (fun _ _ hc _ hod ↦ hodd _ hc hod)
      exact ⟨fun hev ↦ hpar.1 (hj_ord ▸ hev), fun hod ↦ hpar.2 (hj_ord ▸ hod)⟩
    refine ⟨fun j _ hev ↦ ?_, fun j _ hod ↦ ?_⟩
    · rw [(ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight j,
        M.charpolyCoeff_eq_sum_sachsWeight j,
        sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) j]
      exact Finset.sum_congr rfl fun S hS ↦ ((hsw j S hS).1 hev).symm
    · rw [(ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight j,
        M.charpolyCoeff_eq_sum_sachsWeight j,
        sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) j,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(hsw j S hS).2 hod, neg_neg]

/-- Symmetric phrasing of Theorem 2.3: `ofGraph M.underlyingGraph` is
antispectral to `M` iff every even cycle of `M` has weight `1` and every odd cycle has weight
`-1`. -/
theorem ofGraph_areAntispectral_iff (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] :
    (ofGraph M.underlyingGraph).AreAntispectral M ↔
      (∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → Even c.length →
        M.walkWeight c = 1) ∧
      (∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → Odd c.length →
        M.walkWeight c = -1) :=
  ⟨fun h ↦ (M.areAntispectral_ofGraph_iff).mp h.symm,
    fun h ↦ ((M.areAntispectral_ofGraph_iff).mpr h).symm⟩

/-- Remark 2.4: A finite mixed multigraph `M` is cospectral with its
underlying graph `ofGraph M.underlyingGraph` if and only if every mixed cycle of `M` has weight
`1` (equivalently `M.IsPositive`). -/
theorem areCospectral_ofGraph_iff (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] :
    M.AreCospectral (ofGraph M.underlyingGraph) ↔ M.IsPositive := by
  classical
  let _instFE : Finite (ofGraph M.underlyingGraph).edgeSet := finite_ofGraph_edgeSet M
  let _instFV : Finite V(M.underlyingGraph) := M.vertexSet_def ▸ ‹Finite M.vertexSet›
  let _instFEd : Finite E(M.underlyingGraph) := M.edgeSet_def ▸ ‹Finite M.edgeSet›
  let _instFVg : Finite V((ofGraph M.underlyingGraph).underlyingGraph) :=
    (ofGraph_underlyingGraph M.underlyingGraph).symm ▸ _instFV
  let _instFEg : Finite E((ofGraph M.underlyingGraph).underlyingGraph) :=
    (ofGraph_underlyingGraph M.underlyingGraph).symm ▸ _instFEd
  rw [areCospectral_iff_charpoly_eq, isPositive_def]
  constructor
  · intro hcp
    by_contra hbad
    have hbad_ex : ∃ n : ℕ, ∃ v : α, ∃ c : M.underlyingGraph.Walk v v,
        c.IsCycle ∧ c.length = n ∧ M.walkWeight c ≠ 1 := by
      by_contra hnone
      push Not at hnone
      exact hbad fun v c hc ↦ hnone c.length v c hc rfl
    let k := Nat.find hbad_ex
    obtain ⟨v₀, c₀, hc₀, hk_len, hc₀_bad⟩ := Nat.find_spec hbad_ex
    have hk_le : k ≤ M.order := by
      rw [show k = c₀.length from hk_len.symm]
      exact length_le_order_of_isCycle hc₀
    have hmin : ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v),
        c.IsCycle → c.length < k → M.walkWeight c = 1 := by
      intro v c hc hlt
      by_contra hne
      exact Nat.find_min hbad_ex hlt ⟨v, c, hc, rfl, hne⟩
    obtain ⟨hC₀_sachs, hC₀_cyc, hC₀_ord, hC₀_val⟩ := walkGraph_isSachs_and_value hc₀
    have hC₀_mem : M.underlyingGraph.walkGraph c₀ ∈ sachsSubgraphs M.underlyingGraph k :=
      mem_sachsSubgraphs.mpr ⟨hC₀_sachs, hC₀_ord.trans hk_len⟩
    have hceq : M.charpolyCoeff k = (ofGraph M.underlyingGraph).charpolyCoeff k := by
      rw [M.charpolyCoeff_of_le hk_le,
        (ofGraph M.underlyingGraph).charpolyCoeff_of_le (M.order_ofGraph.symm ▸ hk_le),
        M.order_ofGraph, hcp]
    rw [M.charpolyCoeff_eq_sum_sachsWeight k,
      (ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight k,
      sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) k] at hceq
    have hsum0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
        (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re = 0 := by
      have hsub0 : ∑ S ∈ sachsSubgraphs M.underlyingGraph k,
          (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact hceq
      have hre := congrArg Complex.re hsub0
      simpa using hre
    have hterm : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
        (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re =
          if IsCycleGraph S then 2 - M.cycleGraphValue S else 0 := by
      intro S hS
      obtain ⟨hS_sachs, hS_ord⟩ := mem_sachsSubgraphs.mp hS
      rcases hS_sachs.trichotomy with hall | hcyc | ⟨⟨K₀, hK₀⟩, hlt⟩
      · have hnot : ¬ IsCycleGraph S := fun hc ↦ hc.not_isIsolatedEdgeGraph
          (hall ⟨S, (Graph.connected_iff_isConnectedComponentOf_self (G := S)).mp hc.connected⟩)
        simp only [hnot, ↓reduceIte,
          (M.sachsWeight_of_all_isolatedEdges hS_sachs.finite_vertexSet hall).1,
          ((ofGraph M.underlyingGraph).sachsWeight_of_all_isolatedEdges
            hS_sachs.finite_vertexSet hall).1,
          sub_self, Complex.zero_re]
      · simp only [hcyc, ↓reduceIte, M.sachsWeight_of_isCycleGraph hcyc,
          (ofGraph M.underlyingGraph).sachsWeight_of_isCycleGraph hcyc,
          ofGraph_cycleGraphValue M.underlyingGraph hS_sachs.le hcyc, sub_eq_add_neg, add_comm]
        simp
      · have hnot := not_isCycleGraph_of_component_lt ⟨K₀, hK₀, hlt K₀ hK₀⟩
        have hweq := sachsWeight_eq_of_cycleGraphValue_eq_two hS_sachs fun K hKc ↦ by
          obtain ⟨v, _, p, hp, _, _, _, hlen, _⟩ := hKc.exists_walk_isCycle
          have hKM : K.1 ≤ M.underlyingGraph := K.property.le.trans hS_sachs.le
          rw [M.cycleGraphValue_eq_cycleValue hKM hKc hp, M.cycleValue_eq_two_iff_walkWeight]
          exact hmin _ ((Graph.Walk.isCycle_mapLe hKM p).mpr hp)
            (by rw [Graph.Walk.length_mapLe, hlen, ← hS_ord]; exact hlt K hKc)
        simp only [hnot, ↓reduceIte, hweq, sub_self, Complex.zero_re]
    have hnn : ∀ S ∈ sachsSubgraphs M.underlyingGraph k,
        0 ≤ (M.sachsWeight S - (ofGraph M.underlyingGraph).sachsWeight S).re := by
      intro S hS
      rw [hterm S hS]
      split_ifs with hcyc
      · exact sub_nonneg.mpr
          (M.cycleGraphValue_bounds (mem_sachsSubgraphs.mp hS).1.le hcyc).2
      · exact le_rfl
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
    have hC₀_zero := hsum0 _ hC₀_mem
    simp only [hterm _ hC₀_mem, hC₀_cyc, ↓reduceIte, hC₀_val] at hC₀_zero
    have hcv : M.cycleValue c₀ = 2 := by linarith
    exact hc₀_bad ((M.cycleValue_eq_two_iff_walkWeight c₀).mp hcv)
  · intro hpos
    rw [M.charpoly_eq_sum_charpolyCoeff, (ofGraph M.underlyingGraph).charpoly_eq_sum_charpolyCoeff,
      M.order_ofGraph]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine congrArg (· * Polynomial.X ^ (M.order - i)) (congrArg Polynomial.C ?_)
    rw [M.charpolyCoeff_eq_sum_sachsWeight i,
      (ofGraph M.underlyingGraph).charpolyCoeff_eq_sum_sachsWeight i,
      sachsSubgraphs_congr (ofGraph_underlyingGraph M.underlyingGraph) i]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hS_sachs, _⟩ := mem_sachsSubgraphs.mp hS
    exact sachsWeight_eq_of_cycleGraphValue_eq_two hS_sachs fun K hKc ↦ by
      obtain ⟨v, _, p, hp, _⟩ := hKc.exists_walk_isCycle
      rw [M.cycleGraphValue_eq_cycleValue (K.property.le.trans hS_sachs.le) hKc hp,
        M.cycleValue_eq_two_iff_walkWeight]
      exact hpos _ ((Graph.Walk.isCycle_mapLe (K.property.le.trans hS_sachs.le) p).mpr hp)

end AntispectralAndCospectral

/-! ### Bridge Orientation Invariance and Mixed Forests -/

section BridgesAndForests

variable {α : Type u} {β : Type v}

/-- Bridge invariance (general form): if `M₁` and `M₂` have the same underlying graph and agree in
oriented edge weights on every link other than a bridge `e`, then `M₁` and `M₂` are cospectral. -/
theorem areCospectral_of_isBridge_edgeWeight_eq {M₁ M₂ : MixedMultigraph α β}
    [Finite M₁.vertexSet] [Finite M₁.edgeSet] [Finite M₂.vertexSet]
    (hG : M₁.underlyingGraph = M₂.underlyingGraph) {e : β}
    (he : M₁.underlyingGraph.IsBridge e)
    (hwt : ∀ ⦃f : β⦄ ⦃x y : α⦄, f ≠ e → M₁.underlyingGraph.IsLink f x y →
      M₁.edgeWeight f x y = M₂.edgeWeight f x y) :
    M₁.AreCospectral M₂ := by
  let _instFE₂ : Finite M₂.edgeSet := M₂.edgeSet_def ▸ hG ▸ (M₁.edgeSet_def ▸ ‹Finite M₁.edgeSet›)
  let _instFV₁ : Finite V(M₁.underlyingGraph) := M₁.vertexSet_def ▸ ‹Finite M₁.vertexSet›
  let _instFEd₁ : Finite E(M₁.underlyingGraph) := M₁.edgeSet_def ▸ ‹Finite M₁.edgeSet›
  let _instFV₂ : Finite V(M₂.underlyingGraph) := M₂.vertexSet_def ▸ ‹Finite M₂.vertexSet›
  let _instFEd₂ : Finite E(M₂.underlyingGraph) := M₂.edgeSet_def ▸ _instFE₂
  have hord : M₁.order = M₂.order := by
    rw [M₁.order_def, M₂.order_def, M₁.vertexSet_def, M₂.vertexSet_def, hG]
  refine areCospectral_of_forall_charpolyCoeff_eq hord fun i _ ↦ ?_
  rw [M₁.charpolyCoeff_eq_sum_sachsWeight i, M₂.charpolyCoeff_eq_sum_sachsWeight i,
    sachsSubgraphs_congr hG.symm i]
  refine Finset.sum_congr rfl fun S hS_mem ↦ ?_
  obtain ⟨hS, _⟩ := mem_sachsSubgraphs.mp hS_mem
  have := hS.finite_vertexSet.to_subtype
  let _instFC : Fintype S.ConnectedComponent := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [M₁.sachsWeight_eq_prod S, M₂.sachsWeight_eq_prod S]
  refine congrArg ((-1 : ℂ) ^ S.componentCount * ·) (Finset.prod_congr rfl fun K hK ↦ ?_)
  have hKc : IsCycleGraph K.1 := (Finset.mem_filter.mp hK).2
  have hK1 : K.1 ≤ M₁.underlyingGraph := K.property.le.trans hS.le
  have hK2 : K.1 ≤ M₂.underlyingGraph := hG ▸ hK1
  refine congrArg Complex.ofReal
    (MixedMultigraph.cycleGraphValue_eq_of_isLink_weights hK1 hK2 hKc fun f x y hfK ↦ ?_)
  refine hwt (fun hfe ↦ ?_) (hfK.mono hK1)
  subst hfe
  obtain ⟨_, _, p, hp, _, _, hpe, _⟩ := hKc.exists_walk_isCycle
  have hmem : f ∈ (p.mapLe hK1).edges := by
    rw [Graph.Walk.edges_mapLe_eq_edges]
    exact (hpe f).mpr hfK.edge_mem
  exact he.notMem_edges_of_isCycle ((Graph.Walk.isCycle_mapLe hK1 p).mpr hp) hmem

/-- Corollary 2.5: If `e` is a bridge of a finite mixed multigraph `M₁`, and `M₂`
is obtained from `M₁` by changing only the orientation of `e`, then `M₁` and `M₂` are cospectral. -/
theorem areCospectral_of_isBridge_change {M₁ M₂ : MixedMultigraph α β}
    [Finite M₁.vertexSet] [Finite M₁.edgeSet] [Finite M₂.vertexSet]
    (hG : M₁.underlyingGraph = M₂.underlyingGraph) {e : β}
    (he : M₁.underlyingGraph.IsBridge e)
    (harc : ∀ ⦃f : β⦄ ⦃x y : α⦄, f ≠ e → (M₁.isArc f x y ↔ M₂.isArc f x y)) :
    M₁.AreCospectral M₂ := by
  refine areCospectral_of_isBridge_edgeWeight_eq hG he fun f x y hfe hf ↦ ?_
  rcases M₁.isLink_trichotomy hf with hu | ha | har
  · have hm : f ∉ M₂.arcSet := fun h ↦ by
      obtain ⟨a, b, hab⟩ := (M₂.mem_arcSet_iff f).mp h
      exact ((M₁.isUndir_iff f x y).mp hu).2
        ((M₁.mem_arcSet_iff f).mpr ⟨a, b, (harc hfe).mpr hab⟩)
    rw [M₁.edgeWeight_of_isUndir hu,
      M₂.edgeWeight_of_isUndir ((M₂.isUndir_iff f x y).mpr ⟨hG ▸ hf, hm⟩)]
  · rw [M₁.edgeWeight_of_isArc ha, M₂.edgeWeight_of_isArc ((harc hfe).mp ha)]
  · rw [M₁.edgeWeight_of_isArc_rev har, M₂.edgeWeight_of_isArc_rev ((harc hfe).mp har)]

private lemma isForest_eq_of_isLink_endpoints {G : Graph α β} (hfor : G.IsForest) {e₁ e₂ : β}
    {x₁ y₁ x₂ y₂ : α} (h₁ : G.IsLink e₁ x₁ y₁) (h₂ : G.IsLink e₂ x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = y₂) : e₁ = e₂ := by
  subst hx; subst hy
  exact (hfor.eq_of_isLink h₁ h₂).symm

/-- Proposition 2.6: All finite mixed forests with the same underlying graph are
cospectral. -/
theorem IsForest.areCospectral_of_underlyingGraph_eq {M₁ M₂ : MixedMultigraph α β}
    [Finite M₁.vertexSet] [Finite M₂.vertexSet]
    (hfor : M₁.underlyingGraph.IsForest)
    (hG : M₁.underlyingGraph = M₂.underlyingGraph) :
    M₁.AreCospectral M₂ := by
  let _instFV₁ : Finite V(M₁.underlyingGraph) := M₁.vertexSet_def ▸ ‹Finite M₁.vertexSet›
  let _instFV₂ : Finite V(M₂.underlyingGraph) := M₂.vertexSet_def ▸ ‹Finite M₂.vertexSet›
  have hfinE₁ : Finite M₁.edgeSet := by
    rw [M₁.edgeSet_def]
    refine Finite.of_injective
      (fun e : E(M₁.underlyingGraph) ↦
        let h := M₁.underlyingGraph.exists_isLink_of_mem_edgeSet e.2
        ((⟨h.choose, h.choose_spec.choose_spec.left_mem⟩ : V(M₁.underlyingGraph)),
          (⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩ : V(M₁.underlyingGraph))))
      fun e₁ e₂ heq ↦ Subtype.ext ?_
    have h₁ := (M₁.underlyingGraph.exists_isLink_of_mem_edgeSet e₁.2).choose_spec.choose_spec
    have h₂ := (M₁.underlyingGraph.exists_isLink_of_mem_edgeSet e₂.2).choose_spec.choose_spec
    exact isForest_eq_of_isLink_endpoints hfor h₁ h₂
      (congrArg (fun p ↦ p.1.1) heq) (congrArg (fun p ↦ p.2.1) heq)
  let _instFE₁ : Finite M₁.edgeSet := hfinE₁
  let _instFE₂ : Finite M₂.edgeSet := M₂.edgeSet_def ▸ hG ▸ (M₁.edgeSet_def ▸ hfinE₁)
  let _instFEd₁ : Finite E(M₁.underlyingGraph) := M₁.edgeSet_def ▸ hfinE₁
  let _instFEd₂ : Finite E(M₂.underlyingGraph) := M₂.edgeSet_def ▸ _instFE₂
  have hord : M₁.order = M₂.order := by
    rw [M₁.order_def, M₂.order_def, M₁.vertexSet_def, M₂.vertexSet_def, hG]
  refine areCospectral_of_forall_charpolyCoeff_eq hord fun i _ ↦ ?_
  rw [M₁.charpolyCoeff_eq_sum_sachsWeight i, M₂.charpolyCoeff_eq_sum_sachsWeight i,
    sachsSubgraphs_congr hG.symm i]
  refine Finset.sum_congr rfl fun S hS_mem ↦ ?_
  obtain ⟨hS, _⟩ := mem_sachsSubgraphs.mp hS_mem
  have hall : ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1 := by
    intro K
    rcases hS.component_mem K with hi | hc
    · exact hi
    · obtain ⟨v, _, p, hp, _⟩ := hc.exists_walk_isCycle
      exact absurd ((Graph.Walk.isCycle_mapLe (K.property.le.trans hS.le) p).mpr hp)
        (Graph.isForest_def.mp hfor _)
  exact (M₁.sachsWeight_of_all_isolatedEdges hS.finite_vertexSet hall).1.trans
    (M₂.sachsWeight_of_all_isolatedEdges hS.finite_vertexSet hall).1.symm

end BridgesAndForests

end MixedMultigraph

/-! ### Non-Bipartite Antispectral Witness on $C_3$ -/

section CycleThreeAntispectralWitness

/-- The underlying 3-cycle `cycleThreeGraph` is not bipartite. -/
theorem cycleThreeGraph_not_isBipartite : ¬ cycleThreeGraph.IsBipartite := by
  rw [Graph.isBipartite_def]
  rintro ⟨A, B, hAB⟩
  have h01 : cycleThreeGraph.IsLink 0 0 1 := (cycleThreeGraph_isLink 0 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : cycleThreeGraph.IsLink 1 1 2 := (cycleThreeGraph_isLink 1 1 2).mpr (Or.inl ⟨rfl, rfl⟩)
  have h20 : cycleThreeGraph.IsLink 2 2 0 := (cycleThreeGraph_isLink 2 2 0).mpr (Or.inl ⟨rfl, rfl⟩)
  rcases hAB.mem_or_mem (by rw [cycleThreeGraph_vertexSet]; exact Set.mem_univ 0) with h0A | h0B
  · have h1B := hAB.mem_right_of_isLink h01 h0A
    have h2A := hAB.mem_left_of_isLink h12 h1B
    have h0B := hAB.mem_right_of_isLink h20 h2A
    exact hAB.disjoint.notMem_of_mem_left h0A h0B
  · have h1A := hAB.mem_left_of_isLink h01 h0B
    have h2B := hAB.mem_right_of_isLink h12 h1A
    have h0A := hAB.mem_left_of_isLink h20 h2B
    exact hAB.disjoint.notMem_of_mem_left h0A h0B

private lemma cycleThreeThreeArc_edgeWeight_step (e : Fin 3) :
    cycleThreeThreeArc.1.edgeWeight e e (e + 1) = sixthRootOmega :=
  cycleThreeThreeArc.1.edgeWeight_of_isArc ((cycleThreeThreeArc_isArc e e (e + 1)).mpr ⟨rfl, rfl⟩)

private lemma cycleThreeThreeArc_edgeWeight_rev_step (e : Fin 3) :
    cycleThreeThreeArc.1.edgeWeight e (e + 1) e = star sixthRootOmega :=
  cycleThreeThreeArc.1.edgeWeight_of_isArc_rev
    ((cycleThreeThreeArc_isArc e e (e + 1)).mpr ⟨rfl, rfl⟩)

private lemma cycleThreeThreeArc_isCycle_length_and_walkWeight {v : Fin 3}
    {c : cycleThreeThreeArc.1.underlyingGraph.Walk v v} (hc : c.IsCycle) :
    c.length = 3 ∧ cycleThreeThreeArc.1.walkWeight c = -1 := by
  have hV : V(cycleThreeThreeArc.1.underlyingGraph).ncard = 3 := by
    rw [cycleThreeThreeArc.2, cycleThreeGraph_vertexSet]; simp
  have hlen_le : c.length ≤ 3 := by
    have h := MixedMultigraph.length_le_order_of_isCycle hc
    rw [MixedMultigraph.order_def, MixedMultigraph.vertexSet_def, hV] at h
    exact h
  have hlink : ∀ {e x y : Fin 3}, cycleThreeThreeArc.1.underlyingGraph.IsLink e x y →
      (x = e ∧ y = e + 1) ∨ (y = e ∧ x = e + 1) := by
    intro e x y h
    exact (cycleThreeGraph_isLink e x y).mp (cycleThreeThreeArc.2 ▸ h)
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ x _ e₁ h₁ c₁ =>
    cases c₁ with
    | nil => exact absurd rfl h₁.ne
    | @cons _ y _ e₂ h₂ c₂ =>
      cases c₂ with
      | nil =>
        have hnd := (Graph.Walk.isTrail_def _).mp hc.isTrail
        simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
        rcases hlink h₁ with ⟨hv1, hx1⟩ | ⟨hx1, hv1⟩ <;>
          rcases hlink h₂ with ⟨hx2, hv2⟩ | ⟨hv2, hx2⟩
        · have h12 : e₁ = e₂ + 1 := hv1.symm.trans hv2
          have h21 : e₁ + 1 = e₂ := hx1.symm.trans hx2
          rw [h12] at h21
          exact absurd h21 ((by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) e₂)
        · exact absurd (hv1.symm.trans hv2) hnd.1
        · exact absurd (hx1.symm.trans hx2) hnd.1
        · have h12 : e₁ + 1 = e₂ := hv1.symm.trans hv2
          have h21 : e₁ = e₂ + 1 := hx1.symm.trans hx2
          rw [h21] at h12
          exact absurd h12 ((by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) e₂)
      | @cons _ z _ e₃ h₃ c₃ =>
        cases c₃ with
        | cons _ _ _ => simp only [Graph.Walk.length_cons] at hlen_le; omega
        | nil =>
          refine ⟨by simp, ?_⟩
          have hnd := (Graph.Walk.isTrail_def _).mp hc.isTrail
          simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          simp only [MixedMultigraph.walkWeight_cons, MixedMultigraph.walkWeight_nil, mul_one]
          rcases hlink h₁ with ⟨hv1, hx1⟩ | ⟨hx1, hv1⟩
          · rcases hlink h₂ with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
            · rcases hlink h₃ with ⟨hy3, hv3⟩ | ⟨hv3, hy3⟩
              · have w1 : cycleThreeThreeArc.1.edgeWeight e₁ v x = sixthRootOmega := by
                  rw [hv1, hx1]; exact cycleThreeThreeArc_edgeWeight_step e₁
                have w2 : cycleThreeThreeArc.1.edgeWeight e₂ x y = sixthRootOmega := by
                  rw [hx2, hy2]; exact cycleThreeThreeArc_edgeWeight_step e₂
                have w3 : cycleThreeThreeArc.1.edgeWeight e₃ y v = sixthRootOmega := by
                  rw [hy3, hv3]; exact cycleThreeThreeArc_edgeWeight_step e₃
                rw [w1, w2, w3, ← mul_assoc, ← pow_two, ← pow_succ, sixthRootOmega_pow_three]
              · exact absurd (hv1.symm.trans hv3) hnd.1.2
            · exact absurd (add_right_cancel (hx1.symm.trans hx2)) hnd.1.1
          · rcases hlink h₂ with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
            · exact absurd (hx1.symm.trans hx2) hnd.1.1
            · rcases hlink h₃ with ⟨hy3, hv3⟩ | ⟨hv3, hy3⟩
              · exact absurd (add_right_cancel (hv1.symm.trans hv3)) hnd.1.2
              · have w1 : cycleThreeThreeArc.1.edgeWeight e₁ v x = star sixthRootOmega := by
                  rw [hv1, hx1]; exact cycleThreeThreeArc_edgeWeight_rev_step e₁
                have w2 : cycleThreeThreeArc.1.edgeWeight e₂ x y = star sixthRootOmega := by
                  rw [hx2, hy2]; exact cycleThreeThreeArc_edgeWeight_rev_step e₂
                have w3 : cycleThreeThreeArc.1.edgeWeight e₃ y v = star sixthRootOmega := by
                  rw [hy3, hv3]; exact cycleThreeThreeArc_edgeWeight_rev_step e₃
                rw [w1, w2, w3, ← mul_assoc, ← star_mul, ← star_mul, ← pow_two, ← pow_succ',
                  sixthRootOmega_pow_three, star_neg, star_one]

/-- The directed 3-cycle `cycleThreeThreeArc` (with 3 forward arcs and cycle weight `-1`) is
antispectral to its underlying undirected 3-cycle `cycleThreeGraph`. -/
theorem cycleThreeThreeArc_areAntispectral_ofGraph :
    cycleThreeThreeArc.1.AreAntispectral
      (MixedMultigraph.ofGraph cycleThreeThreeArc.1.underlyingGraph) := by
  rw [MixedMultigraph.areAntispectral_ofGraph_iff]
  refine ⟨fun v c hc hev ↦ ?_, fun v c hc _ ↦ ?_⟩
  · obtain ⟨hlen, _⟩ := cycleThreeThreeArc_isCycle_length_and_walkWeight hc
    rw [hlen] at hev
    exact absurd hev (by decide)
  · exact (cycleThreeThreeArc_isCycle_length_and_walkWeight hc).2

end CycleThreeAntispectralWitness

end Papers.arxiv_2206_12777
