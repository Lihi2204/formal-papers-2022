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

public import Papers.arxiv_2206_12777.SachsLocalPairs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Trace

/-!
# Sachs Coefficient Theorem for Mixed Multigraphs

Expansion of the Hermitian characteristic polynomial $\Phi(M, \lambda) = \sum_{i=0}^n c_i
\lambda^{n-i}$ in terms of Sachs subgraphs of $G(M)$, adapted from Section 2.1 (Theorem 2.1) of
Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of
mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `MixedMultigraph.charpolyCoeff_eq_sum_sachsWeight`: Theorem 2.1, expressing $c_i$ as $\sum_S
  (-1)^{r(S)} \prod_{C \subset S} \nu(C)$ over
  Sachs subgraphs $S$ of order $i$.
* `Papers.arxiv_2206_12777.MixedMultigraph.charpoly_eq_sum_sachsWeight`: polynomial form of
  Theorem 2.1, $\Phi(M, \lambda) = \sum_{i=0}^n \left(\sum_S \mathrm{wt}_S(M)\right)
  \lambda^{n-i}$.

## Source correspondence

* Section 2.1, Theorem 2.1 `\label{cha}` (lines 237–242):
  `MixedMultigraph.charpolyCoeff_eq_sum_sachsWeight`,
  `MixedMultigraph.charpoly_eq_sum_sachsWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph Matrix Polynomial

universe u v

section SachsDecomposition

variable {α : Type u} {β : Type v}

private lemma isConnectedComponentOf_of_isClosedSubgraph_connected {G H : Graph α β}
    (hHG : H.IsClosedSubgraph G) (hconn : H.Connected) : H.IsConnectedComponentOf G :=
  (Graph.isConnectedComponentOf_iff).mpr ⟨hHG, hconn.nonempty, fun _ hKG hKne hKH ↦
    hconn.ext_of_isClosedSubgraph (Graph.IsClosedSubgraph.anti_right hKH hHG.le hKG) hKne⟩

private lemma finite_connectedComponent_of_finite_vertexSet {S : Graph α β}
    (hfinV : V(S).Finite) : Finite S.ConnectedComponent := by
  have : Finite V(S) := hfinV.to_subtype
  refine Finite.of_surjective (fun v : V(S) ↦ S.connectedComponentOf v.1 v.2) fun K ↦ ?_
  obtain ⟨v, hv⟩ := K.property.nonempty
  have hvS : v ∈ V(S) := K.property.le.vertexSet_mono hv
  exact ⟨⟨v, hvS⟩, Graph.ConnectedComponent.eq_of_mem_of_mem
    (S.mem_vertexSet_connectedComponentOf_self hvS) hv⟩

private lemma hloc_isCycle {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (h : IsLocalPair M K c φ) : c.IsCycle :=
  ((isLocalPair_def M K c φ).mp h).1

private lemma hloc_mem_support {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (h : IsLocalPair M K c φ) (x : M.vertexSet) :
    x ∈ c.support ↔ x.1 ∈ V(K) :=
  ((isLocalPair_def M K c φ).mp h).2.1 x

private lemma hloc_opt {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (h : IsLocalPair M K c φ) (x : M.vertexSet) :
    match φ x with
    | none => x ∉ c.support
    | some e => x ∈ c.support ∧ K.IsLink e x.1 (c x).1 :=
  ((isLocalPair_def M K c φ).mp h).2.2.1 x

private lemma hloc_edgeSet {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (h : IsLocalPair M K c φ) :
    E(K) = {e : β | ∃ x ∈ c.support, φ x = some e} :=
  ((isLocalPair_def M K c φ).mp h).2.2.2

private def restrictOpt {γ : Type*} [Fintype γ] [DecidableEq γ] (c : Equiv.Perm γ)
    (φ : γ → Option β) (x : γ) : Option β :=
  if x ∈ c.support then φ x else none

private noncomputable def subgraphOfPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (φ : M.vertexSet → Option β) :
    Graph α β :=
  (M.underlyingGraph.induce (Subtype.val '' (σ.support : Set M.vertexSet))).restrict
    (Option.some ⁻¹' (φ '' (σ.support : Set M.vertexSet)))

private lemma subgraphOfPair_le (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (φ : M.vertexSet → Option β) :
    subgraphOfPair M σ φ ≤ M.underlyingGraph :=
  Graph.restrict_le.trans (Graph.induce_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ M.vertexSet_def ▸ x.2)

private lemma vertexSet_subgraphOfPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (φ : M.vertexSet → Option β) :
    V(subgraphOfPair M σ φ) = Subtype.val '' (σ.support : Set M.vertexSet) := by
  simp [subgraphOfPair]

private lemma mem_vertexSet_subgraphOfPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    {x : M.vertexSet} : x.1 ∈ V(subgraphOfPair M σ φ) ↔ x ∈ σ.support := by
  rw [vertexSet_subgraphOfPair]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma subgraphOfPair_isLink_iff (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (φ : M.vertexSet → Option β)
    (e : β) (u v : α) :
    (subgraphOfPair M σ φ).IsLink e u v ↔
      (∃ x ∈ σ.support, φ x = some e) ∧ M.underlyingGraph.IsLink e u v ∧
        (∃ x ∈ σ.support, x.1 = u) ∧ (∃ y ∈ σ.support, y.1 = v) := by
  simp [subgraphOfPair, Graph.restrict_isLink, Graph.induce_isLink]

private lemma edgeSet_subgraphOfPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x)) :
    E(subgraphOfPair M σ φ) = {e : β | ∃ x ∈ σ.support, φ x = some e} := by
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro he
    obtain ⟨u, v, huv⟩ := (subgraphOfPair M σ φ).exists_isLink_of_mem_edgeSet he
    exact ((subgraphOfPair_isLink_iff M σ φ e u v).mp huv).1
  · rintro ⟨x, hx, hφx⟩
    have hv := hvalid x
    rw [hφx, isValidEdgeAt_some] at hv
    exact ((subgraphOfPair_isLink_iff M σ φ e x.1 (σ x).1).mpr
      ⟨⟨x, hx, hφx⟩, hv.2, ⟨x, hx, rfl⟩,
        ⟨σ x, Equiv.Perm.apply_mem_support.mpr hx, rfl⟩⟩).edge_mem

private lemma factor_le_subgraphOfPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    {c : Equiv.Perm M.vertexSet} (hc : c ∈ σ.cycleFactorsFinset) :
    subgraphOfPair M c (restrictOpt c φ) ≤ subgraphOfPair M σ φ := by
  have hsub : c.support ⊆ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc
  refine ⟨fun u hu ↦ ?_, fun e u v huv ↦ ?_⟩
  · rw [vertexSet_subgraphOfPair] at hu ⊢
    rcases hu with ⟨x, hx, rfl⟩
    exact ⟨x, hsub (Finset.mem_coe.mp hx), rfl⟩
  · rw [subgraphOfPair_isLink_iff] at huv ⊢
    rcases huv with ⟨⟨x, hx, hfx⟩, hl, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    have hrx : restrictOpt c φ x = φ x := ite_eq_left_iff.mpr fun hnx ↦ absurd hx hnx
    exact ⟨⟨x, hsub hx, hrx ▸ hfx⟩, hl, ⟨a, hsub ha, rfl⟩, ⟨b, hsub hb, rfl⟩⟩

private lemma factor_isClosedSubgraph (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x))
    {c : Equiv.Perm M.vertexSet} (hc : c ∈ σ.cycleFactorsFinset) :
    (subgraphOfPair M c (restrictOpt c φ)).IsClosedSubgraph (subgraphOfPair M σ φ) := by
  refine Graph.IsClosedSubgraph.mk' (factor_le_subgraphOfPair M hc) fun e u heu hu ↦ ?_
  obtain ⟨v, huv⟩ := heu
  obtain ⟨⟨x, hx, hφx⟩, hl, _, _⟩ := (subgraphOfPair_isLink_iff M σ φ e u v).mp huv
  rw [vertexSet_subgraphOfPair] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  have hv := hvalid x
  rw [hφx, isValidEdgeAt_some] at hv
  have hxc : x ∈ c.support := by
    rcases hl.eq_and_eq_or_eq_and_eq hv.2 with ⟨hyx, _⟩ | ⟨hyx, _⟩
    · exact (Subtype.ext hyx : y = x) ▸ (Finset.mem_coe.mp hy)
    · have hσ : σ x = y := Subtype.ext hyx.symm
      exact (Equiv.Perm.mem_cycleFactorsFinset_support hc x).mp
        (hσ ▸ (Finset.mem_coe.mp hy))
  have hrx : restrictOpt c φ x = φ x := ite_eq_left_iff.mpr fun hnx ↦ absurd hxc hnx
  have hcx : c x = σ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hxc
  exact ((subgraphOfPair_isLink_iff M c (restrictOpt c φ) e x.1 (c x).1).mpr
    ⟨⟨x, hxc, hrx.trans hφx⟩, hcx ▸ hv.2, ⟨x, hxc, rfl⟩,
      ⟨c x, Equiv.Perm.apply_mem_support.mpr hxc, rfl⟩⟩).edge_mem

private lemma factor_isLocalPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x))
    {c : Equiv.Perm M.vertexSet} (hc : c ∈ σ.cycleFactorsFinset) :
    IsLocalPair M (subgraphOfPair M c (restrictOpt c φ)) c (restrictOpt c φ) := by
  have hcf := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  have hsub : c.support ⊆ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc
  refine (isLocalPair_def _ _ _ _).mpr ⟨hcf.1, fun x ↦ (mem_vertexSet_subgraphOfPair M).symm,
    fun x ↦ ?_, ?_⟩
  · by_cases hxc : x ∈ c.support
    · have hrx : restrictOpt c φ x = φ x := ite_eq_left_iff.mpr fun hnx ↦ absurd hxc hnx
      rw [hrx]
      have hv := hvalid x
      cases hφx : φ x with
      | none => rw [hφx, isValidEdgeAt_none] at hv; exact absurd (hsub hxc) hv
      | some e =>
        rw [hφx, isValidEdgeAt_some] at hv
        refine ⟨hxc, (subgraphOfPair_isLink_iff M c (restrictOpt c φ) e x.1 (c x).1).mpr ?_⟩
        exact ⟨⟨x, hxc, hrx.trans hφx⟩, hcf.2 x hxc ▸ hv.2, ⟨x, hxc, rfl⟩,
          ⟨c x, Equiv.Perm.apply_mem_support.mpr hxc, rfl⟩⟩
    · have hrx : restrictOpt c φ x = none := ite_eq_right_iff.mpr fun hx ↦ absurd hx hxc
      rw [hrx]
      exact hxc
  · ext e
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro he
      obtain ⟨u, v, huv⟩ := (subgraphOfPair M c (restrictOpt c φ)).exists_isLink_of_mem_edgeSet he
      exact ((subgraphOfPair_isLink_iff M c (restrictOpt c φ) e u v).mp huv).1
    · rintro ⟨x, hxc, hrx⟩
      have hφx : φ x = some e := by
        rwa [show restrictOpt c φ x = φ x from ite_eq_left_iff.mpr fun hnx ↦ absurd hxc hnx]
          at hrx
      have hv := hvalid x
      rw [hφx, isValidEdgeAt_some] at hv
      exact ((subgraphOfPair_isLink_iff M c (restrictOpt c φ) e x.1 (c x).1).mpr
        ⟨⟨x, hxc, hrx⟩, hcf.2 x hxc ▸ hv.2, ⟨x, hxc, rfl⟩,
          ⟨c x, Equiv.Perm.apply_mem_support.mpr hxc, rfl⟩⟩).edge_mem

private lemma factor_isIsolatedOrCycle (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x))
    {c : Equiv.Perm M.vertexSet} (hc : c ∈ σ.cycleFactorsFinset) :
    IsIsolatedEdgeGraph (subgraphOfPair M c (restrictOpt c φ)) ∨
      IsCycleGraph (subgraphOfPair M c (restrictOpt c φ)) := by
  let K := subgraphOfPair M c (restrictOpt c φ)
  have hloc := (isLocalPair_def _ _ _ _).mp (factor_isLocalPair M hvalid hc)
  have hc_cyc := hloc.1
  have hKM : K ≤ M.underlyingGraph := subgraphOfPair_le M c (restrictOpt c φ)
  have hKL : K.Loopless := M.loopless.anti hKM
  have h2le : 2 ≤ c.support.card := hc_cyc.two_le_card_support
  obtain ⟨x₀, hx₀⟩ := hc_cyc.nonempty_support
  rcases lt_or_ge c.support.card 3 with hlt | hge
  · have hc2 : c.support.card = 2 := by omega
    let y₀ := c x₀
    have hxy : x₀ ≠ y₀ := (Equiv.Perm.mem_support.mp hx₀).symm
    have hy₀ : y₀ ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx₀
    have hsup : c.support = {x₀, y₀} :=
      Finset.eq_of_subset_of_card_le (s := c.support) (t := {x₀, y₀}) (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_ne z x₀ with rfl | hzx
        · exact Or.inl rfl
        · rcases eq_or_ne z y₀ with rfl | hzy
          · exact Or.inr rfl
          · have : 3 ≤ ({x₀, y₀, z} : Finset M.vertexSet).card := by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]), Finset.card_pair hzy.symm]
            have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx₀,
              Finset.insert_subset_iff.mpr ⟨hy₀, Finset.singleton_subset_iff.mpr hz⟩⟩)
            omega) (by rw [Finset.card_pair hxy, hc2])
    have hcy : c y₀ = x₀ := by
      have hmem : c y₀ ∈ c.support := Equiv.Perm.apply_mem_support.mpr hy₀
      rw [hsup, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (Equiv.Perm.mem_support.mp hy₀)
    have hlink : ∀ x ∈ c.support, ∃ e, restrictOpt c φ x = some e ∧ K.IsLink e x.1 (c x).1 := by
      intro x hx
      have hfx := hloc.2.2.1 x
      cases hrx : restrictOpt c φ x with
      | none => rw [hrx] at hfx; exact absurd hx hfx
      | some e => rw [hrx] at hfx; exact ⟨e, rfl, hfx.2⟩
    obtain ⟨e₀, he₀, hl₀⟩ := hlink x₀ hx₀
    obtain ⟨e₁, he₁, hl₁⟩ := hlink y₀ hy₀
    have hl₁' : K.IsLink e₁ x₀.1 y₀.1 := by simpa [y₀, hcy] using hl₁.symm
    have hV : V(K) = {x₀.1, y₀.1} := by
      ext z; rw [vertexSet_subgraphOfPair, hsup]; simp
    have hE : E(K) = {e₀, e₁} := by
      rw [hloc.2.2.2, hsup]; ext f; simp [he₀, he₁, eq_comm]
    rcases eq_or_ne e₀ e₁ with rfl | he01
    · left
      refine (isIsolatedEdgeGraph_iff_ncard K).mpr ⟨hKL, ?_, ?_⟩
      · rw [hV]; exact Set.ncard_pair fun h ↦ hxy (Subtype.ext h)
      · rw [hE, Set.pair_eq_singleton]; exact Set.ncard_singleton e₀
    · right
      have hKb : K = Graph.banana x₀.1 y₀.1 {e₀, e₁} := by
        refine Graph.ext (by simp [hV]) fun f a b ↦ ?_
        simp only [Graph.banana_isLink, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hfab
          have hfE : f ∈ E(K) := hfab.edge_mem
          rw [hE, Set.mem_insert_iff, Set.mem_singleton_iff] at hfE
          rcases hfE with rfl | rfl
          · exact ⟨Or.inl rfl, hfab.eq_and_eq_or_eq_and_eq hl₀⟩
          · exact ⟨Or.inr rfl, hfab.eq_and_eq_or_eq_and_eq hl₁'⟩
        · rintro ⟨rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hl₀
          · exact hl₀.symm
          · exact hl₁'
          · exact hl₁'.symm
      change IsCycleGraph K
      rw [hKb]
      exact isCycleGraph_banana_pair (fun h ↦ hxy (Subtype.ext h)) he01
  · right
    have hlink : ∀ x ∈ c.support, ∃ e, restrictOpt c φ x = some e ∧ K.IsLink e x.1 (c x).1 := by
      intro x hx
      have hfx := hloc.2.2.1 x
      cases hrx : restrictOpt c φ x with
      | none => rw [hrx] at hfx; exact absurd hx hfx
      | some e => rw [hrx] at hfx; exact ⟨e, rfl, hfx.2⟩
    let q := closedIterWalk Subtype.val hc_cyc hlink x₀ hx₀
    have hq_len : q.length = c.support.card := closedIterWalk_length _ _ _ _ _
    have hq_ne : q ≠ .nil := fun h ↦ by simp [h] at hq_len; omega
    have hq_nd_v : q.support.tail.Nodup :=
      closedIterWalk_support_tail_nodup Subtype.val Subtype.val_injective hc_cyc hlink _ hx₀
    have hq_nd_e : q.edges.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have hed := closedIterWalk_edges Subtype.val hc_cyc hlink x₀ hx₀
      have ha' : a.1 < c.support.card := by simpa [hq_len] using a.2
      have hb' : b.1 < c.support.card := by simpa [hq_len] using b.2
      have ha_eq : q.edges[a.1] =
          (hlink ((c ^ a.1) x₀) (Equiv.Perm.pow_apply_mem_support.mpr hx₀)).choose := by
        rw [list_getElem_of_eq hed a.1 a.2 (by simp [ha']), List.getElem_map, List.getElem_range]
      have hb_eq : q.edges[b.1] =
          (hlink ((c ^ b.1) x₀) (Equiv.Perm.pow_apply_mem_support.mpr hx₀)).choose := by
        rw [list_getElem_of_eq hed b.1 b.2 (by simp [hb']), List.getElem_map, List.getElem_range]
      have hla := (hlink ((c ^ a.1) x₀) (Equiv.Perm.pow_apply_mem_support.mpr hx₀)).choose_spec.2
      have hlb := (hlink ((c ^ b.1) x₀) (Equiv.Perm.pow_apply_mem_support.mpr hx₀)).choose_spec.2
      dsimp only at hab
      rw [← ha_eq, hab, hb_eq] at hla
      rcases hla.eq_and_eq_or_eq_and_eq hlb with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (perm_pow_injOn hc_cyc hx₀ ha' hb' (Subtype.ext h1))
      · have hc2 : (c ^ (a.1 + 2)) x₀ = (c ^ a.1) x₀ := by
          calc (c ^ (a.1 + 2)) x₀ = c (c ((c ^ a.1) x₀)) := by
                rw [add_comm a.1 2, pow_add, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            _ = c ((c ^ b.1) x₀) := congrArg c (Subtype.ext h2)
            _ = (c ^ a.1) x₀ := Subtype.ext h1.symm
        have hc2' : (c ^ 2) ((c ^ a.1) x₀) = (c ^ a.1) x₀ := by
          rwa [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
        exact absurd hc2' (perm_pow_ne_self_of_lt hc_cyc
          (Equiv.Perm.pow_apply_mem_support.mpr hx₀) (by decide) hge)
    have hq_cyc : q.IsCycle := (Graph.Walk.isCycle_def q).mpr ⟨hq_ne, hq_nd_e, hq_nd_v⟩
    have hwg_eq : K.walkGraph q = K := by
      refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (Graph.Walk.walkGraph_le_of_pos q (by omega)) le_rfl ?_ ?_
      · ext z
        rw [Graph.Walk.vertexSet_walkGraph, Set.mem_ofPred_eq,
          closedIterWalk_mem_support, vertexSet_subgraphOfPair]
        rfl
      · ext e
        rw [Graph.Walk.edgeSet_walkGraph, Set.mem_ofPred_eq,
          closedIterWalk_mem_edges, hloc.2.2.2, Set.mem_ofPred_eq]
    change IsCycleGraph K
    rw [← hwg_eq]
    exact @isCycleGraph_walkGraph α β K hKL x₀ q hq_cyc

private lemma factor_isConnectedComponentOf (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x))
    {c : Equiv.Perm M.vertexSet} (hc : c ∈ σ.cycleFactorsFinset) :
    (subgraphOfPair M c (restrictOpt c φ)).IsConnectedComponentOf (subgraphOfPair M σ φ) := by
  refine isConnectedComponentOf_of_isClosedSubgraph_connected
    (factor_isClosedSubgraph M hvalid hc) ?_
  rcases factor_isIsolatedOrCycle M hvalid hc with hi | hcyc
  · exact hi.connected
  · exact hcyc.connected

private lemma exists_factor_of_component (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {σ : Equiv.Perm M.vertexSet} {φ : M.vertexSet → Option β}
    (hvalid : ∀ x, isValidEdgeAt M σ x (φ x))
    (K : (subgraphOfPair M σ φ).ConnectedComponent) :
    ∃ c ∈ σ.cycleFactorsFinset, K.1 = subgraphOfPair M c (restrictOpt c φ) := by
  obtain ⟨u, hu⟩ := K.property.nonempty
  obtain ⟨x, hx, rfl⟩ := (vertexSet_subgraphOfPair M σ φ ▸ K.property.le.vertexSet_mono hu)
  have hsup : σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
    have hprod : σ = σ.cycleFactorsFinset.noncommProd id
        (Equiv.Perm.cycleFactorsFinset_mem_commute σ) :=
      (Equiv.Perm.cycleFactorsFinset_noncommProd σ).symm
    conv_lhs => rw [hprod]
    exact Equiv.Perm.support_noncommProd (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ)
  obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hsup ▸ Finset.mem_coe.mp hx)
  have hKc : (subgraphOfPair M c (restrictOpt c φ)).IsConnectedComponentOf
      (subgraphOfPair M σ φ) := factor_isConnectedComponentOf M hvalid hc
  have hKeq : K = ⟨subgraphOfPair M c (restrictOpt c φ), hKc⟩ :=
    Graph.ConnectedComponent.eq_of_mem_of_mem hu ((mem_vertexSet_subgraphOfPair M).mpr hxc)
  exact ⟨c, hc, congrArg Subtype.val hKeq⟩

private lemma subgraphOfPair_mem_sachsSubgraphs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β]
    [Finite V(M.underlyingGraph)] [Finite E(M.underlyingGraph)] {i : ℕ}
    {p : Equiv.Perm M.vertexSet × (M.vertexSet → Option β)} (hp : p ∈ validPairs M i) :
    subgraphOfPair M p.1 p.2 ∈ sachsSubgraphs M.underlyingGraph i := by
  obtain ⟨hcard, hvalid⟩ := (mem_validPairs M).mp hp
  rw [mem_sachsSubgraphs]
  have hS_V : V(subgraphOfPair M p.1 p.2) = Subtype.val '' (p.1.support : Set M.vertexSet) :=
    vertexSet_subgraphOfPair M p.1 p.2
  have hfinV_S : V(subgraphOfPair M p.1 p.2).Finite := by
    rw [hS_V]; exact (Finset.finite_toSet _).image _
  have hfinE_S : E(subgraphOfPair M p.1 p.2).Finite :=
    (M.edgeSet_def ▸ Set.toFinite M.edgeSet).subset (subgraphOfPair_le M p.1 p.2).edgeSet_mono
  refine ⟨(isSachsSubgraph_def _ _).mpr ⟨subgraphOfPair_le M p.1 p.2, hfinV_S, hfinE_S, fun K ↦ ?_⟩,
    ?_⟩
  · obtain ⟨c, hc, hKc⟩ := exists_factor_of_component M hvalid K
    rw [hKc]
    exact factor_isIsolatedOrCycle M hvalid hc
  · rw [hS_V, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hcard]

private noncomputable def compPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] (S : Graph α β) :
    Finset (S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)) :=
  @dite _ (Finite S.ConnectedComponent) (Classical.propDecidable _)
    (fun hfin ↦
      let _instF : Fintype S.ConnectedComponent := @Fintype.ofFinite _ hfin
      let _instD : DecidableEq S.ConnectedComponent := Classical.decEq _
      @Fintype.piFinset S.ConnectedComponent _ _ _ fun K ↦ localPairs M K.1)
    (fun _ ↦ ∅)

private lemma mem_compPairs {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] {S : Graph α β}
    (hSM : S ≤ M.underlyingGraph) (hfinV : V(S).Finite)
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)} :
    ψ ∈ compPairs M S ↔ ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2 := by
  have hfinC : Finite S.ConnectedComponent := finite_connectedComponent_of_finite_vertexSet hfinV
  let _instF : Fintype S.ConnectedComponent := @Fintype.ofFinite _ hfinC
  let _instD : DecidableEq S.ConnectedComponent := Classical.decEq _
  dsimp only [compPairs]
  rw [dite_eq_left hfinC, Fintype.mem_piFinset]
  exact forall_congr' fun K ↦ mem_localPairs M (K.property.le.trans hSM)

private noncomputable def sigmaToPerm (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (S : Graph α β)
    (ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)) :
    Equiv.Perm M.vertexSet :=
  @dite _ (∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2)
    (Classical.propDecidable _)
    (fun hloc ↦
      let _instP : DecidablePred (fun v : α ↦ v ∈ V(S)) := Classical.decPred _
      let toFun : M.vertexSet → M.vertexSet := fun x ↦
        if hx : x.1 ∈ V(S) then (ψ (S.connectedComponentOf x.1 hx)).1 x else x
      let invFun : M.vertexSet → M.vertexSet := fun x ↦
        if hx : x.1 ∈ V(S) then (ψ (S.connectedComponentOf x.1 hx)).1⁻¹ x else x
      have hcomp_fwd : ∀ (x : M.vertexSet) (hx : x.1 ∈ V(S)),
          ∃ hy : ((ψ (S.connectedComponentOf x.1 hx)).1 x).1 ∈ V(S),
            S.connectedComponentOf ((ψ (S.connectedComponentOf x.1 hx)).1 x).1 hy =
              S.connectedComponentOf x.1 hx := by
        intro x hx
        let K := S.connectedComponentOf x.1 hx
        have hxK : x ∈ (ψ K).1.support :=
          (hloc_mem_support (hloc K) x).mpr (S.mem_vertexSet_connectedComponentOf_self hx)
        have hfxK : ((ψ K).1 x).1 ∈ V(K.1) :=
          (hloc_mem_support (hloc K) ((ψ K).1 x)).mp (Equiv.Perm.apply_mem_support.mpr hxK)
        refine ⟨K.property.le.vertexSet_mono hfxK, ?_⟩
        exact Graph.ConnectedComponent.eq_of_mem_of_mem
          (S.mem_vertexSet_connectedComponentOf_self (K.property.le.vertexSet_mono hfxK)) hfxK
      have hcomp_bwd : ∀ (x : M.vertexSet) (hx : x.1 ∈ V(S)),
          ∃ hy : ((ψ (S.connectedComponentOf x.1 hx)).1⁻¹ x).1 ∈ V(S),
            S.connectedComponentOf ((ψ (S.connectedComponentOf x.1 hx)).1⁻¹ x).1 hy =
              S.connectedComponentOf x.1 hx := by
        intro x hx
        let K := S.connectedComponentOf x.1 hx
        have hxK : x ∈ (ψ K).1.support :=
          (hloc_mem_support (hloc K) x).mpr (S.mem_vertexSet_connectedComponentOf_self hx)
        have hbxK : ((ψ K).1⁻¹ x).1 ∈ V(K.1) :=
          (hloc_mem_support (hloc K) ((ψ K).1⁻¹ x)).mp
            (Equiv.Perm.support_inv (ψ K).1 ▸
              (Equiv.Perm.apply_mem_support (f := (ψ K).1⁻¹)).mpr
                (Equiv.Perm.support_inv (ψ K).1 ▸ hxK))
        refine ⟨K.property.le.vertexSet_mono hbxK, ?_⟩
        exact Graph.ConnectedComponent.eq_of_mem_of_mem
          (S.mem_vertexSet_connectedComponentOf_self (K.property.le.vertexSet_mono hbxK)) hbxK
      { toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ by
          dsimp only [toFun, invFun]
          by_cases hx : x.1 ∈ V(S)
          · obtain ⟨hy, hKy⟩ := hcomp_fwd x hx
            rw [dite_eq_left hx, dite_eq_left hy, hKy, ← Equiv.Perm.mul_apply, inv_mul_cancel,
              Equiv.Perm.coe_one, id_eq]
          · rw [dite_eq_right hx, dite_eq_right hx]
        right_inv := fun x ↦ by
          dsimp only [toFun, invFun]
          by_cases hx : x.1 ∈ V(S)
          · obtain ⟨hy, hKy⟩ := hcomp_bwd x hx
            rw [dite_eq_left hx, dite_eq_left hy, hKy, ← Equiv.Perm.mul_apply, mul_inv_cancel,
              Equiv.Perm.coe_one, id_eq]
          · rw [dite_eq_right hx, dite_eq_right hx] })
    (fun _ ↦ 1)

private noncomputable def sigmaToPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (S : Graph α β)
    (ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)) :
    Equiv.Perm M.vertexSet × (M.vertexSet → Option β) :=
  let _instP : DecidablePred (fun v : α ↦ v ∈ V(S)) := Classical.decPred _
  (sigmaToPerm M S ψ,
    fun x ↦ if hx : x.1 ∈ V(S) then (ψ (S.connectedComponentOf x.1 hx)).2 x else none)

private lemma sigmaToPerm_apply_of_mem {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β}
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2)
    {x : M.vertexSet} (hx : x.1 ∈ V(S)) :
    sigmaToPerm M S ψ x = (ψ (S.connectedComponentOf x.1 hx)).1 x := by
  dsimp only [sigmaToPerm]
  rw [dite_eq_left hloc]
  exact dite_eq_left hx

private lemma sigmaToPerm_apply_of_notMem {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β}
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2)
    {x : M.vertexSet} (hx : x.1 ∉ V(S)) :
    sigmaToPerm M S ψ x = x := by
  dsimp only [sigmaToPerm]
  rw [dite_eq_left hloc]
  exact dite_eq_right hx

private lemma sigmaToPair_mem_support_iff {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β}
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2)
    (x : M.vertexSet) :
    x ∈ (sigmaToPerm M S ψ).support ↔ x.1 ∈ V(S) := by
  rw [Equiv.Perm.mem_support]
  by_cases hx : x.1 ∈ V(S)
  · rw [sigmaToPerm_apply_of_mem hloc hx, iff_true_intro hx, iff_true]
    exact Equiv.Perm.mem_support.mp
      ((hloc_mem_support (hloc _) x).mpr (S.mem_vertexSet_connectedComponentOf_self hx))
  · rw [sigmaToPerm_apply_of_notMem hloc hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

private lemma sigmaToPair_mem_validPairs {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β]
    [Finite V(M.underlyingGraph)] [Finite E(M.underlyingGraph)] {i : ℕ}
    {S : Graph α β} (hS : S ∈ sachsSubgraphs M.underlyingGraph i)
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hψ : ψ ∈ compPairs M S) :
    sigmaToPair M S ψ ∈ validPairs M i := by
  classical
  obtain ⟨hSachs, hi⟩ := mem_sachsSubgraphs.mp hS
  have hloc := (mem_compPairs hSachs.le hSachs.finite_vertexSet).mp hψ
  refine (mem_validPairs M).mpr ⟨?_, fun x ↦ ?_⟩
  · have himg : (sigmaToPerm M S ψ).support.image Subtype.val =
        hSachs.finite_vertexSet.toFinset := by
      ext v
      simp only [Finset.mem_image, sigmaToPair_mem_support_iff hloc,
        hSachs.finite_vertexSet.mem_toFinset]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx,
        fun hv ↦ ⟨mkV M (hSachs.le.vertexSet_mono hv), hv, rfl⟩⟩
    dsimp only [sigmaToPair]
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      ← Set.ncard_coe_finset, hSachs.finite_vertexSet.coe_toFinset, hi]
  · dsimp only [sigmaToPair]
    by_cases hx : x.1 ∈ V(S)
    · rw [dite_eq_left hx]
      let K := S.connectedComponentOf x.1 hx
      have hxK : x ∈ (ψ K).1.support :=
        (hloc_mem_support (hloc K) x).mpr (S.mem_vertexSet_connectedComponentOf_self hx)
      have hfx := hloc_opt (hloc K) x
      cases hφx : (ψ K).2 x with
      | none => rw [hφx] at hfx; exact absurd hxK hfx
      | some e =>
        rw [hφx] at hfx
        rw [isValidEdgeAt_some, sigmaToPair_mem_support_iff hloc, sigmaToPerm_apply_of_mem hloc hx]
        exact ⟨hx, hfx.2.mono (K.property.le.trans hSachs.le)⟩
    · rw [dite_eq_right hx, isValidEdgeAt_none, sigmaToPair_mem_support_iff hloc]
      exact hx

private lemma sigmaToPerm_cycleFactorsFinset_card {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β} (hfinV : V(S).Finite)
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2) :
    (sigmaToPerm M S ψ).cycleFactorsFinset.card = S.componentCount := by
  have hfinC : Finite S.ConnectedComponent := finite_connectedComponent_of_finite_vertexSet hfinV
  let _instF : Fintype S.ConnectedComponent := @Fintype.ofFinite _ hfinC
  let _instD : DecidableEq S.ConnectedComponent := Classical.decEq _
  have himg : (sigmaToPerm M S ψ).cycleFactorsFinset =
      Finset.univ.image (fun K : S.ConnectedComponent ↦ (ψ K).1) := by
    ext c
    simp only [Equiv.Perm.mem_cycleFactorsFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc_cyc, hca⟩
      obtain ⟨x₀, hx₀⟩ := hc_cyc.nonempty_support
      have hx₀S : x₀.1 ∈ V(S) := (sigmaToPair_mem_support_iff hloc x₀).mp
        (Equiv.Perm.mem_cycleFactorsFinset_support_le
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hc_cyc, hca⟩) hx₀)
      let K := S.connectedComponentOf x₀.1 hx₀S
      refine ⟨K, ?_⟩
      have hK_mem : (ψ K).1 ∈ (sigmaToPerm M S ψ).cycleFactorsFinset := by
        rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
        refine ⟨hloc_isCycle (hloc K), fun a ha ↦ ?_⟩
        have haK : a.1 ∈ V(K.1) := (hloc_mem_support (hloc K) a).mp ha
        have haS : a.1 ∈ V(S) := K.property.le.vertexSet_mono haK
        rw [sigmaToPerm_apply_of_mem hloc haS,
          Graph.ConnectedComponent.eq_of_mem_of_mem
            (S.mem_vertexSet_connectedComponentOf_self haS) haK]
      have hc_mem : c ∈ (sigmaToPerm M S ψ).cycleFactorsFinset :=
        Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hc_cyc, hca⟩
      by_contra hne
      have hdisj :=
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (sigmaToPerm M S ψ)
          hK_mem hc_mem hne).disjoint_support
      exact Finset.disjoint_left.mp hdisj
        ((hloc_mem_support (hloc K) x₀).mpr (S.mem_vertexSet_connectedComponentOf_self hx₀S)) hx₀
    · rintro ⟨K, rfl⟩
      refine ⟨hloc_isCycle (hloc K), fun a ha ↦ ?_⟩
      have haK : a.1 ∈ V(K.1) := (hloc_mem_support (hloc K) a).mp ha
      have haS : a.1 ∈ V(S) := K.property.le.vertexSet_mono haK
      rw [sigmaToPerm_apply_of_mem hloc haS,
        Graph.ConnectedComponent.eq_of_mem_of_mem
          (S.mem_vertexSet_connectedComponentOf_self haS) haK]
  have hinj : Function.Injective (fun K : S.ConnectedComponent ↦ (ψ K).1) := by
    intro K₁ K₂ heq
    dsimp only at heq
    obtain ⟨y, hy⟩ := (hloc_isCycle (hloc K₁)).nonempty_support
    exact Graph.ConnectedComponent.eq_of_mem_of_mem
      ((hloc_mem_support (hloc K₁) y).mp hy) ((hloc_mem_support (hloc K₂) y).mp (heq ▸ hy))
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Graph.componentCount_def,
    Nat.card_eq_fintype_card]

private lemma subgraphOfPair_sigmaToPair {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β} (hSM : S ≤ M.underlyingGraph)
    (_hSachs : IsSachsSubgraph M.underlyingGraph S)
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2) :
    subgraphOfPair M (sigmaToPair M S ψ).1 (sigmaToPair M S ψ).2 = S := by
  have hvalid : ∀ x, isValidEdgeAt M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x) := by
    intro x
    dsimp only [sigmaToPair]
    by_cases hx : x.1 ∈ V(S)
    · rw [dite_eq_left hx]
      let K := S.connectedComponentOf x.1 hx
      have hxK : x ∈ (ψ K).1.support :=
        (hloc_mem_support (hloc K) x).mpr (S.mem_vertexSet_connectedComponentOf_self hx)
      have hfx := hloc_opt (hloc K) x
      cases hφx : (ψ K).2 x with
      | none => rw [hφx] at hfx; exact absurd hxK hfx
      | some e =>
        rw [hφx] at hfx
        rw [isValidEdgeAt_some, sigmaToPair_mem_support_iff hloc, sigmaToPerm_apply_of_mem hloc hx]
        exact ⟨hx, hfx.2.mono (K.property.le.trans hSM)⟩
    · rw [dite_eq_right hx, isValidEdgeAt_none, sigmaToPair_mem_support_iff hloc]
      exact hx
  refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq (subgraphOfPair_le M _ _) hSM ?_ ?_
  · ext v
    rw [vertexSet_subgraphOfPair]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (sigmaToPair_mem_support_iff hloc x).mp hx
    · intro hv
      exact ⟨mkV M (hSM.vertexSet_mono hv),
        (sigmaToPair_mem_support_iff hloc _).mpr hv, rfl⟩
  · rw [edgeSet_subgraphOfPair M hvalid]
    ext e
    simp only [Set.mem_ofPred_eq, sigmaToPair]
    constructor
    · rintro ⟨x, hx, hφx⟩
      have hxS : x.1 ∈ V(S) := (sigmaToPair_mem_support_iff hloc x).mp hx
      rw [dite_eq_left hxS] at hφx
      let K := S.connectedComponentOf x.1 hxS
      have hxK : x ∈ (ψ K).1.support :=
        (hloc_mem_support (hloc K) x).mpr (S.mem_vertexSet_connectedComponentOf_self hxS)
      have heK : e ∈ E(K.1) := by
        rw [hloc_edgeSet (hloc K), Set.mem_ofPred_eq]
        exact ⟨x, hxK, hφx⟩
      exact K.property.le.edgeSet_mono heK
    · intro he
      obtain ⟨u, v, huv⟩ := S.exists_isLink_of_mem_edgeSet he
      let K := S.connectedComponentOf u huv.left_mem
      have heK : e ∈ E(K.1) :=
        (K.property.isClosedSubgraph.inc_congr
          (S.mem_vertexSet_connectedComponentOf_self huv.left_mem)).mpr huv.inc_left |>.edge_mem
      rw [hloc_edgeSet (hloc K), Set.mem_ofPred_eq] at heK
      obtain ⟨x, hxK, hφx⟩ := heK
      have hxS : x.1 ∈ V(S) := K.property.le.vertexSet_mono ((hloc_mem_support (hloc K) x).mp hxK)
      refine ⟨x, (sigmaToPair_mem_support_iff hloc x).mpr hxS, ?_⟩
      rw [dite_eq_left hxS,
        Graph.ConnectedComponent.eq_of_mem_of_mem
          (S.mem_vertexSet_connectedComponentOf_self hxS) ((hloc_mem_support (hloc K) x).mp hxK),
        hφx]

private lemma sigmaToPair_prod_edgeVal {M : MixedMultigraph α β} [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {S : Graph α β} [Fintype S.ConnectedComponent]
    {ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β)}
    (hloc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2) :
    ∏ x : M.vertexSet, edgeVal M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x) =
      ∏ K : S.ConnectedComponent, ∏ x : M.vertexSet, edgeVal M (ψ K).1 x ((ψ K).2 x) := by
  classical
  let sS : Finset M.vertexSet := Finset.univ.filter fun x : M.vertexSet ↦ x.1 ∈ V(S)
  have hsub : ∏ x : M.vertexSet, edgeVal M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x) =
      ∏ x ∈ sS, edgeVal M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x) := by
    rw [← Finset.prod_subset (Finset.subset_univ sS)]
    intro x _ hnx
    simp only [sS, Finset.mem_filter, Finset.mem_univ, true_and] at hnx
    dsimp only [sigmaToPair]
    rw [dite_eq_right hnx, edgeVal_none]
  have hsS : sS = Finset.univ.biUnion (fun K : S.ConnectedComponent ↦ (ψ K).1.support) := by
    ext x
    simp only [sS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      hloc_mem_support (hloc _) x]
    exact ⟨fun hx ↦ ⟨S.connectedComponentOf x.1 hx,
        S.mem_vertexSet_connectedComponentOf_self hx⟩,
      fun ⟨K, hxK⟩ ↦ K.property.le.vertexSet_mono hxK⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset S.ConnectedComponent)
      (fun K ↦ (ψ K).1.support) := by
    intro K₁ _ K₂ _ hne
    dsimp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem
      ((hloc_mem_support (hloc K₁) x).mp hx₁) ((hloc_mem_support (hloc K₂) x).mp hx₂))
  rw [hsub, hsS, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun K _ ↦ ?_
  calc ∏ x ∈ (ψ K).1.support,
        edgeVal M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x)
      = ∏ x ∈ (ψ K).1.support, edgeVal M (ψ K).1 x ((ψ K).2 x) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxK : x.1 ∈ V(K.1) := (hloc_mem_support (hloc K) x).mp hx
          have hxS : x.1 ∈ V(S) := K.property.le.vertexSet_mono hxK
          have hKeq : S.connectedComponentOf x.1 hxS = K :=
            Graph.ConnectedComponent.eq_of_mem_of_mem
              (S.mem_vertexSet_connectedComponentOf_self hxS) hxK
          dsimp only [sigmaToPair]
          rw [dite_eq_left hxS, hKeq]
          cases hφx : (ψ K).2 x with
          | none => rw [edgeVal_none, edgeVal_none]
          | some e =>
            simp only [edgeVal_some]
            rw [sigmaToPerm_apply_of_mem hloc hxS, hKeq]
    _ = ∏ x : M.vertexSet, edgeVal M (ψ K).1 x ((ψ K).2 x) := by
          rw [← Finset.prod_subset (Finset.subset_univ (ψ K).1.support)]
          intro x _ hnx
          have hfx := hloc_opt (hloc K) x
          cases hφx : (ψ K).2 x with
          | none => rw [edgeVal_none]
          | some e => rw [hφx] at hfx; exact absurd hfx.1 hnx

private lemma charpolyCoeff_eq_sum_sachsWeight_of_le_aux (M : MixedMultigraph α β)
    (instF : Fintype M.vertexSet) (instD : DecidableEq M.vertexSet) [Finite M.edgeSet]
    (instDE : DecidableEq β) [Finite V(M.underlyingGraph)] [Finite E(M.underlyingGraph)]
    (i : ℕ) (hi : i ≤ M.order) :
    M.charpolyCoeff i = ∑ S ∈ sachsSubgraphs M.underlyingGraph i, M.sachsWeight S := by
  let _ := instF
  let _ := instD
  let _ := instDE
  rw [charpolyCoeff_eq_sum_validPairs M i hi]
  have hbij :
      ∑ p ∈ validPairs M i,
        (-1 : ℂ) ^ p.1.cycleFactorsFinset.card * ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x) =
      ∑ p ∈ (sachsSubgraphs M.underlyingGraph i).sigma (compPairs M),
        (-1 : ℂ) ^ (sigmaToPair M p.1 p.2).1.cycleFactorsFinset.card *
          ∏ x : M.vertexSet,
            edgeVal M (sigmaToPair M p.1 p.2).1 x ((sigmaToPair M p.1 p.2).2 x) := by
    refine (Finset.sum_bij (fun p _ ↦ sigmaToPair M p.1 p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · rintro ⟨S, ψ⟩ hp
      rw [Finset.mem_sigma] at hp
      exact sigmaToPair_mem_validPairs hp.1 hp.2
    · rintro ⟨S₁, ψ₁⟩ h₁ ⟨S₂, ψ₂⟩ h₂ heq
      rw [Finset.mem_sigma, mem_sachsSubgraphs] at h₁ h₂
      dsimp only at h₁ h₂ heq
      have hloc₁ := (mem_compPairs h₁.1.1.le h₁.1.1.finite_vertexSet).mp h₁.2
      have hloc₂ := (mem_compPairs h₂.1.1.le h₂.1.1.finite_vertexSet).mp h₂.2
      have hSeq : S₁ = S₂ := by
        have heq1 : (sigmaToPair M S₁ ψ₁).1 = (sigmaToPair M S₂ ψ₂).1 := congrArg Prod.fst heq
        have heq2 : (sigmaToPair M S₁ ψ₁).2 = (sigmaToPair M S₂ ψ₂).2 := congrArg Prod.snd heq
        rw [← subgraphOfPair_sigmaToPair h₁.1.1.le h₁.1.1 hloc₁, heq1, heq2,
          subgraphOfPair_sigmaToPair h₂.1.1.le h₂.1.1 hloc₂]
      subst hSeq
      congr 1
      funext K
      refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (funext fun x ↦ ?_)
      · by_cases hx : x.1 ∈ V(K.1)
        · have hxS : x.1 ∈ V(S₁) := K.property.le.vertexSet_mono hx
          have hK : S₁.connectedComponentOf x.1 hxS = K :=
            Graph.ConnectedComponent.eq_of_mem_of_mem
              (S₁.mem_vertexSet_connectedComponentOf_self hxS) hx
          have h1 := congrArg (fun q ↦ q.1 x) heq
          dsimp only [sigmaToPair] at h1
          rw [sigmaToPerm_apply_of_mem hloc₁ hxS, sigmaToPerm_apply_of_mem hloc₂ hxS, hK] at h1
          exact h1
        · have hx1 : x ∉ (ψ₁ K).1.support := mt (hloc_mem_support (hloc₁ K) x).mp hx
          have hx2 : x ∉ (ψ₂ K).1.support := mt (hloc_mem_support (hloc₂ K) x).mp hx
          rw [Equiv.Perm.notMem_support.mp hx1, Equiv.Perm.notMem_support.mp hx2]
      · by_cases hx : x.1 ∈ V(K.1)
        · have hxS : x.1 ∈ V(S₁) := K.property.le.vertexSet_mono hx
          have hK : S₁.connectedComponentOf x.1 hxS = K :=
            Graph.ConnectedComponent.eq_of_mem_of_mem
              (S₁.mem_vertexSet_connectedComponentOf_self hxS) hx
          have h2 := congrArg (fun q ↦ q.2 x) heq
          dsimp only [sigmaToPair] at h2
          rw [dite_eq_left hxS, dite_eq_left hxS, hK] at h2
          exact h2
        · have hx1 : x ∉ (ψ₁ K).1.support := mt (hloc_mem_support (hloc₁ K) x).mp hx
          have hx2 : x ∉ (ψ₂ K).1.support := mt (hloc_mem_support (hloc₂ K) x).mp hx
          have hf1 := hloc_opt (hloc₁ K) x
          have hf2 := hloc_opt (hloc₂ K) x
          cases hφ1 : (ψ₁ K).2 x with
          | none =>
            cases hφ2 : (ψ₂ K).2 x with
            | none => rfl
            | some e => rw [hφ2] at hf2; exact absurd hf2.1 hx2
          | some e => rw [hφ1] at hf1; exact absurd hf1.1 hx1
    · rintro ⟨σ, φ⟩ hp
      have hpS := subgraphOfPair_mem_sachsSubgraphs M hp
      obtain ⟨hcard, hvalid⟩ := (mem_validPairs M).mp hp
      dsimp only at hcard hvalid
      let S := subgraphOfPair M σ φ
      have hSachs := (mem_sachsSubgraphs.mp hpS).1
      let ψ : S.ConnectedComponent → Equiv.Perm M.vertexSet × (M.vertexSet → Option β) :=
        fun K ↦ let c := (exists_factor_of_component M hvalid K).choose
          (c, restrictOpt c φ)
      have hψ_loc : ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2 := by
        intro K
        dsimp only [ψ]
        have hc := (exists_factor_of_component M hvalid K).choose_spec
        have hfl := factor_isLocalPair M hvalid hc.1
        rwa [← hc.2] at hfl
      refine ⟨⟨S, ψ⟩, Finset.mem_sigma.mpr ⟨hpS,
        (mem_compPairs hSachs.le hSachs.finite_vertexSet).mpr hψ_loc⟩, ?_⟩
      refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (funext fun x ↦ ?_)
      · by_cases hx : x.1 ∈ V(S)
        · rw [show (sigmaToPair M S ψ).1 x = sigmaToPerm M S ψ x from rfl,
            sigmaToPerm_apply_of_mem hψ_loc hx]
          let K := S.connectedComponentOf x.1 hx
          have hc := (exists_factor_of_component M hvalid K).choose_spec
          have hxK : x.1 ∈ V(K.1) := S.mem_vertexSet_connectedComponentOf_self hx
          rw [hc.2, mem_vertexSet_subgraphOfPair] at hxK
          exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1).2 x hxK
        · rw [show (sigmaToPair M S ψ).1 x = sigmaToPerm M S ψ x from rfl,
            sigmaToPerm_apply_of_notMem hψ_loc hx]
          have hnx : x ∉ σ.support := mt (mem_vertexSet_subgraphOfPair M).mpr hx
          exact (Equiv.Perm.notMem_support.mp hnx).symm
      · dsimp only [sigmaToPair]
        by_cases hx : x.1 ∈ V(S)
        · rw [dite_eq_left hx]
          let K := S.connectedComponentOf x.1 hx
          have hc := (exists_factor_of_component M hvalid K).choose_spec
          have hxK : x.1 ∈ V(K.1) := S.mem_vertexSet_connectedComponentOf_self hx
          rw [hc.2, mem_vertexSet_subgraphOfPair] at hxK
          exact ite_eq_left_iff.mpr fun hnx ↦ absurd hxK hnx
        · rw [dite_eq_right hx]
          have hnx : x ∉ σ.support := mt (mem_vertexSet_subgraphOfPair M).mpr hx
          have hv := hvalid x
          cases hφx : φ x with
          | none => rfl
          | some e => rw [hφx, isValidEdgeAt_some] at hv; exact absurd hv.1 hnx
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hSachs, _⟩ := mem_sachsSubgraphs.mp hS
  have hfinC : Finite S.ConnectedComponent :=
    finite_connectedComponent_of_finite_vertexSet hSachs.finite_vertexSet
  let _instFC : Fintype S.ConnectedComponent := @Fintype.ofFinite _ hfinC
  let _instDC : DecidableEq S.ConnectedComponent := Classical.decEq _
  let _instDP : DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1) :=
    Classical.decPred _
  have hloc_of : ∀ ψ ∈ compPairs M S,
      ∀ K : S.ConnectedComponent, IsLocalPair M K.1 (ψ K).1 (ψ K).2 := fun ψ hψ ↦
    (mem_compPairs hSachs.le hSachs.finite_vertexSet).mp hψ
  have hcongr :
      ∑ ψ ∈ compPairs M S,
        (-1 : ℂ) ^ (sigmaToPair M S ψ).1.cycleFactorsFinset.card *
          ∏ x : M.vertexSet, edgeVal M (sigmaToPair M S ψ).1 x ((sigmaToPair M S ψ).2 x) =
      ∑ ψ ∈ compPairs M S,
        (-1 : ℂ) ^ S.componentCount *
          ∏ K : S.ConnectedComponent, ∏ x : M.vertexSet, edgeVal M (ψ K).1 x ((ψ K).2 x) := by
    refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    have hloc := hloc_of ψ hψ
    rw [sigmaToPair_prod_edgeVal hloc,
      show (sigmaToPair M S ψ).1 = sigmaToPerm M S ψ from rfl,
      sigmaToPerm_cycleFactorsFinset_card hSachs.finite_vertexSet hloc]
  rw [hcongr, ← Finset.mul_sum]
  have hcomp_eq : compPairs M S =
      Fintype.piFinset fun K : S.ConnectedComponent ↦ localPairs M K.1 := by
    dsimp only [compPairs]
    rw [dite_eq_left hfinC]
  have hprod_sum :
      (∏ K : S.ConnectedComponent,
        ∑ p ∈ localPairs M K.1, ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x)) =
      ∑ ψ ∈ Fintype.piFinset (fun K : S.ConnectedComponent ↦ localPairs M K.1),
        ∏ K : S.ConnectedComponent, ∏ x : M.vertexSet, edgeVal M (ψ K).1 x ((ψ K).2 x) :=
    Finset.prod_univ_sum (fun K : S.ConnectedComponent ↦ localPairs M K.1)
      (fun (_ : S.ConnectedComponent) p ↦ ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x))
  rw [hcomp_eq, ← hprod_sum, M.sachsWeight_eq_prod_ite]
  refine congrArg ((-1 : ℂ) ^ S.componentCount * ·) (Finset.prod_congr rfl fun K _ ↦ ?_)
  rcases hSachs.component_mem K with hi | hc
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hi hc.not_isIsolatedEdgeGraph]
    exact localPairs_sum_of_isIsolatedEdgeGraph M (K.property.le.trans hSachs.le) hi
  · rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hc hnc]
    exact localPairs_sum_of_isCycleGraph M (K.property.le.trans hSachs.le) hc

private lemma charpolyCoeff_eq_sum_sachsWeight_of_le (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] [Finite V(M.underlyingGraph)] [Finite E(M.underlyingGraph)]
    (i : ℕ) (hi : i ≤ M.order) :
    M.charpolyCoeff i = ∑ S ∈ sachsSubgraphs M.underlyingGraph i, M.sachsWeight S :=
  charpolyCoeff_eq_sum_sachsWeight_of_le_aux M (Fintype.ofFinite M.vertexSet)
    (Classical.decEq M.vertexSet) (Classical.decEq β) i hi

end SachsDecomposition

namespace MixedMultigraph

variable {α : Type u} {β : Type v}

/-- Theorem 2.1: For every `i : ℕ`, the coefficient $c_i$ of $\lambda^{n-i}$ in
$\Phi(M, \lambda)$ equals the sum of signed Sachs weights $\sum_S (-1)^{r(S)} \prod_{C \subset S}
\nu(C)$ over all Sachs subgraphs $S$ of order $i$ in $G(M)$. -/
theorem charpolyCoeff_eq_sum_sachsWeight (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] (i : ℕ) :
    M.charpolyCoeff i =
      ∑ S ∈ @sachsSubgraphs _ _ M.underlyingGraph
        (M.vertexSet_def ▸ ‹Finite M.vertexSet›) (M.edgeSet_def ▸ ‹Finite M.edgeSet›) i,
        M.sachsWeight S := by
  let _ : Finite V(M.underlyingGraph) := M.vertexSet_def ▸ ‹Finite M.vertexSet›
  let _ : Finite E(M.underlyingGraph) := M.edgeSet_def ▸ ‹Finite M.edgeSet›
  by_cases hi : i ≤ M.order
  · exact charpolyCoeff_eq_sum_sachsWeight_of_le M i hi
  · have hgt : M.order < i := Nat.lt_of_not_ge hi
    have hV : V(M.underlyingGraph).ncard < i := by simpa [MixedMultigraph.order_def] using hgt
    rw [M.charpolyCoeff_of_gt hgt, sachsSubgraphs_of_ncard_lt M.underlyingGraph hV,
      Finset.sum_empty]

/-- Polynomial form of Theorem 2.1: $\Phi(M, \lambda) = \sum_{i=0}^n
\left(\sum_{S \in \mathcal{E}_i(M)} \mathrm{wt}_S(M)\right) \lambda^{n-i}$. -/
theorem charpoly_eq_sum_sachsWeight (M : MixedMultigraph α β) [Finite M.vertexSet]
    [Finite M.edgeSet] :
    M.charpoly =
      ∑ i ∈ Finset.range (M.order + 1),
        Polynomial.C (∑ S ∈ @sachsSubgraphs _ _ M.underlyingGraph
          (M.vertexSet_def ▸ ‹Finite M.vertexSet›) (M.edgeSet_def ▸ ‹Finite M.edgeSet›) i,
          M.sachsWeight S) * Polynomial.X ^ (M.order - i) := by
  rw [M.charpoly_eq_sum_charpolyCoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [M.charpolyCoeff_eq_sum_sachsWeight i]

end MixedMultigraph

end Papers.arxiv_2206_12777
