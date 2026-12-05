module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.EdgeCliquePartition

import Mathlib.Data.Fintype.Sum

/-!
# Matching-Double Construction and Iterated Supergraph Families

This module formalizes the Section 2 matching-double construction (`matchingDouble`), its
canonical lifted edge clique partition (`matchingDoubleECP`), the permutation-independent content
formula `edgeCliqueContent (matchingDouble G π) = 2 * edgeCliqueContent G + Fintype.card V`,
content-decomposition invariance across arbitrary matching permutations, and the iterated
matching-double family proving Theorem 2.5 (`exists_connected_supergraph_maxEcpCliqueDegree_eq`).

## Main declarations

* **Matching double and connectivity**: `matchingDouble`, `instDecidableRelMatchingDoubleAdj`,
  `matchingDouble_adj_inl_inl`, `matchingDouble_adj_inr_inr`, `matchingDouble_adj_inl_inr`,
  `matchingDouble_adj_inr_inl`, `inlMatchingDouble`, `inrMatchingDouble`,
  `inlMatchingDouble_apply`, `inrMatchingDouble_apply`, `connected_matchingDouble`.
* **Lifted edge clique partitions, clique degrees, and content invariance**: `matchingDoubleECP`,
  `matchingDoubleECP_def`, `IsEdgeCliquePartition.matchingDoubleECP`,
  `ecpCliqueDegree_matchingDoubleECP_inl`, `ecpCliqueDegree_matchingDoubleECP_inr`,
  `maxEcpCliqueDegree_matchingDoubleECP`, `IsEdgeCliquePartition.card_matchingDoubleECP`,
  `edgeCliqueContent_matchingDouble`, `IsContentDecomp.matchingDoubleECP`.
* **Iterated matching-double family and Theorem 2.5**: `iteratedMatchingVerts`,
  `instFintypeIteratedMatchingVerts`, `instDecidableEqIteratedMatchingVerts`,
  `instNonemptyIteratedMatchingVerts`, `iteratedMatchingGraph`,
  `instDecidableRelIteratedMatchingGraphAdj`, `iteratedMatchingEmbedding`,
  `iteratedMatchingECP`, `connected_iteratedMatchingGraph`,
  `IsEdgeCliquePartition.iteratedMatchingECP`, `maxEcpCliqueDegree_iteratedMatchingECP`,
  `IsContentDecomp.iteratedMatchingECP`, `exists_connected_supergraph_maxEcpCliqueDegree_eq`.

## Source correspondence

Corresponds to Section 2 (`main.tex:179-203`,  and
`\eqref{family_of graphs}`) of Domingos M. Cardoso, Inês Serôdio Costa, and Rui Duarte,
*Sharp bounds on the least eigenvalue of a graph determined from edge clique partitions*
(`arXiv:2201.01224`):
* `main.tex:179-196`: `matchingDouble`, `matchingDoubleECP`,
  `connected_matchingDouble`, `IsEdgeCliquePartition.matchingDoubleECP`,
  `maxEcpCliqueDegree_matchingDoubleECP`, `iteratedMatchingVerts`, `iteratedMatchingGraph`,
  `iteratedMatchingEmbedding`, `iteratedMatchingECP`, `connected_iteratedMatchingGraph`,
  `IsEdgeCliquePartition.iteratedMatchingECP`, `maxEcpCliqueDegree_iteratedMatchingECP`,
  `exists_connected_supergraph_maxEcpCliqueDegree_eq`.
* `main.tex:198-202` (`\eqref{family_of graphs}`): `IsEdgeCliquePartition.card_matchingDoubleECP`,
  `edgeCliqueContent_matchingDouble`, `IsContentDecomp.matchingDoubleECP`,
  `IsContentDecomp.iteratedMatchingECP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph

/-! ### 1. Matching-double construction, embeddings, and connectivity -/

section MatchingDouble

/-- The *matching double* of a graph `G` along a vertex permutation `π`: two disjoint copies of
`G` on `V ⊕ V` joined by the perfect matching connecting `Sum.inl v` to `Sum.inr (π v)` for each
`v : V`. -/
@[expose] def matchingDouble {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V) :
    SimpleGraph (V ⊕ V) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => π u = v
    | Sum.inr v, Sum.inl u => π u = v
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

/-- Decidability instance for adjacency in `matchingDouble G π`. -/
instance instDecidableRelMatchingDoubleAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Equiv.Perm V) : DecidableRel (matchingDouble G π).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inr u, Sum.inr v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr v => inferInstanceAs (Decidable (π u = v))
  | Sum.inr v, Sum.inl u => inferInstanceAs (Decidable (π u = v))

@[simp] theorem matchingDouble_adj_inl_inl {V : Type*} {G : SimpleGraph V} {π : Equiv.Perm V}
    {u v : V} : (matchingDouble G π).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem matchingDouble_adj_inr_inr {V : Type*} {G : SimpleGraph V} {π : Equiv.Perm V}
    {u v : V} : (matchingDouble G π).Adj (Sum.inr u) (Sum.inr v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem matchingDouble_adj_inl_inr {V : Type*} {G : SimpleGraph V} {π : Equiv.Perm V}
    {u v : V} : (matchingDouble G π).Adj (Sum.inl u) (Sum.inr v) ↔ π u = v := Iff.rfl

@[simp] theorem matchingDouble_adj_inr_inl {V : Type*} {G : SimpleGraph V} {π : Equiv.Perm V}
    {u v : V} : (matchingDouble G π).Adj (Sum.inr v) (Sum.inl u) ↔ π u = v := Iff.rfl

/-- Canonical induced graph embedding of `G` onto the left copy of `matchingDouble G π`. -/
def inlMatchingDouble {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V) :
    G ↪g matchingDouble G π :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

/-- Canonical induced graph embedding of `G` onto the right copy of `matchingDouble G π`. -/
def inrMatchingDouble {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V) :
    G ↪g matchingDouble G π :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

@[simp] theorem inlMatchingDouble_apply {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V)
    (v : V) : inlMatchingDouble G π v = Sum.inl v := by rfl

@[simp] theorem inrMatchingDouble_apply {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V)
    (v : V) : inrMatchingDouble G π v = Sum.inr v := by rfl

/-- If `G` is connected, then `matchingDouble G π` is connected for every permutation `π`. -/
theorem connected_matchingDouble {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (π : Equiv.Perm V) : (matchingDouble G π).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hinl : ∀ u v : V, (matchingDouble G π).Reachable (Sum.inl u) (Sum.inl v) := fun u v ↦
    (hG u v).map (inlMatchingDouble G π).toHom
  have hinr : ∀ w : V, (matchingDouble G π).Reachable (Sum.inr w) (Sum.inl (π.symm w)) :=
    fun w ↦ Adj.reachable (by simp)
  refine @Connected.mk _ (matchingDouble G π) (fun x y ↦ ?_) ⟨Sum.inl v₀⟩
  cases x with
  | inl u => cases y with
    | inl v => exact hinl u v
    | inr w => exact (hinl u (π.symm w)).trans (hinr w).symm
  | inr w₁ => cases y with
    | inl v => exact (hinr w₁).trans (hinl (π.symm w₁) v)
    | inr w₂ => exact (hinr w₁).trans ((hinl (π.symm w₁) (π.symm w₂)).trans (hinr w₂).symm)

end MatchingDouble

/-! ### 2. Lifted edge clique partitions, clique degrees, and content invariance -/

section MatchingDoubleECP

private lemma ecp_part_image_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ↪g H)
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    {E' : Finset (Sym2 V)} (hE' : E' ∈ P) :
    (E'.image (Sym2.map (φ : V → W))).Nonempty ∧
      E'.image (Sym2.map (φ : V → W)) ⊆ H.edgeFinset ∧
      ∀ ⦃x y : W⦄, x ∈ edgeEndVerts (E'.image (Sym2.map (φ : V → W))) →
        y ∈ edgeEndVerts (E'.image (Sym2.map (φ : V → W))) → x ≠ y →
        s(x, y) ∈ E'.image (Sym2.map (φ : V → W)) := by
  refine ⟨(hP.nonempty_of_mem hE').image _, fun e' he' ↦ ?_, fun {x y} hx hy hxy ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    induction e using Sym2.ind with | _ u v =>
    exact mem_edgeFinset.mpr
      (φ.map_rel_iff.mpr (mem_edgeFinset.mp (hP.subset_edgeFinset hE' he)))
  · rw [edgeEndVerts_image_sym2Map] at hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr
      ⟨s(u, v), hP.mk_mem_of_mem_edgeEndVerts hE' hu hv fun hEq ↦ hxy (congrArg φ hEq), rfl⟩

private lemma edgeCliqueContent_le_card_filter_range_of_embedding {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ↪g H)
    (hIso : ∀ {K : Set W}, H.IsClique K → ∀ u₁ u₂ : V, u₁ ≠ u₂ →
      φ u₁ ∈ K → φ u₂ ∈ K → ∀ w ∈ K, ∃ u : V, φ u = w)
    {Q : Finset (Finset (Sym2 W))} (hQ : IsEdgeCliquePartition H Q) :
    edgeCliqueContent G ≤
      #(Q.filter fun E' ↦ ∀ w ∈ edgeEndVerts E', ∃ u : V, φ u = w) := by
  let Qφ := Q.filter fun E' ↦ ∀ w ∈ edgeEndVerts E', ∃ u : V, φ u = w
  let K : Finset (Sym2 W) → Finset V :=
    fun E' ↦ Finset.univ.filter fun u ↦ φ u ∈ edgeEndVerts E'
  have himgK : ∀ E' ∈ Qφ, (K E').image φ = edgeEndVerts E' := fun E' hE' ↦ by
    ext w; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hw ↦ let ⟨u, hu⟩ := (Finset.mem_filter.mp hE').2 w hw; ⟨u, hu ▸ hw, hu⟩⟩
    rintro ⟨u, hu, rfl⟩; exact hu
  have hC : G.IsEdgeDisjointCliqueDecomp (Qφ.image K) := by
    rw [isEdgeDisjointCliqueDecomp_def]
    refine ⟨fun S hS ↦ ?_, fun S₁ h₁ S₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
    · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hS
      have hE'Q := (Finset.mem_filter.mp hE').1
      refine ⟨fun a ha b hb hab ↦ φ.map_rel_iff.mp (hQ.isClique_edgeEndVerts E' hE'Q
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (φ.injective.ne hab)), ?_⟩
      have hc := Finset.card_image_of_injective (K E') φ.injective
      rw [himgK E' hE'] at hc; exact hc ▸ hQ.two_le_card_edgeEndVerts E' hE'Q
    · obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp h₂
      have hsub : (K E₁ ∩ K E₂).image φ ⊆ edgeEndVerts E₁ ∩ edgeEndVerts E₂ := fun _ hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2,
           (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2⟩
      have hne_ev : edgeEndVerts E₁ ≠ edgeEndVerts E₂ := fun hEq ↦ hne (congrArg K (by
        rw [hQ.eq_cliqueEdgeFinset_edgeEndVerts E₁ (Finset.mem_filter.mp hE₁).1,
            hQ.eq_cliqueEdgeFinset_edgeEndVerts E₂ (Finset.mem_filter.mp hE₂).1, hEq]))
      calc #(K E₁ ∩ K E₂) = #((K E₁ ∩ K E₂).image φ) :=
              (Finset.card_image_of_injective _ φ.injective).symm
        _ ≤ #(edgeEndVerts E₁ ∩ edgeEndVerts E₂) := Finset.card_le_card hsub
        _ ≤ 1 := hQ.isEdgeDisjointCliqueDecomp_image_edgeEndVerts.card_inter_le_one
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hE₁).1)
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hE₂).1) hne_ev
    · obtain ⟨E', ⟨hE'Q, heE'⟩, _⟩ :=
        hQ.unique_mem_of_mem_edgeFinset s(φ u, φ v) (mem_edgeFinset.mpr (φ.map_rel_iff.mpr huv))
      have hφu : φ u ∈ edgeEndVerts E' :=
        mem_edgeEndVerts.mpr ⟨s(φ u, φ v), heE', Sym2.mem_mk_left _ _⟩
      have hφv : φ v ∈ edgeEndVerts E' :=
        mem_edgeEndVerts.mpr ⟨s(φ u, φ v), heE', Sym2.mem_mk_right _ _⟩
      have hE'φ : E' ∈ Qφ := Finset.mem_filter.mpr
        ⟨hE'Q, fun w hw ↦ hIso (hQ.isClique_edgeEndVerts E' hE'Q) u v huv.ne hφu hφv w hw⟩
      exact ⟨K E', Finset.mem_image_of_mem K hE'φ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hφu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hφv⟩⟩
  calc edgeCliqueContent G ≤ #((Qφ.image K).image cliqueEdgeFinset) :=
          (isEdgeCliquePartition_image_cliqueEdgeFinset hC).edgeCliqueContent_le
    _ = #(Qφ.image K) := card_image_cliqueEdgeFinset_of_isEdgeDisjointCliqueDecomp hC
    _ ≤ #Qφ := Finset.card_image_le

private lemma not_mem_image_inl_of_mem_inr {V : Type*} [DecidableEq V]
    {E₁ E₂ : Finset (Sym2 V)} {e : Sym2 (V ⊕ V)}
    (h₁ : e ∈ E₁.image (Sym2.map (Sum.inl : V → V ⊕ V)))
    (h₂ : e ∈ E₂.image (Sym2.map (Sum.inr : V → V ⊕ V))) : False := by
  obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp h₂
  induction a₁ using Sym2.ind with | _ u _ =>
  induction a₂ using Sym2.ind with | _ w _ => simp at hEq

private lemma not_mk_inl_inr_mem_image_inl {V : Type*} [DecidableEq V] {E' : Finset (Sym2 V)}
    {u w : V} (h : s(Sum.inl u, Sum.inr w) ∈ E'.image (Sym2.map (Sum.inl : V → V ⊕ V))) :
    False := by
  obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
  induction a using Sym2.ind with | _ _ _ => simp at hEq

private lemma not_mk_inl_inr_mem_image_inr {V : Type*} [DecidableEq V] {E' : Finset (Sym2 V)}
    {u w : V} (h : s(Sum.inl u, Sum.inr w) ∈ E'.image (Sym2.map (Sum.inr : V → V ⊕ V))) :
    False := by
  obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
  induction a using Sym2.ind with | _ _ _ => simp at hEq

private lemma matching_cross_edge_inj {V : Type*} (π : Equiv.Perm V) :
    Function.Injective
      (fun v : V ↦ ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V)))) := by
  intro u v hEq
  rcases Sym2.eq_iff.mp (Finset.singleton_injective hEq) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Sum.inl.inj h1
  · exact absurd h1 (by simp)

section FiniteMatchingDouble

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical extension of an edge family `P` on `V` to `V ⊕ V` along `π`: the copy of `P` on
`Sum.inl`, the copy of `P` on `Sum.inr`, and the singleton matching edges
`{s(Sum.inl v, Sum.inr (π v))}` for `v : V`. -/
@[expose] def matchingDoubleECP (P : Finset (Finset (Sym2 V))) (π : Equiv.Perm V) :
    Finset (Finset (Sym2 (V ⊕ V))) :=
  P.image (fun E' ↦ E'.image (Sym2.map (Sum.inl : V → V ⊕ V))) ∪
    P.image (fun E' ↦ E'.image (Sym2.map (Sum.inr : V → V ⊕ V))) ∪
    Finset.univ.image (fun v : V ↦ ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V))))

/-- Definitional expansion of `matchingDoubleECP`. -/
theorem matchingDoubleECP_def (P : Finset (Finset (Sym2 V))) (π : Equiv.Perm V) :
    matchingDoubleECP P π = P.image (fun E' ↦ E'.image (Sym2.map (Sum.inl : V → V ⊕ V))) ∪
      P.image (fun E' ↦ E'.image (Sym2.map (Sum.inr : V → V ⊕ V))) ∪
      Finset.univ.image (fun v : V ↦ ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V)))) :=
  by rfl

/-- If `P` is an edge clique partition of `G`, then `matchingDoubleECP P π` is an edge clique
partition of `matchingDouble G π`. -/
theorem IsEdgeCliquePartition.matchingDoubleECP {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) (π : Equiv.Perm V) :
    IsEdgeCliquePartition (matchingDouble G π) (arxiv_2201_01224.matchingDoubleECP P π) := by
  have h1 : ∀ F ∈ arxiv_2201_01224.matchingDoubleECP P π, F.Nonempty ∧
      F ⊆ (matchingDouble G π).edgeFinset ∧ ∀ ⦃x y : V ⊕ V⦄,
        x ∈ edgeEndVerts F → y ∈ edgeEndVerts F → x ≠ y → s(x, y) ∈ F := fun F hF ↦ by
    rw [matchingDoubleECP_def] at hF
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hF
    rcases hF with (⟨E', hE', rfl⟩ | ⟨E', hE', rfl⟩) | ⟨v, rfl⟩
    · exact ecp_part_image_embedding (inlMatchingDouble G π) hP hE'
    · exact ecp_part_image_embedding (inrMatchingDouble G π) hP hE'
    · refine ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr (by simp),
        fun {x y} hx hy hxy ↦ ?_⟩
      rw [edgeEndVerts_singleton_mk] at hx hy; rw [Finset.mem_singleton, Sym2.eq_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hxy
  rw [isEdgeCliquePartition_def]
  refine ⟨h1, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_,
    Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun F hF ↦ (h1 F hF).2.1) fun e he ↦ ?_⟩
  · rw [matchingDoubleECP_def] at hF₁ hF₂
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hF₁ hF₂
    change Disjoint F₁ F₂; refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases hF₁ with (⟨E₁, hE₁, rfl⟩ | ⟨E₁, hE₁, rfl⟩) | ⟨v₁, rfl⟩ <;>
      rcases hF₂ with (⟨E₂, hE₂, rfl⟩ | ⟨E₂, hE₂, rfl⟩) | ⟨v₂, rfl⟩
    · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.map.injective Sum.inl_injective hEq.symm with rfl
      exact Finset.disjoint_left.mp
        (hP.pairwiseDisjoint hE₁ hE₂ fun hE ↦ hne (congrArg _ hE)) ha₁ ha₂
    · exact not_mem_image_inl_of_mem_inr he₁ he₂
    · rw [Finset.mem_singleton] at he₂; subst he₂; exact not_mk_inl_inr_mem_image_inl he₁
    · exact not_mem_image_inl_of_mem_inr he₂ he₁
    · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.map.injective Sum.inr_injective hEq.symm with rfl
      exact Finset.disjoint_left.mp
        (hP.pairwiseDisjoint hE₁ hE₂ fun hE ↦ hne (congrArg _ hE)) ha₁ ha₂
    · rw [Finset.mem_singleton] at he₂; subst he₂; exact not_mk_inl_inr_mem_image_inr he₁
    · rw [Finset.mem_singleton] at he₁; subst he₁; exact not_mk_inl_inr_mem_image_inl he₂
    · rw [Finset.mem_singleton] at he₁; subst he₁; exact not_mk_inl_inr_mem_image_inr he₂
    · rw [Finset.mem_singleton] at he₁ he₂; exact hne (congrArg _ (he₁.symm.trans he₂))
  · rw [matchingDoubleECP_def, Finset.mem_biUnion]
    induction e using Sym2.ind with | _ x y =>
    have hadj : (matchingDouble G π).Adj x y := mem_edgeFinset.mp he
    cases x with
    | inl u => cases y with
      | inl v =>
        obtain ⟨E', ⟨hE', heE'⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset s(u, v)
          (mem_edgeFinset.mpr (matchingDouble_adj_inl_inl.mp hadj))
        exact ⟨E'.image (Sym2.map Sum.inl),
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hE')),
          Finset.mem_image_of_mem _ heE'⟩
      | inr w =>
        rw [matchingDouble_adj_inl_inr] at hadj; subst hadj
        exact ⟨{s(Sum.inl u, Sum.inr (π u))},
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          Finset.mem_singleton_self _⟩
    | inr w => cases y with
      | inl u =>
        rw [matchingDouble_adj_inr_inl] at hadj; subst hadj
        exact ⟨{s(Sum.inl u, Sum.inr (π u))},
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          by rw [id_eq, Finset.mem_singleton, Sym2.eq_swap]⟩
      | inr v =>
        obtain ⟨E', ⟨hE', heE'⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset s(w, v)
          (mem_edgeFinset.mpr (matchingDouble_adj_inr_inr.mp hadj))
        exact ⟨E'.image (Sym2.map Sum.inr),
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hE')),
          Finset.mem_image_of_mem _ heE'⟩

/-- Clique degree of a left vertex `Sum.inl v` in `matchingDoubleECP P π`. -/
@[simp] theorem ecpCliqueDegree_matchingDoubleECP_inl (P : Finset (Finset (Sym2 V)))
    (π : Equiv.Perm V) (v : V) :
    ecpCliqueDegree (matchingDoubleECP P π) (Sum.inl v) = ecpCliqueDegree P v + 1 := by
  let fL : Finset (Sym2 V) → Finset (Sym2 (V ⊕ V)) :=
    fun E' ↦ E'.image (Sym2.map (Sum.inl : V → V ⊕ V))
  have hfL_inj : Function.Injective fL :=
    Finset.image_injective (Sym2.map.injective Sum.inl_injective)
  have hfilter : (matchingDoubleECP P π).filter (fun F ↦ Sum.inl v ∈ edgeEndVerts F) =
      insert ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V)))
        ((P.filter fun E' ↦ v ∈ edgeEndVerts E').image fL) := by
    ext F
    simp only [matchingDoubleECP_def, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨(⟨E', hE', rfl⟩ | ⟨E', _, rfl⟩) | ⟨u, rfl⟩, hvF⟩
      · rw [edgeEndVerts_image_sym2Map, Finset.mem_image] at hvF
        obtain ⟨u, hu, hEq⟩ := hvF; rw [Sum.inl.inj hEq] at hu; exact Or.inr ⟨E', ⟨hE', hu⟩, rfl⟩
      · rw [edgeEndVerts_image_sym2Map, Finset.mem_image] at hvF
        obtain ⟨_, _, hEq⟩ := hvF; exact absurd hEq (by simp)
      · rw [edgeEndVerts_singleton_mk, Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with hEq | hEq
        · rw [Sum.inl.inj hEq]; exact Or.inl rfl
        · exact absurd hEq (by simp)
    · rintro (rfl | ⟨E', ⟨hE', hvE'⟩, rfl⟩)
      · exact ⟨Or.inr ⟨v, rfl⟩,
          by rw [edgeEndVerts_singleton_mk]; exact Finset.mem_insert_self _ _⟩
      · exact ⟨Or.inl (Or.inl ⟨E', hE', rfl⟩),
          by rw [edgeEndVerts_image_sym2Map]; exact Finset.mem_image_of_mem Sum.inl hvE'⟩
  have hnotMem : ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V))) ∉
      (P.filter fun E' ↦ v ∈ edgeEndVerts E').image fL := fun hmem ↦ by
    obtain ⟨E', _, hEq⟩ := Finset.mem_image.mp hmem
    exact not_mk_inl_inr_mem_image_inl (hEq ▸ Finset.mem_singleton_self _)
  rw [ecpCliqueDegree_def, hfilter, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ hfL_inj, ← ecpCliqueDegree_def, Nat.add_comm]

/-- Clique degree of a right vertex `Sum.inr w` in `matchingDoubleECP P π`. -/
@[simp] theorem ecpCliqueDegree_matchingDoubleECP_inr (P : Finset (Finset (Sym2 V)))
    (π : Equiv.Perm V) (w : V) :
    ecpCliqueDegree (matchingDoubleECP P π) (Sum.inr w) = ecpCliqueDegree P w + 1 := by
  let fR : Finset (Sym2 V) → Finset (Sym2 (V ⊕ V)) :=
    fun E' ↦ E'.image (Sym2.map (Sum.inr : V → V ⊕ V))
  have hfR_inj : Function.Injective fR :=
    Finset.image_injective (Sym2.map.injective Sum.inr_injective)
  have hfilter : (matchingDoubleECP P π).filter (fun F ↦ Sum.inr w ∈ edgeEndVerts F) =
      insert ({s(Sum.inl (π.symm w), Sum.inr w)} : Finset (Sym2 (V ⊕ V)))
        ((P.filter fun E' ↦ w ∈ edgeEndVerts E').image fR) := by
    ext F
    simp only [matchingDoubleECP_def, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨(⟨E', _, rfl⟩ | ⟨E', hE', rfl⟩) | ⟨u, rfl⟩, hwF⟩
      · rw [edgeEndVerts_image_sym2Map, Finset.mem_image] at hwF
        obtain ⟨_, _, hEq⟩ := hwF; exact absurd hEq (by simp)
      · rw [edgeEndVerts_image_sym2Map, Finset.mem_image] at hwF
        obtain ⟨u, hu, hEq⟩ := hwF; rw [Sum.inr.inj hEq] at hu; exact Or.inr ⟨E', ⟨hE', hu⟩, rfl⟩
      · rw [edgeEndVerts_singleton_mk, Finset.mem_insert, Finset.mem_singleton] at hwF
        rcases hwF with hEq | hEq
        · exact absurd hEq (by simp)
        · have hu : u = π.symm w := by rw [Sum.inr.inj hEq, Equiv.symm_apply_apply]
          subst hu; rw [Equiv.apply_symm_apply]; exact Or.inl rfl
    · rintro (rfl | ⟨E', ⟨hE', hwE'⟩, rfl⟩)
      · refine ⟨Or.inr ⟨π.symm w, by simp⟩, ?_⟩
        rw [edgeEndVerts_singleton_mk]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact ⟨Or.inl (Or.inr ⟨E', hE', rfl⟩),
          by rw [edgeEndVerts_image_sym2Map]; exact Finset.mem_image_of_mem Sum.inr hwE'⟩
  have hnotMem : ({s(Sum.inl (π.symm w), Sum.inr w)} : Finset (Sym2 (V ⊕ V))) ∉
      (P.filter fun E' ↦ w ∈ edgeEndVerts E').image fR := fun hmem ↦ by
    obtain ⟨E', _, hEq⟩ := Finset.mem_image.mp hmem
    exact not_mk_inl_inr_mem_image_inr (hEq ▸ Finset.mem_singleton_self _)
  rw [ecpCliqueDegree_def, hfilter, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ hfR_inj, ← ecpCliqueDegree_def, Nat.add_comm]

/-- On a nonempty vertex type `V`, `matchingDoubleECP P π` increases `maxEcpCliqueDegree` by
exactly `1`. -/
@[simp] theorem maxEcpCliqueDegree_matchingDoubleECP [Nonempty V]
    (P : Finset (Finset (Sym2 V))) (π : Equiv.Perm V) :
    maxEcpCliqueDegree (matchingDoubleECP P π) = maxEcpCliqueDegree P + 1 := by
  apply le_antisymm
  · rw [maxEcpCliqueDegree_le_iff]; rintro (v | w)
    · rw [ecpCliqueDegree_matchingDoubleECP_inl]
      exact Nat.add_le_add_right (ecpCliqueDegree_le_maxEcpCliqueDegree P v) 1
    · rw [ecpCliqueDegree_matchingDoubleECP_inr]
      exact Nat.add_le_add_right (ecpCliqueDegree_le_maxEcpCliqueDegree P w) 1
  · obtain ⟨v, hv⟩ := exists_ecpCliqueDegree_eq_maxEcpCliqueDegree P
    rw [← hv, ← ecpCliqueDegree_matchingDoubleECP_inl P π v]
    exact ecpCliqueDegree_le_maxEcpCliqueDegree (matchingDoubleECP P π) (Sum.inl v)

/-- For any edge clique partition `P` of `G`,
`#(matchingDoubleECP P π) = 2 * #P + Fintype.card V`. -/
theorem IsEdgeCliquePartition.card_matchingDoubleECP {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) (π : Equiv.Perm V) :
    #(arxiv_2201_01224.matchingDoubleECP P π) = 2 * #P + Fintype.card V := by
  let L := P.image fun E' ↦ E'.image (Sym2.map (Sum.inl : V → V ⊕ V))
  let R := P.image fun E' ↦ E'.image (Sym2.map (Sum.inr : V → V ⊕ V))
  let M := Finset.univ.image fun v : V ↦ ({s(Sum.inl v, Sum.inr (π v))} : Finset (Sym2 (V ⊕ V)))
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun F hFL hFR ↦ by
    obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp hFL
    obtain ⟨E₂, _, hEq⟩ := Finset.mem_image.mp hFR
    obtain ⟨e₁, he₁⟩ := hP.nonempty_of_mem hE₁
    exact not_mem_image_inl_of_mem_inr (Finset.mem_image_of_mem _ he₁)
      (hEq ▸ Finset.mem_image_of_mem _ he₁)
  have hLM : Disjoint (L ∪ R) M := Finset.disjoint_left.mpr fun F hFLR hFM ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hFM
    rcases Finset.mem_union.mp hFLR with hFL | hFR
    · obtain ⟨E₁, _, hEq⟩ := Finset.mem_image.mp hFL
      exact not_mk_inl_inr_mem_image_inl (hEq ▸ Finset.mem_singleton_self _)
    · obtain ⟨E₂, _, hEq⟩ := Finset.mem_image.mp hFR
      exact not_mk_inl_inr_mem_image_inr (hEq ▸ Finset.mem_singleton_self _)
  have hcardL : #L = #P := Finset.card_image_of_injective P
    (Finset.image_injective (Sym2.map.injective Sum.inl_injective))
  have hcardR : #R = #P := Finset.card_image_of_injective P
    (Finset.image_injective (Sym2.map.injective Sum.inr_injective))
  have hcardM : #M = Fintype.card V := by
    simpa [M] using Finset.card_image_of_injective Finset.univ (matching_cross_edge_inj π)
  rw [matchingDoubleECP_def, Finset.card_union_of_disjoint hLM,
    Finset.card_union_of_disjoint hLR, hcardL, hcardR, hcardM, two_mul]

/-- Exact content formula for `matchingDouble G π`: for every finite simple graph `G` and every
permutation `π : Equiv.Perm V`, `edgeCliqueContent (matchingDouble G π) =
2 * edgeCliqueContent G + Fintype.card V`, independent of `π`. -/
theorem edgeCliqueContent_matchingDouble (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Equiv.Perm V) :
    edgeCliqueContent (matchingDouble G π) = 2 * edgeCliqueContent G + Fintype.card V := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_isContentDecomp G
    calc edgeCliqueContent (matchingDouble G π)
        ≤ #(matchingDoubleECP P π) :=
          (hP.isEdgeCliquePartition.matchingDoubleECP π).edgeCliqueContent_le
      _ = 2 * #P + Fintype.card V := hP.isEdgeCliquePartition.card_matchingDoubleECP π
      _ = 2 * edgeCliqueContent G + Fintype.card V := by rw [hP.card_eq_edgeCliqueContent]
  · rw [le_edgeCliqueContent_iff]; intro Q hQ
    let QL := Q.filter fun E' ↦ ∀ w ∈ edgeEndVerts E', ∃ u : V, inlMatchingDouble G π u = w
    let QR := Q.filter fun E' ↦ ∀ w ∈ edgeEndVerts E', ∃ u : V, inrMatchingDouble G π u = w
    let QM := Q \ (QL ∪ QR)
    have hL : edgeCliqueContent G ≤ #QL := by
      refine edgeCliqueContent_le_card_filter_range_of_embedding (inlMatchingDouble G π) ?_ hQ
      intro K hK u₁ u₂ hu h₁ h₂ w hw
      cases w with
      | inl u => exact ⟨u, rfl⟩
      | inr z =>
        have hadj₁ : π u₁ = z := hK h₁ hw (by simp)
        have hadj₂ : π u₂ = z := hK h₂ hw (by simp)
        exact absurd (π.injective (hadj₁.trans hadj₂.symm)) hu
    have hR : edgeCliqueContent G ≤ #QR := by
      refine edgeCliqueContent_le_card_filter_range_of_embedding (inrMatchingDouble G π) ?_ hQ
      intro K hK w₁ w₂ hwne h₁ h₂ x hx
      cases x with
      | inr w => exact ⟨w, rfl⟩
      | inl u =>
        have hadj₁ : π u = w₁ := hK hx h₁ (by simp)
        have hadj₂ : π u = w₂ := hK hx h₂ (by simp)
        exact absurd (hadj₁.symm.trans hadj₂) hwne
    have hdisjLR : Disjoint QL QR := Finset.disjoint_left.mpr fun E' hEL hER ↦ by
      obtain ⟨e, he⟩ := hQ.nonempty_of_mem (Finset.mem_filter.mp hEL).1
      induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ edgeEndVerts E' := mem_edgeEndVerts.mpr ⟨s(x, y), he, Sym2.mem_mk_left x y⟩
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hEL).2 x hx
      obtain ⟨_, hEq⟩ := (Finset.mem_filter.mp hER).2 (Sum.inl u) hx
      exact absurd hEq (by simp)
    have hsubLR : QL ∪ QR ⊆ Q :=
      Finset.union_subset (Finset.filter_subset _ Q) (Finset.filter_subset _ Q)
    have hM : Fintype.card V ≤ #QM := by
      classical
      have hex : ∀ u : V, ∃ E' ∈ QM, s(Sum.inl u, Sum.inr (π u)) ∈ E' := fun u ↦ by
        obtain ⟨E', ⟨hE'Q, heE'⟩, _⟩ :=
          hQ.unique_mem_of_mem_edgeFinset s(Sum.inl u, Sum.inr (π u)) (by simp)
        have hnotL : E' ∉ QL := fun hEL ↦ by
          obtain ⟨_, hz⟩ := (Finset.mem_filter.mp hEL).2 (Sum.inr (π u))
            (mem_edgeEndVerts.mpr ⟨_, heE', Sym2.mem_mk_right _ _⟩)
          exact absurd hz (by simp)
        have hnotR : E' ∉ QR := fun hER ↦ by
          obtain ⟨_, hz⟩ := (Finset.mem_filter.mp hER).2 (Sum.inl u)
            (mem_edgeEndVerts.mpr ⟨_, heE', Sym2.mem_mk_left _ _⟩)
          exact absurd hz (by simp)
        exact ⟨E', Finset.mem_sdiff.mpr ⟨hE'Q, Finset.notMem_union.mpr ⟨hnotL, hnotR⟩⟩, heE'⟩
      choose g hgM hge using hex
      have hginj : Function.Injective g := fun u₁ u₂ hEq ↦ by
        have hE'Q : g u₁ ∈ Q := (Finset.mem_sdiff.mp (hgM u₁)).1
        have he₁ : s(Sum.inl u₁, Sum.inr (π u₁)) ∈ g u₁ := hge u₁
        have he₂ : s(Sum.inl u₂, Sum.inr (π u₂)) ∈ g u₁ := hEq ▸ hge u₂
        have hadj := hQ.isClique_edgeEndVerts (g u₁) hE'Q
          (mem_edgeEndVerts.mpr ⟨_, he₂, Sym2.mem_mk_left _ _⟩)
          (mem_edgeEndVerts.mpr ⟨_, he₁, Sym2.mem_mk_right _ _⟩) (by simp)
        exact π.injective (matchingDouble_adj_inl_inr.mp hadj).symm
      calc Fintype.card V = #(Finset.univ.image g) :=
            (Finset.card_image_of_injective Finset.univ hginj).symm
        _ ≤ #QM := Finset.card_le_card (Finset.image_subset_iff.mpr fun u _ ↦ hgM u)
    have hpart : #Q = #QL + #QR + #QM := by
      rw [← Finset.union_sdiff_of_subset hsubLR,
        Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.card_union_of_disjoint hdisjLR]
    omega

/-- Content-decomposition permutation invariance: if `P` is a content decomposition of `G`, then
`matchingDoubleECP P π` is a content decomposition of `matchingDouble G π` for every permutation
`π : Equiv.Perm V`. -/
theorem IsContentDecomp.matchingDoubleECP {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsContentDecomp G P) (π : Equiv.Perm V) :
    IsContentDecomp (matchingDouble G π) (arxiv_2201_01224.matchingDoubleECP P π) :=
  isContentDecomp_def.mpr ⟨hP.isEdgeCliquePartition.matchingDoubleECP π, by
    rw [hP.isEdgeCliquePartition.card_matchingDoubleECP π, hP.card_eq_edgeCliqueContent,
      edgeCliqueContent_matchingDouble]⟩

end FiniteMatchingDouble

end MatchingDoubleECP

/-! ### 3. Iterated matching-double family and Theorem 2.5 -/

section IteratedMatching

universe u

/-- Iterated doubled vertex type `iteratedMatchingVerts V n` obtained by forming `W ⊕ W` `n`
times starting from `V`. -/
@[expose] def iteratedMatchingVerts (V : Type u) : ℕ → Type u
  | 0 => V
  | n + 1 => iteratedMatchingVerts V n ⊕ iteratedMatchingVerts V n

section IteratedInstances

variable {V : Type u}

/-- `Fintype` instance on `iteratedMatchingVerts V n`. -/
instance instFintypeIteratedMatchingVerts [Fintype V] :
    ∀ n : ℕ, Fintype (iteratedMatchingVerts V n)
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 => @instFintypeSum _ _
      (instFintypeIteratedMatchingVerts n) (instFintypeIteratedMatchingVerts n)

/-- `DecidableEq` instance on `iteratedMatchingVerts V n`. -/
instance instDecidableEqIteratedMatchingVerts [DecidableEq V] :
    ∀ n : ℕ, DecidableEq (iteratedMatchingVerts V n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 => @instDecidableEqSum _ _
      (instDecidableEqIteratedMatchingVerts n) (instDecidableEqIteratedMatchingVerts n)

/-- `Nonempty` instance on `iteratedMatchingVerts V n`. -/
instance instNonemptyIteratedMatchingVerts [Nonempty V] :
    ∀ n : ℕ, Nonempty (iteratedMatchingVerts V n)
  | 0 => inferInstanceAs (Nonempty V)
  | n + 1 => let ⟨v⟩ := instNonemptyIteratedMatchingVerts n; ⟨Sum.inl v⟩

/-- Iterated matching-double graph `iteratedMatchingGraph H π n` constructed from `H` and `π`. -/
@[expose] def iteratedMatchingGraph (H : SimpleGraph V)
    (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, SimpleGraph (iteratedMatchingVerts V n)
  | 0 => H
  | n + 1 => matchingDouble (iteratedMatchingGraph H π n) (π n)

/-- Decidability instance for adjacency in `iteratedMatchingGraph H π n`. -/
instance instDecidableRelIteratedMatchingGraphAdj [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, DecidableRel (iteratedMatchingGraph H π n).Adj
  | 0 => inferInstanceAs (DecidableRel H.Adj)
  | n + 1 => @instDecidableRelMatchingDoubleAdj (iteratedMatchingVerts V n)
      (instDecidableEqIteratedMatchingVerts n) (iteratedMatchingGraph H π n)
      (instDecidableRelIteratedMatchingGraphAdj H π n) (π n)

/-- Canonical induced graph embedding `H ↪g iteratedMatchingGraph H π n` via left inclusions. -/
def iteratedMatchingEmbedding (H : SimpleGraph V)
    (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, H ↪g iteratedMatchingGraph H π n
  | 0 => Embedding.refl
  | n + 1 =>
    (inlMatchingDouble (iteratedMatchingGraph H π n) (π n)).comp (iteratedMatchingEmbedding H π n)

/-- Iterated ECP `iteratedMatchingECP P π n` on `iteratedMatchingGraph H π n`. -/
def iteratedMatchingECP [Fintype V] [DecidableEq V] (P : Finset (Finset (Sym2 V)))
    (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, Finset (Finset (Sym2 (iteratedMatchingVerts V n)))
  | 0 => P
  | n + 1 => matchingDoubleECP (iteratedMatchingECP P π n) (π n)

/-- If `H` is connected, then `iteratedMatchingGraph H π n` is connected for every `n : ℕ`. -/
theorem connected_iteratedMatchingGraph {H : SimpleGraph V} (hH : H.Connected)
    (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, (iteratedMatchingGraph H π n).Connected
  | 0 => hH
  | n + 1 => connected_matchingDouble (connected_iteratedMatchingGraph hH π n) (π n)

/-- If `P` is an ECP of `H`, then `iteratedMatchingECP P π n` is an ECP of
`iteratedMatchingGraph H π n`. -/
theorem IsEdgeCliquePartition.iteratedMatchingECP [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition H P) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, IsEdgeCliquePartition (iteratedMatchingGraph H π n)
      (arxiv_2201_01224.iteratedMatchingECP P π n)
  | 0 => hP
  | n + 1 => (hP.iteratedMatchingECP π n).matchingDoubleECP (π n)

/-- On a nonempty vertex type `V`, `maxEcpCliqueDegree (iteratedMatchingECP P π n) =
maxEcpCliqueDegree P + n`. -/
@[simp] theorem maxEcpCliqueDegree_iteratedMatchingECP [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finset (Finset (Sym2 V))) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, maxEcpCliqueDegree (iteratedMatchingECP P π n) = maxEcpCliqueDegree P + n
  | 0 => (Nat.add_zero _).symm
  | n + 1 => by
    change maxEcpCliqueDegree (matchingDoubleECP (iteratedMatchingECP P π n) (π n)) =
      maxEcpCliqueDegree P + (n + 1)
    rw [maxEcpCliqueDegree_matchingDoubleECP, maxEcpCliqueDegree_iteratedMatchingECP P π n,
      Nat.add_assoc]

/-- If `P` is a content decomposition of `H`, then `iteratedMatchingECP P π n` is a content
decomposition of `iteratedMatchingGraph H π n` for every `n : ℕ` and permutation sequence `π`. -/
theorem IsContentDecomp.iteratedMatchingECP [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsContentDecomp H P) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m)) :
    ∀ n : ℕ, IsContentDecomp (iteratedMatchingGraph H π n)
      (arxiv_2201_01224.iteratedMatchingECP P π n)
  | 0 => hP
  | n + 1 => (hP.iteratedMatchingECP π n).matchingDoubleECP (π n)

end IteratedInstances

/-- For every connected finite simple graph `H` with an edge clique partition `P` and every
integer `k ≥ maxEcpCliqueDegree P`, there exists a connected finite simple graph `G_k` containing
`H` as an induced subgraph and admitting an edge clique partition `P_k` with
`maxEcpCliqueDegree P_k = k` (which is a content decomposition of `G_k` whenever `P` is a content
decomposition of `H`). -/
theorem exists_connected_supergraph_maxEcpCliqueDegree_eq {V : Type u} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {P : Finset (Finset (Sym2 V))} {k : ℕ} (hH : H.Connected)
    (hP : IsEdgeCliquePartition H P) (hk : maxEcpCliqueDegree P ≤ k) :
    ∃ (W : Type u) (instFT : Fintype W) (instDE : DecidableEq W)
      (G_k : SimpleGraph W) (instDR : DecidableRel G_k.Adj)
      (P_k : Finset (Finset (Sym2 W))),
      Nonempty (H ↪g G_k) ∧
        G_k.Connected ∧
        @IsEdgeCliquePartition W instFT instDE G_k instDR P_k ∧
        @maxEcpCliqueDegree W instFT instDE P_k = k ∧
        (IsContentDecomp H P → @IsContentDecomp W instFT instDE G_k instDR P_k) := by
  have hne : Nonempty V := hH.nonempty
  let n := k - maxEcpCliqueDegree P
  let π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m) := fun _ ↦ Equiv.refl _
  refine ⟨iteratedMatchingVerts V n, inferInstance, inferInstance,
    iteratedMatchingGraph H π n, inferInstance, iteratedMatchingECP P π n,
    ⟨iteratedMatchingEmbedding H π n⟩, connected_iteratedMatchingGraph hH π n,
    hP.iteratedMatchingECP π n, ?_, fun hC ↦ hC.iteratedMatchingECP π n⟩
  have hmax := @maxEcpCliqueDegree_iteratedMatchingECP V _ _ hne P π n
  omega

end IteratedMatching

end Papers.arxiv_2201_01224
