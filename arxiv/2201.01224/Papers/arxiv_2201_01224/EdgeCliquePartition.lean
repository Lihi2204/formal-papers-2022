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

public import PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition

import Mathlib.Data.Fintype.Powerset

/-!
# Edge Clique Partitions, Graph Content, and Clique Degrees

This module formalizes the foundational Section 2 definitions and properties of edge clique
partitions (ECPs) of finite simple graphs, Orlin's graph content `C(G)` and content
decompositions, vertex clique degrees `m_v(P)` and maximum clique degrees `m_G(P)`, together with
their canonical equivalence with vertex-set edge-disjoint clique decompositions
`SimpleGraph.IsEdgeDisjointCliqueDecomp`.

## Main declarations

* **Clique edge finsets and induced end-vertices**: `cliqueEdgeFinset`, `cliqueEdgeFinset_def`,
  `mem_cliqueEdgeFinset`, `mem_cliqueEdgeFinset_iff`, `cliqueEdgeFinset_empty`,
  `cliqueEdgeFinset_pair`, `card_cliqueEdgeFinset`, `cliqueEdgeFinset_nonempty_iff`,
  `card_image_cliqueEdgeFinset_of_isEdgeDisjointCliqueDecomp`, `edgeEndVerts`, `edgeEndVerts_def`,
  `mem_edgeEndVerts`, `edgeEndVerts_empty`, `edgeEndVerts_singleton_mk`, `edgeEndVerts_mono`,
  `edgeEndVerts_cliqueEdgeFinset`, `edgeEndVerts_image_sym2Map`.
* **Edge clique partitions and canonical equivalence**: `IsEdgeCliquePartition`,
  `instDecidableIsEdgeCliquePartition`, `isEdgeCliquePartition_def`,
  `IsEdgeCliquePartition.nonempty_of_mem`, `IsEdgeCliquePartition.subset_edgeFinset`,
  `IsEdgeCliquePartition.mk_mem_of_mem_edgeEndVerts`, `IsEdgeCliquePartition.pairwiseDisjoint`,
  `IsEdgeCliquePartition.biUnion_eq_edgeFinset`, `IsEdgeCliquePartition.isClique_edgeEndVerts`,
  `IsEdgeCliquePartition.two_le_card_edgeEndVerts`,
  `IsEdgeCliquePartition.eq_cliqueEdgeFinset_edgeEndVerts`,
  `IsEdgeCliquePartition.unique_mem_of_mem_edgeFinset`,
  `IsEdgeCliquePartition.card_edgeFinset_eq_sum_card`, `isEdgeCliquePartition_bot_iff`,
  `IsEdgeCliquePartition.isEdgeDisjointCliqueDecomp_image_edgeEndVerts`,
  `IsEdgeCliquePartition.card_image_edgeEndVerts`, `isEdgeCliquePartition_image_cliqueEdgeFinset`,
  `ecpEquivCliqueDecomp`, `ecpEquivCliqueDecomp_apply_coe`, `ecpEquivCliqueDecomp_symm_apply_coe`,
  `card_ecpEquivCliqueDecomp`, `singleEdgeECP`, `singleEdgeECP_def`, `mem_singleEdgeECP`,
  `isEdgeCliquePartition_singleEdgeECP`, `card_singleEdgeECP`, `exists_isEdgeCliquePartition`.
* **Content `C(G)`, content decompositions, and clique degrees**: `edgeCliquePartitions`,
  `edgeCliquePartitions_def`, `mem_edgeCliquePartitions`, `edgeCliquePartitions_nonempty`,
  `edgeCliqueContent`, `edgeCliqueContent_def`, `IsEdgeCliquePartition.edgeCliqueContent_le`,
  `le_edgeCliqueContent_iff`, `IsContentDecomp`, `instDecidableIsContentDecomp`,
  `isContentDecomp_def`, `IsContentDecomp.isEdgeCliquePartition`,
  `IsContentDecomp.card_eq_edgeCliqueContent`, `exists_isContentDecomp`,
  `isContentDecomp_iff_forall_le`, `edgeCliqueContent_bot`, `edgeCliqueContent_le_card_edgeFinset`,
  `ecpCliqueDegree`, `ecpCliqueDegree_def`, `ecpCliqueDegree_empty`,
  `sum_edgeEndVerts_eq_sum_ecpCliqueDegree_nsmul`, `maxEcpCliqueDegree`,
  `maxEcpCliqueDegree_def`, `maxEcpCliqueDegree_empty`, `ecpCliqueDegree_le_maxEcpCliqueDegree`,
  `maxEcpCliqueDegree_le_iff`, `maxEcpCliqueDegree_eq_sup'`,
  `exists_ecpCliqueDegree_eq_maxEcpCliqueDegree`, `ecpCliqueDegree_le_card`,
  `maxEcpCliqueDegree_le_card`, `IsContentDecomp.maxEcpCliqueDegree_le_edgeCliqueContent`.

## Source correspondence

Corresponds to Section 2 (, `main.tex:97-117`, together with the induced-edge
end-vertex notation on `main.tex:91`) of Domingos M. Cardoso, Inês Serôdio Costa, and Rui Duarte,
*Sharp bounds on the least eigenvalue of a graph determined from edge clique partitions*
(`arXiv:2201.01224`):
* `main.tex:91, 99-103`: `edgeEndVerts`, `cliqueEdgeFinset`, `IsEdgeCliquePartition`,
  `ecpEquivCliqueDecomp`, `singleEdgeECP`, `edgeCliqueContent`, `IsContentDecomp`.
* , ,
  (`main.tex:104-113`): `ecpCliqueDegree`, `maxEcpCliqueDegree`,
  `ecpCliqueDegree_le_maxEcpCliqueDegree`, `exists_ecpCliqueDegree_eq_maxEcpCliqueDegree`.
*  (`main.tex:115-117`): `ecpCliqueDegree_le_card`,
  `maxEcpCliqueDegree_le_card`, `IsContentDecomp.maxEcpCliqueDegree_le_edgeCliqueContent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph

/-! ### 1. Edge end-vertices, clique edge finsets, and edge clique partitions -/

section CliqueEdgeFinset

private lemma exists_other_of_two_le_card {V : Type*} {K : Finset V} (hK : 2 ≤ K.card) (v : V) :
    ∃ u ∈ K, u ≠ v := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  exact if h : a = v then ⟨b, hb, h ▸ hab.symm⟩ else ⟨a, ha, h⟩

variable {V : Type*} [DecidableEq V]

/-- The finset of unordered non-diagonal pairs of vertices in a finset `K`, representing the edge
set of the complete graph induced on `K`. -/
@[expose] def cliqueEdgeFinset (K : Finset V) : Finset (Sym2 V) :=
  K.offDiag.image fun x ↦ s(x.1, x.2)

/-- Definitional expansion of `cliqueEdgeFinset`. -/
theorem cliqueEdgeFinset_def (K : Finset V) :
    cliqueEdgeFinset K = K.offDiag.image fun x ↦ s(x.1, x.2) := rfl

@[simp, grind =] theorem mem_cliqueEdgeFinset {K : Finset V} {u v : V} :
    s(u, v) ∈ cliqueEdgeFinset K ↔ u ∈ K ∧ v ∈ K ∧ u ≠ v := by
  rw [cliqueEdgeFinset_def, Finset.mem_image]
  refine ⟨?_, fun ⟨hu, hv, huv⟩ ↦ ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hab, hEq⟩
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, hne⟩
  · exact ⟨hb, ha, hne.symm⟩

/-- Characterization of membership in `cliqueEdgeFinset K` for an arbitrary `Sym2 V` element. -/
theorem mem_cliqueEdgeFinset_iff {K : Finset V} {e : Sym2 V} :
    e ∈ cliqueEdgeFinset K ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_cliqueEdgeFinset, Sym2.mk_isDiag_iff]
  refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨huv, fun w hw ↦ ?_⟩, fun ⟨huv, hmem⟩ ↦
    ⟨hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v), huv⟩⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

@[simp] theorem cliqueEdgeFinset_empty : cliqueEdgeFinset (∅ : Finset V) = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v => simp

@[simp] theorem cliqueEdgeFinset_pair {u v : V} (h : u ≠ v) :
    cliqueEdgeFinset ({u, v} : Finset V) = {s(u, v)} := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [mem_cliqueEdgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind

/-- The number of edges in `cliqueEdgeFinset K` equals `K.card.choose 2`. -/
theorem card_cliqueEdgeFinset (K : Finset V) : #(cliqueEdgeFinset K) = K.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 K]
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv, huv⟩ := mem_cliqueEdgeFinset.mp he
    rw [Sym2.toFinset_mk_eq, Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
      Finset.card_pair huv⟩
  · intro e₁ _ e₂ _ hEq; ext w; rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]
  · intro s hs
    obtain ⟨hsK, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨s(u, v), mem_cliqueEdgeFinset.mpr ⟨hsK (Finset.mem_insert_self u {v}),
      hsK (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), huv⟩, Sym2.toFinset_mk_eq⟩

/-- `cliqueEdgeFinset K` is nonempty if and only if `2 ≤ K.card`. -/
theorem cliqueEdgeFinset_nonempty_iff {K : Finset V} :
    (cliqueEdgeFinset K).Nonempty ↔ 2 ≤ K.card := by
  rw [← Finset.card_pos, card_cliqueEdgeFinset]
  match K.card with | 0 | 1 => decide | n + 2 => simp [Nat.choose_succ_succ]

/-- `cliqueEdgeFinset` is injective on vertex finsets of cardinality at least `2`, so
`#(C.image cliqueEdgeFinset) = #C` for any edge-disjoint clique decomposition `C`. -/
theorem card_image_cliqueEdgeFinset_of_isEdgeDisjointCliqueDecomp {G : SimpleGraph V}
    {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) :
    #(C.image cliqueEdgeFinset) = #C := by
  have hsub : ∀ {A B : Finset V}, 2 ≤ A.card →
      cliqueEdgeFinset A = cliqueEdgeFinset B → A ⊆ B := fun hA hEq v hv ↦ by
    obtain ⟨u, hu, huv⟩ := exists_other_of_two_le_card hA v
    exact (mem_cliqueEdgeFinset.mp (hEq ▸ mem_cliqueEdgeFinset.mpr ⟨hv, hu, huv.symm⟩)).1
  exact Finset.card_image_of_injOn fun K₁ h₁ K₂ h₂ hEq ↦
    Finset.Subset.antisymm (hsub (hC.two_le_card h₁) hEq) (hsub (hC.two_le_card h₂) hEq.symm)

end CliqueEdgeFinset

section BasicECP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices incident to at least one edge in `E'`, representing the vertex set of
the subgraph induced by the edge set `E'`. -/
@[expose] def edgeEndVerts (E' : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ E', v ∈ e

/-- Definitional expansion of `edgeEndVerts`. -/
theorem edgeEndVerts_def (E' : Finset (Sym2 V)) :
    edgeEndVerts E' = Finset.univ.filter fun v ↦ ∃ e ∈ E', v ∈ e := rfl

@[simp, grind =] theorem mem_edgeEndVerts {E' : Finset (Sym2 V)} {v : V} :
    v ∈ edgeEndVerts E' ↔ ∃ e ∈ E', v ∈ e := by simp [edgeEndVerts_def]

@[simp] theorem edgeEndVerts_empty : edgeEndVerts (∅ : Finset (Sym2 V)) = ∅ := by ext v; simp

@[simp] theorem edgeEndVerts_singleton_mk (u v : V) :
    edgeEndVerts ({s(u, v)} : Finset (Sym2 V)) = {u, v} := by ext w; simp

/-- Monotonicity of `edgeEndVerts` with respect to edge-set inclusion. -/
theorem edgeEndVerts_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeEndVerts E₁ ⊆ edgeEndVerts E₂ := fun _ hv ↦
  let ⟨e, he, hve⟩ := mem_edgeEndVerts.mp hv; mem_edgeEndVerts.mpr ⟨e, h he, hve⟩

/-- For any finset `K` of at least `2` vertices, the end-vertices of `cliqueEdgeFinset K` recover
`K` itself. -/
theorem edgeEndVerts_cliqueEdgeFinset {K : Finset V} (hK : 2 ≤ K.card) :
    edgeEndVerts (cliqueEdgeFinset K) = K := by
  ext v; simp only [mem_edgeEndVerts]
  refine ⟨fun ⟨e, he, hv⟩ ↦ (mem_cliqueEdgeFinset_iff.mp he).2 v hv, fun hv ↦ ?_⟩
  obtain ⟨u, hu, huv⟩ := exists_other_of_two_le_card hK v
  exact ⟨s(v, u), mem_cliqueEdgeFinset.mpr ⟨hv, hu, huv.symm⟩, Sym2.mem_mk_left v u⟩

/-- Pushing an edge set forward along `f : V → W` sends `edgeEndVerts E'` to its image under `f`.
-/
theorem edgeEndVerts_image_sym2Map {W : Type*} [Fintype W] [DecidableEq W]
    (f : V → W) (E' : Finset (Sym2 V)) :
    edgeEndVerts (E'.image (Sym2.map f)) = (edgeEndVerts E').image f := by
  ext w; simp only [mem_edgeEndVerts, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact ⟨a, ⟨s(a, b), he, Sym2.mem_mk_left a b⟩, rfl⟩
    · exact ⟨b, ⟨s(a, b), he, Sym2.mem_mk_right a b⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩; refine ⟨Sym2.map f e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hv with hEq | hEq <;> subst hEq
    · exact Sym2.mem_mk_left (f v) (f b)
    · exact Sym2.mem_mk_right (f a) (f v)

/-- A family `P` of edge sets is an *edge clique partition* (ECP) of a finite simple graph `G` if
each member `E' ∈ P` is a nonempty subset of `G.edgeFinset` containing the edge between every pair
of distinct vertices in `edgeEndVerts E'`, the parts of `P` are pairwise disjoint, and their union
equals `G.edgeFinset`. -/
def IsEdgeCliquePartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset (Sym2 V))) : Prop :=
  (∀ E' ∈ P, E'.Nonempty ∧ E' ⊆ G.edgeFinset ∧
    ∀ ⦃u v : V⦄, u ∈ edgeEndVerts E' → v ∈ edgeEndVerts E' → u ≠ v → s(u, v) ∈ E') ∧
  (P : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ P.biUnion id = G.edgeFinset

/-- Definitional unfolding of `IsEdgeCliquePartition`. -/
theorem isEdgeCliquePartition_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} : IsEdgeCliquePartition G P ↔
      (∀ E' ∈ P, E'.Nonempty ∧ E' ⊆ G.edgeFinset ∧
        ∀ ⦃u v : V⦄, u ∈ edgeEndVerts E' → v ∈ edgeEndVerts E' → u ≠ v → s(u, v) ∈ E') ∧
      (P : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ P.biUnion id = G.edgeFinset := by rfl

/-- Decidability instance for `IsEdgeCliquePartition`. -/
instance instDecidableIsEdgeCliquePartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset (Sym2 V))) : Decidable (IsEdgeCliquePartition G P) :=
  let _ : Decidable (∀ E' ∈ P, E'.Nonempty ∧ E' ⊆ G.edgeFinset ∧
      ∀ ⦃u v : V⦄, u ∈ edgeEndVerts E' → v ∈ edgeEndVerts E' → u ≠ v → s(u, v) ∈ E') :=
    decidable_of_iff (∀ E' ∈ P, E'.Nonempty ∧ E' ⊆ G.edgeFinset ∧
        ∀ u ∈ edgeEndVerts E', ∀ v ∈ edgeEndVerts E', u ≠ v → s(u, v) ∈ E')
      ⟨fun h E' hE' ↦ ⟨(h E' hE').1, (h E' hE').2.1, fun {u v} hu hv ↦ (h E' hE').2.2 u hu v hv⟩,
       fun h E' hE' ↦ ⟨(h E' hE').1, (h E' hE').2.1, fun _ hu _ hv ↦ (h E' hE').2.2 hu hv⟩⟩
  let _ : Decidable ((P : Set (Finset (Sym2 V))).PairwiseDisjoint id) :=
    decidable_of_iff (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) Iff.rfl
  let _ : Decidable (P.biUnion id = G.edgeFinset) := inferInstance
  decidable_of_iff
    ((∀ E' ∈ P, E'.Nonempty ∧ E' ⊆ G.edgeFinset ∧
      ∀ ⦃u v : V⦄, u ∈ edgeEndVerts E' → v ∈ edgeEndVerts E' → u ≠ v → s(u, v) ∈ E') ∧
      (P : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ P.biUnion id = G.edgeFinset)
    isEdgeCliquePartition_def.symm

/-- Nonemptiness of every part of an edge clique partition. -/
theorem IsEdgeCliquePartition.nonempty_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    {E' : Finset (Sym2 V)} (hE' : E' ∈ P) : E'.Nonempty := (hP.1 E' hE').1

/-- Inclusion of every part of an edge clique partition in `G.edgeFinset`. -/
theorem IsEdgeCliquePartition.subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    {E' : Finset (Sym2 V)} (hE' : E' ∈ P) : E' ⊆ G.edgeFinset := (hP.1 E' hE').2.1

/-- Edge-completeness of each part `E' ∈ P` on `edgeEndVerts E'`. -/
theorem IsEdgeCliquePartition.mk_mem_of_mem_edgeEndVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    {E' : Finset (Sym2 V)} (hE' : E' ∈ P) {u v : V}
    (hu : u ∈ edgeEndVerts E') (hv : v ∈ edgeEndVerts E') (hne : u ≠ v) : s(u, v) ∈ E' :=
  (hP.1 E' hE').2.2 hu hv hne

/-- Pairwise disjointness of the parts of an edge clique partition. -/
theorem IsEdgeCliquePartition.pairwiseDisjoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    (P : Set (Finset (Sym2 V))).PairwiseDisjoint id := hP.2.1

/-- Coverage of `G.edgeFinset` by the union of parts of an edge clique partition. -/
theorem IsEdgeCliquePartition.biUnion_eq_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    P.biUnion id = G.edgeFinset := hP.2.2

/-- For every part `E' ∈ P` of an edge clique partition of `G`, `edgeEndVerts E'` is a clique of
`G`. -/
theorem IsEdgeCliquePartition.isClique_edgeEndVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    ∀ E' ∈ P, G.IsClique (edgeEndVerts E' : Set V) := fun _ hE' _ hu _ hv hne ↦
  mem_edgeFinset.mp (hP.subset_edgeFinset hE' (hP.mk_mem_of_mem_edgeEndVerts hE' hu hv hne))

/-- For every part `E' ∈ P` of an edge clique partition, `edgeEndVerts E'` has at least `2`
vertices. -/
theorem IsEdgeCliquePartition.two_le_card_edgeEndVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    ∀ E' ∈ P, 2 ≤ (edgeEndVerts E').card := by
  intro E' hE'
  obtain ⟨e, he⟩ := hP.nonempty_of_mem hE'
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := mem_edgeFinset.mp (hP.subset_edgeFinset hE' he)
  have hsub : ({u, v} : Finset V) ⊆ edgeEndVerts E' := Finset.insert_subset_iff.mpr
    ⟨mem_edgeEndVerts.mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩,
      Finset.singleton_subset_iff.mpr (mem_edgeEndVerts.mpr ⟨s(u, v), he, Sym2.mem_mk_right u v⟩)⟩
  exact (Finset.card_pair hadj.ne).symm ▸ Finset.card_le_card hsub

/-- Every part `E' ∈ P` of an edge clique partition equals `cliqueEdgeFinset (edgeEndVerts E')`. -/
theorem IsEdgeCliquePartition.eq_cliqueEdgeFinset_edgeEndVerts {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    ∀ E' ∈ P, E' = cliqueEdgeFinset (edgeEndVerts E') := by
  intro E' hE'; ext e; induction e using Sym2.ind with | _ u v =>
  rw [mem_cliqueEdgeFinset]
  refine ⟨fun he ↦ ?_, fun ⟨hu, hv, hne⟩ ↦ hP.mk_mem_of_mem_edgeEndVerts hE' hu hv hne⟩
  have hadj : G.Adj u v := mem_edgeFinset.mp (hP.subset_edgeFinset hE' he)
  exact ⟨mem_edgeEndVerts.mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩,
    mem_edgeEndVerts.mpr ⟨s(u, v), he, Sym2.mem_mk_right u v⟩, hadj.ne⟩

/-- Every edge of `G` belongs to a unique part of an edge clique partition `P`. -/
theorem IsEdgeCliquePartition.unique_mem_of_mem_edgeFinset {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    ∀ e ∈ G.edgeFinset, ∃! E', E' ∈ P ∧ e ∈ E' := by
  intro e he; rw [← hP.biUnion_eq_edgeFinset, Finset.mem_biUnion] at he
  obtain ⟨E', hE'P, heE'⟩ := he
  refine ⟨E', ⟨hE'P, heE'⟩, fun E'' ⟨hE''P, heE''⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hE''P hE'P hne) heE'' heE'

/-- The number of edges of `G` equals the sum of `#E'` over all parts `E' ∈ P` of an edge clique
partition `P`. -/
theorem IsEdgeCliquePartition.card_edgeFinset_eq_sum_card {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    #G.edgeFinset = ∑ E' ∈ P, #E' := by
  rw [← hP.biUnion_eq_edgeFinset, Finset.card_biUnion hP.pairwiseDisjoint]; rfl

/-- The empty family is the unique edge clique partition of the edgeless graph `⊥`. -/
@[simp, grind =] theorem isEdgeCliquePartition_bot_iff {P : Finset (Finset (Sym2 V))} :
    IsEdgeCliquePartition (⊥ : SimpleGraph V) P ↔ P = ∅ := by
  refine ⟨fun hP ↦ Finset.eq_empty_iff_forall_notMem.mpr fun E' hE' ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := hP.nonempty_of_mem hE'
    have hbot := hP.subset_edgeFinset hE' he; simp at hbot
  · rintro rfl; refine ⟨by simp, by simp, ?_⟩; ext e; simp

/-- Taking end-vertex sets sends an edge clique partition `P` of `G` to a vertex-set edge-disjoint
clique decomposition of `G`. -/
theorem IsEdgeCliquePartition.isEdgeDisjointCliqueDecomp_image_edgeEndVerts {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    G.IsEdgeDisjointCliqueDecomp (P.image edgeEndVerts) := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hK
    exact ⟨hP.isClique_edgeEndVerts E' hE', hP.two_le_card_edgeEndVerts E' hE'⟩
  · obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp h₂
    by_contra! hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    exact Finset.disjoint_left.mp
      (hP.pairwiseDisjoint hE₁ hE₂ fun hEq ↦ hne (congrArg edgeEndVerts hEq))
      (hP.mk_mem_of_mem_edgeEndVerts hE₁ (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)
      (hP.mk_mem_of_mem_edgeEndVerts hE₂ (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 huv)
  · obtain ⟨E', ⟨hE'P, heE'⟩, _⟩ :=
      hP.unique_mem_of_mem_edgeFinset s(u, v) (mem_edgeFinset.mpr huv)
    exact ⟨edgeEndVerts E', Finset.mem_image_of_mem edgeEndVerts hE'P,
      mem_edgeEndVerts.mpr ⟨s(u, v), heE', Sym2.mem_mk_left u v⟩,
      mem_edgeEndVerts.mpr ⟨s(u, v), heE', Sym2.mem_mk_right u v⟩⟩

/-- `edgeEndVerts` is injective on the parts of any edge clique partition, so
`#(P.image edgeEndVerts) = #P`. -/
theorem IsEdgeCliquePartition.card_image_edgeEndVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    #(P.image edgeEndVerts) = #P :=
  Finset.card_image_of_injOn fun E₁ hE₁ E₂ hE₂ hEq ↦ by
    rw [hP.eq_cliqueEdgeFinset_edgeEndVerts E₁ hE₁, hP.eq_cliqueEdgeFinset_edgeEndVerts E₂ hE₂, hEq]

/-- Taking clique edge finsets sends a vertex-set edge-disjoint clique decomposition `C` of `G` to
an edge clique partition of `G`. -/
theorem isEdgeCliquePartition_image_cliqueEdgeFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) :
    IsEdgeCliquePartition G (C.image cliqueEdgeFinset) := by
  rw [isEdgeCliquePartition_def]
  refine ⟨fun E' hE' ↦ ?_, fun E₁ h₁ E₂ h₂ hne ↦ ?_, ?_⟩
  · obtain ⟨K, hKC, rfl⟩ := Finset.mem_image.mp hE'
    have h2 : 2 ≤ K.card := hC.two_le_card hKC
    refine ⟨cliqueEdgeFinset_nonempty_iff.mpr h2, fun e he ↦ ?_, fun {u v} hu hv huv ↦ ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mem_cliqueEdgeFinset.mp he
      exact mem_edgeFinset.mpr (hC.isClique hKC hu hv huv)
    · rw [edgeEndVerts_cliqueEdgeFinset h2] at hu hv
      exact mem_cliqueEdgeFinset.mpr ⟨hu, hv, huv⟩
  · obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp h₂
    change Disjoint (cliqueEdgeFinset K₁) (cliqueEdgeFinset K₂)
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu₁, hv₁, huv⟩ := mem_cliqueEdgeFinset.mp he₁
    obtain ⟨hu₂, hv₂, _⟩ := mem_cliqueEdgeFinset.mp he₂
    have hle := hC.card_inter_le_one hK₁ hK₂ fun hEq ↦ hne (congrArg cliqueEdgeFinset hEq)
    have hsub : ({u, v} : Finset V) ⊆ K₁ ∩ K₂ := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨hu₁, hu₂⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv₁, hv₂⟩)⟩
    have h2 : 2 ≤ #(K₁ ∩ K₂) := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
    omega
  · ext e; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset]
    refine ⟨fun ⟨_, ⟨K, hKC, rfl⟩, he⟩ ↦ ?_, fun huv ↦ ?_⟩
    · obtain ⟨hu, hv, huv⟩ := mem_cliqueEdgeFinset.mp he; exact hC.isClique hKC hu hv huv
    · obtain ⟨K, ⟨hKC, hu, hv⟩, _⟩ := hC.unique_mem_of_adj huv
      exact ⟨cliqueEdgeFinset K, ⟨K, hKC, rfl⟩, mem_cliqueEdgeFinset.mpr ⟨hu, hv, huv.ne⟩⟩

/-- Canonical cardinality-preserving equivalence between edge clique partitions of `G` and
vertex-set edge-disjoint clique decompositions of `G`. -/
def ecpEquivCliqueDecomp (G : SimpleGraph V) [DecidableRel G.Adj] :
    {P : Finset (Finset (Sym2 V)) // IsEdgeCliquePartition G P} ≃
      {C : Finset (Finset V) // G.IsEdgeDisjointCliqueDecomp C} where
  toFun P := ⟨P.1.image edgeEndVerts, P.2.isEdgeDisjointCliqueDecomp_image_edgeEndVerts⟩
  invFun C := ⟨C.1.image cliqueEdgeFinset, isEdgeCliquePartition_image_cliqueEdgeFinset C.2⟩
  left_inv P := by
    apply Subtype.ext; ext E'; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨E₀, hE₀, rfl⟩, hEq⟩ ↦ ?_, fun hE' ↦
      ⟨edgeEndVerts E', ⟨E', hE', rfl⟩, (P.2.eq_cliqueEdgeFinset_edgeEndVerts E' hE').symm⟩⟩
    rw [← hEq, ← P.2.eq_cliqueEdgeFinset_edgeEndVerts E₀ hE₀]; exact hE₀
  right_inv C := by
    apply Subtype.ext; ext K; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨K₀, hK₀, rfl⟩, hEq⟩ ↦ ?_, fun hK ↦
      ⟨cliqueEdgeFinset K, ⟨K, hK, rfl⟩, edgeEndVerts_cliqueEdgeFinset (C.2.two_le_card hK)⟩⟩
    rw [← hEq, edgeEndVerts_cliqueEdgeFinset (C.2.two_le_card hK₀)]; exact hK₀

@[simp] theorem ecpEquivCliqueDecomp_apply_coe (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : {P : Finset (Finset (Sym2 V)) // IsEdgeCliquePartition G P}) :
    ((ecpEquivCliqueDecomp G P) : Finset (Finset V)) = P.1.image edgeEndVerts := by rfl

@[simp] theorem ecpEquivCliqueDecomp_symm_apply_coe (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : {C : Finset (Finset V) // G.IsEdgeDisjointCliqueDecomp C}) :
    ((ecpEquivCliqueDecomp G).symm C : Finset (Finset (Sym2 V))) =
      C.1.image cliqueEdgeFinset := by rfl

/-- `ecpEquivCliqueDecomp G` preserves the number of parts. -/
theorem card_ecpEquivCliqueDecomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : {P : Finset (Finset (Sym2 V)) // IsEdgeCliquePartition G P}) :
    #((ecpEquivCliqueDecomp G P) : Finset (Finset V)) = #P.1 := P.2.card_image_edgeEndVerts

/-- The canonical singleton-edge partition of `G`, placing each edge of `G.edgeFinset` in its own
singleton part `{e}`. -/
@[expose] def singleEdgeECP (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Sym2 V)) :=
  G.edgeFinset.image ({·})

/-- Definitional expansion of `singleEdgeECP`. -/
theorem singleEdgeECP_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    singleEdgeECP G = G.edgeFinset.image ({·}) := rfl

@[simp, grind =] theorem mem_singleEdgeECP {G : SimpleGraph V} [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} :
    E' ∈ singleEdgeECP G ↔ ∃ e ∈ G.edgeFinset, ({e} : Finset (Sym2 V)) = E' :=
  Finset.mem_image

/-- The singleton-edge family `singleEdgeECP G` is an edge clique partition of every finite simple
graph `G`. -/
theorem isEdgeCliquePartition_singleEdgeECP (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeCliquePartition G (singleEdgeECP G) := by
  rw [isEdgeCliquePartition_def]
  refine ⟨fun E' hE' ↦ ?_, fun E₁ h₁ E₂ h₂ hne ↦ ?_, by ext e; simp [singleEdgeECP_def]⟩
  · obtain ⟨e, he, rfl⟩ := mem_singleEdgeECP.mp hE'
    refine ⟨Finset.singleton_nonempty e, Finset.singleton_subset_iff.mpr he,
      fun {u v} hu hv huv ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
    rw [edgeEndVerts_singleton_mk] at hu hv; rw [Finset.mem_singleton, Sym2.eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv; grind
  · obtain ⟨e₁, _, rfl⟩ := mem_singleEdgeECP.mp h₁
    obtain ⟨e₂, _, rfl⟩ := mem_singleEdgeECP.mp h₂
    exact Finset.disjoint_singleton.mpr fun hEq ↦ hne (congrArg _ hEq)

/-- The cardinality of `singleEdgeECP G` equals `#G.edgeFinset`. -/
@[simp] theorem card_singleEdgeECP (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(singleEdgeECP G) = #G.edgeFinset :=
  Finset.card_image_of_injective G.edgeFinset Finset.singleton_injective

/-- Every finite simple graph admits at least one edge clique partition. -/
theorem exists_isEdgeCliquePartition (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P, IsEdgeCliquePartition G P :=
  ⟨singleEdgeECP G, isEdgeCliquePartition_singleEdgeECP G⟩

end BasicECP

/-! ### 2. Content `C(G)`, content decompositions, and clique degrees -/

section ContentAndDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of all edge clique partitions of a finite simple graph `G`. -/
def edgeCliquePartitions (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Finset (Sym2 V))) := Finset.univ.filter (IsEdgeCliquePartition G)

/-- Definitional expansion of `edgeCliquePartitions`. -/
theorem edgeCliquePartitions_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCliquePartitions G = Finset.univ.filter (IsEdgeCliquePartition G) := by rfl

@[simp, grind =] theorem mem_edgeCliquePartitions {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} :
    P ∈ edgeCliquePartitions G ↔ IsEdgeCliquePartition G P := by
  rw [edgeCliquePartitions_def, Finset.mem_filter_univ]

/-- The finset `edgeCliquePartitions G` is nonempty for every finite simple graph `G`. -/
theorem edgeCliquePartitions_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeCliquePartitions G).Nonempty :=
  ⟨singleEdgeECP G, mem_edgeCliquePartitions.mpr (isEdgeCliquePartition_singleEdgeECP G)⟩

/-- The *content* `C(G)` of a finite simple graph `G`: the minimum cardinality `#P` over all edge
clique partitions `P` of `G`. -/
def edgeCliqueContent (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((edgeCliquePartitions G).image Finset.card).min'
    ((edgeCliquePartitions_nonempty G).image Finset.card)

/-- Definitional expansion of `edgeCliqueContent`. -/
theorem edgeCliqueContent_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCliqueContent G = ((edgeCliquePartitions G).image Finset.card).min'
      ((edgeCliquePartitions_nonempty G).image Finset.card) := by rfl

/-- Every edge clique partition `P` of `G` has cardinality at least `edgeCliqueContent G`. -/
theorem IsEdgeCliquePartition.edgeCliqueContent_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    edgeCliqueContent G ≤ #P :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (mem_edgeCliquePartitions.mpr hP))

/-- Lower-bound characterization of `edgeCliqueContent G`. -/
theorem le_edgeCliqueContent_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    k ≤ edgeCliqueContent G ↔ ∀ P, IsEdgeCliquePartition G P → k ≤ #P := by
  rw [edgeCliqueContent_def, Finset.le_min'_iff]; simp

/-- An edge clique partition `P` of `G` is a *content decomposition* of `G` if `#P` achieves the
minimum `edgeCliqueContent G`. -/
def IsContentDecomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset (Sym2 V))) : Prop :=
  IsEdgeCliquePartition G P ∧ #P = edgeCliqueContent G

/-- Decidability instance for `IsContentDecomp`. -/
instance instDecidableIsContentDecomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset (Sym2 V))) : Decidable (IsContentDecomp G P) :=
  inferInstanceAs (Decidable (IsEdgeCliquePartition G P ∧ #P = edgeCliqueContent G))

/-- Definitional unfolding of `IsContentDecomp`. -/
theorem isContentDecomp_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} :
    IsContentDecomp G P ↔ IsEdgeCliquePartition G P ∧ #P = edgeCliqueContent G := Iff.rfl

/-- Every content decomposition of `G` is an edge clique partition of `G`. -/
theorem IsContentDecomp.isEdgeCliquePartition {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsContentDecomp G P) :
    IsEdgeCliquePartition G P := hP.1

/-- The cardinality of a content decomposition of `G` equals `edgeCliqueContent G`. -/
theorem IsContentDecomp.card_eq_edgeCliqueContent {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsContentDecomp G P) :
    #P = edgeCliqueContent G := hP.2

/-- Every finite simple graph admits at least one content decomposition. -/
theorem exists_isContentDecomp (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P, IsContentDecomp G P := by
  obtain ⟨P, hP, hcard⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((edgeCliquePartitions G).image Finset.card)
    ((edgeCliquePartitions_nonempty G).image Finset.card))
  exact ⟨P, mem_edgeCliquePartitions.mp hP, hcard⟩

/-- Minimality characterization of `IsContentDecomp`. -/
theorem isContentDecomp_iff_forall_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} : IsContentDecomp G P ↔
      IsEdgeCliquePartition G P ∧ ∀ P', IsEdgeCliquePartition G P' → #P ≤ #P' := by
  rw [isContentDecomp_def]
  refine and_congr_right fun hP ↦ ⟨fun hEq P' hP' ↦ hEq ▸ hP'.edgeCliqueContent_le, fun hle ↦ ?_⟩
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_isContentDecomp G
  exact le_antisymm (hcard₀ ▸ hle P₀ hP₀) hP.edgeCliqueContent_le

/-- The content of the edgeless graph `⊥` is `0`. -/
@[simp] theorem edgeCliqueContent_bot : edgeCliqueContent (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (isEdgeCliquePartition_bot_iff.mpr rfl).edgeCliqueContent_le

/-- The content of `G` is at most `#G.edgeFinset`. -/
theorem edgeCliqueContent_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCliqueContent G ≤ #G.edgeFinset :=
  card_singleEdgeECP G ▸ (isEdgeCliquePartition_singleEdgeECP G).edgeCliqueContent_le

/-- The *clique degree* `m_v(P)` of a vertex `v` relative to an edge family `P`: the number of
parts `E' ∈ P` whose end-vertex set `edgeEndVerts E'` contains `v`. -/
@[expose] def ecpCliqueDegree (P : Finset (Finset (Sym2 V))) (v : V) : ℕ :=
  #(P.filter fun E' ↦ v ∈ edgeEndVerts E')

/-- Definitional expansion of `ecpCliqueDegree`. -/
theorem ecpCliqueDegree_def (P : Finset (Finset (Sym2 V))) (v : V) :
    ecpCliqueDegree P v = #(P.filter fun E' ↦ v ∈ edgeEndVerts E') := rfl

@[simp] theorem ecpCliqueDegree_empty (v : V) :
    ecpCliqueDegree (∅ : Finset (Finset (Sym2 V))) v = 0 := by simp [ecpCliqueDegree_def]

/-- Fiberwise double-sum identity: summing a vertex weight `f` over `edgeEndVerts E'` across all
parts `E' ∈ P` equals summing `ecpCliqueDegree P v • f v` over all `v : V`. -/
theorem sum_edgeEndVerts_eq_sum_ecpCliqueDegree_nsmul {M : Type*} [AddCommMonoid M]
    (P : Finset (Finset (Sym2 V))) (f : V → M) :
    ∑ E' ∈ P, ∑ v ∈ edgeEndVerts E', f v = ∑ v : V, ecpCliqueDegree P v • f v := by
  calc ∑ E' ∈ P, ∑ v ∈ edgeEndVerts E', f v
      = ∑ E' ∈ P, ∑ v : V, if v ∈ edgeEndVerts E' then f v else 0 :=
        Finset.sum_congr rfl fun E' _ ↦ by rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ v : V, ∑ E' ∈ P, if v ∈ edgeEndVerts E' then f v else 0 := Finset.sum_comm
    _ = ∑ v : V, ecpCliqueDegree P v • f v := Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, ecpCliqueDegree_def]

/-- The *maximum clique degree* `m_G(P)` relative to `P`: the supremum of `ecpCliqueDegree P v`
over all vertices `v : V`. -/
@[expose] def maxEcpCliqueDegree (P : Finset (Finset (Sym2 V))) : ℕ :=
  Finset.univ.sup (ecpCliqueDegree P)

/-- Definitional expansion of `maxEcpCliqueDegree`. -/
theorem maxEcpCliqueDegree_def (P : Finset (Finset (Sym2 V))) :
    maxEcpCliqueDegree P = Finset.univ.sup (ecpCliqueDegree P) := rfl

@[simp] theorem maxEcpCliqueDegree_empty :
    maxEcpCliqueDegree (∅ : Finset (Finset (Sym2 V))) = 0 := by simp [maxEcpCliqueDegree_def]

/-- Every vertex's clique degree is bounded above by `maxEcpCliqueDegree P`. -/
theorem ecpCliqueDegree_le_maxEcpCliqueDegree (P : Finset (Finset (Sym2 V))) (v : V) :
    ecpCliqueDegree P v ≤ maxEcpCliqueDegree P :=
  Finset.le_sup (f := ecpCliqueDegree P) (Finset.mem_univ v)

/-- Upper-bound characterization of `maxEcpCliqueDegree`. -/
theorem maxEcpCliqueDegree_le_iff {P : Finset (Finset (Sym2 V))} {k : ℕ} :
    maxEcpCliqueDegree P ≤ k ↔ ∀ v : V, ecpCliqueDegree P v ≤ k := by
  rw [maxEcpCliqueDegree_def, Finset.sup_le_iff]; simp

/-- On a nonempty vertex type, `maxEcpCliqueDegree P` agrees with `Finset.sup'` over
`Finset.univ`. -/
theorem maxEcpCliqueDegree_eq_sup' [Nonempty V] (P : Finset (Finset (Sym2 V))) :
    maxEcpCliqueDegree P = Finset.univ.sup' Finset.univ_nonempty (ecpCliqueDegree P) :=
  (Finset.sup'_eq_sup Finset.univ_nonempty (ecpCliqueDegree P)).symm

/-- On a nonempty vertex type, some vertex `v : V` achieves `ecpCliqueDegree P v =
maxEcpCliqueDegree P`. -/
theorem exists_ecpCliqueDegree_eq_maxEcpCliqueDegree [Nonempty V]
    (P : Finset (Finset (Sym2 V))) : ∃ v : V, ecpCliqueDegree P v = maxEcpCliqueDegree P := by
  rw [maxEcpCliqueDegree_eq_sup']
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ecpCliqueDegree P)
  exact ⟨v, hv.symm⟩

/-- For every vertex `v`, `ecpCliqueDegree P v ≤ #P`. -/
theorem ecpCliqueDegree_le_card (P : Finset (Finset (Sym2 V))) (v : V) :
    ecpCliqueDegree P v ≤ #P := Finset.card_filter_le P _

/-- For every edge family `P`, `maxEcpCliqueDegree P ≤ #P`. -/
theorem maxEcpCliqueDegree_le_card (P : Finset (Finset (Sym2 V))) :
    maxEcpCliqueDegree P ≤ #P := maxEcpCliqueDegree_le_iff.mpr (ecpCliqueDegree_le_card P)

/-- For any content decomposition `P` of `G`, `maxEcpCliqueDegree P ≤ edgeCliqueContent G`. -/
theorem IsContentDecomp.maxEcpCliqueDegree_le_edgeCliqueContent {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsContentDecomp G P) :
    maxEcpCliqueDegree P ≤ edgeCliqueContent G :=
  hP.card_eq_edgeCliqueContent ▸ maxEcpCliqueDegree_le_card P

end ContentAndDegrees

end Papers.arxiv_2201_01224
