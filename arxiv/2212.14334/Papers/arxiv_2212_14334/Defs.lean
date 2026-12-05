module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Łącki, Vahab Mirrokni, Christian
   Sohler, "Constant Approximation for Normalized Modularity and Associations Clustering",
   arXiv:2212.14334, https://arxiv.org/abs/2212.14334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Normalized Modularity and Associations Clustering

This module formalizes Section 1.1 (`sec:objective`, Definition `def:quality`, Equation `eq:ncut`,
and edge-density / partial-clustering definitions) of Jakub Łącki, Vahab Mirrokni, and Christian
Sohler, *Constant Approximation for Normalized Modularity and Associations Clustering*
(`arXiv:2212.14334`).

## Main definitions

- `Clustering`: a vertex partition `Finpartition (Finset.univ : Finset V)`.
- `PartialClustering`: a finite family of pairwise disjoint nonempty subsets of `V`.
- `innerEdges`, `outEdges`, `weightSum`, `volume`: basic cluster edge and weight statistics.
- `clusterQuality`, `clusteringQuality`, `partialClusteringQuality`, `optQuality`: the objective
  `q_w(C)` and `Q_w^λ(𝒞)` (Definition `def:quality`).
- `degWeight`, `clusteringQualityDeg`, `normAssoc`, `normCut`, `edgeDensity`: degree-weighted
  specializations, normalized associations, normalized cut, and cluster edge density.
- `IsApproxClustering`: `α`-approximation predicate for maximization objectives.

## Main results

- `volume_eq_two_mul_innerEdges_add_outEdges`: handshaking identity for a vertex subset `C`.
- `clusteringQualityDeg_eq_sub_normCut`: Equation (`eq:ncut`),
  `Q_deg^λ(𝒞) = (λ + 1) * |𝒞| - NCut(𝒞)`.
- `normCut_add_normAssoc`: duality `NCut(𝒞) + NAssoc(𝒞) = |𝒞|`.
- `clusteringQuality_unitWeight_eq_two_mul_sum_edgeDensity`: relation to edge density.
- `exists_optClustering`: existence of an optimal clustering attaining `optQuality`.
- `PartialClustering.quality_le_extendToClustering`: extending a partial clustering to a full
  clustering does not decrease `Q_w^0` (or `Q_w^λ` for `λ ≥ 0`).
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph

section Carriers

variable {V : Type*}

/-- A clustering of a finite vertex set `V` is a partition of `Finset.univ` into pairwise
disjoint nonempty subsets (`Finpartition Finset.univ`). -/
abbrev Clustering (V : Type*) [Fintype V] [DecidableEq V] : Type _ :=
  Finpartition (Finset.univ : Finset V)

/-- A partial clustering of `V` is a finite set of pairwise disjoint nonempty subsets of `V`,
i.e., a partition of some subset `U ⊆ V`. -/
@[ext]
structure PartialClustering (V : Type*) where
  /-- The finite family of clusters. -/
  parts : Finset (Finset V)
  /-- Distinct clusters are pairwise disjoint. -/
  pairwiseDisjoint : Set.PairwiseDisjoint (parts : Set (Finset V)) id
  /-- Every cluster is nonempty. -/
  nonempty_of_mem : ∀ C ∈ parts, C.Nonempty

/-- The empty partial clustering (partition of `∅`). -/
def PartialClustering.empty (V : Type*) : PartialClustering V where
  parts := ∅
  pairwiseDisjoint := by simp
  nonempty_of_mem := by simp

/-- The empty partial clustering has no parts. -/
@[simp]
lemma PartialClustering.empty_parts (V : Type*) :
    (PartialClustering.empty V).parts = ∅ := by rfl

/-- The union of all vertices covered by a partial clustering. -/
noncomputable def PartialClustering.support (P : PartialClustering V) : Finset V := by
  classical
  exact P.parts.biUnion id

/-- Membership in `P.support` iff membership in some cluster of `P`. -/
lemma PartialClustering.mem_support_iff (P : PartialClustering V) {v : V} :
    v ∈ P.support ↔ ∃ C ∈ P.parts, v ∈ C := by
  classical
  simp [PartialClustering.support]

/-- Distinct clusters of a partial clustering are disjoint. -/
lemma PartialClustering.disjoint_of_ne (P : PartialClustering V) {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ :=
  P.pairwiseDisjoint h₁ h₂ hne

/-- Two clusters of a partial clustering sharing a vertex are equal. -/
lemma PartialClustering.eq_of_mem (P : PartialClustering V) {C₁ C₂ : Finset V} {v : V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂) : C₁ = C₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint_of_ne h₁ h₂ hne) hv₁ hv₂

/-- View a full clustering as a partial clustering. -/
def Clustering.toPartial [Fintype V] [DecidableEq V] (𝒞 : Clustering V) : PartialClustering V where
  parts := 𝒞.parts
  pairwiseDisjoint := 𝒞.supIndep.pairwiseDisjoint
  nonempty_of_mem := fun _ hC ↦ 𝒞.nonempty_of_mem_parts hC

/-- The parts of `𝒞.toPartial` coincide with `𝒞.parts`. -/
@[simp]
lemma Clustering.toPartial_parts [Fintype V] [DecidableEq V] (𝒞 : Clustering V) :
    𝒞.toPartial.parts = 𝒞.parts := by rfl

/-- Extend a partial clustering `P` to a full clustering of `V` by placing every uncovered vertex
in its own singleton cluster. -/
noncomputable def PartialClustering.extendToClustering [Fintype V] [DecidableEq V]
    (P : PartialClustering V) : Clustering V :=
  Finpartition.ofExistsUnique
    (P.parts ∪ (Finset.univ \ P.support).image (fun v ↦ ({v} : Finset V)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun v _ ↦ by
      by_cases hv : v ∈ P.support
      · rw [P.mem_support_iff] at hv
        obtain ⟨C, hC, hvC⟩ := hv
        refine ⟨C, ⟨Finset.mem_union_left _ hC, hvC⟩, ?_⟩
        rintro D ⟨hD, hvD⟩
        rcases Finset.mem_union.mp hD with hD' | hD'
        · exact P.eq_of_mem hD' hC hvD hvC
        · rw [Finset.mem_image] at hD'
          obtain ⟨u, hu, rfl⟩ := hD'
          rw [Finset.mem_singleton] at hvD
          subst hvD
          exact absurd (P.mem_support_iff.mpr ⟨C, hC, hvC⟩) (Finset.mem_sdiff.mp hu).2
      · refine ⟨{v}, ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩),
          Finset.mem_singleton_self v⟩, ?_⟩
        rintro D ⟨hD, hvD⟩
        rcases Finset.mem_union.mp hD with hD' | hD'
        · exact absurd (P.mem_support_iff.mpr ⟨D, hD', hvD⟩) hv
        · rw [Finset.mem_image] at hD'
          obtain ⟨u, _, rfl⟩ := hD'
          rw [Finset.mem_singleton] at hvD
          subst hvD
          rfl)
    (by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (P.nonempty_of_mem ∅ h).ne_empty rfl
      · rw [Finset.mem_image] at h
        obtain ⟨u, _, hu⟩ := h
        exact Finset.singleton_ne_empty u hu)

/-- Parts of `P.extendToClustering` are `P.parts` together with singletons for uncovered
vertices. -/
lemma PartialClustering.mem_extendToClustering_parts_iff [Fintype V] [DecidableEq V]
    (P : PartialClustering V) (C : Finset V) :
    C ∈ P.extendToClustering.parts ↔
      C ∈ P.parts ∨ ∃ v : V, v ∉ P.support ∧ C = {v} := by
  simp [PartialClustering.extendToClustering, Finpartition.ofExistsUnique, eq_comm]

/-- The all-singletons clustering `⊥` of `V`. -/
def singletonClustering (V : Type*) [Fintype V] [DecidableEq V] : Clustering V := ⊥

/-- The single-cluster clustering `{V}` of a nonempty vertex set `V`. -/
def indiscreteClustering (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] : Clustering V :=
  Finpartition.indiscrete Finset.univ_nonempty.ne_empty

/-- The parts of `singletonClustering V` are all singletons `{v}`. -/
lemma singletonClustering_parts (V : Type*) [Fintype V] [DecidableEq V] :
    (singletonClustering V).parts =
      Finset.univ.map ⟨singleton, Finset.singleton_injective⟩ :=
  Finpartition.parts_bot Finset.univ

/-- `singletonClustering V` has `Fintype.card V` clusters. -/
lemma singletonClustering_card_parts (V : Type*) [Fintype V] [DecidableEq V] :
    (singletonClustering V).parts.card = Fintype.card V := by
  simp [singletonClustering]

/-- `indiscreteClustering V` has `{Finset.univ}` as its unique cluster. -/
lemma indiscreteClustering_parts (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (indiscreteClustering V).parts = {Finset.univ} := by rfl

/-- `indiscreteClustering V` has exactly one cluster. -/
lemma indiscreteClustering_card_parts (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (indiscreteClustering V).parts.card = 1 := by
  simp [indiscreteClustering_parts]

/-- The type of all clusterings of a finite vertex set `V` is finite. -/
lemma finite_clustering (V : Type*) [Fintype V] [DecidableEq V] : Finite (Clustering V) :=
  Finite.of_injective Finpartition.parts fun _ _ h ↦ Finpartition.ext h

end Carriers

section WeightSum

variable {V : Type*}

/-- The total vertex weight `w(C) = ∑ v ∈ C, w v`. -/
def weightSum (w : V → ℝ) (C : Finset V) : ℝ :=
  ∑ v ∈ C, w v

/-- Explicit sum formula for `weightSum w C`. -/
lemma weightSum_eq (w : V → ℝ) (C : Finset V) :
    weightSum w C = ∑ v ∈ C, w v := by rfl

/-- `weightSum w C` is positive for nonempty `C` under positive vertex weights. -/
lemma weightSum_pos {w : V → ℝ} (hw : ∀ v, 0 < w v) {C : Finset V} (hC : C.Nonempty) :
    0 < weightSum w C :=
  Finset.sum_pos (fun v _ ↦ hw v) hC

/-- `weightSum w C` is nonnegative under positive vertex weights. -/
lemma weightSum_nonneg {w : V → ℝ} (hw : ∀ v, 0 < w v) (C : Finset V) :
    0 ≤ weightSum w C :=
  Finset.sum_nonneg (fun v _ ↦ (hw v).le)

/-- `weightSum w` is monotone with respect to set inclusion under positive weights. -/
lemma weightSum_mono {w : V → ℝ} (hw : ∀ v, 0 < w v) {C₁ C₂ : Finset V} (h : C₁ ⊆ C₂) :
    weightSum w C₁ ≤ weightSum w C₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ ↦ (hw v).le)

/-- `weightSum w {v} = w v`. -/
lemma weightSum_singleton (w : V → ℝ) (v : V) : weightSum w {v} = w v := by
  simp [weightSum]

/-- `weightSum w` is additive on disjoint unions. -/
lemma weightSum_union_disjoint [DecidableEq V] (w : V → ℝ) {C₁ C₂ : Finset V}
    (h : Disjoint C₁ C₂) :
    weightSum w (C₁ ∪ C₂) = weightSum w C₁ + weightSum w C₂ :=
  Finset.sum_union h

end WeightSum

section EdgeAndVolumeStats

variable {V : Type*} [Fintype V]

/-- Classical degree of a vertex `v` in a finite simple graph `G`. -/
noncomputable def vertexDeg (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

/-- The finset `E(C)` of edges of `G` with both endpoints in `C`. -/
noncomputable def innerEdges (G : SimpleGraph V) (C : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ C)

/-- The finset `E_out(C)` of edges of `G` with exactly one endpoint in `C`. -/
noncomputable def outEdges (G : SimpleGraph V) (C : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ (∃ v ∈ e, v ∈ C) ∧ (∃ v ∈ e, v ∉ C))

/-- The degree weight function `v ↦ (deg_G(v) : ℝ)`. -/
noncomputable def degWeight (G : SimpleGraph V) (v : V) : ℝ :=
  (vertexDeg G v : ℝ)

/-- The volume `vol(C) = ∑ v ∈ C, deg_G(v)` of a vertex subset `C`. -/
noncomputable def volume (G : SimpleGraph V) (C : Finset V) : ℕ :=
  ∑ v ∈ C, vertexDeg G v

/-- A finite graph has no isolated vertices iff every vertex has at least one neighbor. -/
def NoIsolatedVertices (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

omit [Fintype V] in
/-- Characterization of `NoIsolatedVertices`. -/
lemma noIsolatedVertices_iff (G : SimpleGraph V) :
    NoIsolatedVertices G ↔ ∀ v : V, ∃ u : V, G.Adj v u := by rfl

/-- `volume G C` equals the sum of vertex degrees over `C`. -/
lemma volume_eq_sum (G : SimpleGraph V) (C : Finset V) :
    volume G C = ∑ v ∈ C, vertexDeg G v := by rfl

/-- The volume of a singleton `{v}` equals its degree. -/
@[simp]
lemma volume_singleton (G : SimpleGraph V) (v : V) :
    volume G {v} = vertexDeg G v := by
  simp [volume]

/-- `vertexDeg G v` equals `G.degree v` for any decidable adjacency instance. -/
lemma vertexDeg_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeg G v = G.degree v := by
  classical
  unfold vertexDeg
  simp only [SimpleGraph.degree]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- `0 < vertexDeg G v` iff `v` has a neighbor in `G`. -/
lemma vertexDeg_pos_iff (G : SimpleGraph V) (v : V) :
    0 < vertexDeg G v ↔ ∃ u : V, G.Adj v u := by
  classical
  rw [vertexDeg_eq_degree]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h
    exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
  · rintro ⟨u, hu⟩
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu⟩

/-- Under `NoIsolatedVertices G`, every vertex has strictly positive `degWeight`. -/
lemma degWeight_pos {G : SimpleGraph V} (hiso : NoIsolatedVertices G) (v : V) :
    0 < degWeight G v := by
  unfold degWeight
  exact_mod_cast (vertexDeg_pos_iff G v).mpr (hiso v)

/-- Membership criterion for `innerEdges G C`. -/
lemma mem_innerEdges_iff (G : SimpleGraph V) (C : Finset V) (e : Sym2 V) :
    e ∈ innerEdges G C ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ C := by
  classical
  simp [innerEdges]

/-- Membership criterion for `s(u, v) ∈ innerEdges G C`. -/
lemma mem_innerEdges_mk_iff (G : SimpleGraph V) (C : Finset V) (u v : V) :
    s(u, v) ∈ innerEdges G C ↔ G.Adj u v ∧ u ∈ C ∧ v ∈ C := by
  rw [mem_innerEdges_iff]
  simp only [mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨h, hall⟩
    exact ⟨h, hall u (Or.inl rfl), hall v (Or.inr rfl)⟩
  · rintro ⟨h, hu, hv⟩
    refine ⟨h, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl <;> assumption

/-- Membership criterion for `outEdges G C`. -/
lemma mem_outEdges_iff (G : SimpleGraph V) (C : Finset V) (e : Sym2 V) :
    e ∈ outEdges G C ↔ e ∈ G.edgeSet ∧ (∃ v ∈ e, v ∈ C) ∧ (∃ v ∈ e, v ∉ C) := by
  classical
  simp [outEdges]

/-- Membership criterion for `s(u, v) ∈ outEdges G C`. -/
lemma mem_outEdges_mk_iff (G : SimpleGraph V) (C : Finset V) (u v : V) :
    s(u, v) ∈ outEdges G C ↔ G.Adj u v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C)) := by
  rw [mem_outEdges_iff]
  simp only [mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨h, ⟨x, rfl | rfl, hx⟩, ⟨y, rfl | rfl, hy⟩⟩
    · exact absurd hx hy
    · exact ⟨h, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨h, Or.inr ⟨hy, hx⟩⟩
    · exact absurd hx hy
  · rintro ⟨h, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨h, ⟨u, Or.inl rfl, hu⟩, ⟨v, Or.inr rfl, hv⟩⟩
    · exact ⟨h, ⟨v, Or.inr rfl, hv⟩, ⟨u, Or.inl rfl, hu⟩⟩

/-- `innerEdges G C` is a subset of `G.edgeFinset`. -/
lemma innerEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    innerEdges G C ⊆ G.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact ((mem_innerEdges_iff G C e).mp he).1

/-- `innerEdges` is monotone in the graph. -/
lemma innerEdges_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (C : Finset V) :
    innerEdges G₁ C ⊆ innerEdges G₂ C := by
  intro e he
  rw [mem_innerEdges_iff] at he ⊢
  exact ⟨SimpleGraph.edgeSet_mono h he.1, he.2⟩

/-- `innerEdges` is monotone in the vertex subset. -/
lemma innerEdges_subset_mono (G : SimpleGraph V) {C₁ C₂ : Finset V} (h : C₁ ⊆ C₂) :
    innerEdges G C₁ ⊆ innerEdges G C₂ := by
  intro e he
  rw [mem_innerEdges_iff] at he ⊢
  exact ⟨he.1, fun v hv ↦ h (he.2 v hv)⟩

/-- `innerEdges G ∅ = ∅`. -/
lemma innerEdges_empty (G : SimpleGraph V) : innerEdges G ∅ = ∅ := by
  ext e
  rw [mem_innerEdges_iff]
  simp only [notMem_empty, imp_false, iff_false, not_and, not_forall, not_not]
  intro _
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩

/-- `innerEdges G {v} = ∅` (simple graphs have no self-loops). -/
lemma innerEdges_singleton (G : SimpleGraph V) (v : V) : innerEdges G {v} = ∅ := by
  ext e
  rw [mem_innerEdges_iff]
  simp only [Finset.mem_singleton, notMem_empty, iff_false, not_and]
  intro he hall
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x = v := hall x (Sym2.mem_mk_left x y)
    have hy : y = v := hall y (Sym2.mem_mk_right x y)
    rw [hx, hy] at he
    exact G.loopless.irrefl v he

/-- `innerEdges G Finset.univ = G.edgeFinset`. -/
lemma innerEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    innerEdges G Finset.univ = G.edgeFinset := by
  ext e
  rw [mem_innerEdges_iff, mem_edgeFinset]
  simp

/-- `outEdges G Finset.univ = ∅`. -/
lemma outEdges_univ (G : SimpleGraph V) : outEdges G Finset.univ = ∅ := by
  ext e
  rw [mem_outEdges_iff]
  simp

/-- Disjoint vertex subsets have disjoint inner edge sets. -/
lemma disjoint_innerEdges_of_disjoint (G : SimpleGraph V) {C₁ C₂ : Finset V}
    (hdisj : Disjoint C₁ C₂) : Disjoint (innerEdges G C₁) (innerEdges G C₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_innerEdges_iff] at he₁ he₂
  induction e using Sym2.ind with
  | _ u v =>
    exact Finset.disjoint_left.mp hdisj
      (he₁.2 u (Sym2.mem_mk_left u v)) (he₂.2 u (Sym2.mem_mk_left u v))

/-- The total number of inner edges across a partial clustering is at most `|E(G)|`. -/
lemma sum_card_innerEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PartialClustering V) :
    ∑ C ∈ P.parts, (innerEdges G C).card ≤ G.edgeFinset.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (P.parts : Set (Finset V)) (innerEdges G) := by
    intro C₁ h₁ C₂ h₂ hne
    exact disjoint_innerEdges_of_disjoint G (P.disjoint_of_ne h₁ h₂ hne)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_biUnion] at he
  obtain ⟨C, _, hC⟩ := he
  exact innerEdges_subset_edgeFinset G C hC

/-- The total number of inner edges across a full clustering is at most `|E(G)|`. -/
lemma sum_card_innerEdges_clustering_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒞 : Clustering V) :
    ∑ C ∈ 𝒞.parts, (innerEdges G C).card ≤ G.edgeFinset.card := by
  simpa [Clustering.toPartial_parts] using sum_card_innerEdges_le G 𝒞.toPartial

/-- `weightSum (degWeight G) C = (volume G C : ℝ)`. -/
lemma weightSum_degWeight (G : SimpleGraph V) (C : Finset V) :
    weightSum (degWeight G) C = (volume G C : ℝ) := by
  simp [weightSum, degWeight, volume]

/-- Under `NoIsolatedVertices G`, every nonempty subset has strictly positive volume. -/
lemma volume_pos {G : SimpleGraph V} (hiso : NoIsolatedVertices G)
    {C : Finset V} (hC : C.Nonempty) : 0 < volume G C := by
  unfold volume
  exact Finset.sum_pos (fun v _ ↦ (vertexDeg_pos_iff G v).mpr (hiso v)) hC

/-- The volume of the whole vertex set equals `2 * |E(G)|`. -/
lemma volume_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    volume G Finset.univ = 2 * G.edgeFinset.card := by
  unfold volume
  simp_rw [vertexDeg_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

/-- The sum of cluster volumes across any clustering equals `2 * |E(G)|`. -/
lemma sum_volume_eq_two_mul_card_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (𝒞 : Clustering V) :
    ∑ C ∈ 𝒞.parts, volume G C = 2 * G.edgeFinset.card := by
  calc
    ∑ C ∈ 𝒞.parts, volume G C
        = ∑ C ∈ 𝒞.parts, ∑ v ∈ C, G.degree v := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          unfold volume
          simp_rw [vertexDeg_eq_degree]
    _ = ∑ v ∈ 𝒞.parts.biUnion id, G.degree v :=
          (Finset.sum_biUnion 𝒞.supIndep.pairwiseDisjoint).symm
    _ = ∑ v : V, G.degree v := by rw [𝒞.biUnion_parts]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- Handshaking identity on a vertex subset `C`:
`vol(C) = 2 * |E(C)| + |E_out(C)|`. -/
theorem volume_eq_two_mul_innerEdges_add_outEdges (G : SimpleGraph V) (C : Finset V) :
    volume G C = 2 * (innerEdges G C).card + (outEdges G C).card := by
  classical
  let E_in := innerEdges G C
  let E_out := outEdges G C
  have hdeg_sum :
      volume G C =
        ∑ v ∈ C, ∑ e ∈ G.edgeFinset, if v ∈ e then (1 : ℕ) else 0 := by
    unfold volume
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexDeg_eq_degree, ← G.card_incidenceFinset_eq_degree v]
    have hinc : G.incidenceFinset v = G.edgeFinset.filter (fun e ↦ v ∈ e) := by
      ext e
      simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [hinc, Finset.card_filter]
  rw [hdeg_sum, Finset.sum_comm]
  have hcount : ∀ e ∈ G.edgeFinset,
      (∑ v ∈ C, if v ∈ e then (1 : ℕ) else 0) =
        (if e ∈ E_in then 2 else 0) + (if e ∈ E_out then 1 else 0) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj he
      have hsum : (∑ x ∈ C, if x ∈ s(u, v) then (1 : ℕ) else 0) =
          (if u ∈ C then 1 else 0) + (if v ∈ C then 1 else 0) := by
        have hfilt : (C.filter (fun x ↦ x ∈ s(u, v))) =
            (if u ∈ C then {u} else ∅) ∪ (if v ∈ C then {v} else ∅) := by
          ext x
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
          by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
            simp only [hu, hv, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty,
              or_false, false_or] <;> grind
        rw [← Finset.card_filter, hfilt, Finset.card_union_of_disjoint]
        · by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv]
        · by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv, huv]
      rw [hsum]
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
      · have hin : s(u, v) ∈ E_in := (mem_innerEdges_mk_iff G C u v).mpr ⟨he, hu, hv⟩
        have hout : s(u, v) ∉ E_out := by
          rw [mem_outEdges_mk_iff]; simp [hu, hv]
        simp [hu, hv, hin, hout]
      · have hin : s(u, v) ∉ E_in := by
          rw [mem_innerEdges_mk_iff]; simp [hu, hv]
        have hout : s(u, v) ∈ E_out := (mem_outEdges_mk_iff G C u v).mpr ⟨he, Or.inl ⟨hu, hv⟩⟩
        simp [hu, hv, hin, hout]
      · have hin : s(u, v) ∉ E_in := by
          rw [mem_innerEdges_mk_iff]; simp [hu, hv]
        have hout : s(u, v) ∈ E_out := (mem_outEdges_mk_iff G C u v).mpr ⟨he, Or.inr ⟨hu, hv⟩⟩
        simp [hu, hv, hin, hout]
      · have hin : s(u, v) ∉ E_in := by
          rw [mem_innerEdges_mk_iff]; simp [hu, hv]
        have hout : s(u, v) ∉ E_out := by
          rw [mem_outEdges_mk_iff]; simp [hu, hv]
        simp [hu, hv, hin, hout]
  rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib]
  have h1 : (∑ e ∈ G.edgeFinset, if e ∈ E_in then (2 : ℕ) else 0) = 2 * E_in.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro he
    exact mem_edgeFinset.mpr ((mem_innerEdges_iff G C e).mp he).1
  have h2 : (∑ e ∈ G.edgeFinset, if e ∈ E_out then (1 : ℕ) else 0) = E_out.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro he
    exact mem_edgeFinset.mpr ((mem_outEdges_iff G C e).mp he).1
  rw [h1, h2]

end EdgeAndVolumeStats

section ClusterQuality

variable {V : Type*} [Fintype V]

/-- Quality of a single cluster `C`: `q_w(C) = 2 * |E(C)| / w(C)` (Definition `def:quality`). -/
noncomputable def clusterQuality (G : SimpleGraph V) (w : V → ℝ) (C : Finset V) : ℝ :=
  2 * ((innerEdges G C).card : ℝ) / weightSum w C

/-- Quality `Q_w^0(P) = ∑ C ∈ P, q_w(C)` of a partial clustering `P`. -/
noncomputable def partialClusteringQuality (G : SimpleGraph V) (w : V → ℝ)
    (P : PartialClustering V) : ℝ :=
  ∑ C ∈ P.parts, clusterQuality G w C

/-- Edge density `d(C) = |E(C)| / |C|`. -/
noncomputable def edgeDensity (G : SimpleGraph V) (C : Finset V) : ℝ :=
  ((innerEdges G C).card : ℝ) / (C.card : ℝ)

/-- Explicit formula for `clusterQuality G w C`. -/
lemma clusterQuality_eq (G : SimpleGraph V) (w : V → ℝ) (C : Finset V) :
    clusterQuality G w C = 2 * ((innerEdges G C).card : ℝ) / weightSum w C := by rfl

/-- Explicit formula for `partialClusteringQuality G w P`. -/
lemma partialClusteringQuality_eq (G : SimpleGraph V) (w : V → ℝ) (P : PartialClustering V) :
    partialClusteringQuality G w P = ∑ C ∈ P.parts, clusterQuality G w C := by rfl

/-- Single-cluster quality is nonnegative under positive vertex weights. -/
lemma clusterQuality_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (C : Finset V) : 0 ≤ clusterQuality G w C := by
  unfold clusterQuality
  exact div_nonneg (by positivity) (weightSum_nonneg hw C)

/-- Singleton clusters have quality `0`. -/
lemma clusterQuality_singleton (G : SimpleGraph V) (w : V → ℝ) (v : V) :
    clusterQuality G w {v} = 0 := by
  simp [clusterQuality, innerEdges_singleton]

/-- The empty cluster has quality `0`. -/
lemma clusterQuality_empty (G : SimpleGraph V) (w : V → ℝ) :
    clusterQuality G w ∅ = 0 := by
  simp [clusterQuality, innerEdges_empty]

/-- Single-cluster quality is monotone in the graph. -/
lemma clusterQuality_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (C : Finset V) :
    clusterQuality G₁ w C ≤ clusterQuality G₂ w C := by
  unfold clusterQuality
  apply div_le_div_of_nonneg_right _ (weightSum_nonneg hw C)
  have hcard : (innerEdges G₁ C).card ≤ (innerEdges G₂ C).card :=
    Finset.card_le_card (innerEdges_mono h C)
  have hcardR : ((innerEdges G₁ C).card : ℝ) ≤ ((innerEdges G₂ C).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Partial clustering quality is nonnegative under positive vertex weights. -/
lemma partialClusteringQuality_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (P : PartialClustering V) : 0 ≤ partialClusteringQuality G w P :=
  Finset.sum_nonneg fun C _ ↦ clusterQuality_nonneg G hw C

/-- Partial clustering quality is monotone in the graph. -/
lemma partialClusteringQuality_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (P : PartialClustering V) :
    partialClusteringQuality G₁ w P ≤ partialClusteringQuality G₂ w P :=
  Finset.sum_le_sum fun C _ ↦ clusterQuality_mono_graph h hw C

end ClusterQuality

section ClusteringObjectives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quality of a clustering `𝒞` with regularization parameter `λ`:
`Q_w^λ(𝒞) = ∑ C ∈ 𝒞, (λ + q_w(C))` (Definition `def:quality`). -/
noncomputable def clusteringQuality (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞 : Clustering V) : ℝ :=
  ∑ C ∈ 𝒞.parts, (lam + clusterQuality G w C)

/-- Degree-weighted clustering quality `Q^λ(𝒞) = Q_deg^λ(𝒞)`. -/
noncomputable def clusteringQualityDeg (G : SimpleGraph V) (lam : ℝ) (𝒞 : Clustering V) : ℝ :=
  clusteringQuality G (degWeight G) lam 𝒞

/-- Normalized associations `NAssoc(𝒞) = Q_deg^0(𝒞)`. -/
noncomputable def normAssoc (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  clusteringQualityDeg G 0 𝒞

/-- Normalized cut `NCut(𝒞) = ∑ C ∈ 𝒞, |E_out(C)| / vol(C)`. -/
noncomputable def normCut (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  ∑ C ∈ 𝒞.parts, ((outEdges G C).card : ℝ) / (volume G C : ℝ)

/-- A clustering `𝒞` is `α`-approximate for an objective `f` if `f 𝒞 ≥ α * f 𝒞'` for all `𝒞'`. -/
def IsApproxClustering (f : Clustering V → ℝ) (alpha : ℝ) (𝒞 : Clustering V) : Prop :=
  ∀ 𝒞' : Clustering V, alpha * f 𝒞' ≤ f 𝒞

/-- Optimal value `Q_w^λ(Opt_G^λ)` over all clusterings of `G`. -/
noncomputable def optQuality (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) : ℝ :=
  sSup (Set.range (clusteringQuality G w lam))

/-- Optimal degree-weighted quality `Q^λ(Opt_G^λ)`. -/
noncomputable def optQualityDeg (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  optQuality G (degWeight G) lam

/-- Explicit formula for `clusteringQuality G w lam 𝒞`. -/
lemma clusteringQuality_eq (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) (𝒞 : Clustering V) :
    clusteringQuality G w lam 𝒞 = ∑ C ∈ 𝒞.parts, (lam + clusterQuality G w C) := by rfl

/-- Explicit formula for `clusteringQuality G w 0 𝒞`. -/
lemma clusteringQuality_zero_eq (G : SimpleGraph V) (w : V → ℝ) (𝒞 : Clustering V) :
    clusteringQuality G w 0 𝒞 = ∑ C ∈ 𝒞.parts, clusterQuality G w C := by
  simp [clusteringQuality]

/-- Explicit formula for `clusteringQualityDeg G lam 𝒞`. -/
lemma clusteringQualityDeg_eq (G : SimpleGraph V) (lam : ℝ) (𝒞 : Clustering V) :
    clusteringQualityDeg G lam 𝒞 = clusteringQuality G (degWeight G) lam 𝒞 := by rfl

/-- Explicit formula for `optQualityDeg G lam`. -/
lemma optQualityDeg_eq (G : SimpleGraph V) (lam : ℝ) :
    optQualityDeg G lam = optQuality G (degWeight G) lam := by rfl

/-- Explicit formula for `normAssoc G 𝒞`. -/
lemma normAssoc_eq (G : SimpleGraph V) (𝒞 : Clustering V) :
    normAssoc G 𝒞 = clusteringQualityDeg G 0 𝒞 := by rfl

/-- Explicit formula for `normCut G 𝒞`. -/
lemma normCut_eq (G : SimpleGraph V) (𝒞 : Clustering V) :
    normCut G 𝒞 = ∑ C ∈ 𝒞.parts, ((outEdges G C).card : ℝ) / (volume G C : ℝ) := by rfl

/-- Decomposition `Q_w^λ(𝒞) = λ * |𝒞| + Q_w^0(𝒞)`. -/
lemma clusteringQuality_eq_mul_card_add_zero (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞 : Clustering V) :
    clusteringQuality G w lam 𝒞 = lam * (𝒞.parts.card : ℝ) + clusteringQuality G w 0 𝒞 := by
  unfold clusteringQuality
  simp only [zero_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `Q_w^0(𝒞)` equals `partialClusteringQuality G w 𝒞.toPartial`. -/
lemma clusteringQuality_zero_eq_partial (G : SimpleGraph V) (w : V → ℝ) (𝒞 : Clustering V) :
    clusteringQuality G w 0 𝒞 = partialClusteringQuality G w 𝒞.toPartial := by
  simp [clusteringQuality, partialClusteringQuality]

/-- `Q_w^0(𝒞)` is nonnegative under positive vertex weights. -/
lemma clusteringQuality_zero_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (𝒞 : Clustering V) : 0 ≤ clusteringQuality G w 0 𝒞 := by
  rw [clusteringQuality_zero_eq_partial]
  exact partialClusteringQuality_nonneg G hw 𝒞.toPartial

/-- `Q_w^λ(𝒞)` is nonnegative for `λ ≥ 0` and positive vertex weights. -/
lemma clusteringQuality_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {lam : ℝ} (hlam : 0 ≤ lam) (𝒞 : Clustering V) :
    0 ≤ clusteringQuality G w lam 𝒞 := by
  rw [clusteringQuality_eq_mul_card_add_zero]
  have h0 := clusteringQuality_zero_nonneg G hw 𝒞
  have h1 : 0 ≤ lam * (𝒞.parts.card : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
  linarith

/-- Clustering quality is monotone in the graph. -/
lemma clusteringQuality_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (lam : ℝ) (𝒞 : Clustering V) :
    clusteringQuality G₁ w lam 𝒞 ≤ clusteringQuality G₂ w lam 𝒞 := by
  unfold clusteringQuality
  refine Finset.sum_le_sum fun C _ ↦ ?_
  have hq := clusterQuality_mono_graph h hw C
  linarith

/-- The all-singletons clustering has quality `λ * |V|`. -/
lemma clusteringQuality_singletonClustering (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) :
    clusteringQuality G w lam (singletonClustering V) = lam * (Fintype.card V : ℝ) := by
  rw [clusteringQuality_eq_mul_card_add_zero, singletonClustering_card_parts]
  suffices h : clusteringQuality G w 0 (singletonClustering V) = 0 by linarith
  unfold clusteringQuality
  rw [singletonClustering_parts, Finset.sum_map]
  simp [clusterQuality_singleton]

/-- Extending a partial clustering by singleton clusters preserves `Q_w^0` exactly. -/
theorem PartialClustering.quality_extendToClustering_eq (G : SimpleGraph V) (w : V → ℝ)
    (P : PartialClustering V) :
    clusteringQuality G w 0 P.extendToClustering = partialClusteringQuality G w P := by
  unfold clusteringQuality partialClusteringQuality
  simp only [zero_add]
  have hparts : P.extendToClustering.parts =
      P.parts ∪ (Finset.univ \ P.support).image (fun v ↦ ({v} : Finset V)) := by
    ext C
    rw [P.mem_extendToClustering_parts_iff]
    simp [eq_comm]
  rw [hparts, Finset.sum_union]
  · suffices h :
        ∑ C ∈ (Finset.univ \ P.support).image (fun v ↦ ({v} : Finset V)),
          clusterQuality G w C = 0 by linarith
    apply Finset.sum_eq_zero
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨v, _, rfl⟩ := hC
    exact clusterQuality_singleton G w v
  · rw [Finset.disjoint_left]
    intro C hC hC'
    rw [Finset.mem_image] at hC'
    obtain ⟨v, hv, rfl⟩ := hC'
    exact (Finset.mem_sdiff.mp hv).2
      (P.mem_support_iff.mpr ⟨{v}, hC, Finset.mem_singleton_self v⟩)

/-- Extending a partial clustering to a full clustering does not decrease `Q_w^λ` when `λ ≥ 0`. -/
theorem PartialClustering.quality_le_extendToClustering (G : SimpleGraph V) (w : V → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (P : PartialClustering V) :
    partialClusteringQuality G w P ≤ clusteringQuality G w lam P.extendToClustering := by
  rw [clusteringQuality_eq_mul_card_add_zero, P.quality_extendToClustering_eq]
  have h1 : 0 ≤ lam * (P.extendToClustering.parts.card : ℝ) :=
    mul_nonneg hlam (Nat.cast_nonneg _)
  linarith

/-- Equation (`eq:ncut`, `main.tex:202`):
`Q_deg^λ(𝒞) = (λ + 1) * |𝒞| - NCut(𝒞)` for a graph with no isolated vertices. -/
theorem clusteringQualityDeg_eq_sub_normCut (G : SimpleGraph V)
    (hiso : NoIsolatedVertices G) (lam : ℝ) (𝒞 : Clustering V) :
    clusteringQualityDeg G lam 𝒞 = (lam + 1) * (𝒞.parts.card : ℝ) - normCut G 𝒞 := by
  unfold clusteringQualityDeg clusteringQuality normCut
  have hterm : ∀ C ∈ 𝒞.parts,
      lam + clusterQuality G (degWeight G) C =
        (lam + 1) - ((outEdges G C).card : ℝ) / (volume G C : ℝ) := by
    intro C hC
    have hvol_pos : (0 : ℝ) < (volume G C : ℝ) := by
      exact_mod_cast volume_pos hiso (𝒞.nonempty_of_mem_parts hC)
    have hhs : (volume G C : ℝ) =
        2 * ((innerEdges G C).card : ℝ) + ((outEdges G C).card : ℝ) := by
      exact_mod_cast volume_eq_two_mul_innerEdges_add_outEdges G C
    unfold clusterQuality
    rw [weightSum_degWeight]
    have hne : (volume G C : ℝ) ≠ 0 := hvol_pos.ne'
    field_simp [hne]
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Duality between normalized cut and normalized associations:
`NCut(𝒞) + NAssoc(𝒞) = |𝒞|`. -/
theorem normCut_add_normAssoc (G : SimpleGraph V) (hiso : NoIsolatedVertices G)
    (𝒞 : Clustering V) :
    normCut G 𝒞 + normAssoc G 𝒞 = (𝒞.parts.card : ℝ) := by
  unfold normAssoc
  rw [clusteringQualityDeg_eq_sub_normCut G hiso 0 𝒞]
  ring

/-- Edge density identity (`main.tex:229`): for unit vertex weights `w ≡ 1`,
`Q_w^0(𝒞) = 2 * ∑ C ∈ 𝒞, d(C)`. -/
theorem clusteringQuality_unitWeight_eq_two_mul_sum_edgeDensity (G : SimpleGraph V)
    (𝒞 : Clustering V) :
    clusteringQuality G (fun _ ↦ 1) 0 𝒞 = 2 * ∑ C ∈ 𝒞.parts, edgeDensity G C := by
  unfold clusteringQuality edgeDensity clusterQuality weightSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp only [zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- The range of `clusteringQuality G w lam` is finite on a finite vertex set `V`. -/
lemma finite_range_clusteringQuality (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) :
    (Set.range (clusteringQuality G w lam)).Finite := by
  have _ : Finite (Clustering V) := finite_clustering V
  exact Set.finite_range _

/-- Every finite graph admits an optimal clustering attaining `optQuality G w lam`. -/
theorem exists_optClustering (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) :
    ∃ 𝒞 : Clustering V, clusteringQuality G w lam 𝒞 = optQuality G w lam := by
  have hne : (Set.range (clusteringQuality G w lam)).Nonempty :=
    ⟨clusteringQuality G w lam (singletonClustering V), singletonClustering V, rfl⟩
  have hmem := Set.Nonempty.csSup_mem hne (finite_range_clusteringQuality G w lam)
  rcases hmem with ⟨𝒞, h𝒞⟩
  exact ⟨𝒞, h𝒞⟩

/-- Every clustering has quality at most `optQuality G w lam`. -/
theorem clusteringQuality_le_optQuality (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞 : Clustering V) :
    clusteringQuality G w lam 𝒞 ≤ optQuality G w lam :=
  le_csSup (finite_range_clusteringQuality G w lam).bddAbove ⟨𝒞, rfl⟩

/-- Every partial clustering has `Q_w^0` at most `optQuality G w 0`. -/
theorem partialClusteringQuality_le_optQuality (G : SimpleGraph V) (w : V → ℝ)
    (P : PartialClustering V) :
    partialClusteringQuality G w P ≤ optQuality G w 0 := by
  rw [← P.quality_extendToClustering_eq G w]
  exact clusteringQuality_le_optQuality G w 0 P.extendToClustering

/-- For `λ ≥ 0` and positive vertex weights, `optQuality G w lam` is nonnegative. -/
lemma optQuality_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ optQuality G w lam :=
  (clusteringQuality_nonneg G hw hlam (singletonClustering V)).trans
    (clusteringQuality_le_optQuality G w lam (singletonClustering V))

/-- Monotonicity of `optQuality` with respect to subgraphs. -/
lemma optQuality_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (lam : ℝ) :
    optQuality G₁ w lam ≤ optQuality G₂ w lam := by
  obtain ⟨𝒞, h𝒞⟩ := exists_optClustering G₁ w lam
  rw [← h𝒞]
  exact (clusteringQuality_mono_graph h hw lam 𝒞).trans
    (clusteringQuality_le_optQuality G₂ w lam 𝒞)

/-- `IsApproxClustering` characterization in terms of `optQuality` for `0 ≤ alpha`. -/
theorem isApproxClustering_iff_le_optQuality (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    {alpha : ℝ} (halpha : 0 ≤ alpha) (𝒞 : Clustering V) :
    IsApproxClustering (clusteringQuality G w lam) alpha 𝒞 ↔
      alpha * optQuality G w lam ≤ clusteringQuality G w lam 𝒞 := by
  constructor
  · intro h
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w lam
    rw [← hopt]
    exact h 𝒞opt
  · intro h 𝒞'
    exact (mul_le_mul_of_nonneg_left (clusteringQuality_le_optQuality G w lam 𝒞') halpha).trans h

end ClusteringObjectives

end Papers.arxiv_2212_14334
