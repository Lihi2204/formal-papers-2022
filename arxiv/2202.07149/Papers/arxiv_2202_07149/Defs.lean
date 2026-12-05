module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Saturation
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt

/-!
# Core Definitions and Structural API for Loose `3`-Cycle Saturation

Foundational definitions and structural API lemmas for the asymptotic discharging lower bound on
the saturation number of the `3`-uniform loose `3`-cycle `looseCycle 3 3` (`C_3^{(3)}`):

1. **Neighborhoods, edge types, `2`-edge loose links, and good/bad pairs**:
   `openNhbd`, `closedNhbd`, `IsEdgeOfType`, `IsLink`, `IsGoodPair`, `IsBadPair`, degree-based
   neighborhood cardinality bounds, five-vertex link unpacking, `C_3^{(3)}`-embedding exclusion,
   and the `C_3^{(3)}`-saturation non-edge insertion bridge.
2. **Vertex classes, flatness, support, and slow scale `ell`**:
   `ell`, `lowVertices` (`L`), `nonLowVertices` (`M`), `highVertices` (`H`), `degAtMost` (`L_i`),
   `mWeight`, `IsKFlat`, `IsAtLeastKFlat`, `IsSupported`, `IsUnsupported`, double-counting bounds
   on `#M` and `#H`, codegree expansion of `mWeight`, and the unique non-low neighbor structure of
   `1`-flat vertices.

## Main declarations

- `Papers.arxiv_2202_07149.openNhbd`, `closedNhbd`, `IsEdgeOfType`, `IsLink`, `IsGoodPair`,
  `IsBadPair`, `IsLink.five_vertices`, `IsLink.embeds_looseCycle_of_edge`,
  `IsLink.mem_union_of_not_embeds`, `exists_isLink_of_notMem`,
  `exists_isLink_of_card_three_notMem`
- `Papers.arxiv_2202_07149.ell`, `lowVertices`, `nonLowVertices`, `highVertices`, `degAtMost`,
  `mWeight`, `IsKFlat`, `IsAtLeastKFlat`, `IsSupported`, `IsUnsupported`,
  `card_nonLowVertices_mul_le`, `card_highVertices_le`, `mWeight_eq_sum_codegree`,
  `IsKFlat.exists_unique_nonLow_of_one`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 1.4 (lines 162–167): `openNhbd`, `closedNhbd`, `IsEdgeOfType`, `IsLink`, `IsGoodPair`,
  `IsBadPair`.
- Section 3 (lines 242–264): `ell`, `lowVertices`, `nonLowVertices`, `highVertices`, `degAtMost`,
  `mWeight`, `IsKFlat`, `IsAtLeastKFlat`.
- Section 5 (line 713): `IsSupported`, `IsUnsupported`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Neighborhoods, Edge Types, `2`-Edge Loose Links, and Good/Bad Pairs -/

section NeighborhoodsAndLinks

variable {r : ℕ} {V : Type*}

/-- The open neighborhood `N_G(A)` of a finite vertex set `A`: vertices `u ∉ A` sharing a
hyperedge of `G` with some vertex of `A`. -/
def openNhbd [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (A : Finset V) : Finset V :=
  univ.filter fun u ↦ u ∉ A ∧ ∃ e ∈ G.edges, u ∈ e ∧ (e ∩ A).Nonempty

/-- Definitional unfolding of `openNhbd G A`. -/
lemma openNhbd_def [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (A : Finset V) :
    openNhbd G A = univ.filter fun u ↦ u ∉ A ∧ ∃ e ∈ G.edges, u ∈ e ∧ (e ∩ A).Nonempty := by
  rfl

/-- Membership characterization for `openNhbd G A`. -/
@[simp, grind =] lemma mem_openNhbd_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph r V}
    {A : Finset V} {u : V} :
    u ∈ openNhbd G A ↔ u ∉ A ∧ ∃ e ∈ G.edges, u ∈ e ∧ (e ∩ A).Nonempty := by
  rw [openNhbd_def, mem_filter]
  simp

/-- Membership characterization for `openNhbd G {v}`. -/
@[grind =] lemma mem_openNhbd_singleton_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {v u : V} :
    u ∈ openNhbd G {v} ↔ u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e := by
  rw [mem_openNhbd_iff, mem_singleton]
  refine and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, hw⟩
    rcases mem_inter.mp hw with ⟨hwe, hwv⟩
    rwa [mem_singleton.mp hwv] at hwe
  · intro hv
    exact ⟨v, mem_inter.mpr ⟨hv, mem_singleton_self v⟩⟩

/-- Adjacency in `openNhbd G` is symmetric on singletons. -/
lemma mem_openNhbd_singleton_comm [Fintype V] [DecidableEq V] {G : UniformHypergraph r V}
    {u v : V} : u ∈ openNhbd G {v} ↔ v ∈ openNhbd G {u} := by
  simp only [mem_openNhbd_singleton_iff, ne_comm]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm

/-- The closed neighborhood `N_G[A] = A ∪ N_G(A)` of a finite vertex set `A`. -/
def closedNhbd [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (A : Finset V) : Finset V :=
  A ∪ openNhbd G A

/-- Definitional unfolding of `closedNhbd G A`. -/
lemma closedNhbd_def [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (A : Finset V) :
    closedNhbd G A = A ∪ openNhbd G A := by rfl

/-- Membership characterization for `closedNhbd G A`. -/
@[simp, grind =] lemma mem_closedNhbd_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph r V}
    {A : Finset V} {u : V} :
    u ∈ closedNhbd G A ↔ u ∈ A ∨ ∃ e ∈ G.edges, u ∈ e ∧ (e ∩ A).Nonempty := by
  rw [closedNhbd_def, mem_union, mem_openNhbd_iff]
  by_cases hu : u ∈ A <;> simp [hu]

/-- Every set is contained in its closed neighborhood. -/
lemma subset_closedNhbd [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (A : Finset V) :
    A ⊆ closedNhbd G A := by
  rw [closedNhbd_def]; exact subset_union_left

/-- Closed neighborhoods are monotone under vertex-subset inclusion. -/
lemma closedNhbd_mono [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) {A B : Finset V}
    (hAB : A ⊆ B) : closedNhbd G A ⊆ closedNhbd G B := by
  intro u hu
  rw [mem_closedNhbd_iff] at hu ⊢
  rcases hu with huA | ⟨e, he, hue, w, hw⟩
  · exact Or.inl (hAB huA)
  · rcases mem_inter.mp hw with ⟨hwe, hwA⟩
    exact Or.inr ⟨e, he, hue, w, mem_inter.mpr ⟨hwe, hAB hwA⟩⟩

/-- The open neighborhood of `A ∪ B` is contained in `openNhbd G A ∪ openNhbd G B`. -/
lemma openNhbd_union_subset [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (A B : Finset V) : openNhbd G (A ∪ B) ⊆ openNhbd G A ∪ openNhbd G B := by
  intro u hu
  rcases mem_openNhbd_iff.mp hu with ⟨huAB, e, he, hue, w, hw⟩
  rw [mem_union, not_or] at huAB
  rcases mem_inter.mp hw with ⟨hwe, hwAB⟩
  rcases mem_union.mp hwAB with hwA | hwB
  · exact mem_union_left _ (mem_openNhbd_iff.mpr ⟨huAB.1, e, he, hue, w, mem_inter.mpr ⟨hwe, hwA⟩⟩)
  · exact mem_union_right _ (mem_openNhbd_iff.mpr ⟨huAB.2, e, he, hue, w, mem_inter.mpr ⟨hwe, hwB⟩⟩)

/-- The open neighborhood of `A` is contained in the union of singleton open neighborhoods of its
elements. -/
lemma openNhbd_subset_biUnion [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (A : Finset V) : openNhbd G A ⊆ A.biUnion fun v ↦ openNhbd G {v} := by
  intro u hu
  rcases mem_openNhbd_iff.mp hu with ⟨huA, e, he, hue, v, hv⟩
  rcases mem_inter.mp hv with ⟨hve, hvA⟩
  refine mem_biUnion.mpr ⟨v, hvA, mem_openNhbd_singleton_iff.mpr ⟨?_, e, he, hue, hve⟩⟩
  rintro rfl
  exact huA hvA

/-- In a `3`-uniform hypergraph, a vertex `v` has at most `2 * G.degree v` neighbors. -/
theorem card_openNhbd_singleton_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (v : V) :
    #(openNhbd G {v}) ≤ 2 * G.degree v := by
  have hsub : openNhbd G {v} ⊆ (G.incEdges v).biUnion fun e ↦ e.erase v := by
    intro u hu
    rcases mem_openNhbd_singleton_iff.mp hu with ⟨huv, e, he, hue, hve⟩
    exact mem_biUnion.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩, mem_erase.mpr ⟨huv, hue⟩⟩
  calc #(openNhbd G {v})
      ≤ #((G.incEdges v).biUnion fun e ↦ e.erase v) := card_le_card hsub
    _ ≤ ∑ e ∈ G.incEdges v, #(e.erase v) := card_biUnion_le
    _ = ∑ _e ∈ G.incEdges v, 2 := by
        refine sum_congr rfl fun e he ↦ ?_
        rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
        rw [card_erase_of_mem hve, G.edge_card e heG]
    _ = 2 * G.degree v := by rw [sum_const, smul_eq_mul, mul_comm, degree_def]

/-- In a `3`-uniform hypergraph, `#(closedNhbd G {v}) ≤ 2 * G.degree v + 1`. -/
theorem card_closedNhbd_singleton_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (v : V) : #(closedNhbd G {v}) ≤ 2 * G.degree v + 1 := by
  rw [closedNhbd_def]
  calc #({v} ∪ openNhbd G {v}) ≤ #{v} + #(openNhbd G {v}) := card_union_le _ _
    _ ≤ 1 + 2 * G.degree v := by
        rw [card_singleton]
        exact Nat.add_le_add_left (card_openNhbd_singleton_le G v) 1
    _ = 2 * G.degree v + 1 := Nat.add_comm _ _

/-- In a `3`-uniform hypergraph, `#(openNhbd G A) ≤ ∑ v ∈ A, 2 * G.degree v`. -/
theorem card_openNhbd_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (A : Finset V) :
    #(openNhbd G A) ≤ ∑ v ∈ A, 2 * G.degree v :=
  calc #(openNhbd G A)
      ≤ #(A.biUnion fun v ↦ openNhbd G {v}) := card_le_card (openNhbd_subset_biUnion G A)
    _ ≤ ∑ v ∈ A, #(openNhbd G {v}) := card_biUnion_le
    _ ≤ ∑ v ∈ A, 2 * G.degree v := sum_le_sum fun v _ ↦ card_openNhbd_singleton_le G v

/-- In a `3`-uniform hypergraph, `#(closedNhbd G A) ≤ #A + ∑ v ∈ A, 2 * G.degree v`. -/
theorem card_closedNhbd_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (A : Finset V) :
    #(closedNhbd G A) ≤ #A + ∑ v ∈ A, 2 * G.degree v := by
  rw [closedNhbd_def]
  exact (card_union_le A (openNhbd G A)).trans (Nat.add_le_add_left (card_openNhbd_le G A) #A)

/-- A hyperedge `e` of `G` is of type `(A, B, C)` if `e ∈ G.edges` and `e = {a, b, c}` for
pairwise distinct vertices `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
def IsEdgeOfType [DecidableEq V] (G : UniformHypergraph 3 V) (A B C : Set V) (e : Finset V) :
    Prop :=
  e ∈ G.edges ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ e = {a, b, c} ∧ a ∈ A ∧ b ∈ B ∧ c ∈ C

/-- Definitional unfolding of `IsEdgeOfType G A B C e`. -/
lemma isEdgeOfType_def [DecidableEq V] (G : UniformHypergraph 3 V) (A B C : Set V) (e : Finset V) :
    IsEdgeOfType G A B C e =
      (e ∈ G.edges ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ e = {a, b, c} ∧
        a ∈ A ∧ b ∈ B ∧ c ∈ C) := by
  rfl

/-- Logical characterization of `IsEdgeOfType G A B C e`. -/
@[simp, grind =] lemma isEdgeOfType_iff [DecidableEq V] {G : UniformHypergraph 3 V}
    {A B C : Set V} {e : Finset V} :
    IsEdgeOfType G A B C e ↔
      e ∈ G.edges ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ e = {a, b, c} ∧
        a ∈ A ∧ b ∈ B ∧ c ∈ C :=
  Iff.rfl

/-- Swapping the first two type sets preserves `IsEdgeOfType`. -/
lemma IsEdgeOfType.swap₁₂ [DecidableEq V] {G : UniformHypergraph 3 V} {A B C : Set V}
    {e : Finset V} (h : IsEdgeOfType G A B C e) : IsEdgeOfType G B A C e := by
  rcases h with ⟨he, a, b, c, hab, hac, hbc, rfl, ha, hb, hc⟩
  refine ⟨he, b, a, c, hab.symm, hbc, hac, ?_, hb, ha, hc⟩
  ext x; simp; tauto

/-- Swapping the last two type sets preserves `IsEdgeOfType`. -/
lemma IsEdgeOfType.swap₂₃ [DecidableEq V] {G : UniformHypergraph 3 V} {A B C : Set V}
    {e : Finset V} (h : IsEdgeOfType G A B C e) : IsEdgeOfType G A C B e := by
  rcases h with ⟨he, a, b, c, hab, hac, hbc, rfl, ha, hb, hc⟩
  refine ⟨he, a, c, b, hac, hab, hbc.symm, ?_, ha, hc, hb⟩
  ext x; simp; tauto

/-- Cyclically rotating `(A, B, C)` to `(B, C, A)` preserves `IsEdgeOfType`. -/
lemma IsEdgeOfType.rotate [DecidableEq V] {G : UniformHypergraph 3 V} {A B C : Set V}
    {e : Finset V} (h : IsEdgeOfType G A B C e) : IsEdgeOfType G B C A e :=
  h.swap₁₂.swap₂₃

/-- A **`u, v`-link** in `G` with center `c` is a `2`-edge loose path `(e₁, e₂)` from `u` to `v`:
`u ≠ v`, `e₁, e₂ ∈ G.edges`, `u ∈ e₁ \ e₂`, `v ∈ e₂ \ e₁`, and `e₁ ∩ e₂ = {c}`. -/
def IsLink [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) (e₁ e₂ : Finset V) (c : V) :
    Prop :=
  u ≠ v ∧ e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ u ∈ e₁ ∧ u ∉ e₂ ∧ v ∈ e₂ ∧ v ∉ e₁ ∧ e₁ ∩ e₂ = {c}

/-- Definitional unfolding of `IsLink G u v e₁ e₂ c`. -/
lemma isLink_def [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) (e₁ e₂ : Finset V) (c : V) :
    IsLink G u v e₁ e₂ c =
      (u ≠ v ∧ e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ u ∈ e₁ ∧ u ∉ e₂ ∧ v ∈ e₂ ∧ v ∉ e₁ ∧
        e₁ ∩ e₂ = {c}) := by
  rfl

/-- Logical characterization of `IsLink G u v e₁ e₂ c`. -/
@[simp, grind =] lemma isLink_iff [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} :
    IsLink G u v e₁ e₂ c ↔
      u ≠ v ∧ e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ u ∈ e₁ ∧ u ∉ e₂ ∧ v ∈ e₂ ∧ v ∉ e₁ ∧
        e₁ ∩ e₂ = {c} :=
  Iff.rfl

/-- Reversing the two edges of a `u, v`-link produces a `v, u`-link with the same center. -/
lemma IsLink.symm [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V} {e₁ e₂ : Finset V} {c : V}
    (h : IsLink G u v e₁ e₂ c) : IsLink G v u e₂ e₁ c := by
  rcases h with ⟨huv, he₁, he₂, hu1, hu2, hv2, hv1, hinter⟩
  exact ⟨huv.symm, he₂, he₁, hv2, hv1, hu1, hu2, by rwa [inter_comm]⟩

private lemma card_three_split_local [DecidableEq V] {e : Finset V} (he : #e = 3)
    {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z ∈ e, z ≠ x ∧ z ≠ y ∧ e = {x, y, z} := by
  have hsub : {x, y} ⊆ e := fun w hw ↦ by
    rcases mem_insert.mp hw with rfl | hw'
    · exact hx
    · rw [mem_singleton.mp hw']; exact hy
  have hcard : #(e \ {x, y}) = 1 := by
    rw [card_sdiff_of_subset hsub, he, card_pair hxy]
  rcases card_eq_one.mp hcard with ⟨z, hz⟩
  have hzs : z ∈ e \ {x, y} := hz ▸ mem_singleton_self z
  rcases mem_sdiff.mp hzs with ⟨hze, hzn⟩
  have hzx : z ≠ x := fun h ↦ hzn (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzn (by simp [h])
  refine ⟨z, hze, hzx, hzy, ?_⟩
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · by_cases hwx : w = x
    · simp [hwx]
    · by_cases hwy : w = y
      · simp [hwy]
      · have hw' : w ∈ e \ {x, y} := mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
        rw [hz, mem_singleton] at hw'
        simp [hw']
  · rcases mem_insert.mp hw with rfl | hw'
    · exact hx
    · rcases mem_insert.mp hw' with rfl | hw''
      · exact hy
      · rw [mem_singleton.mp hw'']; exact hze

/-- Every `u, v`-link `(e₁, e₂)` with center `c` unpacks into five pairwise distinct vertices
`u, v, c, w₁, w₂` with `e₁ = {u, c, w₁}` and `e₂ = {v, c, w₂}`. -/
theorem IsLink.five_vertices [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) :
    ∃ w₁ w₂ : V, List.Pairwise (· ≠ ·) [u, v, c, w₁, w₂] ∧
      e₁ = {u, c, w₁} ∧ e₂ = {v, c, w₂} := by
  rcases h with ⟨huv, he₁, he₂, hu1, hu2, hv2, hv1, hinter⟩
  have hc1 : c ∈ e₁ := (mem_inter.mp (hinter ▸ mem_singleton_self c)).1
  have hc2 : c ∈ e₂ := (mem_inter.mp (hinter ▸ mem_singleton_self c)).2
  have huc : u ≠ c := fun hEq ↦ hu2 (hEq ▸ hc2)
  have hvc : v ≠ c := fun hEq ↦ hv1 (hEq ▸ hc1)
  rcases card_three_split_local (G.edge_card e₁ he₁) hu1 hc1 huc with ⟨w₁, hw1_1, hw1u, hw1c, he1eq⟩
  rcases card_three_split_local (G.edge_card e₂ he₂) hv2 hc2 hvc with ⟨w₂, hw2_2, hw2v, hw2c, he2eq⟩
  have hw1v : w₁ ≠ v := fun hEq ↦ hv1 (hEq ▸ hw1_1)
  have hw2u : w₂ ≠ u := fun hEq ↦ hu2 (hEq ▸ hw2_2)
  have hw12 : w₁ ≠ w₂ := by
    rintro rfl
    have hmem : w₁ ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨hw1_1, hw2_2⟩
    rw [hinter, mem_singleton] at hmem
    exact hw1c hmem
  refine ⟨w₁, w₂, ?_, he1eq, he2eq⟩
  simp [List.pairwise_cons, huv, huc, hw1u.symm, hw2u.symm, hvc, hw1v.symm, hw2v.symm,
    hw1c.symm, hw2c.symm, hw12]

/-- A `u, v`-link `(e₁, e₂)` together with a third hyperedge `{u, v, z} ∈ G.edges` with
`z ∉ e₁ ∪ e₂` yields an embedding of `looseCycle 3 3` into `G`. -/
theorem IsLink.embeds_looseCycle_of_edge [DecidableEq V] {G : UniformHypergraph 3 V} {u v z : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c)
    (he : ({u, v, z} : Finset V) ∈ G.edges) (hz : z ∉ e₁ ∪ e₂) :
    (looseCycle 3 3).Embeds G := by
  rcases h.five_vertices with ⟨w₁, w₂, hp, he1eq, he2eq⟩
  rw [mem_union, not_or] at hz
  have hzu : z ≠ u := fun hEq ↦ hz.1 (hEq ▸ h.2.2.2.1)
  have hzv : z ≠ v := fun hEq ↦ hz.2 (hEq ▸ h.2.2.2.2.2.1)
  have hzc : z ≠ c := fun hEq ↦ hz.1 (hEq ▸ by rw [he1eq]; simp)
  have hzw1 : z ≠ w₁ := fun hEq ↦ hz.1 (hEq ▸ by rw [he1eq]; simp)
  have hzw2 : z ≠ w₂ := fun hEq ↦ hz.2 (hEq ▸ by rw [he2eq]; simp)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hp
  rcases hp with ⟨⟨huv, huc, huw1, huw2⟩, ⟨hvc, hvw1, hvw2⟩, ⟨hcw1, hcw2⟩, hw12⟩
  refine looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨u, c, v, w₁, w₂, z, ?_, ?_, ?_, ?_⟩
  · simp [List.pairwise_cons, huv, huc, huw1, huw2, hzu.symm, hvc.symm, hvw1, hvw2, hzv.symm,
      hcw1, hcw2, hzc.symm, hw12, hzw1.symm, hzw2.symm]
  · exact he1eq ▸ h.2.1
  · have hperm : ({c, v, w₂} : Finset V) = {v, c, w₂} := by ext x; simp; tauto
    rw [hperm]; exact he2eq ▸ h.2.2.1
  · have hperm : ({v, u, z} : Finset V) = {u, v, z} := by ext x; simp; tauto
    rwa [hperm]

/-- Contrapositive form of `IsLink.embeds_looseCycle_of_edge`: in a `C_3^{(3)}`-free hypergraph,
every hyperedge `{u, v, z}` across the endpoints of a `u, v`-link `(e₁, e₂)` has `z ∈ e₁ ∪ e₂`. -/
theorem IsLink.mem_union_of_not_embeds [DecidableEq V] {G : UniformHypergraph 3 V} {u v z : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c)
    (hfree : ¬ (looseCycle 3 3).Embeds G) (he : ({u, v, z} : Finset V) ∈ G.edges) :
    z ∈ e₁ ∪ e₂ := by
  by_contra hnot
  exact hfree (h.embeds_looseCycle_of_edge he hnot)

/-- Two vertices `u, v` form a **good pair** in `G` if `G` contains a `u, v`-link. -/
def IsGoodPair [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) : Prop :=
  ∃ e₁ e₂ c, IsLink G u v e₁ e₂ c

/-- Definitional unfolding of `IsGoodPair G u v`. -/
lemma isGoodPair_def [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) :
    IsGoodPair G u v = ∃ e₁ e₂ c, IsLink G u v e₁ e₂ c := by rfl

/-- Logical characterization of `IsGoodPair G u v`. -/
@[simp, grind =] lemma isGoodPair_iff [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V} :
    IsGoodPair G u v ↔ ∃ e₁ e₂ c, IsLink G u v e₁ e₂ c := Iff.rfl

/-- Symmetry of `IsGoodPair`. -/
lemma IsGoodPair.symm [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    (h : IsGoodPair G u v) : IsGoodPair G v u :=
  let ⟨e₁, e₂, c, hlink⟩ := h; ⟨e₂, e₁, c, hlink.symm⟩

/-- The endpoints of a good pair are distinct. -/
lemma IsGoodPair.ne [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    (h : IsGoodPair G u v) : u ≠ v :=
  let ⟨_, _, _, hlink⟩ := h; hlink.1

/-- Two distinct vertices `u ≠ v` form a **bad pair** in `G` if `G` contains no `u, v`-link. -/
def IsBadPair [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ IsGoodPair G u v

/-- Definitional unfolding of `IsBadPair G u v`. -/
lemma isBadPair_def [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) :
    IsBadPair G u v = (u ≠ v ∧ ¬ IsGoodPair G u v) := by rfl

/-- Logical characterization of `IsBadPair G u v`. -/
@[simp, grind =] lemma isBadPair_iff [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V} :
    IsBadPair G u v ↔ u ≠ v ∧ ¬ IsGoodPair G u v := Iff.rfl

/-- Symmetry of `IsBadPair`. -/
lemma IsBadPair.symm [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    (h : IsBadPair G u v) : IsBadPair G v u :=
  ⟨h.1.symm, fun hgood ↦ h.2 hgood.symm⟩

/-- The endpoints of a bad pair are distinct. -/
lemma IsBadPair.ne [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    (h : IsBadPair G u v) : u ≠ v := h.1

/-- Saturation non-edge insertion bridge for a `3`-element non-edge `e`: in a
`C_3^{(3)}`-saturated hypergraph, every missing `3`-element set `e` contains two distinct vertices
`u, v` joined by a `u, v`-link `(e₁, e₂)` disjoint from the third vertex of `e`. -/
theorem exists_isLink_of_card_three_notMem [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3))
    {e : Finset V} (he : #e = 3) (hnot : e ∉ G.edges) :
    ∃ u ∈ e, ∃ v ∈ e, ∃ e₁ e₂ c, IsLink G u v e₁ e₂ c ∧
      (∀ w ∈ e, w ≠ u → w ∉ e₁) ∧ (∀ w ∈ e, w ≠ v → w ∉ e₂) := by
  have hins := hsat.embeds_insertEdge he hnot
  rw [looseCycle_three_three_embeds_insertEdge_iff hsat.not_embeds he] at hins
  rcases hins with ⟨u, hue, v, hve, huv, c, w₁, w₂, hce, hw1e, hw2e, hw12, hcw1, hcw2, h1, h2⟩
  refine ⟨u, hue, v, hve, {u, c, w₁}, {v, c, w₂}, c, ?_, ?_, ?_⟩
  · refine ⟨huv, h1, h2, by simp, ?_, by simp, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨huv, fun h ↦ hce (h ▸ hue), fun h ↦ hw2e (h ▸ hue)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨huv.symm, fun h ↦ hce (h ▸ hve), fun h ↦ hw1e (h ▸ hve)⟩
    · ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx2⟩
        · rcases hx2 with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact absurd hue hce
          · exact absurd hue hw2e
        · rfl
        · rcases hx2 with rfl | rfl | rfl
          · exact absurd hve hw1e
          · exact absurd rfl hcw1.symm
          · exact absurd rfl hw12
      · rintro rfl; simp
  · intro w hwe hwu hw1
    simp only [mem_insert, mem_singleton] at hw1
    rcases hw1 with rfl | rfl | rfl
    · exact hwu rfl
    · exact hce hwe
    · exact hw1e hwe
  · intro w hwe hwv hw2
    simp only [mem_insert, mem_singleton] at hw2
    rcases hw2 with rfl | rfl | rfl
    · exact hwv rfl
    · exact hce hwe
    · exact hw2e hwe

/-- Saturation non-edge insertion bridge on three explicit pairwise distinct vertices `a, b, c`:
if `{a, b, c} ∉ G.edges`, then one of the three pairs in `{a, b, c}` has a link avoiding the third
vertex. -/
theorem exists_isLink_of_notMem [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : ({a, b, c} : Finset V) ∉ G.edges) :
    (∃ e₁ e₂ q, IsLink G a b e₁ e₂ q ∧ c ∉ e₁ ∧ c ∉ e₂) ∨
      (∃ e₁ e₂ q, IsLink G a c e₁ e₂ q ∧ b ∉ e₁ ∧ b ∉ e₂) ∨
      (∃ e₁ e₂ q, IsLink G b c e₁ e₂ q ∧ a ∉ e₁ ∧ a ∉ e₂) := by
  have hcard : #({a, b, c} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  rcases exists_isLink_of_card_three_notMem hsat hcard hnot with
    ⟨u, hu, v, hv, e₁, e₂, q, hlink, hdisj1, hdisj2⟩
  have hne : u ≠ v := hlink.1
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨e₁, e₂, q, hlink,
      hdisj1 c (by simp) hac.symm, hdisj2 c (by simp) hbc.symm⟩
  · exact Or.inr (Or.inl ⟨e₁, e₂, q, hlink,
      hdisj1 b (by simp) hab.symm, hdisj2 b (by simp) hbc⟩)
  · exact Or.inl ⟨e₂, e₁, q, hlink.symm,
      hdisj2 c (by simp) hac.symm, hdisj1 c (by simp) hbc.symm⟩
  · exact absurd rfl hne
  · exact Or.inr (Or.inr ⟨e₁, e₂, q, hlink,
      hdisj1 a (by simp) hab, hdisj2 a (by simp) hac⟩)
  · exact Or.inr (Or.inl ⟨e₂, e₁, q, hlink.symm,
      hdisj2 b (by simp) hab.symm, hdisj1 b (by simp) hbc⟩)
  · exact Or.inr (Or.inr ⟨e₂, e₁, q, hlink.symm,
      hdisj2 a (by simp) hab, hdisj1 a (by simp) hac⟩)
  · exact absurd rfl hne

end NeighborhoodsAndLinks

/-! ### 2. Vertex Classes, Flatness, Support, and Canonical Slow Scale `ell` -/

section VertexClasses

variable {V : Type*}

/-- The canonical slow-growing scale `ℓ(n) = ⌊√(⌊log₂ n⌋)⌋` tending to infinity with
`ℓ(n) ≪ log n`. -/
def ell (n : ℕ) : ℕ := Nat.sqrt (Nat.log 2 n)

/-- Definitional unfolding of `ell n`. -/
lemma ell_def (n : ℕ) : ell n = Nat.sqrt (Nat.log 2 n) := by rfl

/-- `ell` is monotone. -/
lemma ell_mono : Monotone ell := fun _ _ h ↦ Nat.sqrt_le_sqrt (Nat.log_mono_right h)

/-- The finset `L = {v ∈ V | G.degree v < l}` of low vertices of `G`. -/
def lowVertices [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) : Finset V :=
  univ.filter fun v ↦ G.degree v < l

/-- Definitional unfolding of `lowVertices G l`. -/
lemma lowVertices_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    lowVertices G l = univ.filter fun v ↦ G.degree v < l := by rfl

/-- Membership characterization for `lowVertices G l`. -/
@[simp, grind =] lemma mem_lowVertices_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ lowVertices G l ↔ G.degree v < l := by
  rw [lowVertices_def, mem_filter]; simp

/-- The finset `M = V \ L` of non-low vertices of `G`. -/
def nonLowVertices [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) : Finset V :=
  univ \ lowVertices G l

/-- Definitional unfolding of `nonLowVertices G l`. -/
lemma nonLowVertices_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    nonLowVertices G l = univ \ lowVertices G l := by rfl

/-- Membership characterization for `nonLowVertices G l`. -/
@[simp, grind =] lemma mem_nonLowVertices_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ nonLowVertices G l ↔ l ≤ G.degree v := by
  rw [nonLowVertices_def, mem_sdiff, mem_lowVertices_iff]
  simp

/-- `lowVertices G l` and `nonLowVertices G l` are disjoint. -/
lemma disjoint_lowVertices_nonLowVertices [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    Disjoint (lowVertices G l) (nonLowVertices G l) :=
  disjoint_left.mpr fun _ hvL hvM ↦ by
    have h1 := mem_lowVertices_iff.mp hvL
    have h2 := mem_nonLowVertices_iff.mp hvM
    omega

/-- `lowVertices G l` and `nonLowVertices G l` partition `univ`. -/
@[simp] lemma lowVertices_union_nonLowVertices [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    lowVertices G l ∪ nonLowVertices G l = univ := by
  ext v; simp [Nat.lt_or_ge]

/-- The finset `H = {v ∈ V | |V| / l² ≤ d_G(v)}` of high vertices of `G`. -/
noncomputable def highVertices [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact univ.filter fun v ↦ (Fintype.card V : ℝ) / (l : ℝ) ^ 2 ≤ (G.degree v : ℝ)

/-- Definitional unfolding of `highVertices G l`. -/
lemma highVertices_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    highVertices G l = by
      classical
      exact univ.filter fun v ↦ (Fintype.card V : ℝ) / (l : ℝ) ^ 2 ≤ (G.degree v : ℝ) := by
  rfl

/-- Membership characterization for `highVertices G l`. -/
@[simp, grind =] lemma mem_highVertices_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ highVertices G l ↔ (Fintype.card V : ℝ) / (l : ℝ) ^ 2 ≤ (G.degree v : ℝ) := by
  classical rw [highVertices_def, mem_filter]; simp

/-- Natural-number characterization of `highVertices G l` when `0 < l`. -/
theorem mem_highVertices_iff_nat [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hl : 0 < l) {v : V} :
    v ∈ highVertices G l ↔ Fintype.card V ≤ l ^ 2 * G.degree v := by
  rw [mem_highVertices_iff]
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hl2, mul_comm]
  exact_mod_cast Iff.rfl

/-- Whenever `1 ≤ l` and `l ^ 3 ≤ Fintype.card V`, every high vertex is non-low (`H ⊆ M`). -/
theorem highVertices_subset_nonLowVertices [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) {l : ℕ} (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    highVertices G l ⊆ nonLowVertices G l := by
  intro v hv
  rw [mem_nonLowVertices_iff]
  have hnat := (mem_highVertices_iff_nat (by omega : 0 < l)).mp hv
  have hmul : l ^ 2 * l ≤ l ^ 2 * G.degree v := by
    calc l ^ 2 * l = l ^ 3 := by ring
      _ ≤ Fintype.card V := hn
      _ ≤ l ^ 2 * G.degree v := hnat
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Double-counting bound on non-low vertices: `#(nonLowVertices G l) * l ≤ 3 * #G.edges`. -/
theorem card_nonLowVertices_mul_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) : #(nonLowVertices G l) * l ≤ 3 * #G.edges := by
  rw [← G.sum_degree_eq_mul_card_edges]
  calc #(nonLowVertices G l) * l
      = ∑ _v ∈ nonLowVertices G l, l := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ nonLowVertices G l, G.degree v :=
        sum_le_sum fun v hv ↦ mem_nonLowVertices_iff.mp hv
    _ ≤ ∑ v : V, G.degree v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Under `#G.edges ≤ 2 * Fintype.card V`, `#(nonLowVertices G l) * l ≤ 6 * Fintype.card V`. -/
theorem card_nonLowVertices_mul_le_six_mul [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hE : #G.edges ≤ 2 * Fintype.card V) (l : ℕ) :
    #(nonLowVertices G l) * l ≤ 6 * Fintype.card V :=
  (card_nonLowVertices_mul_le G l).trans (by omega)

/-- Real-valued bound `(#(nonLowVertices G l) : ℝ) ≤ 6 * |V| / l` when `0 < l` and
`#G.edges ≤ 2 * |V|`. -/
theorem card_nonLowVertices_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hE : #G.edges ≤ 2 * Fintype.card V) {l : ℕ} (hl : 0 < l) :
    (#(nonLowVertices G l) : ℝ) ≤ 6 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rw [le_div_iff₀ hlR]
  exact_mod_cast card_nonLowVertices_mul_le_six_mul hE l

/-- Double-counting bound on high vertices: when `0 < l`, `1 ≤ |V|`, and `#G.edges ≤ 2 * |V|`,
`#(highVertices G l) ≤ 6 * l ^ 2`. -/
theorem card_highVertices_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hn : 1 ≤ Fintype.card V) (hE : #G.edges ≤ 2 * Fintype.card V) {l : ℕ} (hl : 0 < l) :
    #(highVertices G l) ≤ 6 * l ^ 2 := by
  have hsum : #(highVertices G l) * Fintype.card V ≤ 6 * l ^ 2 * Fintype.card V := by
    have h1 : #(highVertices G l) * Fintype.card V ≤
        ∑ v ∈ highVertices G l, l ^ 2 * G.degree v := by
      calc #(highVertices G l) * Fintype.card V
          = ∑ _v ∈ highVertices G l, Fintype.card V := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ highVertices G l, l ^ 2 * G.degree v :=
            sum_le_sum fun v hv ↦ (mem_highVertices_iff_nat hl).mp hv
    have h2 : ∑ v ∈ highVertices G l, l ^ 2 * G.degree v ≤ l ^ 2 * (3 * #G.edges) := by
      rw [← mul_sum, ← G.sum_degree_eq_mul_card_edges]
      exact Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    have h3 : l ^ 2 * (3 * #G.edges) ≤ 6 * l ^ 2 * Fintype.card V := by
      calc l ^ 2 * (3 * #G.edges) ≤ l ^ 2 * (3 * (2 * Fintype.card V)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
        _ = 6 * l ^ 2 * Fintype.card V := by ring
    exact h1.trans (h2.trans h3)
  exact Nat.le_of_mul_le_mul_right hsum hn

/-- The finset `L_i = {v ∈ V | G.degree v ≤ i}` of vertices of degree at most `i`. -/
def degAtMost [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (i : ℕ) : Finset V :=
  univ.filter fun v ↦ G.degree v ≤ i

/-- Definitional unfolding of `degAtMost G i`. -/
lemma degAtMost_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (i : ℕ) :
    degAtMost G i = univ.filter fun v ↦ G.degree v ≤ i := by rfl

/-- Membership characterization for `degAtMost G i`. -/
@[simp, grind =] lemma mem_degAtMost_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {i : ℕ} {v : V} :
    v ∈ degAtMost G i ↔ G.degree v ≤ i := by
  rw [degAtMost_def, mem_filter]; simp

/-- Whenever `i < l`, `degAtMost G i ⊆ lowVertices G l`. -/
lemma degAtMost_subset_lowVertices [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    {i l : ℕ} (hil : i < l) : degAtMost G i ⊆ lowVertices G l := fun _ hv ↦
  mem_lowVertices_iff.mpr (Nat.lt_of_le_of_lt (mem_degAtMost_iff.mp hv) hil)

/-- The `M`-weight of a vertex `v`: total number of vertices of `nonLowVertices G l` across all
hyperedges incident to `v`, counted with multiplicities. -/
def mWeight [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l)

/-- Definitional unfolding of `mWeight G l v`. -/
lemma mWeight_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    mWeight G l v = ∑ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) := by rfl

/-- For any vertex `v`, `mWeight G l v` equals the sum of codegrees `G.codegree {h, v}` over all
`h ∈ nonLowVertices G l`. -/
theorem mWeight_eq_sum_codegree [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (v : V) :
    mWeight G l v = ∑ h ∈ nonLowVertices G l, G.codegree {h, v} := by
  have h1 : mWeight G l v =
      ∑ e ∈ G.incEdges v, ∑ h ∈ nonLowVertices G l, if h ∈ e then 1 else 0 := by
    rw [mWeight_def]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_filter, ← card_eq_sum_ones, inter_comm]
    congr 1
  rw [h1, sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [codegree_def, card_eq_sum_ones, sum_filter, ← sum_filter]
  have heq : (G.incEdges v).filter (fun e ↦ h ∈ e) = G.edges.filter ({h, v} ⊆ ·) := by
    ext e
    simp only [mem_filter, mem_incEdges_iff, insert_subset_iff, singleton_subset_iff]
    tauto
  rw [heq, sum_filter]

/-- A vertex `v` is **`i`-flat** in `G` if `v ∈ lowVertices G l` and `mWeight G l v = i`. -/
def IsKFlat [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l i : ℕ) (v : V) : Prop :=
  v ∈ lowVertices G l ∧ mWeight G l v = i

/-- Definitional unfolding of `IsKFlat G l i v`. -/
lemma isKFlat_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l i : ℕ) (v : V) :
    IsKFlat G l i v = (v ∈ lowVertices G l ∧ mWeight G l v = i) := by rfl

/-- Logical characterization of `IsKFlat G l i v`. -/
@[simp, grind =] lemma isKFlat_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l i : ℕ} {v : V} :
    IsKFlat G l i v ↔ v ∈ lowVertices G l ∧ mWeight G l v = i := Iff.rfl

/-- A vertex `v` is **`i^+`-flat** in `G` if `v ∈ lowVertices G l` and `i ≤ mWeight G l v`. -/
def IsAtLeastKFlat [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l i : ℕ) (v : V) :
    Prop :=
  v ∈ lowVertices G l ∧ i ≤ mWeight G l v

/-- Definitional unfolding of `IsAtLeastKFlat G l i v`. -/
lemma isAtLeastKFlat_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l i : ℕ)
    (v : V) :
    IsAtLeastKFlat G l i v = (v ∈ lowVertices G l ∧ i ≤ mWeight G l v) := by rfl

/-- Logical characterization of `IsAtLeastKFlat G l i v`. -/
@[simp, grind =] lemma isAtLeastKFlat_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l i : ℕ} {v : V} :
    IsAtLeastKFlat G l i v ↔ v ∈ lowVertices G l ∧ i ≤ mWeight G l v := Iff.rfl

/-- `v` is `i^+`-flat iff `v` is `j`-flat for some `j ≥ i`. -/
lemma isAtLeastKFlat_iff_exists [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l i : ℕ} {v : V} :
    IsAtLeastKFlat G l i v ↔ ∃ j ≥ i, IsKFlat G l j v :=
  ⟨fun ⟨hv, hge⟩ ↦ ⟨mWeight G l v, hge, hv, rfl⟩,
    fun ⟨_, hj, hv, hEq⟩ ↦ ⟨hv, hEq ▸ hj⟩⟩

/-- Structural unpacking of a `1`-flat vertex `v`: there is a unique non-low neighbor `h ∈ M`
of `v`, with `G.codegree {h, v} = 1`, `openNhbd G {v} \ {h} ⊆ L`, a unique incident edge
`e = {h, v, w}` intersecting `M` (with `w ∈ L`), and every other incident edge contained in `L`. -/
theorem IsKFlat.exists_unique_nonLow_of_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hv : IsKFlat G l 1 v) :
    ∃ h : V, h ∈ nonLowVertices G l ∧ h ∈ openNhbd G {v} ∧
      (∀ h' ∈ nonLowVertices G l, h' ∈ openNhbd G {v} → h' = h) ∧
      G.codegree {h, v} = 1 ∧
      openNhbd G {v} \ {h} ⊆ lowVertices G l ∧
      ∃ e ∈ G.incEdges v, ∃ w ∈ lowVertices G l, e = {h, v, w} ∧
        ∀ e' ∈ G.incEdges v, e' ≠ e → e' ⊆ lowVertices G l := by
  rcases hv with ⟨hvL, hmw⟩
  have hsum : ∑ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 1 := hmw
  have hex : ∃ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 1 ∧
      ∀ e' ∈ G.incEdges v, e' ≠ e → #(e' ∩ nonLowVertices G l) = 0 := by
    by_contra hnone
    push Not at hnone
    have hge2 : ∀ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) ≠ 0 →
        ∃ e' ∈ G.incEdges v, e' ≠ e ∧ #(e' ∩ nonLowVertices G l) ≠ 0 := by
      intro e he hne
      by_cases hc : #(e ∩ nonLowVertices G l) = 1
      · exact hnone e he hc
      · have h2 : 2 ≤ #(e ∩ nonLowVertices G l) := by omega
        have hs : 2 ≤ ∑ x ∈ G.incEdges v, #(x ∩ nonLowVertices G l) :=
          h2.trans (single_le_sum (f := fun x ↦ #(x ∩ nonLowVertices G l))
            (fun _ _ ↦ Nat.zero_le _) he)
        omega
    by_cases hall0 : ∀ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 0
    · have hz : ∑ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 0 := sum_eq_zero hall0
      omega
    · push Not at hall0
      rcases hall0 with ⟨e₁, he₁, hne1⟩
      rcases hge2 e₁ he₁ hne1 with ⟨e₂, he₂, h21, hne2⟩
      have hpos1 : 1 ≤ #(e₁ ∩ nonLowVertices G l) := Nat.pos_of_ne_zero hne1
      have hpos2 : 1 ≤ #(e₂ ∩ nonLowVertices G l) := Nat.pos_of_ne_zero hne2
      have hs : #(e₁ ∩ nonLowVertices G l) + #(e₂ ∩ nonLowVertices G l) ≤
          ∑ x ∈ G.incEdges v, #(x ∩ nonLowVertices G l) :=
        add_le_sum (f := fun x ↦ #(x ∩ nonLowVertices G l))
          (fun _ _ ↦ Nat.zero_le _) he₁ he₂ h21.symm
      omega
  rcases hex with ⟨e, he, hcard1, hother0⟩
  rcases card_eq_one.mp hcard1 with ⟨h, heh⟩
  have hhe : h ∈ e := (mem_inter.mp (heh ▸ mem_singleton_self h)).1
  have hhM : h ∈ nonLowVertices G l := (mem_inter.mp (heh ▸ mem_singleton_self h)).2
  have heG : e ∈ G.edges := (mem_incEdges_iff.mp he).1
  have hve : v ∈ e := (mem_incEdges_iff.mp he).2
  have hhv : h ≠ v := fun hEq ↦
    (disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hvL) (hEq ▸ hhM)
  rcases card_three_split_local (G.edge_card e heG) hhe hve hhv with ⟨w, hwe, hwh, hwv, heeq⟩
  have hwL : w ∈ lowVertices G l := by
    by_contra hwNotL
    have hwM : w ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ w, hwNotL⟩
    have hwmem : w ∈ e ∩ nonLowVertices G l := mem_inter.mpr ⟨hwe, hwM⟩
    rw [heh, mem_singleton] at hwmem
    exact hwh hwmem
  have hother_sub : ∀ e' ∈ G.incEdges v, e' ≠ e → e' ⊆ lowVertices G l := by
    intro e' he' hne x hxe'
    by_contra hxNotL
    have hxM : x ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ x, hxNotL⟩
    have hpos : 0 < #(e' ∩ nonLowVertices G l) :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe', hxM⟩⟩
    have h0 := hother0 e' he' hne
    omega
  have huniq_nhbd : ∀ h' ∈ nonLowVertices G l, h' ∈ openNhbd G {v} → h' = h := by
    intro h' hh'M hh'N
    rcases mem_openNhbd_singleton_iff.mp hh'N with ⟨_, e', he'G, hh'e', hve'⟩
    have he'inc : e' ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨he'G, hve'⟩
    by_cases he'eq : e' = e
    · subst he'eq
      have hmem : h' ∈ e' ∩ nonLowVertices G l := mem_inter.mpr ⟨hh'e', hh'M⟩
      rw [heh, mem_singleton] at hmem; exact hmem
    · exfalso
      exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l)
        (hother_sub e' he'inc he'eq hh'e') hh'M
  have hcodeg : G.codegree {h, v} = 1 := by
    rw [codegree_def]
    refine card_eq_one.mpr ⟨e, ?_⟩
    ext e'
    simp only [mem_filter, mem_singleton, insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨he'G, hhe', hve'⟩
      by_contra hne
      exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l)
        (hother_sub e' (mem_incEdges_iff.mpr ⟨he'G, hve'⟩) hne hhe') hhM
    · rintro rfl
      exact ⟨heG, hhe, hve⟩
  refine ⟨h, hhM, mem_openNhbd_singleton_iff.mpr ⟨hhv, e, heG, hhe, hve⟩, huniq_nhbd, hcodeg, ?_,
    e, he, w, hwL, heeq, hother_sub⟩
  intro x hx
  rcases mem_sdiff.mp hx with ⟨hxN, hxh⟩
  by_contra hxNotL
  have hxM : x ∈ nonLowVertices G l := by
    rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ x, hxNotL⟩
  exact hxh (mem_singleton.mpr (huniq_nhbd x hxM hxN))

/-- A low vertex `v ∈ lowVertices G l` is **supported** if it lies in some `(M, M, v)` edge, i.e.
an edge `e ∈ G.edges` with `v ∈ e` and `2 ≤ #(e ∩ nonLowVertices G l)`. -/
def IsSupported [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : Prop :=
  v ∈ lowVertices G l ∧ ∃ e ∈ G.edges, v ∈ e ∧ 2 ≤ #(e ∩ nonLowVertices G l)

/-- Definitional unfolding of `IsSupported G l v`. -/
lemma isSupported_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    IsSupported G l v =
      (v ∈ lowVertices G l ∧ ∃ e ∈ G.edges, v ∈ e ∧ 2 ≤ #(e ∩ nonLowVertices G l)) := by
  rfl

/-- Logical characterization of `IsSupported G l v`. -/
@[simp, grind =] lemma isSupported_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} :
    IsSupported G l v ↔
      v ∈ lowVertices G l ∧ ∃ e ∈ G.edges, v ∈ e ∧ 2 ≤ #(e ∩ nonLowVertices G l) :=
  Iff.rfl

/-- A low vertex `v ∈ lowVertices G l` is **unsupported** if it is not supported. -/
def IsUnsupported [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    Prop :=
  v ∈ lowVertices G l ∧ ¬ IsSupported G l v

/-- Definitional unfolding of `IsUnsupported G l v`. -/
lemma isUnsupported_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    IsUnsupported G l v = (v ∈ lowVertices G l ∧ ¬ IsSupported G l v) := by rfl

/-- Logical characterization of `IsUnsupported G l v`. -/
@[simp, grind =] lemma isUnsupported_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} :
    IsUnsupported G l v ↔ v ∈ lowVertices G l ∧ ¬ IsSupported G l v := Iff.rfl

/-- Every `0`-flat or `1`-flat vertex is unsupported. -/
lemma IsKFlat.isUnsupported_of_le_one [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l i : ℕ} {v : V} (hi : i ≤ 1) (hv : IsKFlat G l i v) : IsUnsupported G l v := by
  refine ⟨hv.1, fun hsupp ↦ ?_⟩
  rcases hsupp.2 with ⟨e, heG, hve, hcard⟩
  have hle : #(e ∩ nonLowVertices G l) ≤ mWeight G l v := by
    rw [mWeight_def]
    exact single_le_sum (f := fun e' ↦ #(e' ∩ nonLowVertices G l))
      (fun _ _ ↦ Nat.zero_le _) (mem_incEdges_iff.mpr ⟨heG, hve⟩)
  rw [hv.2] at hle
  omega

/-- Every edge incident to an unsupported vertex contains at most one non-low vertex. -/
lemma IsUnsupported.card_inter_nonLowVertices_le_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hv : IsUnsupported G l v)
    {e : Finset V} (he : e ∈ G.edges) (hve : v ∈ e) :
    #(e ∩ nonLowVertices G l) ≤ 1 := by
  by_contra hgt
  exact hv.2 ⟨hv.1, e, he, hve, by omega⟩

/-- For an unsupported vertex `v`, `mWeight G l v ≤ G.degree v`. -/
lemma IsUnsupported.mWeight_le_degree [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} (hv : IsUnsupported G l v) : mWeight G l v ≤ G.degree v := by
  rw [mWeight_def, degree_def, card_eq_sum_ones]
  exact sum_le_sum fun e he ↦
    hv.card_inter_nonLowVertices_le_one (mem_incEdges_iff.mp he).1 (mem_incEdges_iff.mp he).2

end VertexClasses

end Papers.arxiv_2202_07149
