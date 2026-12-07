module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Dániel Gerbner, Anastasia
   Halfpap, "On the number of $A$-transversals in hypergraphs", arXiv:2211.14101 (v1, 2022-11-25),
   https://arxiv.org/abs/2211.14101. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14101.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Strongly Independent Sets in 3-Uniform Hypergraphs

This module formalizes the sharp Moon–Moser analogue for the number `msisCount` of maximal
strongly independent sets (`{0, 1}`-transversals) in finite `3`-uniform hypergraphs, proved under
standard Lean axioms.

## Main declarations

- **Closed neighborhoods, induced subhypergraphs, and $2$-shadow**:
  `closedNeighborhood`, `self_mem_closedNeighborhood`, `one_le_card_closedNeighborhood`,
  `card_closedNeighborhood_ne_two`, `induceSubtype`,
  `exists_mem_inter_closedNeighborhood_of_isMaximalStronglyIndep`, `twoShadow`,
  `msisCount_eq_twoShadow_misCount`, `msisCount_le_sum_twoShadow_induce`.
- **Counterexample to the vertex-deleted hypergraph claim**:
  `bowtieHypergraph`, `isMaximalStronglyIndep_bowtieHypergraph_pair`,
  `not_isMaximalStronglyIndep_induceSubtype_bowtieHypergraph`, `msisCount_bowtieHypergraph_eq_five`,
  `sum_msisCount_induceSubtype_bowtieHypergraph_eq_three`,
  `not_msisCount_le_sum_closedNeighborhood`.
- **Extremal bound `msisBound` inequalities**:
  `msisBound_zero`, `msisBound_one`, `msisBound_two`, `msisBound_three`, `msisBound_four`,
  `msisBound_five`, `msisBound_mono`, `three_mul_msisBound_sub_three`,
  `four_mul_msisBound_sub_four_le`, `five_mul_msisBound_sub_five_le`, `mul_msisBound_sub_lt`,
  `mul_msisBound_sub_le`.
- **Main upper bound, attainment, and sharpness**:
  `msisCount_le_msisBound`, `maxMaximalATransversals_zero_one_three_le_msisBound`,
  `exists_threeUniform_msisCount_eq_msisBound`,
  `maxMaximalATransversals_zero_one_three_eq_msisBound`,
  `forall_threeUniform_msisCount_ne_msisBound_five`.

## Source correspondence

- `main.tex` (`arXiv:2211.14101v2`):
  -  (`msisCount_le_msisBound`, `maxMaximalATransversals_zero_one_three_le_msisBound`,
    `exists_threeUniform_msisCount_eq_msisBound`,
    `maxMaximalATransversals_zero_one_three_eq_msisBound`,
    `forall_threeUniform_msisCount_ne_msisBound_five`).
  - Section 2 proof components (`closedNeighborhood`, `induceSubtype`, `msisBound_mono`,
    `mul_msisBound_sub_le`, and the extremal constructions on `Fin n` for `6 ≤ n`).

## Formalization Notes

In the Section 2 proof of  (`main.tex`, lines 351–355,
`arXiv:2211.14101v2`), the text asserts that if $X$ is a maximal strongly independent set of
$\mathcal{H}$ and $v \in N[x] \cap X$, then $X \setminus \{v\}$ is a maximal strongly independent
set in the induced $3$-uniform subhypergraph on $V(\mathcal{H}) \setminus N[v]$, concluding
$\mathrm{MSIS}(\mathcal{H}) \leq \sum_{v \in N[x]} \mathrm{MSIS}(\mathcal{H} - N[v])$. Both the
maximality step and the displayed inequality fail on the $5$-vertex $3$-uniform hypergraph
`bowtieHypergraph` with edges `{{0, 1, 2}, {2, 3, 4}}` (`x = 0`, `N[0] = {0, 1, 2}`): the maximal
strongly independent set `{0, 3}` restricts to `{3}` on `{3, 4}`, which is not maximal in the
edgeless induced subhypergraph on `{3, 4}`
(`not_isMaximalStronglyIndep_induceSubtype_bowtieHypergraph`), and
`msisCount bowtieHypergraph = 5 > 3 = ∑ v ∈ N[0], msisCount (bowtieHypergraph - N[v])`
(`not_msisCount_le_sum_closedNeighborhood`). The theorem statement itself holds
and is proved here by routing the neighborhood-deletion recurrence through the $2$-shadow graph
`twoShadow H` (`msisCount_le_sum_twoShadow_induce`), applying the graph Moon–Moser bound on
induced subgraphs, and decomposing isolated triangles directly via `disjSumHypergraph`.
-/

public section

namespace Papers.arxiv_2211_14101

open Finset TauCeti

/-! ### 1. Closed Neighborhoods, Induced Subhypergraphs, and the $2$-Shadow Graph -/

section NeighborhoodsAndShadow

variable {r : ℕ} {V : Type*}

/-- The **closed neighborhood** $N[v]$ of a vertex `v` in an `r`-uniform hypergraph `H`: all
vertices `u` with `u = v` or sharing at least one hyperedge of `H` with `v`. -/
def closedNeighborhood [DecidableEq V] [Fintype V] (H : UniformHypergraph r V) (v : V) :
    Finset V :=
  Finset.univ.filter fun u ↦ u = v ∨ ∃ e ∈ H.edges, v ∈ e ∧ u ∈ e

lemma closedNeighborhood_def [DecidableEq V] [Fintype V] (H : UniformHypergraph r V) (v : V) :
    closedNeighborhood H v =
      Finset.univ.filter fun u ↦ u = v ∨ ∃ e ∈ H.edges, v ∈ e ∧ u ∈ e := by
  rfl

@[simp, grind =] lemma mem_closedNeighborhood_iff [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {v u : V} :
    u ∈ closedNeighborhood H v ↔ u = v ∨ ∃ e ∈ H.edges, v ∈ e ∧ u ∈ e := by
  rw [closedNeighborhood_def, mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_univ u, h⟩⟩

lemma self_mem_closedNeighborhood [DecidableEq V] [Fintype V] (H : UniformHypergraph r V)
    (v : V) : v ∈ closedNeighborhood H v :=
  mem_closedNeighborhood_iff.mpr (Or.inl rfl)

lemma mem_closedNeighborhood_comm [DecidableEq V] [Fintype V] {H : UniformHypergraph r V}
    {u v : V} : u ∈ closedNeighborhood H v ↔ v ∈ closedNeighborhood H u := by
  simp only [mem_closedNeighborhood_iff]
  constructor <;> rintro (rfl | ⟨e, he, h₁, h₂⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨e, he, h₂, h₁⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, he, h₂, h₁⟩

lemma subset_closedNeighborhood_of_mem_edges [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) {v : V} (hv : v ∈ e) :
    e ⊆ closedNeighborhood H v := fun _ hu ↦
  mem_closedNeighborhood_iff.mpr (Or.inr ⟨e, he, hv, hu⟩)

lemma closedNeighborhood_nonempty [DecidableEq V] [Fintype V] (H : UniformHypergraph r V)
    (v : V) : (closedNeighborhood H v).Nonempty :=
  ⟨v, self_mem_closedNeighborhood H v⟩

lemma one_le_card_closedNeighborhood [DecidableEq V] [Fintype V] (H : UniformHypergraph r V)
    (v : V) : 1 ≤ #(closedNeighborhood H v) :=
  Finset.card_pos.mpr (closedNeighborhood_nonempty H v)

lemma closedNeighborhood_eq_singleton_of_forall_notMem [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {v : V} (h : ∀ e ∈ H.edges, v ∉ e) :
    closedNeighborhood H v = {v} := by
  ext u
  rw [mem_closedNeighborhood_iff, mem_singleton]
  exact ⟨fun hu ↦ hu.elim id fun ⟨e, he, hv, _⟩ ↦ False.elim (h e he hv), Or.inl⟩

lemma card_closedNeighborhood_ge_of_mem_edges [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) {v : V} (hv : v ∈ e) :
    r ≤ #(closedNeighborhood H v) := by
  calc
    r = #e := (H.edge_card e he).symm
    _ ≤ #(closedNeighborhood H v) :=
      Finset.card_le_card (subset_closedNeighborhood_of_mem_edges he hv)

lemma card_closedNeighborhood_eq_one_or_ge [DecidableEq V] [Fintype V]
    (H : UniformHypergraph r V) (v : V) :
    #(closedNeighborhood H v) = 1 ∨ r ≤ #(closedNeighborhood H v) := by
  by_cases hv : ∃ e ∈ H.edges, v ∈ e
  · rcases hv with ⟨e, he, hve⟩
    exact Or.inr (card_closedNeighborhood_ge_of_mem_edges he hve)
  · push Not at hv
    left
    rw [closedNeighborhood_eq_singleton_of_forall_notMem hv, Finset.card_singleton]

/-- In a `3`-uniform hypergraph, no closed neighborhood has cardinality `2`. -/
lemma card_closedNeighborhood_ne_two [DecidableEq V] [Fintype V]
    (H : UniformHypergraph 3 V) (v : V) : #(closedNeighborhood H v) ≠ 2 := by
  rcases card_closedNeighborhood_eq_one_or_ge H v with h1 | h3 <;> omega

lemma exists_edge_eq_closedNeighborhood_of_card_eq_three [DecidableEq V] [Fintype V]
    {H : UniformHypergraph 3 V} {v : V} (hcard : #(closedNeighborhood H v) = 3) :
    ∃ e ∈ H.edges, v ∈ e ∧ e = closedNeighborhood H v := by
  have hv : ∃ e ∈ H.edges, v ∈ e := by
    by_contra hno
    push Not at hno
    rw [closedNeighborhood_eq_singleton_of_forall_notMem hno, Finset.card_singleton] at hcard
    omega
  rcases hv with ⟨e, he, hve⟩
  refine ⟨e, he, hve, Finset.eq_of_subset_of_card_le
    (subset_closedNeighborhood_of_mem_edges he hve) ?_⟩
  rw [H.edge_card e he, hcard]

private lemma map_subtype_preimage_eq {V : Type*} {U e : Finset V} (heU : e ⊆ U) :
    (e.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn).map
      (Function.Embedding.subtype (· ∈ U)) = e := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_preimage,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heU hx, hx⟩⟩

/-- The induced `r`-uniform subhypergraph of `H` on the vertex subtype `{w : V // w ∈ U}`. -/
noncomputable def induceSubtype [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    UniformHypergraph r {w : V // w ∈ U} where
  edges := (H.edges.filter (· ⊆ U)).image
    fun e ↦ e.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rcases Finset.mem_filter.mp he₀ with ⟨he₀H, he₀U⟩
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ U)), map_subtype_preimage_eq he₀U]
    exact H.edge_card e₀ he₀H

lemma induceSubtype_def [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    induceSubtype H U =
      ⟨(H.edges.filter (· ⊆ U)).image
        fun e ↦ e.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn,
        fun e he ↦ by
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          rcases Finset.mem_filter.mp he₀ with ⟨he₀H, he₀U⟩
          rw [← Finset.card_map (Function.Embedding.subtype (· ∈ U)),
            map_subtype_preimage_eq he₀U]
          exact H.edge_card e₀ he₀H⟩ := by
  rfl

@[simp, grind =] lemma mem_induceSubtype_edges_iff [DecidableEq V] {H : UniformHypergraph r V}
    {U : Finset V} {e' : Finset {w : V // w ∈ U}} :
    e' ∈ (induceSubtype H U).edges ↔
      e'.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges := by
  rw [induceSubtype_def]
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e₀, ⟨he₀H, he₀U⟩, rfl⟩
    rwa [map_subtype_preimage_eq he₀U]
  · intro heH
    refine ⟨e'.map (Function.Embedding.subtype (· ∈ U)), ⟨heH, fun x hx ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩
      exact w.2
    · ext w
      simp

lemma isStronglyIndep_induceSubtype_preimage [DecidableEq V] {H : UniformHypergraph r V}
    {U S : Finset V} (hS : IsStronglyIndep H S) :
    IsStronglyIndep (induceSubtype H U)
      (S.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn) := by
  rw [isStronglyIndep_iff_forall_pair] at hS ⊢
  intro u hu w hw huw e' he' ⟨hue', hwe'⟩
  have heH := mem_induceSubtype_edges_iff.mp he'
  exact hS u.1 (Finset.mem_preimage.mp hu) w.1 (Finset.mem_preimage.mp hw)
    (Subtype.coe_ne_coe.mpr huw) _ heH
    ⟨Finset.mem_map.mpr ⟨u, hue', rfl⟩, Finset.mem_map.mpr ⟨w, hwe', rfl⟩⟩

/-- Every maximal strongly independent set of `H` intersects the closed neighborhood `N[x]` of any
vertex `x`. -/
theorem inter_closedNeighborhood_nonempty_of_isMaximalStronglyIndep [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} (x : V) {X : Finset V} (hX : IsMaximalStronglyIndep H X) :
    (X ∩ closedNeighborhood H x).Nonempty := by
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  rcases isMaximalStronglyIndep_iff_insert.mp hX with ⟨hXsi, hmax⟩
  have hxX : x ∉ X := fun hx ↦ by
    have hmem : x ∈ X ∩ closedNeighborhood H x :=
      Finset.mem_inter.mpr ⟨hx, self_mem_closedNeighborhood H x⟩
    rw [hno] at hmem
    exact Finset.notMem_empty x hmem
  refine hmax x hxX ((isStronglyIndep_insert_iff hXsi).mpr fun u huX hux e he ⟨hue, hxe⟩ ↦ ?_)
  have huN : u ∈ closedNeighborhood H x :=
    mem_closedNeighborhood_iff.mpr (Or.inr ⟨e, he, hxe, hue⟩)
  have hmem : u ∈ X ∩ closedNeighborhood H x := Finset.mem_inter.mpr ⟨huX, huN⟩
  rw [hno] at hmem
  exact Finset.notMem_empty u hmem

lemma exists_mem_inter_closedNeighborhood_of_isMaximalStronglyIndep [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} (x : V) {X : Finset V} (hX : IsMaximalStronglyIndep H X) :
    ∃ v ∈ closedNeighborhood H x, v ∈ X := by
  obtain ⟨v, hv⟩ := inter_closedNeighborhood_nonempty_of_isMaximalStronglyIndep x hX
  exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩

lemma subset_sdiff_closedNeighborhood_of_mem_isStronglyIndep [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {X : Finset V} (hX : IsStronglyIndep H X) {v : V} (hvX : v ∈ X) :
    X \ {v} ⊆ Finset.univ \ closedNeighborhood H v := by
  intro w hw
  rcases Finset.mem_sdiff.mp hw with ⟨hwX, hwv⟩
  rw [Finset.mem_singleton] at hwv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwN ↦ ?_⟩
  rcases mem_closedNeighborhood_iff.mp hwN with rfl | ⟨e, he, hve, hwe⟩
  · exact hwv rfl
  · exact (isStronglyIndep_iff_forall_pair.mp hX) w hwX v hvX hwv e he ⟨hwe, hve⟩

lemma insert_map_preimage_sdiff_closedNeighborhood [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {X : Finset V} (hX : IsStronglyIndep H X) {v : V} (hvX : v ∈ X) :
    insert v ((X.preimage (Subtype.val :
      {w : V // w ∈ Finset.univ \ closedNeighborhood H v} → V) Subtype.val_injective.injOn).map
      (Function.Embedding.subtype _)) = X := by
  have hsub := subset_sdiff_closedNeighborhood_of_mem_isStronglyIndep hX hvX
  ext u
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype,
    Finset.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  refine ⟨?_, fun huX ↦ ?_⟩
  · rintro (rfl | ⟨_, hu⟩)
    · exact hvX
    · exact hu
  · by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨hsub (Finset.mem_sdiff.mpr ⟨huX, by simp [huv]⟩), huX⟩

lemma injOn_preimage_sdiff_closedNeighborhood [DecidableEq V] [Fintype V]
    (H : UniformHypergraph r V) (v : V) :
    Set.InjOn
      (fun X : Finset V ↦ X.preimage
        (Subtype.val : {w : V // w ∈ Finset.univ \ closedNeighborhood H v} → V)
        Subtype.val_injective.injOn)
      {X : Finset V | IsStronglyIndep H X ∧ v ∈ X} := by
  rintro X ⟨hX, hvX⟩ Y ⟨hY, hvY⟩ hEq
  dsimp only at hEq
  have h1 := insert_map_preimage_sdiff_closedNeighborhood hX hvX
  have h2 := insert_map_preimage_sdiff_closedNeighborhood hY hvY
  rw [← h1, ← h2, hEq]

/-- The **2-shadow** simple graph of an `r`-uniform hypergraph `H` on `V`, joining distinct vertices
`u` and `v` whenever some hyperedge of `H` contains both `u` and `v`. -/
def twoShadow (H : UniformHypergraph r V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma twoShadow_def (H : UniformHypergraph r V) :
    twoShadow H =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =] lemma twoShadow_adj {H : UniformHypergraph r V} {u v : V} :
    (twoShadow H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e :=
  Iff.rfl

lemma isStronglyIndep_iff_twoShadow_isIndepSet {H : UniformHypergraph r V} {S : Finset V} :
    IsStronglyIndep H S ↔ (twoShadow H).IsIndepSet (S : Set V) := by
  rw [isStronglyIndep_iff_forall_pair, SimpleGraph.IsIndepSet]
  exact ⟨fun h u hu w hw huw hadj ↦
    let ⟨_, e, he, hue, hwe⟩ := twoShadow_adj.mp hadj
    h u hu w hw huw e he ⟨hue, hwe⟩,
    fun h u hu w hw huw e he ⟨hue, hwe⟩ ↦ h hu hw huw (twoShadow_adj.mpr ⟨huw, e, he, hue, hwe⟩)⟩

lemma isMaximalStronglyIndep_iff_twoShadow_maximal {H : UniformHypergraph r V} {S : Finset V} :
    IsMaximalStronglyIndep H S ↔ Maximal (twoShadow H).IsIndepSet (S : Set V) := by
  classical
  rw [isMaximalStronglyIndep_iff_insert, SimpleGraph.isMaximalIndepSet_iff]
  simp_rw [isStronglyIndep_iff_twoShadow_isIndepSet]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hT hST x hxT ↦ ?_, fun hmax v hvS hins ↦ ?_⟩
  · by_contra hxS
    have hsub : ((insert x S : Finset V) : Set V) ⊆ T := by
      rw [Finset.coe_insert]; exact Set.insert_subset hxT hST
    exact hmax x hxS (hT.mono hsub)
  · exact hvS (hmax (insert v (S : Set V)) (by simpa [Finset.coe_insert] using hins)
      (Set.subset_insert v _) (Set.mem_insert v _))

/-- The number of maximal strongly independent sets of `H` equals the number of maximal
independent sets of its `2`-shadow graph `twoShadow H`. -/
theorem msisCount_eq_twoShadow_misCount [Fintype V] (H : UniformHypergraph r V) :
    msisCount H = (twoShadow H).misCount := by
  classical
  rw [msisCount_def, SimpleGraph.misCount_def]
  congr 1
  ext S
  rw [mem_msisFinsets_iff, SimpleGraph.mem_maximalIndepFinsets_iff,
    isMaximalStronglyIndep_iff_twoShadow_maximal]

lemma closedNeighborhood_eq_twoShadow_closedNeighborFinset [DecidableEq V] [Fintype V]
    (H : UniformHypergraph r V) (v : V) :
    closedNeighborhood H v = (twoShadow H).closedNeighborFinset v := by
  ext u
  rw [mem_closedNeighborhood_iff, SimpleGraph.mem_closedNeighborFinset, twoShadow_adj]
  constructor
  · rintro (rfl | ⟨e, he, hve, hue⟩)
    · exact Or.inl rfl
    · by_cases huv : v = u
      · exact Or.inl huv.symm
      · exact Or.inr ⟨huv, e, he, hve, hue⟩
  · rintro (rfl | ⟨_, e, he, hve, hue⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, hve, hue⟩

/-- Corrected neighborhood-branching bound via induced subgraphs of the `2`-shadow `twoShadow H`:
`msisCount H ≤ ∑ v ∈ closedNeighborhood H x, ((twoShadow H).induce (N[v])ᶜ).misCount`. -/
theorem msisCount_le_sum_twoShadow_induce [DecidableEq V] [Fintype V]
    (H : UniformHypergraph r V) (x : V) :
    msisCount H ≤ ∑ v ∈ closedNeighborhood H x,
      ((twoShadow H).induce (closedNeighborhood H v : Set V)ᶜ).misCount := by
  classical
  rw [msisCount_eq_twoShadow_misCount]
  let G := twoShadow H
  have hcov : G.maximalIndepFinsets ⊆
      (closedNeighborhood H x).biUnion fun v ↦ G.maximalIndepFinsets.filter (v ∈ ·) := by
    intro S hS
    have hSmax : IsMaximalStronglyIndep H S :=
      isMaximalStronglyIndep_iff_twoShadow_maximal.mpr
        ((G.mem_maximalIndepFinsets_iff S).mp hS)
    obtain ⟨v, hvN, hvS⟩ :=
      exists_mem_inter_closedNeighborhood_of_isMaximalStronglyIndep x hSmax
    exact Finset.mem_biUnion.mpr ⟨v, hvN, Finset.mem_filter.mpr ⟨hS, hvS⟩⟩
  rw [G.misCount_def]
  calc
    #G.maximalIndepFinsets ≤
        #((closedNeighborhood H x).biUnion fun v ↦ G.maximalIndepFinsets.filter (v ∈ ·)) :=
      Finset.card_le_card hcov
    _ ≤ ∑ v ∈ closedNeighborhood H x, #(G.maximalIndepFinsets.filter (v ∈ ·)) :=
      Finset.card_biUnion_le
    _ = ∑ v ∈ closedNeighborhood H x,
        (G.induce (closedNeighborhood H v : Set V)ᶜ).misCount := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [G.card_filter_mem_maximalIndepFinsets v]
      have hset : (G.closedNeighborSet v)ᶜ = (closedNeighborhood H v : Set V)ᶜ := by
        rw [← G.coe_closedNeighborFinset v,
          ← closedNeighborhood_eq_twoShadow_closedNeighborFinset H v]
      rw [hset]

end NeighborhoodsAndShadow

/-! ### 2. Counterexample to the Hypergraph Vertex-Deletion Claim -/

section BowtieCounterexample

/-- The `5`-vertex `3`-uniform bowtie hypergraph with edges `{0, 1, 2}` and `{2, 3, 4}`. -/
def bowtieHypergraph : UniformHypergraph 3 (Fin 5) where
  edges := {({0, 1, 2} : Finset (Fin 5)), ({2, 3, 4} : Finset (Fin 5))}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he'
    · decide
    · rw [Finset.mem_singleton.mp he']; decide

lemma edges_bowtieHypergraph :
    bowtieHypergraph.edges =
      {({0, 1, 2} : Finset (Fin 5)), ({2, 3, 4} : Finset (Fin 5))} := by
  rfl

lemma closedNeighborhood_bowtieHypergraph_zero :
    closedNeighborhood bowtieHypergraph 0 = ({0, 1, 2} : Finset (Fin 5)) := by
  ext u
  fin_cases u <;> simp [mem_closedNeighborhood_iff, edges_bowtieHypergraph]

lemma closedNeighborhood_bowtieHypergraph_one :
    closedNeighborhood bowtieHypergraph 1 = ({0, 1, 2} : Finset (Fin 5)) := by
  ext u
  fin_cases u <;> simp [mem_closedNeighborhood_iff, edges_bowtieHypergraph]

lemma closedNeighborhood_bowtieHypergraph_two :
    closedNeighborhood bowtieHypergraph 2 = Finset.univ := by
  ext u
  fin_cases u <;> simp [mem_closedNeighborhood_iff, edges_bowtieHypergraph]

private lemma induceSubtype_bowtieHypergraph_edges_empty {v : Fin 5}
    (hv : v ∈ ({0, 1, 2} : Finset (Fin 5))) :
    (induceSubtype bowtieHypergraph (Finset.univ \ closedNeighborhood bowtieHypergraph v)).edges =
      ∅ := by
  have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    omega
  rcases hv012 with rfl | rfl | rfl
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro e' he'
    have heH := mem_induceSubtype_edges_iff.mp he'
    have hnot : ∀ w : {w : Fin 5 // w ∈ Finset.univ \ closedNeighborhood bowtieHypergraph 0},
        w.1 ∉ ({0, 1, 2} : Finset (Fin 5)) := fun w h ↦ by
      rw [← closedNeighborhood_bowtieHypergraph_zero] at h
      exact (Finset.mem_sdiff.mp w.2).2 h
    rw [edges_bowtieHypergraph, Finset.mem_insert, Finset.mem_singleton] at heH
    rcases heH with he012 | he234
    · have h0 : (0 : Fin 5) ∈ e'.map (Function.Embedding.subtype _) := he012 ▸ by decide
      rcases Finset.mem_map.mp h0 with ⟨w, _, hw0⟩
      rw [Function.Embedding.coe_subtype] at hw0
      exact hnot w (by rw [hw0]; decide)
    · have h2 : (2 : Fin 5) ∈ e'.map (Function.Embedding.subtype _) := he234 ▸ by decide
      rcases Finset.mem_map.mp h2 with ⟨w, _, hw2⟩
      rw [Function.Embedding.coe_subtype] at hw2
      exact hnot w (by rw [hw2]; decide)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro e' he'
    have heH := mem_induceSubtype_edges_iff.mp he'
    have hnot : ∀ w : {w : Fin 5 // w ∈ Finset.univ \ closedNeighborhood bowtieHypergraph 1},
        w.1 ∉ ({0, 1, 2} : Finset (Fin 5)) := fun w h ↦ by
      rw [← closedNeighborhood_bowtieHypergraph_one] at h
      exact (Finset.mem_sdiff.mp w.2).2 h
    rw [edges_bowtieHypergraph, Finset.mem_insert, Finset.mem_singleton] at heH
    rcases heH with he012 | he234
    · have h0 : (0 : Fin 5) ∈ e'.map (Function.Embedding.subtype _) := he012 ▸ by decide
      rcases Finset.mem_map.mp h0 with ⟨w, _, hw0⟩
      rw [Function.Embedding.coe_subtype] at hw0
      exact hnot w (by rw [hw0]; decide)
    · have h2 : (2 : Fin 5) ∈ e'.map (Function.Embedding.subtype _) := he234 ▸ by decide
      rcases Finset.mem_map.mp h2 with ⟨w, _, hw2⟩
      rw [Function.Embedding.coe_subtype] at hw2
      exact hnot w (by rw [hw2]; decide)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro e' he'
    have hne : (e'.map (Function.Embedding.subtype _)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_map, (induceSubtype _ _).edge_card e' he']
      omega
    rcases hne with ⟨x, hx⟩
    rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩
    have hmem : ∀ u : Fin 5, u ∈ closedNeighborhood bowtieHypergraph 2 := fun u ↦ by
      rw [closedNeighborhood_bowtieHypergraph_two]
      exact Finset.mem_univ u
    exact (Finset.mem_sdiff.mp w.2).2 (hmem w.1)

private lemma isStronglyIndep_bowtieHypergraph_iff {S : Finset (Fin 5)} :
    IsStronglyIndep bowtieHypergraph S ↔
      #( ({0, 1, 2} : Finset (Fin 5)) ∩ S ) ≤ 1 ∧
        #( ({2, 3, 4} : Finset (Fin 5)) ∩ S ) ≤ 1 := by
  rw [isStronglyIndep_iff_card_inter, edges_bowtieHypergraph]
  simp

/-- `{0, 3}` is a maximal strongly independent set of `bowtieHypergraph`. -/
theorem isMaximalStronglyIndep_bowtieHypergraph_pair :
    IsMaximalStronglyIndep bowtieHypergraph ({0, 3} : Finset (Fin 5)) := by
  rw [isMaximalStronglyIndep_iff_insert, isStronglyIndep_bowtieHypergraph_iff]
  refine ⟨by decide, fun v hv hsi ↦ ?_⟩
  rw [isStronglyIndep_bowtieHypergraph_iff] at hsi
  fin_cases v <;> simp at hv <;> exact absurd hsi (by decide)

/-- Restricting the maximal strongly independent set `{0, 3}` of `bowtieHypergraph` to
`Finset.univ \ closedNeighborhood bowtieHypergraph 0 = {3, 4}` is **not** maximal strongly
independent in the induced `3`-uniform subhypergraph, refuting the neighborhood-deletion maximality
claim in the source paper. -/
theorem not_isMaximalStronglyIndep_induceSubtype_bowtieHypergraph :
    ¬ IsMaximalStronglyIndep
      (induceSubtype bowtieHypergraph (Finset.univ \ closedNeighborhood bowtieHypergraph 0))
      (({0, 3} : Finset (Fin 5)).preimage Subtype.val Subtype.val_injective.injOn) := by
  intro hmax
  have hemp : induceSubtype bowtieHypergraph
      (Finset.univ \ closedNeighborhood bowtieHypergraph 0) = UniformHypergraph.empty 3 _ :=
    UniformHypergraph.ext
      ((induceSubtype_bowtieHypergraph_edges_empty (by decide)).trans
        UniformHypergraph.edges_empty.symm)
  rw [hemp, isMaximalStronglyIndep_iff] at hmax
  have huniv : IsStronglyIndep
      (UniformHypergraph.empty 3
        {w : Fin 5 // w ∈ Finset.univ \ closedNeighborhood bowtieHypergraph 0})
      Finset.univ := by
    rw [isStronglyIndep_iff_isATransversal]
    exact isATransversal_empty_hypergraph 3 _ _ _
  have heq := hmax.2 huniv (Finset.subset_univ _)
  have hmem4 : (⟨4, by
      rw [Finset.mem_sdiff, closedNeighborhood_bowtieHypergraph_zero]
      exact ⟨Finset.mem_univ 4, by decide⟩⟩ :
      {w : Fin 5 // w ∈ Finset.univ \ closedNeighborhood bowtieHypergraph 0}) ∈
      (({0, 3} : Finset (Fin 5)).preimage Subtype.val Subtype.val_injective.injOn) := by
    rw [heq]
    exact Finset.mem_univ _
  rw [Finset.mem_preimage] at hmem4
  exact absurd hmem4 (by decide)

private lemma bowtie_not_both {S : Finset (Fin 5)} (hS : IsStronglyIndep bowtieHypergraph S)
    {a b : Fin 5} (hab : a ≠ b) (he : ∃ e ∈ bowtieHypergraph.edges, a ∈ e ∧ b ∈ e)
    (ha : a ∈ S) : b ∉ S := fun hb ↦ by
  rcases he with ⟨e, heH, hae, hbe⟩
  exact (isStronglyIndep_iff_forall_pair.mp hS) a ha b hb hab e heH ⟨hae, hbe⟩

private lemma msisFinsets_bowtieHypergraph :
    msisFinsets bowtieHypergraph =
      {({2} : Finset (Fin 5)), {0, 3}, {0, 4}, {1, 3}, {1, 4}} := by
  ext S
  rw [mem_msisFinsets_iff, isMaximalStronglyIndep_iff_insert]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hS, hmax⟩
    have hcard := isStronglyIndep_bowtieHypergraph_iff.mp hS
    by_cases h2 : (2 : Fin 5) ∈ S
    · left
      have h0 : (0 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
        ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h2
      have h1 : (1 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
        ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h2
      have h3 : (3 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
        ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h2
      have h4 : (4 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
        ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h2
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun x hx ↦ by
        fin_cases x
        · exact absurd hx h0
        · exact absurd hx h1
        · rfl
        · exact absurd hx h3
        · exact absurd hx h4⟩
    · have h01 : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S := by
        by_contra hno
        push Not at hno
        refine hmax 0 hno.1 (isStronglyIndep_bowtieHypergraph_iff.mpr ⟨?_, ?_⟩)
        · have heq : ({0, 1, 2} : Finset (Fin 5)) ∩ insert 0 S = {0} := by
            ext y; fin_cases y <;> simp [hno.1, hno.2, h2]
          rw [heq]; decide
        · have heq : ({2, 3, 4} : Finset (Fin 5)) ∩ insert 0 S = {2, 3, 4} ∩ S := by
            ext y; fin_cases y <;> simp
          rw [heq]; exact hcard.2
      have h34 : (3 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S := by
        by_contra hno
        push Not at hno
        refine hmax 3 hno.1 (isStronglyIndep_bowtieHypergraph_iff.mpr ⟨?_, ?_⟩)
        · have heq : ({0, 1, 2} : Finset (Fin 5)) ∩ insert 3 S = {0, 1, 2} ∩ S := by
            ext y; fin_cases y <;> simp
          rw [heq]; exact hcard.1
        · have heq : ({2, 3, 4} : Finset (Fin 5)) ∩ insert 3 S = {3} := by
            ext y; fin_cases y <;> simp [hno.1, hno.2, h2]
          rw [heq]; decide
      have hpair : ∀ {a b a' b' : Fin 5}, a ∈ S → b ∈ S → a' ∉ S → b' ∉ S →
          (2 : Fin 5) ∉ S → (∀ x : Fin 5, x = a ∨ x = b ∨ x = a' ∨ x = b' ∨ x = 2) →
          S = {a, b} := by
        intro a b a' b' ha hb ha' hb' h2' hc
        refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rcases hc x with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hx ha'
          · exact absurd hx hb'
          · exact absurd hx h2'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      rcases h01 with h0 | h1 <;> rcases h34 with h3 | h4
      · have h1n : (1 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h0
        have h4n : (4 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h3
        right; left
        exact hpair h0 h3 h1n h4n h2 (fun x ↦ by fin_cases x <;> decide)
      · have h1n : (1 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h0
        have h3n : (3 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h4
        right; right; left
        exact hpair h0 h4 h1n h3n h2 (fun x ↦ by fin_cases x <;> decide)
      · have h0n : (0 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h1
        have h4n : (4 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h3
        right; right; right; left
        exact hpair h1 h3 h0n h4n h2 (fun x ↦ by fin_cases x <;> decide)
      · have h0n : (0 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({0, 1, 2} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h1
        have h3n : (3 : Fin 5) ∉ S := bowtie_not_both hS (by decide)
          ⟨({2, 3, 4} : Finset (Fin 5)), by simp [edges_bowtieHypergraph], by decide⟩ h4
        right; right; right; right
        exact hpair h1 h4 h0n h3n h2 (fun x ↦ by fin_cases x <;> decide)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [isStronglyIndep_bowtieHypergraph_iff]
      refine ⟨by decide, fun v hv hsi ↦ ?_⟩
      rw [isStronglyIndep_bowtieHypergraph_iff] at hsi
      fin_cases v <;> simp at hv <;> exact absurd hsi (by decide)
    · exact isMaximalStronglyIndep_iff_insert.mp isMaximalStronglyIndep_bowtieHypergraph_pair
    · rw [isStronglyIndep_bowtieHypergraph_iff]
      refine ⟨by decide, fun v hv hsi ↦ ?_⟩
      rw [isStronglyIndep_bowtieHypergraph_iff] at hsi
      fin_cases v <;> simp at hv <;> exact absurd hsi (by decide)
    · rw [isStronglyIndep_bowtieHypergraph_iff]
      refine ⟨by decide, fun v hv hsi ↦ ?_⟩
      rw [isStronglyIndep_bowtieHypergraph_iff] at hsi
      fin_cases v <;> simp at hv <;> exact absurd hsi (by decide)
    · rw [isStronglyIndep_bowtieHypergraph_iff]
      refine ⟨by decide, fun v hv hsi ↦ ?_⟩
      rw [isStronglyIndep_bowtieHypergraph_iff] at hsi
      fin_cases v <;> simp at hv <;> exact absurd hsi (by decide)

/-- `bowtieHypergraph` has exactly `5` maximal strongly independent sets. -/
theorem msisCount_bowtieHypergraph_eq_five : msisCount bowtieHypergraph = 5 := by
  rw [msisCount_def, msisFinsets_bowtieHypergraph]
  decide

/-- Summing `msisCount (induceSubtype bowtieHypergraph (univ \ N[v]))` over `v ∈ N[0]` yields
`3`. -/
theorem sum_msisCount_induceSubtype_bowtieHypergraph_eq_three :
    ∑ v ∈ closedNeighborhood bowtieHypergraph 0,
      msisCount (induceSubtype bowtieHypergraph
        (Finset.univ \ closedNeighborhood bowtieHypergraph v)) = 3 := by
  rw [closedNeighborhood_bowtieHypergraph_zero]
  have hterm : ∀ v ∈ ({0, 1, 2} : Finset (Fin 5)),
      msisCount (induceSubtype bowtieHypergraph
        (Finset.univ \ closedNeighborhood bowtieHypergraph v)) = 1 := fun v hv ↦ by
    have hemp : induceSubtype bowtieHypergraph
        (Finset.univ \ closedNeighborhood bowtieHypergraph v) = UniformHypergraph.empty 3 _ :=
      UniformHypergraph.ext
        ((induceSubtype_bowtieHypergraph_edges_empty hv).trans UniformHypergraph.edges_empty.symm)
    rw [hemp, msisCount_empty_hypergraph]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  decide

/-- The hypergraph neighborhood-deletion inequality stated in the proof of the `3`-uniform
Moon–Moser bound in the source paper fails for `bowtieHypergraph` at `x = 0` (`5 ≰ 3`). -/
theorem not_msisCount_le_sum_closedNeighborhood :
    ¬ ∀ {V : Type} [DecidableEq V] [Fintype V] (H : UniformHypergraph 3 V) (x : V),
      msisCount H ≤ ∑ v ∈ closedNeighborhood H x,
        msisCount (induceSubtype H (Finset.univ \ closedNeighborhood H v)) := by
  intro h
  have hbad := h bowtieHypergraph 0
  rw [msisCount_bowtieHypergraph_eq_five,
    sum_msisCount_induceSubtype_bowtieHypergraph_eq_three] at hbad
  omega

end BowtieCounterexample

/-! ### 3. General Graph Moon–Moser Upper Bound (Internal Helper) -/

section GraphMoonMoser

private lemma moonMoserBound_zero : moonMoserBound 0 = 1 := by
  rw [moonMoserBound_of_mod_eq_zero (by omega)]; norm_num

private lemma moonMoserBound_one : moonMoserBound 1 = 4 / 3 := by
  rw [moonMoserBound_of_mod_eq_one (by omega)]; norm_num

private lemma moonMoserBound_two : moonMoserBound 2 = 2 := by
  rw [moonMoserBound_of_mod_eq_two (by omega)]; norm_num

private lemma moonMoserBound_three : moonMoserBound 3 = 3 := by
  rw [moonMoserBound_of_mod_eq_zero (by omega)]; norm_num

private lemma moonMoserBound_four : moonMoserBound 4 = 4 := by
  rw [moonMoserBound_of_mod_eq_one (by omega)]; norm_num

private lemma moonMoserBound_five : moonMoserBound 5 = 6 := by
  rw [moonMoserBound_of_mod_eq_two (by omega)]; norm_num

private lemma moonMoserBound_add_three (n : ℕ) :
    moonMoserBound (n + 3) = 3 * moonMoserBound n := by
  have hdiv : (n + 3) / 3 = n / 3 + 1 := Nat.add_div_right n (by omega)
  have hmod : (n + 3) % 3 = n % 3 := Nat.add_mod_right n 3
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · rw [moonMoserBound_of_mod_eq_zero (hmod.trans h0), moonMoserBound_of_mod_eq_zero h0, hdiv,
      pow_succ']
  · rw [moonMoserBound_of_mod_eq_one (hmod.trans h1), moonMoserBound_of_mod_eq_one h1]
    have hexp : (((n + 3 : ℕ) : ℤ) / 3 - 1) = ((n : ℤ) / 3 - 1) + 1 := by omega
    rw [hexp, zpow_add_one₀ (by norm_num)]; ring
  · rw [moonMoserBound_of_mod_eq_two (hmod.trans h2), moonMoserBound_of_mod_eq_two h2, hdiv,
      pow_succ']; ring

private lemma moonMoserBound_mono : Monotone moonMoserBound := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [moonMoserBound_zero, moonMoserBound_one]; linarith
    | 1 => rw [moonMoserBound_one, moonMoserBound_two]; linarith
    | 2 => rw [moonMoserBound_two, moonMoserBound_three]; linarith
    | k + 3 =>
      rw [moonMoserBound_add_three k, show k + 3 + 1 = (k + 1) + 3 by omega,
        moonMoserBound_add_three (k + 1)]
      exact mul_le_mul_of_nonneg_left (ih k (by omega)) (by norm_num)

private lemma two_mul_moonMoserBound_sub_two_le {n : ℕ} (hn : 2 ≤ n) :
    2 * moonMoserBound (n - 2) ≤ moonMoserBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn5
    · rw [moonMoserBound_zero, moonMoserBound_two]; norm_num
    · rw [moonMoserBound_one, moonMoserBound_three]; norm_num
    · rw [moonMoserBound_two, moonMoserBound_four]; norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn5
      rw [show k + 5 - 2 = (k + 2 - 2) + 3 by omega, moonMoserBound_add_three (k + 2 - 2),
        show k + 5 = (k + 2) + 3 by omega, moonMoserBound_add_three (k + 2)]
      linarith [ih (k + 2) (by omega) (by omega)]

private lemma four_mul_moonMoserBound_sub_four_le {n : ℕ} (hn : 4 ≤ n) :
    4 * moonMoserBound (n - 4) ≤ moonMoserBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | hn7
    · rw [moonMoserBound_zero, moonMoserBound_four]; norm_num
    · rw [moonMoserBound_one, moonMoserBound_five]; norm_num
    · rw [moonMoserBound_two, show (6 : ℕ) = 3 + 3 by rfl, moonMoserBound_add_three,
        moonMoserBound_three]; norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn7
      rw [show k + 7 - 4 = (k + 4 - 4) + 3 by omega, moonMoserBound_add_three (k + 4 - 4),
        show k + 7 = (k + 4) + 3 by omega, moonMoserBound_add_three (k + 4)]
      linarith [ih (k + 4) (by omega) (by omega)]

private lemma mul_moonMoserBound_sub_le {d n : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (d : ℝ) * moonMoserBound (n - d) ≤ moonMoserBound n := by
  induction d using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with
      rfl | rfl | rfl | rfl | hd5
    · simpa using moonMoserBound_mono (by omega : n - 1 ≤ n)
    · simpa using two_mul_moonMoserBound_sub_two_le (by omega)
    · have h3 : 3 * moonMoserBound (n - 3) = moonMoserBound n := by
        rw [← moonMoserBound_add_three (n - 3), Nat.sub_add_cancel hdn]
      simpa using h3.le
    · simpa using four_mul_moonMoserBound_sub_four_le (by omega)
    · have hexp : n - (d - 3) = n - d + 3 := by omega
      have hstep : (d : ℝ) * moonMoserBound (n - d) ≤
          ((d - 3 : ℕ) : ℝ) * moonMoserBound (n - (d - 3)) := by
        rw [hexp, moonMoserBound_add_three]
        have hdle : (d : ℝ) ≤ 3 * ((d - 3 : ℕ) : ℝ) := by
          have : d ≤ 3 * (d - 3) := by omega
          exact_mod_cast this
        calc
          (d : ℝ) * moonMoserBound (n - d) ≤
              (3 * ((d - 3 : ℕ) : ℝ)) * moonMoserBound (n - d) :=
            mul_le_mul_of_nonneg_right hdle (moonMoserBound_pos (n - d)).le
          _ = ((d - 3 : ℕ) : ℝ) * (3 * moonMoserBound (n - d)) := by ring
      exact hstep.trans (ih (d - 3) (by omega) (by omega) (by omega))

private lemma misCount_le_sum_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    G.misCount ≤ ∑ v ∈ G.closedNeighborFinset x,
      (G.induce (G.closedNeighborSet v)ᶜ).misCount := by
  classical
  have hcov : G.maximalIndepFinsets ⊆
      (G.closedNeighborFinset x).biUnion fun v ↦ G.maximalIndepFinsets.filter (v ∈ ·) := by
    intro S hS
    have hSmax := (G.mem_maximalIndepFinsets_iff S).mp hS
    by_cases hxS : x ∈ S
    · exact Finset.mem_biUnion.mpr ⟨x, G.self_mem_closedNeighborFinset x,
        Finset.mem_filter.mpr ⟨hS, hxS⟩⟩
    · rw [SimpleGraph.isMaximalIndepSet_iff] at hSmax
      have hnotind : ¬ G.IsIndepSet (insert x (S : Set V)) := fun hins ↦
        hxS (hSmax.2 (insert x (S : Set V)) hins (Set.subset_insert x _) (Set.mem_insert x _))
      have hex : ∃ v ∈ S, G.Adj x v := by
        by_contra hno
        push Not at hno
        apply hnotind
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab
        · exact hno b hb
        · exact fun hba ↦ hno a ha hba.symm
        · exact hSmax.1 ha hb hab
      obtain ⟨v, hvS, hxv⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨v, (G.mem_closedNeighborFinset x v).mpr (Or.inr hxv),
        Finset.mem_filter.mpr ⟨hS, hvS⟩⟩
  rw [G.misCount_def]
  calc
    #G.maximalIndepFinsets ≤
        #((G.closedNeighborFinset x).biUnion fun v ↦ G.maximalIndepFinsets.filter (v ∈ ·)) :=
      Finset.card_le_card hcov
    _ ≤ ∑ v ∈ G.closedNeighborFinset x, #(G.maximalIndepFinsets.filter (v ∈ ·)) :=
      Finset.card_biUnion_le
    _ = ∑ v ∈ G.closedNeighborFinset x, (G.induce (G.closedNeighborSet v)ᶜ).misCount := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [G.card_filter_mem_maximalIndepFinsets v]

private lemma misCount_le_moonMoserBound_of_card (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (G : SimpleGraph W),
      Fintype.card W = n → (G.misCount : ℝ) ≤ moonMoserBound n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hW
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
      rw [G.misCount_of_isEmpty, Nat.cast_one, moonMoserBound_zero]
    · have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x, _, hxmin⟩ := Finset.exists_min_image Finset.univ
        (fun v : W ↦ #(G.closedNeighborFinset v)) Finset.univ_nonempty
      let d := #(G.closedNeighborFinset x)
      have hd1 : 1 ≤ d := Finset.card_pos.mpr ⟨x, G.self_mem_closedNeighborFinset x⟩
      have hdn : d ≤ n := hW ▸ Finset.card_le_univ _
      have hsum := misCount_le_sum_closedNeighborFinset G x
      have hterm : ∀ v ∈ G.closedNeighborFinset x,
          ((G.induce (G.closedNeighborSet v)ᶜ).misCount : ℝ) ≤ moonMoserBound (n - d) := by
        intro v _
        have : Fintype ↥(G.closedNeighborSet v)ᶜ := Fintype.ofFinite _
        have hcardv : Fintype.card ↥(G.closedNeighborSet v)ᶜ =
            n - #(G.closedNeighborFinset v) := by
          rw [Fintype.card_of_subtype (Finset.univ \ G.closedNeighborFinset v)
              (fun u ↦ by simp),
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW]
        have h1v : 1 ≤ #(G.closedNeighborFinset v) :=
          Finset.card_pos.mpr ⟨v, G.self_mem_closedNeighborFinset v⟩
        have hlt : Fintype.card ↥(G.closedNeighborSet v)ᶜ < n := by omega
        have hle := ih _ hlt (G.induce (G.closedNeighborSet v)ᶜ) rfl
        have hdle : d ≤ #(G.closedNeighborFinset v) := hxmin v (Finset.mem_univ v)
        exact hle.trans (moonMoserBound_mono (by omega))
      calc
        (G.misCount : ℝ) ≤ ∑ v ∈ G.closedNeighborFinset x,
            ((G.induce (G.closedNeighborSet v)ᶜ).misCount : ℝ) := by
          exact_mod_cast hsum
        _ ≤ ∑ _v ∈ G.closedNeighborFinset x, moonMoserBound (n - d) :=
          Finset.sum_le_sum hterm
        _ = (d : ℝ) * moonMoserBound (n - d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ moonMoserBound n := mul_moonMoserBound_sub_le hd1 hdn

private lemma misCount_le_moonMoserBound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.misCount : ℝ) ≤ moonMoserBound (Fintype.card V) :=
  misCount_le_moonMoserBound_of_card (Fintype.card V) G rfl

end GraphMoonMoser

/-! ### 4. Properties of `msisBound` -/

section MsisBoundProperties

/-- Evaluation `msisBound 0 = 1`. -/
@[simp] theorem msisBound_zero : msisBound 0 = 1 := by
  rw [msisBound_of_mod_eq_zero (by omega)]; norm_num

/-- Evaluation `msisBound 1 = 4 / 3`. -/
@[simp] theorem msisBound_one : msisBound 1 = 4 / 3 := by
  rw [msisBound_of_mod_eq_one (by omega)]
  have hneg : (((1 : ℕ) : ℝ) - 4) / 3 = (-1 : ℤ) := by norm_num
  rw [hneg, Real.rpow_intCast]; norm_num

/-- Evaluation `msisBound 2 = 16 / 9`. -/
@[simp] theorem msisBound_two : msisBound 2 = 16 / 9 := by
  rw [msisBound_of_mod_eq_two (by omega)]
  have hneg : (((2 : ℕ) : ℝ) - 8) / 3 = (-2 : ℤ) := by norm_num
  rw [hneg, Real.rpow_intCast]; norm_num

/-- Evaluation `msisBound 3 = 3`. -/
@[simp] theorem msisBound_three : msisBound 3 = 3 := by
  rw [msisBound_add_three 0, msisBound_zero]; norm_num

/-- Evaluation `msisBound 4 = 4`. -/
@[simp] theorem msisBound_four : msisBound 4 = 4 := by
  rw [msisBound_add_three 1, msisBound_one]; norm_num

/-- Evaluation `msisBound 5 = 16 / 3`. -/
@[simp] theorem msisBound_five : msisBound 5 = 16 / 3 := by
  rw [msisBound_add_three 2, msisBound_two]; norm_num

/-- `msisBound` is monotone non-decreasing on `ℕ`. -/
theorem msisBound_mono : Monotone msisBound := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [msisBound_zero, msisBound_one]; linarith
    | 1 => rw [msisBound_one, msisBound_two]; linarith
    | 2 => rw [msisBound_two, msisBound_three]; linarith
    | k + 3 =>
      rw [msisBound_add_three k, show k + 3 + 1 = (k + 1) + 3 by omega,
        msisBound_add_three (k + 1)]
      exact mul_le_mul_of_nonneg_left (ih k (by omega)) (by norm_num)

/-- Periodicity identity `3 * msisBound (n - 3) = msisBound n` for `3 ≤ n`. -/
theorem three_mul_msisBound_sub_three {n : ℕ} (hn : 3 ≤ n) :
    3 * msisBound (n - 3) = msisBound n := by
  rw [← msisBound_add_three (n - 3), Nat.sub_add_cancel hn]

/-- Branching inequality `4 * msisBound (n - 4) ≤ msisBound n` for `4 ≤ n`. -/
theorem four_mul_msisBound_sub_four_le {n : ℕ} (hn : 4 ≤ n) :
    4 * msisBound (n - 4) ≤ msisBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | hn7
    · rw [msisBound_zero, msisBound_four]; norm_num
    · rw [msisBound_one, msisBound_five]; norm_num
    · rw [msisBound_two, show msisBound 6 = msisBound (3 + 3) by rfl, msisBound_add_three,
        msisBound_three]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn7
      rw [show k + 7 - 4 = (k + 4 - 4) + 3 by omega, msisBound_add_three (k + 4 - 4),
        show k + 7 = (k + 4) + 3 by omega, msisBound_add_three (k + 4)]
      linarith [ih (k + 4) (by omega) (by omega)]

/-- Branching inequality `5 * msisBound (n - 5) ≤ msisBound n` for `5 ≤ n`. -/
theorem five_mul_msisBound_sub_five_le {n : ℕ} (hn : 5 ≤ n) :
    5 * msisBound (n - 5) ≤ msisBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with rfl | rfl | rfl | hn8
    · rw [msisBound_zero, msisBound_five]; norm_num
    · rw [msisBound_one, show msisBound 6 = msisBound (3 + 3) by rfl, msisBound_add_three,
        msisBound_three]
      norm_num
    · rw [msisBound_two, show msisBound 7 = msisBound (4 + 3) by rfl, msisBound_add_three,
        msisBound_four]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn8
      rw [show k + 8 - 5 = (k + 5 - 5) + 3 by omega, msisBound_add_three (k + 5 - 5),
        show k + 8 = (k + 5) + 3 by omega, msisBound_add_three (k + 5)]
      linarith [ih (k + 5) (by omega) (by omega)]

/-- Strict step reduction `d * msisBound (n - d) < (d - 3) * msisBound (n - (d - 3))` for
`5 ≤ d ≤ n`. -/
theorem mul_msisBound_sub_lt {d n : ℕ} (hd : 5 ≤ d) (hdn : d ≤ n) :
    (d : ℝ) * msisBound (n - d) < ((d - 3 : ℕ) : ℝ) * msisBound (n - (d - 3)) := by
  rw [show n - (d - 3) = n - d + 3 by omega, msisBound_add_three]
  have hdlt : (d : ℝ) < 3 * ((d - 3 : ℕ) : ℝ) := by
    have : d < 3 * (d - 3) := by omega
    exact_mod_cast this
  calc
    (d : ℝ) * msisBound (n - d) < (3 * ((d - 3 : ℕ) : ℝ)) * msisBound (n - d) :=
      mul_lt_mul_of_pos_right hdlt (msisBound_pos (n - d))
    _ = ((d - 3 : ℕ) : ℝ) * (3 * msisBound (n - d)) := by ring

/-- Key degree-branching inequality: for every `d ≥ 1` with `d ≠ 2` and `d ≤ n`,
`(d : ℝ) * msisBound (n - d) ≤ msisBound n`. -/
theorem mul_msisBound_sub_le {d n : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2) (hdn : d ≤ n) :
    (d : ℝ) * msisBound (n - d) ≤ msisBound n := by
  induction d using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    rcases (show d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d by omega) with
      rfl | rfl | rfl | rfl | hd6
    · simpa using msisBound_mono (by omega : n - 1 ≤ n)
    · simpa using (three_mul_msisBound_sub_three (by omega)).le
    · simpa using four_mul_msisBound_sub_four_le (by omega)
    · simpa using five_mul_msisBound_sub_five_le (by omega)
    · exact (mul_msisBound_sub_lt (by omega) hdn).le.trans
        (ih (d - 3) (by omega) (by omega) (by omega) (by omega))

private lemma moonMoserBound_eq_msisBound_of_mod_ne_two {n : ℕ} (hn : n % 3 ≠ 2) :
    moonMoserBound n = msisBound n := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with h0 | h1
  · rw [moonMoserBound_of_mod_eq_zero h0, msisBound_of_mod_eq_zero_natPow h0]
  · rw [moonMoserBound_of_mod_eq_one h1, msisBound_of_mod_eq_one h1]
    let q := n / 3
    have hm : n = 3 * q + 1 := by omega
    have hq : (n : ℤ) / 3 - 1 = (q : ℤ) - 1 := by omega
    have hr : (((n : ℝ) - 4) / 3) = (((q : ℤ) - 1 : ℤ) : ℝ) := by
      rw [hm]; push_cast; ring
    rw [hq, hr, Real.rpow_intCast]

private lemma moonMoserBound_le_nine_div_eight_mul_msisBound (n : ℕ) :
    moonMoserBound n ≤ (9 / 8 : ℝ) * msisBound n := by
  by_cases hn : n % 3 = 2
  · rw [moonMoserBound_of_mod_eq_two hn, msisBound_of_mod_eq_two hn]
    have hexp : ((n / 3 : ℕ) : ℝ) = (((n : ℝ) - 8) / 3) + 2 := by
      have hm : n = 3 * (n / 3) + 2 := by omega
      conv_rhs => rw [hm]
      push_cast; ring
    have hrpow : (0 : ℝ) < (3 : ℝ) ^ (((n : ℝ) - 8) / 3) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [← Real.rpow_natCast 3 (n / 3), hexp, Real.rpow_add (by norm_num), Real.rpow_two]
    norm_num
    linarith
  · rw [moonMoserBound_eq_msisBound_of_mod_ne_two hn]
    linarith [msisBound_pos n]

private lemma two_mul_moonMoserBound_sub_three_add_moonMoserBound_sub_four {n : ℕ}
    (hn5 : 5 ≤ n) (hnmod : n % 3 = 2) :
    2 * moonMoserBound (n - 3) + moonMoserBound (n - 4) = msisBound n := by
  have hm3 : (n - 3) % 3 = 2 := by omega
  have hm4 : (n - 4) % 3 = 1 := by omega
  rw [moonMoserBound_of_mod_eq_two hm3, moonMoserBound_eq_msisBound_of_mod_ne_two (by omega),
    msisBound_of_mod_eq_one hm4, msisBound_of_mod_eq_two hnmod]
  have h1 : (((n - 3) / 3 : ℕ) : ℝ) = (((n : ℝ) - 8) / 3) + 1 := by
    have hm : n = 3 * ((n - 3) / 3) + 5 := by omega
    conv_rhs => rw [hm]
    push_cast; ring
  have h2 : (((n - 4 : ℕ) : ℝ) - 4) / 3 = ((n : ℝ) - 8) / 3 := by
    have hsub : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
      have : (4 : ℕ) ≤ n := by omega
      exact Nat.cast_sub this
    rw [hsub]; ring
  rw [← Real.rpow_natCast 3 ((n - 3) / 3), h1, Real.rpow_add_one (by norm_num), h2]
  ring

private lemma mul_moonMoserBound_sub_le_msisBound {d n : ℕ} (hn5 : 5 ≤ n) (hnmod : n % 3 = 2)
    (hd4 : 4 ≤ d) (hdn : d ≤ n) :
    (d : ℝ) * moonMoserBound (n - d) ≤ msisBound n := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases (show d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ 9 ≤ d by omega) with
      rfl | rfl | rfl | rfl | rfl | hd9
    · have hne : (n - 4) % 3 ≠ 2 := by omega
      rw [moonMoserBound_eq_msisBound_of_mod_ne_two hne]
      exact four_mul_msisBound_sub_four_le (by omega)
    · have hne : (n - 5) % 3 ≠ 2 := by omega
      rw [moonMoserBound_eq_msisBound_of_mod_ne_two hne]
      exact five_mul_msisBound_sub_five_le (by omega)
    · have h9 : 9 * msisBound (n - 6) = msisBound n := by
        have h3 := three_mul_msisBound_sub_three (n := n - 3) (by omega)
        rw [show n - 3 - 3 = n - 6 by omega] at h3
        linarith [three_mul_msisBound_sub_three (n := n) (by omega)]
      have hm := moonMoserBound_le_nine_div_eight_mul_msisBound (n - 6)
      push_cast; linarith [msisBound_pos (n - 6)]
    · have h12 : 12 * msisBound (n - 7) ≤ msisBound n := by
        have h3 := three_mul_msisBound_sub_three (n := n - 4) (by omega)
        rw [show n - 4 - 3 = n - 7 by omega] at h3
        linarith [four_mul_msisBound_sub_four_le (n := n) (by omega)]
      have hm := moonMoserBound_le_nine_div_eight_mul_msisBound (n - 7)
      push_cast; linarith [msisBound_pos (n - 7)]
    · have h15 : 15 * msisBound (n - 8) ≤ msisBound n := by
        have h3 := three_mul_msisBound_sub_three (n := n - 5) (by omega)
        rw [show n - 5 - 3 = n - 8 by omega] at h3
        linarith [five_mul_msisBound_sub_five_le (n := n) (by omega)]
      have hm := moonMoserBound_le_nine_div_eight_mul_msisBound (n - 8)
      push_cast; linarith [msisBound_pos (n - 8)]
    · have hexp : n - (d - 3) = n - d + 3 := by omega
      have hstep : (d : ℝ) * moonMoserBound (n - d) ≤
          ((d - 3 : ℕ) : ℝ) * moonMoserBound (n - (d - 3)) := by
        rw [hexp, moonMoserBound_add_three]
        have hdle : (d : ℝ) ≤ 3 * ((d - 3 : ℕ) : ℝ) := by
          have : d ≤ 3 * (d - 3) := by omega
          exact_mod_cast this
        calc
          (d : ℝ) * moonMoserBound (n - d) ≤
              (3 * ((d - 3 : ℕ) : ℝ)) * moonMoserBound (n - d) :=
            mul_le_mul_of_nonneg_right hdle (moonMoserBound_pos (n - d)).le
          _ = ((d - 3 : ℕ) : ℝ) * (3 * moonMoserBound (n - d)) := by ring
      exact hstep.trans (ih (d - 3) (by omega) (by omega) (by omega))

end MsisBoundProperties

/-! ### 5. Main Upper Bound, Attainment for `n ≥ 6`, and Sharpness at `n = 5` -/

section MainTheorem

private lemma msisCount_eq_three_mul_induceSubtype_of_isolated_edge {V : Type*}
    [DecidableEq V] [Fintype V] (H : UniformHypergraph 3 V) {e : Finset V}
    (he : e ∈ H.edges) (hiso : ∀ w ∈ e, #(closedNeighborhood H w) = 3) :
    msisCount H = 3 * msisCount (induceSubtype H (Finset.univ \ e)) := by
  classical
  have he3 : #e = 3 := H.edge_card e he
  have hdisj : ∀ e' ∈ H.edges, e' ≠ e → e' ⊆ Finset.univ \ e := by
    intro e' he' hne x hx'
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxe ↦ ?_⟩
    have hsub : e' ⊆ closedNeighborhood H x := subset_closedNeighborhood_of_mem_edges he' hx'
    have hsub2 : e ⊆ closedNeighborhood H x := subset_closedNeighborhood_of_mem_edges he hxe
    have heq : e = closedNeighborhood H x :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [he3, hiso x hxe])
    rw [← heq] at hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [H.edge_card e' he', he3]))
  let φe : Fin 3 ≃ {w : V // w ∈ e} :=
    (finCongr (by rw [Fintype.card_coe, he3] : 3 = Fintype.card {w : V // w ∈ e})).trans
      (Fintype.equivFin {w : V // w ∈ e}).symm
  let hincomp : {w : V // w ∈ Finset.univ \ e} ≃ {w : V // w ∉ e} :=
    Equiv.subtypeEquivRight fun w ↦ by simp
  let φ : Fin 3 ⊕ {w : V // w ∈ Finset.univ \ e} ≃ V :=
    (Equiv.sumCongr φe hincomp).trans (Equiv.sumCompl (· ∈ e))
  have hφ_inl : ∀ i : Fin 3, φ (Sum.inl i) = (φe i).1 := fun i ↦ rfl
  have hφ_inr : ∀ w : {w : V // w ∈ Finset.univ \ e}, φ (Sum.inr w) = w.1 := fun w ↦ by
    simp [φ, hincomp]
  have hmap_symm : ∀ (s : Finset (Fin 3 ⊕ {w : V // w ∈ Finset.univ \ e})) (f : Finset V),
      s = f.map φ.symm.toEmbedding ↔ s.map φ.toEmbedding = f := fun s f ↦ by
    constructor
    · intro h
      rw [h, Finset.map_map]
      ext x
      simp
    · intro h
      rw [← h, Finset.map_map]
      ext y
      simp
  have hmap :
      (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 3))
        (induceSubtype H (Finset.univ \ e))).mapEquiv φ = H := by
    ext f
    rw [UniformHypergraph.mem_mapEquiv_edges_iff, mem_disjSumHypergraph_edges_iff]
    have huniv_map :
        (Finset.univ : Finset (Fin 3)).map (Function.Embedding.inl.trans φ.toEmbedding) = e := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.inl_apply, true_and, hφ_inl]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φe i).2, fun hx ↦ ⟨φe.symm ⟨x, hx⟩, by simp⟩⟩
    constructor
    · rintro (⟨e₁, he₁, hfe⟩ | ⟨e₂, he₂, hfe⟩)
      · rw [UniformHypergraph.mem_edges_complete] at he₁
        have he1univ : e₁ = Finset.univ := Finset.eq_univ_of_card e₁ (by simpa using he₁)
        have hfe' := (hmap_symm (e₁.map Function.Embedding.inl) f).mp hfe
        have he_eq : f = e := by rw [← hfe', he1univ, Finset.map_map, huniv_map]
        rwa [he_eq]
      · rw [mem_induceSubtype_edges_iff] at he₂
        have hfe' := (hmap_symm (e₂.map Function.Embedding.inr) f).mp hfe
        have he_eq : f = e₂.map (Function.Embedding.subtype _) := by
          rw [← hfe', Finset.map_map]
          ext x
          simp [hφ_inr]
        rwa [he_eq]
    · intro hfH
      by_cases hfe : f = e
      · subst hfe
        refine Or.inl ⟨Finset.univ, by simp, (hmap_symm _ _).mpr ?_⟩
        rw [Finset.map_map, huniv_map]
      · have hfsub := hdisj f hfH hfe
        refine Or.inr ⟨f.preimage Subtype.val Subtype.val_injective.injOn,
          mem_induceSubtype_edges_iff.mpr ?_, (hmap_symm _ _).mpr ?_⟩
        · rwa [map_subtype_preimage_eq hfsub]
        · rw [Finset.map_map]
          have hcomp : Function.Embedding.inr.trans φ.toEmbedding =
              Function.Embedding.subtype (· ∈ Finset.univ \ e) := by
            ext w
            exact hφ_inr w
          rw [hcomp]
          exact map_subtype_preimage_eq hfsub
  calc
    msisCount H = msisCount ((disjSumHypergraph (UniformHypergraph.complete 3 (Fin 3))
        (induceSubtype H (Finset.univ \ e))).mapEquiv φ) := by rw [hmap]
    _ = msisCount (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 3))
        (induceSubtype H (Finset.univ \ e))) := msisCount_mapEquiv φ _
    _ = msisCount (UniformHypergraph.complete 3 (Fin 3)) *
        msisCount (induceSubtype H (Finset.univ \ e)) := msisCount_disjSumHypergraph _ _
    _ = 3 * msisCount (induceSubtype H (Finset.univ \ e)) := by
      rw [msisCount_complete_three (by simp)]
      simp

private lemma msisCount_le_msisBound_of_card (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (H : UniformHypergraph 3 W),
      Fintype.card W = n → (msisCount H : ℝ) ≤ msisBound n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hW
    by_cases hn3 : n < 3
    · have hemp : H = UniformHypergraph.empty 3 W := by
        ext e
        rw [UniformHypergraph.edges_empty]
        refine ⟨fun he ↦ ?_, fun hfalse ↦ False.elim (Finset.notMem_empty e hfalse)⟩
        have hle : #e ≤ Fintype.card W := e.card_le_univ
        rw [H.edge_card e he, hW] at hle
        omega
      rw [hemp, msisCount_empty_hypergraph, Nat.cast_one]
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
      · rw [msisBound_zero]
      · rw [msisBound_one]; norm_num
      · rw [msisBound_two]; norm_num
    · by_cases hnmod : n % 3 = 2
      · have hn5 : 5 ≤ n := by omega
        have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨x, _, hxmin⟩ := Finset.exists_min_image Finset.univ
          (fun v : W ↦ #(closedNeighborhood H v)) Finset.univ_nonempty
        let d := #(closedNeighborhood H x)
        have hd1 : 1 ≤ d := one_le_card_closedNeighborhood H x
        have hd2 : d ≠ 2 := card_closedNeighborhood_ne_two H x
        have hdn : d ≤ n := hW ▸ Finset.card_le_univ _
        have hbound : ∀ v : W,
            (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) ≤
              moonMoserBound (n - #(closedNeighborhood H v)) := fun v ↦ by
          have : Fintype ↥(closedNeighborhood H v : Set W)ᶜ := Fintype.ofFinite _
          have hcardv : Fintype.card ↥(closedNeighborhood H v : Set W)ᶜ =
              n - #(closedNeighborhood H v) := by
            rw [Fintype.card_of_subtype (Finset.univ \ closedNeighborhood H v)
                (fun u ↦ by simp),
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW]
          exact hcardv ▸ misCount_le_moonMoserBound
            ((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ)
        rcases (show d = 1 ∨ d = 3 ∨ 4 ≤ d by omega) with hd_eq | hd_eq | hd4
        · have hsing : closedNeighborhood H x = {x} :=
            Finset.card_eq_one.mp hd_eq |>.elim fun y hy ↦ by
              have hx := self_mem_closedNeighborhood H x
              rw [hy, Finset.mem_singleton] at hx
              exact hy.trans (by simp [hx])
          have hsum := msisCount_le_sum_twoShadow_induce H x
          rw [hsing, Finset.sum_singleton] at hsum
          have hle : (msisCount H : ℝ) ≤ moonMoserBound (n - 1) := by
            have hx1 : #(closedNeighborhood H x) = 1 := hd_eq
            exact (Nat.cast_le.mpr hsum).trans (hx1 ▸ hbound x)
          have hmod1 : (n - 1) % 3 ≠ 2 := by omega
          rw [moonMoserBound_eq_msisBound_of_mod_ne_two hmod1] at hle
          exact hle.trans (msisBound_mono (by omega))
        · obtain ⟨e, he, _, he_eq⟩ :=
            exists_edge_eq_closedNeighborhood_of_card_eq_three hd_eq
          by_cases hiso : ∀ w ∈ e, #(closedNeighborhood H w) = 3
          · have hsplit := msisCount_eq_three_mul_induceSubtype_of_isolated_edge H he hiso
            have hcard_rem : @Fintype.card {w : W // w ∈ Finset.univ \ e}
                (Finset.Subtype.fintype _) = n - 3 := by
              rw [Fintype.card_coe (Finset.univ \ e), Finset.card_sdiff, Finset.inter_univ,
                Finset.card_univ, hW, H.edge_card e he]
            have hih := @ih (n - 3) (by omega) {w : W // w ∈ Finset.univ \ e}
              (Finset.Subtype.fintype _) (induceSubtype H (Finset.univ \ e)) hcard_rem
            calc
              (msisCount H : ℝ) = 3 * (msisCount (induceSubtype H (Finset.univ \ e)) : ℝ) := by
                exact_mod_cast hsplit
              _ ≤ 3 * msisBound (n - 3) := mul_le_mul_of_nonneg_left hih (by norm_num)
              _ = msisBound n := three_mul_msisBound_sub_three (by omega)
          · push Not at hiso
            obtain ⟨z, hze, hzne3⟩ := hiso
            have hzN : z ∈ closedNeighborhood H x := he_eq ▸ hze
            have hzge3 : 3 ≤ #(closedNeighborhood H z) := by
              have hle := hxmin z (Finset.mem_univ z)
              change d ≤ #(closedNeighborhood H z) at hle
              omega
            have hzge4 : 4 ≤ #(closedNeighborhood H z) := by omega
            have hsum := msisCount_le_sum_twoShadow_induce H x
            have hsum_cast : (msisCount H : ℝ) ≤ ∑ v ∈ closedNeighborhood H x,
                (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) := by
              exact_mod_cast hsum
            rw [← Finset.add_sum_erase (closedNeighborhood H x) _ hzN] at hsum_cast
            have herase_card : #((closedNeighborhood H x).erase z) = 2 := by
              rw [Finset.card_erase_of_mem hzN]; change d - 1 = 2; omega
            have hzterm : (((twoShadow H).induce
                (closedNeighborhood H z : Set W)ᶜ).misCount : ℝ) ≤
                moonMoserBound (n - 4) :=
              (hbound z).trans (moonMoserBound_mono (by omega))
            have hother : ∑ v ∈ (closedNeighborhood H x).erase z,
                (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) ≤
                2 * moonMoserBound (n - 3) := by
              calc
                ∑ v ∈ (closedNeighborhood H x).erase z,
                    (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) ≤
                    ∑ _v ∈ (closedNeighborhood H x).erase z, moonMoserBound (n - 3) := by
                  refine Finset.sum_le_sum fun v _ ↦ (hbound v).trans (moonMoserBound_mono ?_)
                  have hle := hxmin v (Finset.mem_univ v)
                  change d ≤ #(closedNeighborhood H v) at hle
                  omega
                _ = 2 * moonMoserBound (n - 3) := by
                  rw [Finset.sum_const, herase_card, nsmul_eq_mul]; norm_num
            have hfin := two_mul_moonMoserBound_sub_three_add_moonMoserBound_sub_four hn5 hnmod
            linarith
        · have hsum := msisCount_le_sum_twoShadow_induce H x
          have hsum_cast : (msisCount H : ℝ) ≤ ∑ v ∈ closedNeighborhood H x,
              (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) := by
            exact_mod_cast hsum
          have hterm : ∑ v ∈ closedNeighborhood H x,
              (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) ≤
              (d : ℝ) * moonMoserBound (n - d) := by
            calc
              ∑ v ∈ closedNeighborhood H x,
                  (((twoShadow H).induce (closedNeighborhood H v : Set W)ᶜ).misCount : ℝ) ≤
                  ∑ _v ∈ closedNeighborhood H x, moonMoserBound (n - d) :=
                Finset.sum_le_sum fun v _ ↦
                  (hbound v).trans (moonMoserBound_mono (Nat.sub_le_sub_left
                    (hxmin v (Finset.mem_univ v)) n))
              _ = (d : ℝ) * moonMoserBound (n - d) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          exact (hsum_cast.trans hterm).trans
            (mul_moonMoserBound_sub_le_msisBound hn5 hnmod hd4 hdn)
      · rw [msisCount_eq_twoShadow_misCount, ← moonMoserBound_eq_msisBound_of_mod_ne_two hnmod,
          ← hW]
        exact misCount_le_moonMoserBound (twoShadow H)

/-- **Upper bound of the `3`-uniform Moon–Moser theorem**: every `3`-uniform hypergraph on `n`
vertices has at most `msisBound n` maximal strongly independent sets. -/
theorem msisCount_le_msisBound {V : Type*} [Fintype V] (H : UniformHypergraph 3 V) :
    (msisCount H : ℝ) ≤ msisBound (Fintype.card V) :=
  msisCount_le_msisBound_of_card (Fintype.card V) H rfl

/-- Extremal corollary: `maxMaximalATransversals {0, 1} 3 n ≤ msisBound n` for all `n : ℕ`. -/
theorem maxMaximalATransversals_zero_one_three_le_msisBound (n : ℕ) :
    (maxMaximalATransversals ({0, 1} : Set ℕ) 3 n : ℝ) ≤ msisBound n := by
  obtain ⟨H, hH⟩ := exists_maximalATransversalCount_eq_maxMaximalATransversals ({0, 1} : Set ℕ) 3 n
  rw [← hH, ← msisCount_eq_maximalATransversalCount H]
  simpa using msisCount_le_msisBound H

private def triVerts : ℕ → Type
  | 0 => Empty
  | k + 1 => Fin 3 ⊕ triVerts k

private instance instFintypeTriVerts : ∀ k : ℕ, Fintype (triVerts k)
  | 0 => inferInstanceAs (Fintype Empty)
  | k + 1 => let _ := instFintypeTriVerts k; inferInstanceAs (Fintype (Fin 3 ⊕ triVerts k))

private instance instDecidableEqTriVerts : ∀ k : ℕ, DecidableEq (triVerts k)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 => let _ := instDecidableEqTriVerts k; inferInstanceAs (DecidableEq (Fin 3 ⊕ triVerts k))

private lemma card_triVerts (k : ℕ) : Fintype.card (triVerts k) = 3 * k := by
  induction k with
  | zero =>
    change Fintype.card Empty = 0
    simp
  | succ k ih =>
    change Fintype.card (Fin 3 ⊕ triVerts k) = 3 * (k + 1)
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    omega

private def triHypergraph : ∀ k : ℕ, UniformHypergraph 3 (triVerts k)
  | 0 => UniformHypergraph.empty 3 Empty
  | k + 1 => disjSumHypergraph (UniformHypergraph.complete 3 (Fin 3)) (triHypergraph k)

private lemma msisCount_triHypergraph (k : ℕ) : msisCount (triHypergraph k) = 3 ^ k := by
  induction k with
  | zero =>
    change msisCount (UniformHypergraph.empty 3 Empty) = 1
    simp
  | succ k ih =>
    change msisCount (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 3))
      (triHypergraph k)) = 3 ^ (k + 1)
    rw [msisCount_disjSumHypergraph, msisCount_complete_three (by simp), Fintype.card_fin, ih,
      pow_succ']

/-- For every `n ≥ 6`, there exists a `3`-uniform hypergraph on `Fin n` attaining
`msisCount H = msisBound n`. -/
theorem exists_threeUniform_msisCount_eq_msisBound {n : ℕ} (hn : 6 ≤ n) :
    ∃ H : UniformHypergraph 3 (Fin n), (msisCount H : ℝ) = msisBound n := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · let k := n / 3
    have hcard : Fintype.card (triVerts k) = n := by rw [card_triVerts]; omega
    let φ : triVerts k ≃ Fin n := (Fintype.equivFin (triVerts k)).trans (finCongr hcard)
    refine ⟨(triHypergraph k).mapEquiv φ, ?_⟩
    rw [msisCount_mapEquiv, msisCount_triHypergraph, msisBound_of_mod_eq_zero_natPow h0]
    push_cast; rfl
  · let k := (n - 4) / 3
    let H₀ := disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4)) (triHypergraph k)
    have hcard : Fintype.card (Fin 4 ⊕ triVerts k) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, card_triVerts]; omega
    let φ : Fin 4 ⊕ triVerts k ≃ Fin n :=
      (Fintype.equivFin (Fin 4 ⊕ triVerts k)).trans (finCongr hcard)
    refine ⟨H₀.mapEquiv φ, ?_⟩
    rw [msisCount_mapEquiv]
    change (msisCount (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4))
        (triHypergraph k)) : ℝ) = msisBound n
    rw [msisCount_disjSumHypergraph, msisCount_complete_three (by simp), Fintype.card_fin,
      msisCount_triHypergraph, msisBound_of_mod_eq_one_natPow (by omega) h1]
    push_cast; rfl
  · let k := (n - 8) / 3
    let H₀ := disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4))
      (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4)) (triHypergraph k))
    have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 ⊕ triVerts k)) = n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_triVerts]; omega
    let φ : Fin 4 ⊕ (Fin 4 ⊕ triVerts k) ≃ Fin n :=
      (Fintype.equivFin (Fin 4 ⊕ (Fin 4 ⊕ triVerts k))).trans (finCongr hcard)
    refine ⟨H₀.mapEquiv φ, ?_⟩
    rw [msisCount_mapEquiv]
    change (msisCount (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4))
        (disjSumHypergraph (UniformHypergraph.complete 3 (Fin 4))
          (triHypergraph k))) : ℝ) = msisBound n
    rw [msisCount_disjSumHypergraph, msisCount_disjSumHypergraph,
      msisCount_complete_three (by simp), Fintype.card_fin, msisCount_triHypergraph,
      msisBound_of_mod_eq_two_natPow (by omega) h2]
    push_cast; ring

/-- Exact extremal formula for `3`-uniform hypergraphs: for every `n ≥ 6`,
`maxMaximalATransversals {0, 1} 3 n = msisBound n`. -/
theorem maxMaximalATransversals_zero_one_three_eq_msisBound {n : ℕ} (hn : 6 ≤ n) :
    (maxMaximalATransversals ({0, 1} : Set ℕ) 3 n : ℝ) = msisBound n := by
  obtain ⟨H, hH⟩ := exists_threeUniform_msisCount_eq_msisBound hn
  have hle : msisBound n ≤ (maxMaximalATransversals ({0, 1} : Set ℕ) 3 n : ℝ) := by
    rw [← hH, msisCount_eq_maximalATransversalCount]
    exact_mod_cast maximalATransversalCount_le_maxMaximalATransversals_fin H
  exact le_antisymm (maxMaximalATransversals_zero_one_three_le_msisBound n) hle

/-- Sharpness of the `6 ≤ n` hypothesis at `n = 5`: since `msisBound 5 = 16 / 3` is non-integral,
no `3`-uniform hypergraph on `5` vertices attains `msisCount H = msisBound 5`. -/
theorem forall_threeUniform_msisCount_ne_msisBound_five (H : UniformHypergraph 3 (Fin 5)) :
    (msisCount H : ℝ) ≠ msisBound 5 := by
  intro h
  rw [msisBound_five] at h
  have hmul : (3 * msisCount H : ℕ) = 16 := by
    exact_mod_cast (show (3 : ℝ) * (msisCount H : ℝ) = 16 by linarith)
  omega

end MainTheorem

end Papers.arxiv_2211_14101
