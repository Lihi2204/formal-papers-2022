module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rey Anaya, Alvaro Belmonte, Nathan Shank,
   Elise Sinani, Bryan Walker, "Generalized Bondage Number: The $k$-synchronous bondage number
   of a graph", arXiv:2208.07484, https://arxiv.org/abs/2208.07484. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07484.Defs

/-!
# Properties of $\mathrm{Sb}_2(G)$, Degree Bounds, Disjoint Unions, and Pendants

Formalizes the general structural properties of the $2$-synchronous and $k$-synchronous bondage
numbers from Anaya, Belmonte, Shank, Sinani, and Walker, *Generalized Bondage Number: The
$k$-synchronous bondage number of a graph* (`arXiv:2208.07484`).

## Main declarations

- **Two successive minimum bondage moves**:
  `syncBondageNumber_two_le_bondageNumber_add_setBondageNumber_minBondageGraphs`,
  `syncBondageNumber_two_eq_bondageNumber_add_setBondageNumber_minBondageGraphs`.
- **Degree-isolation bounds**:
  `incidentEdgeFinset`, `inducedEdgeCount`, `card_incidentEdgeFinset_add_inducedEdgeCount`,
  `syncBondageNumber_le_sum_degree_sub_inducedEdgeCount`, `bondageNumber_le_add_degree_sub_one`,
  `inducedTripleEdgeCount`, `syncBondageNumber_two_le_degree_add_sub_inducedTripleEdgeCount`,
  `syncBondageNumber_two_le_sInf_inducedP3`, `syncBondageNumber_two_le_degree_add_four_sub_two`,
  `syncBondageNumber_two_le_sInf_inducedP2s`.
- **Disjoint unions**:
  `syncBondageNumber_two_sigmaGraph`, `syncBondageNumber_two_eq_min_of_iso_sigmaGraph`.
- **Pendant vertices and pendant edges**:
  `mem_of_isMinDominatingSet_of_two_pendant`, `dominationNumber_deleteEdges_pendant`,
  `syncBondageNumber_one_eq_one_of_two_pendant`, `bondageNumber_eq_one_of_two_pendant`,
  `syncBondageNumber_pendant_set_eq_card_sub`.

## Source correspondence

- `KSynchronousBondage.tex`, Theorem 3.1 (`\label{stepwise}`, lines 138–150):
  `syncBondageNumber_two_le_bondageNumber_add_setBondageNumber_minBondageGraphs`,
  `syncBondageNumber_two_eq_bondageNumber_add_setBondageNumber_minBondageGraphs`.
- `KSynchronousBondage.tex`, Theorem 3.5 (`\label{InducedP3}`, lines 200–210):
  `inducedTripleEdgeCount`, `syncBondageNumber_two_le_degree_add_sub_inducedTripleEdgeCount`,
  `syncBondageNumber_two_le_sInf_inducedP3`.
- `KSynchronousBondage.tex`, Theorem 3.6 (`\label{InducedP2s}`, lines 212–223):
  `syncBondageNumber_two_le_degree_add_four_sub_two`, `syncBondageNumber_two_le_sInf_inducedP2s`.
- `KSynchronousBondage.tex`, Proposition 4.2 (`\label{disjointbondage}`, lines 242–245):
  `syncBondageNumber_two_sigmaGraph`, `syncBondageNumber_two_eq_min_of_iso_sigmaGraph`.
- `KSynchronousBondage.tex`, Lemma 4.3 (`\label{pendantvertminimumgamma}`, lines 249–255):
  `mem_of_isMinDominatingSet_of_two_pendant`.
- `KSynchronousBondage.tex`, Theorem 4.4 (`\label{2pendantbondage}`, lines 259–265):
  `dominationNumber_deleteEdges_pendant`, `syncBondageNumber_one_eq_one_of_two_pendant`,
  `bondageNumber_eq_one_of_two_pendant`.
- `KSynchronousBondage.tex`, Corollary 4.5 (lines 269–271):
  `syncBondageNumber_pendant_set_eq_card_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07484

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Two Successive Minimum Bondage Moves -/

lemma IsBondageSet.subset_edgeSet [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : IsBondageSet G E) : (E : Set (Sym2 V)) ⊆ G.edgeSet := ((isBondageSet_iff G E).mp h).1
lemma IsMinBondageSet.isBondageSet [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : IsMinBondageSet G E) : IsBondageSet G E := ((isMinBondageSet_iff G E).mp h).1
lemma IsMinBondageSet.subset_edgeSet [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : IsMinBondageSet G E) : (E : Set (Sym2 V)) ⊆ G.edgeSet := h.isBondageSet.subset_edgeSet
lemma IsKSyncBondageSet.subset_edgeSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (h : IsKSyncBondageSet G k E) : (E : Set (Sym2 V)) ⊆ G.edgeSet :=
  ((isKSyncBondageSet_iff G k E).mp h).1
lemma IsKSyncBondageSet.dominationNumber_deleteEdges_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (h : IsKSyncBondageSet G k E) :
    (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + k :=
  ((isKSyncBondageSet_iff G k E).mp h).2
lemma IsMinKSyncBondageSet.isKSyncBondageSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (h : IsMinKSyncBondageSet G k E) : IsKSyncBondageSet G k E :=
  ((isMinKSyncBondageSet_iff G k E).mp h).1
lemma IsMinKSyncBondageSet.subset_edgeSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (h : IsMinKSyncBondageSet G k E) : (E : Set (Sym2 V)) ⊆ G.edgeSet :=
  h.isKSyncBondageSet.subset_edgeSet
lemma IsMinKSyncBondageSet.dominationNumber_deleteEdges_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (h : IsMinKSyncBondageSet G k E) :
    (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + k :=
  h.isKSyncBondageSet.dominationNumber_deleteEdges_eq

/-- Under $\gamma(G) + 1 \le |V|$, the set $\mathrm{MBG}(G)$ of minimum bondage graphs of $G$ is
nonempty. -/
theorem minBondageGraphs_nonempty [Fintype V] (G : SimpleGraph V)
    (h : G.dominationNumber + 1 ≤ Fintype.card V) : (minBondageGraphs G).Nonempty := by
  obtain ⟨E, hE, _⟩ := exists_isMinBondageSet G h
  exact ⟨G.deleteEdges (E : Set (Sym2 V)), (mem_minBondageGraphs_iff G _).mpr ⟨E, hE, rfl⟩⟩

/-- For every minimum bondage graph $G' \in \mathrm{MBG}(G)$, $b(\mathrm{MBG}(G)) \le b(G')$. -/
theorem setBondageNumber_minBondageGraphs_le [Fintype V] {G G' : SimpleGraph V}
    (hG' : G' ∈ minBondageGraphs G) :
    setBondageNumber (minBondageGraphs G) ≤ bondageNumber G' := by
  rw [setBondageNumber_def]; exact Nat.sInf_le ⟨G', hG', rfl⟩

/-- Under $\gamma(G) + 1 \le |V|$, there exists a minimum bondage graph $G' \in \mathrm{MBG}(G)$
attaining $b(G') = b(\mathrm{MBG}(G))$. -/
theorem exists_mem_minBondageGraphs_bondageNumber_eq [Fintype V] (G : SimpleGraph V)
    (h : G.dominationNumber + 1 ≤ Fintype.card V) :
    ∃ G' ∈ minBondageGraphs G, bondageNumber G' = setBondageNumber (minBondageGraphs G) := by
  rw [setBondageNumber_def]
  exact Nat.sInf_mem ((minBondageGraphs_nonempty G h).image bondageNumber)

/-- For any finite simple graph $G$ satisfying $\gamma(G) + 2 \le |V|$,
$\mathrm{Sb}_2(G) \le b(G) + b(\mathrm{MBG}(G))$. -/
theorem syncBondageNumber_two_le_bondageNumber_add_setBondageNumber_minBondageGraphs [Fintype V]
    (G : SimpleGraph V) (h : G.dominationNumber + 2 ≤ Fintype.card V) :
    syncBondageNumber G 2 ≤ bondageNumber G + setBondageNumber (minBondageGraphs G) := by
  classical
  obtain ⟨G', hG'mem, hG'eq⟩ := exists_mem_minBondageGraphs_bondageNumber_eq G (by omega)
  rcases (mem_minBondageGraphs_iff G G').mp hG'mem with ⟨E₁, hE₁, rfl⟩
  have hE₁dom := hE₁.dominationNumber_deleteEdges_eq
  obtain ⟨E₂, hE₂, hE₂card⟩ :=
    exists_isMinBondageSet (G.deleteEdges (E₁ : Set (Sym2 V))) (by omega)
  have hsub₂ : (E₂ : Set (Sym2 V)) ⊆ G.edgeSet := by
    have h2 := hE₂.subset_edgeSet; rw [edgeSet_deleteEdges] at h2; exact h2.trans Set.sdiff_subset
  have hsub : ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_union]; exact Set.union_subset hE₁.subset_edgeSet hsub₂
  have h2sync : IsKSyncBondageSet G 2 (E₁ ∪ E₂) := by
    rw [isKSyncBondageSet_iff]
    refine ⟨hsub, ?_⟩
    rw [Finset.coe_union, ← deleteEdges_deleteEdges, hE₂.dominationNumber_deleteEdges_eq, hE₁dom]
  calc
    syncBondageNumber G 2 ≤ (E₁ ∪ E₂).card := syncBondageNumber_le_of_isKSyncBondageSet h2sync
    _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
    _ = bondageNumber G + setBondageNumber (minBondageGraphs G) := by
      rw [hE₁.card_eq_bondageNumber, hE₂card, hG'eq]

/-- Let $G$ be a finite simple graph satisfying $\gamma(G) + 2 \le |V|$. If
$b(\mathrm{MBG}(G)) \le 2$, then $\mathrm{Sb}_2(G) = b(G) + b(\mathrm{MBG}(G))$. -/
theorem syncBondageNumber_two_eq_bondageNumber_add_setBondageNumber_minBondageGraphs [Fintype V]
    (G : SimpleGraph V) (h : G.dominationNumber + 2 ≤ Fintype.card V)
    (hMBG : setBondageNumber (minBondageGraphs G) ≤ 2) :
    syncBondageNumber G 2 = bondageNumber G + setBondageNumber (minBondageGraphs G) := by
  classical
  refine le_antisymm
    (syncBondageNumber_two_le_bondageNumber_add_setBondageNumber_minBondageGraphs G h) ?_
  obtain ⟨E, hE, hEcard⟩ := exists_isMinKSyncBondageSet G h
  have hEsub := hE.subset_edgeSet
  have hEdom := hE.dominationNumber_deleteEdges_eq
  obtain ⟨E₁, hE₁sub, hE₁dom⟩ :=
    exists_subset_dominationNumber_deleteEdges_eq G E (k := 1) (by omega)
  let G'' := G.deleteEdges (E₁ : Set (Sym2 V))
  let E₂ := E \ E₁
  have hE₁edge : (E₁ : Set (Sym2 V)) ⊆ G.edgeSet := (Finset.coe_subset.mpr hE₁sub).trans hEsub
  have hbE₁ : bondageNumber G ≤ E₁.card :=
    bondageNumber_le_of_isBondageSet ((isBondageSet_iff G E₁).mpr ⟨hE₁edge, by omega⟩)
  have hunion : E₁ ∪ E₂ = E := Finset.union_sdiff_of_subset hE₁sub
  have hcard_split : E.card = E₁.card + E₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  have hE₂edge : (E₂ : Set (Sym2 V)) ⊆ G''.edgeSet := by
    rw [edgeSet_deleteEdges, Finset.coe_sdiff]; exact Set.sdiff_subset_sdiff_left hEsub
  have hG''del : G''.deleteEdges (E₂ : Set (Sym2 V)) = G.deleteEdges (E : Set (Sym2 V)) := by
    dsimp [G'']; rw [deleteEdges_deleteEdges, ← Finset.coe_union, hunion]
  have hbE₂ : bondageNumber G'' ≤ E₂.card := by
    refine bondageNumber_le_of_isBondageSet ((isBondageSet_iff G'' E₂).mpr ⟨hE₂edge, ?_⟩)
    rw [hG''del, hEdom]
    change (G.deleteEdges (E₁ : Set (Sym2 V))).dominationNumber < G.dominationNumber + 2; omega
  have h1E₂ : 1 ≤ E₂.card := by
    have hG''card : G''.dominationNumber + 1 ≤ Fintype.card V := by
      change (G.deleteEdges (E₁ : Set (Sym2 V))).dominationNumber + 1 ≤ Fintype.card V; omega
    exact (one_le_bondageNumber G'' hG''card).trans hbE₂
  by_cases hE₁eq : E₁.card = bondageNumber G
  · have hE₁min : IsMinBondageSet G E₁ := by
      rw [isMinBondageSet_iff_isMinKSyncBondageSet_one,
        isMinKSyncBondageSet_iff_card_eq_syncBondageNumber,
        ← bondageNumber_eq_syncBondageNumber_one, isKSyncBondageSet_iff]
      exact ⟨⟨hE₁edge, hE₁dom⟩, hE₁eq⟩
    have hG''mem : G'' ∈ minBondageGraphs G :=
      (mem_minBondageGraphs_iff G G'').mpr ⟨E₁, hE₁min, rfl⟩
    have := (setBondageNumber_minBondageGraphs_le hG''mem).trans hbE₂
    omega
  · omega

/-! ### 2. Degree-Isolation Bounds and Theorems 3.5 and 3.6 -/

/-- The finset of edges of $G$ incident to at least one vertex in $U$. -/
def incidentEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e

lemma incidentEdgeFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : incidentEdgeFinset G U = G.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e := by rfl

@[simp]
lemma mem_incidentEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (e : Sym2 V) :
    e ∈ incidentEdgeFinset G U ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ U, u ∈ e := Finset.mem_filter

lemma coe_incidentEdgeFinset_subset_edgeSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : (incidentEdgeFinset G U : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he; rw [Finset.mem_coe, mem_incidentEdgeFinset, mem_edgeFinset] at he; exact he.1

/-- The number of edges of the subgraph of $G$ induced by $U$, i.e. edges with both endpoints in
$U$. -/
def inducedEdgeCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U).card

lemma inducedEdgeCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) :
    inducedEdgeCount G U = (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U).card := by rfl

/-- `inducedEdgeCount G U` equals the number of edges of the induced subgraph `G.induce U`. -/
theorem inducedEdgeCount_eq_card_induce_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    inducedEdgeCount G U = (G.induce (U : Set V)).edgeFinset.card := by
  rw [inducedEdgeCount_def]
  refine Finset.card_bij
    (fun e he ↦ e.pmap (fun x hx ↦ ⟨x, Finset.mem_coe.mpr ((Finset.mem_filter.mp he).2 x hx)⟩)
      fun _ hx ↦ hx) ?_ ?_ ?_
  · intro e he
    have hedge := (Finset.mem_filter.mp he).1
    rw [mem_edgeFinset] at hedge ⊢; induction e with | h x y => exact hedge
  · intro e₁ _ e₂ _ hpmap
    induction e₁ with | h x₁ y₁ => induction e₂ with | h x₂ y₂ =>
    exact congrArg (Sym2.map Subtype.val) hpmap
  · intro e he
    rw [mem_edgeFinset] at he; induction e with | h x y =>
    refine ⟨s(x.1, y.1), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩, rfl⟩
    intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Finset.mem_coe.mp x.2
    · exact Finset.mem_coe.mp y.2

private lemma card_filter_mem_sym2_eq [Fintype V] [DecidableEq V] (U : Finset V) {x y : V}
    (hne : x ≠ y) :
    (U.filter fun u ↦ u ∈ s(x, y)).card =
      (if ∃ u ∈ U, u ∈ s(x, y) then 1 else 0) + (if ∀ z ∈ s(x, y), z ∈ U then 1 else 0) := by
  have hsub : U.filter (fun u ↦ u ∈ s(x, y)) = ({x, y} : Finset V).filter (· ∈ U) := by
    ext u; simp [Sym2.mem_iff, and_comm]
  have hex : (∃ u ∈ U, u ∈ s(x, y)) ↔ (x ∈ U ∨ y ∈ U) := by simp only [Sym2.mem_iff]; aesop
  have hall : (∀ z ∈ s(x, y), z ∈ U) ↔ (x ∈ U ∧ y ∈ U) := by simp [Sym2.mem_iff]
  rw [hsub, Finset.filter_insert, Finset.filter_singleton]
  simp only [hex, hall]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy, hne]

/-- For any vertex subset $U \subseteq V$, the number of edges incident to $U$ plus the number of
edges in the induced subgraph on $U$ equals $\sum_{u \in U} \deg(u)$. -/
theorem card_incidentEdgeFinset_add_inducedEdgeCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (incidentEdgeFinset G U).card + inducedEdgeCount G U = ∑ u ∈ U, G.degree u := by
  have hdeg : ∀ u ∈ U, G.degree u = ∑ e ∈ G.edgeFinset, if u ∈ e then 1 else 0 := fun u _ ↦ by
    rw [← G.card_incidenceFinset_eq_degree u, G.incidenceFinset_eq_filter u, Finset.card_filter]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_comm, incidentEdgeFinset_def, inducedEdgeCount_def,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [mem_edgeFinset] at he; induction e with | h x y =>
  rw [← Finset.card_filter (fun u ↦ u ∈ s(x, y)) U, card_filter_mem_sym2_eq U (G.ne_of_adj he)]

/-- The number of edges of $G$ incident to $U$ is $\sum_{u \in U} \deg(u) - \sigma(U)$. -/
theorem card_incidentEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    (incidentEdgeFinset G U).card = (∑ u ∈ U, G.degree u) - inducedEdgeCount G U := by
  have := card_incidentEdgeFinset_add_inducedEdgeCount G U; omega

/-- Deleting `incidentEdgeFinset G U` isolates every vertex in $U$. -/
theorem not_adj_deleteEdges_incidentEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {u : V} (hu : u ∈ U) (v : V) :
    ¬ (G.deleteEdges (incidentEdgeFinset G U : Set (Sym2 V))).Adj u v := by
  rw [deleteEdges_adj, Finset.mem_coe, mem_incidentEdgeFinset, mem_edgeFinset]
  rintro ⟨hadj, hnot⟩; exact hnot ⟨hadj, u, hu, Sym2.mem_mk_left u v⟩

/-- If $U_0 \subseteq U$ dominates $U$ in $G$, then deleting all edges incident to $U$ increases
the domination number of $G$ by at least $|U| - |U_0|$. -/
theorem dominationNumber_add_le_deleteEdges_incidentEdgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U U₀ : Finset V} (hU₀ : U₀ ⊆ U)
    (hdomU : ∀ u ∈ U, u ∈ U₀ ∨ ∃ v ∈ U₀, G.Adj u v) :
    G.dominationNumber + (U.card - U₀.card) ≤
      (G.deleteEdges (incidentEdgeFinset G U : Set (Sym2 V))).dominationNumber := by
  obtain ⟨D', hD', hD'card⟩ :=
    (G.deleteEdges
      (incidentEdgeFinset G U : Set (Sym2 V))).exists_isDominatingSet_card_eq_dominationNumber
  have hUsubD' : U ⊆ D' := fun u hu ↦ by
    by_contra huD'
    obtain ⟨v, _, hadj⟩ := hD' u huD'
    exact not_adj_deleteEdges_incidentEdgeFinset G hu v hadj
  let D : Finset V := (D' \ U) ∪ U₀
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro x hx
    have hx' : x ∉ D' \ U ∧ x ∉ U₀ := by simpa [D, Finset.mem_union] using hx
    by_cases hxU : x ∈ U
    · rcases hdomU x hxU with hx₀ | ⟨v, hv₀, hadj⟩
      · exact (hx'.2 hx₀).elim
      · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_right _ hv₀), hadj⟩
    · obtain ⟨v, hvD', hadj⟩ := hD' x (fun h ↦ hx'.1 (Finset.mem_sdiff.mpr ⟨h, hxU⟩))
      have hvU : v ∉ U := fun hv ↦ not_adj_deleteEdges_incidentEdgeFinset G hv x hadj.symm
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvD', hvU⟩)),
        G.deleteEdges_le _ hadj⟩
  have hDcard : D.card = D'.card - U.card + U₀.card := by
    rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_left.mono_right hU₀),
      Finset.card_sdiff_of_subset hUsubD']
  have := Finset.card_le_card hU₀
  have := Finset.card_le_card hUsubD'
  have := G.dominationNumber_le_of_isDominatingSet hDdom
  omega

/-- **General Degree-Isolation Upper Bound**:
If $U_0 \subseteq U$ dominates $U$ in $G$, then
$\mathrm{Sb}_{|U| - |U_0|}(G) \le \sum_{u \in U} \deg(u) - \sigma(U)$. -/
theorem syncBondageNumber_le_sum_degree_sub_inducedEdgeCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U U₀ : Finset V} (hU₀ : U₀ ⊆ U)
    (hdomU : ∀ u ∈ U, u ∈ U₀ ∨ ∃ v ∈ U₀, G.Adj u v) :
    syncBondageNumber G (U.card - U₀.card) ≤
      (∑ u ∈ U, G.degree u) - inducedEdgeCount G U := by
  rw [← card_incidentEdgeFinset G U]
  exact syncBondageNumber_le_card_of_dominationNumber_le
    (coe_incidentEdgeFinset_subset_edgeSet G U)
    (dominationNumber_add_le_deleteEdges_incidentEdgeFinset G hU₀ hdomU)

/-- For any two adjacent vertices $u, v$ in a finite simple graph $G$,
$b(G) \le \deg(u) + \deg(v) - 1$. -/
theorem bondageNumber_le_add_degree_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    bondageNumber G ≤ G.degree u + G.degree v - 1 := by
  classical
  have hne : u ≠ v := G.ne_of_adj hadj
  have hdomU :
      ∀ x ∈ ({u, v} : Finset V),
        x ∈ ({u} : Finset V) ∨ ∃ y ∈ ({u} : Finset V), G.Adj x y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact Or.inl (Finset.mem_singleton_self x)
    · rw [Finset.mem_singleton.mp hxv]
      exact Or.inr ⟨u, Finset.mem_singleton_self u, hadj.symm⟩
  have hbound := syncBondageNumber_le_sum_degree_sub_inducedEdgeCount G (by simp) hdomU
  have hcard : ({u, v} : Finset V).card - ({u} : Finset V).card = 1 := by
    rw [Finset.card_pair hne, Finset.card_singleton]
  have hind : 1 ≤ inducedEdgeCount G {u, v} := by
    rw [inducedEdgeCount_def, Finset.one_le_card]
    refine ⟨s(u, v), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun z hz ↦ ?_⟩⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  rw [hcard, Finset.sum_pair hne, ← bondageNumber_eq_syncBondageNumber_one] at hbound
  omega

/-- The size $\sigma(u, v, w)$ of the subgraph of $G$ induced by $\{u, v, w\}$. -/
def inducedTripleEdgeCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v w : V) : ℕ := inducedEdgeCount G {u, v, w}

lemma inducedTripleEdgeCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v w : V) :
    inducedTripleEdgeCount G u v w = inducedEdgeCount G {u, v, w} := by rfl

/-- For any vertices $u, v, w \in V$ with $u \ne w$ such that $v$ is adjacent to both $u$ and $w$,
$\mathrm{Sb}_2(G) \le \deg(u) + \deg(v) + \deg(w) - \sigma(u, v, w)$. -/
theorem syncBondageNumber_two_le_degree_add_sub_inducedTripleEdgeCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V} (huw : u ≠ w) (hvu : G.Adj v u)
    (hvw : G.Adj v w) :
    syncBondageNumber G 2 ≤
      G.degree u + G.degree v + G.degree w - inducedTripleEdgeCount G u v w := by
  have huv : u ≠ v := (G.ne_of_adj hvu).symm
  have hvw' : v ≠ w := G.ne_of_adj hvw
  have hu_notMem : u ∉ ({v, w} : Finset V) := by simp [huv, huw]
  have hdomU :
      ∀ x ∈ ({u, v, w} : Finset V),
        x ∈ ({v} : Finset V) ∨ ∃ y ∈ ({v} : Finset V), G.Adj x y := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr ⟨v, rfl, hvu.symm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, rfl, hvw.symm⟩
  have hbound := syncBondageNumber_le_sum_degree_sub_inducedEdgeCount G (by simp) hdomU
  have hcard : ({u, v, w} : Finset V).card - ({v} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_pair hvw', Finset.card_singleton]
  have hsum :
      (∑ x ∈ ({u, v, w} : Finset V), G.degree x) = G.degree u + G.degree v + G.degree w := by
    rw [Finset.sum_insert hu_notMem, Finset.sum_pair hvw', add_assoc]
  rw [hcard, hsum, ← inducedTripleEdgeCount_def] at hbound
  exact hbound

/-- $\mathrm{Sb}_2(G) \le \min\{\deg(u) + \deg(v) + \deg(w) - \sigma(u, v, w)\}$ over all
3-element subsets $\{u, v, w\} \subseteq V$ where $v$ is adjacent to both $u$ and $w$. -/
theorem syncBondageNumber_two_le_sInf_inducedP3 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hne : {m : ℕ | ∃ u v w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧
      G.degree u + G.degree v + G.degree w - inducedTripleEdgeCount G u v w = m}.Nonempty) :
    syncBondageNumber G 2 ≤ sInf {m : ℕ | ∃ u v w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧
      G.degree u + G.degree v + G.degree w - inducedTripleEdgeCount G u v w = m} := by
  refine le_csInf hne ?_
  rintro m ⟨u, v, w, huw, hvu, hvw, rfl⟩
  exact syncBondageNumber_two_le_degree_add_sub_inducedTripleEdgeCount G huw hvu hvw

/-- For any 4-element subset $\{u, v, s, t\} \subseteq V$ where $uv, st \in E(G)$ and the size of
the induced subgraph on $\{u, v, s, t\}$ is $2$,
$\mathrm{Sb}_2(G) \le \deg(u) + \deg(v) + \deg(s) + \deg(t) - 2$. -/
theorem syncBondageNumber_two_le_degree_add_four_sub_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v s t : V}
    (hcard4 : ({u, v, s, t} : Finset V).card = 4) (huv : G.Adj u v) (hst : G.Adj s t)
    (hind : inducedEdgeCount G {u, v, s, t} = 2) :
    syncBondageNumber G 2 ≤ G.degree u + G.degree v + G.degree s + G.degree t - 2 := by
  have hu_notMem : u ∉ ({v, s, t} : Finset V) := fun h ↦ by
    have hle : ({u, v, s, t} : Finset V).card ≤ 3 := by
      rw [Finset.insert_eq_of_mem h]
      exact (Finset.card_insert_le v {s, t}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le s {t}).trans (by simp)) 1)
    omega
  have hv_notMem : v ∉ ({s, t} : Finset V) := fun h ↦ by
    have hle : ({u, v, s, t} : Finset V).card ≤ 3 := by
      refine (Finset.card_insert_le u {v, s, t}).trans ?_
      rw [Finset.insert_eq_of_mem h]
      exact Nat.add_le_add_right ((Finset.card_insert_le s {t}).trans (by simp)) 1
    omega
  have hst_ne : s ≠ t := G.ne_of_adj hst
  have hus_ne : u ≠ s := fun h ↦ hu_notMem (by simp [h])
  have hU₀ : ({u, s} : Finset V) ⊆ {u, v, s, t} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hdomU :
      ∀ x ∈ ({u, v, s, t} : Finset V),
        x ∈ ({u, s} : Finset V) ∨ ∃ y ∈ ({u, s} : Finset V), G.Adj x y := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨u, Or.inl rfl, huv.symm⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨s, Or.inr rfl, hst.symm⟩
  have hbound := syncBondageNumber_le_sum_degree_sub_inducedEdgeCount G hU₀ hdomU
  have hcard : ({u, v, s, t} : Finset V).card - ({u, s} : Finset V).card = 2 := by
    rw [hcard4, Finset.card_pair hus_ne]
  have hsum :
      (∑ x ∈ ({u, v, s, t} : Finset V), G.degree x) =
        G.degree u + G.degree v + G.degree s + G.degree t := by
    rw [Finset.sum_insert hu_notMem, Finset.sum_insert hv_notMem, Finset.sum_pair hst_ne]; omega
  rw [hcard, hsum, hind] at hbound
  exact hbound

/-- $\mathrm{Sb}_2(G) \le \min\{\deg(u) + \deg(v) + \deg(s) + \deg(t) - 2\}$ over all 4-element
subsets $\{u, v, s, t\} \subseteq V$ where $uv, st \in E(G)$ and the size of the induced subgraph
on $\{u, v, s, t\}$ is $2$. -/
theorem syncBondageNumber_two_le_sInf_inducedP2s [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hne : {m : ℕ | ∃ u v s t : V, ({u, v, s, t} : Finset V).card = 4 ∧ G.Adj u v ∧ G.Adj s t ∧
      inducedEdgeCount G {u, v, s, t} = 2 ∧
        G.degree u + G.degree v + G.degree s + G.degree t - 2 = m}.Nonempty) :
    syncBondageNumber G 2 ≤
      sInf {m : ℕ | ∃ u v s t : V, ({u, v, s, t} : Finset V).card = 4 ∧ G.Adj u v ∧ G.Adj s t ∧
        inducedEdgeCount G {u, v, s, t} = 2 ∧
          G.degree u + G.degree v + G.degree s + G.degree t - 2 = m} := by
  refine le_csInf hne ?_
  rintro m ⟨u, v, s, t, hcard4, huv, hst, hind, rfl⟩
  exact syncBondageNumber_two_le_degree_add_four_sub_two G hcard4 huv hst hind

/-! ### 3. Disjoint Unions of Components -/

/-- Embedding `Sym2 (W i) ↪ Sym2 (Σ i, W i)` mapping an edge in the $i$-th component to the
disjoint union `Σ i, W i`. -/
def sigmaSym2Embedding {ι : Type*} (W : ι → Type*) (i : ι) :
    Sym2 (W i) ↪ Sym2 (Σ i, W i) :=
  ⟨Sym2.map (Sigma.mk i), Sym2.map.injective sigma_mk_injective⟩

@[simp]
lemma sigmaSym2Embedding_apply {ι : Type*} (W : ι → Type*) (i : ι) (e : Sym2 (W i)) :
    sigmaSym2Embedding W i e = Sym2.map (Sigma.mk i) e := by rfl

/-- For an edge finset $E$ in `sigmaGraph C`, the restriction of $E$ to the $i$-th component. -/
noncomputable def sigmaComponentEdges {ι : Type*} {W : ι → Type*}
    (E : Finset (Sym2 (Σ i, W i))) (i : ι) : Finset (Sym2 (W i)) :=
  E.preimage (sigmaSym2Embedding W i) (sigmaSym2Embedding W i).injective.injOn

@[simp]
lemma mem_sigmaComponentEdges {ι : Type*} {W : ι → Type*} (E : Finset (Sym2 (Σ i, W i))) (i : ι)
    (e : Sym2 (W i)) :
    e ∈ sigmaComponentEdges E i ↔ Sym2.map (Sigma.mk i) e ∈ E := by simp [sigmaComponentEdges]

/-- Deleting an edge set $E$ from `sigmaGraph C` is equal to taking `sigmaGraph` of the
componentwise edge-deleted graphs `(C i).deleteEdges (sigmaComponentEdges E i)`. -/
theorem deleteEdges_sigmaGraph {ι : Type*} {W : ι → Type*} (C : ∀ i, SimpleGraph (W i))
    (E : Finset (Sym2 (Σ i, W i))) :
    (sigmaGraph C).deleteEdges (E : Set (Sym2 (Σ i, W i))) =
      sigmaGraph (fun i ↦ (C i).deleteEdges (sigmaComponentEdges E i : Set (Sym2 (W i)))) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp [deleteEdges_adj, sigmaGraph_adj_mk_mk]
  · simp [deleteEdges_adj, sigmaGraph_adj_mk, hij]

private lemma sym2_map_sigma_mk_ne {ι : Type*} {W : ι → Type*} {l₁ l₂ : ι} (hne : l₁ ≠ l₂)
    (e₁ : Sym2 (W l₁)) (e₂ : Sym2 (W l₂)) :
    Sym2.map (Sigma.mk l₁) e₁ ≠ Sym2.map (Sigma.mk l₂) e₂ := by
  intro heq
  induction e₁ with | h u₁ v₁ => induction e₂ with | h u₂ v₂ =>
  change s(Sigma.mk l₁ u₁, Sigma.mk l₁ v₁) = s(Sigma.mk l₂ u₂, Sigma.mk l₂ v₂) at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hne (congrArg Sigma.fst h1)

private lemma coe_map_sigmaSym2Embedding_subset_edgeSet {ι : Type*} {W : ι → Type*}
    (C : ∀ i, SimpleGraph (W i)) (i : ι) {Eᵢ : Finset (Sym2 (W i))}
    (hEᵢ : (Eᵢ : Set (Sym2 (W i))) ⊆ (C i).edgeSet) :
    ((Eᵢ.map (sigmaSym2Embedding W i) : Finset (Sym2 (Σ j, W j))) : Set _) ⊆
      (sigmaGraph C).edgeSet := by
  intro z hz
  rw [Finset.mem_coe, Finset.mem_map] at hz
  rcases hz with ⟨e, he, rfl⟩
  have hedge := hEᵢ (Finset.mem_coe.mpr he)
  induction e with | h u v => simpa [sigmaGraph_adj_mk_mk] using hedge

private lemma sigmaComponentEdges_map_self {ι : Type*} {W : ι → Type*} (i : ι)
    (Eᵢ : Finset (Sym2 (W i))) :
    sigmaComponentEdges (Eᵢ.map (sigmaSym2Embedding W i)) i = Eᵢ := by
  ext e; simp [(Sym2.map.injective sigma_mk_injective).eq_iff]

private lemma sigmaComponentEdges_map_of_ne {ι : Type*} {W : ι → Type*} {i j : ι} (hj : j ≠ i)
    (Eᵢ : Finset (Sym2 (W i))) :
    sigmaComponentEdges (Eᵢ.map (sigmaSym2Embedding W i)) j = ∅ := by
  ext e
  simp only [mem_sigmaComponentEdges, Finset.notMem_empty, iff_false, Finset.mem_map,
    sigmaSym2Embedding_apply, not_exists, not_and]
  exact fun e' _ heq ↦ sym2_map_sigma_mk_ne hj.symm e' e heq

private lemma sigmaComponentEdges_union {ι : Type*} {W : ι → Type*} [DecidableEq (Sym2 (Σ i, W i))]
    [∀ i, DecidableEq (Sym2 (W i))] (E₁ E₂ : Finset (Sym2 (Σ i, W i))) (i : ι) :
    sigmaComponentEdges (E₁ ∪ E₂) i = sigmaComponentEdges E₁ i ∪ sigmaComponentEdges E₂ i := by
  ext e; simp

/-- Every edge of `sigmaGraph C` lies in the image of `sigmaSym2Embedding W i` for a unique
component $i$. -/
theorem card_eq_sum_card_sigmaComponentEdges {ι : Type*} [Fintype ι] {W : ι → Type*}
    (C : ∀ i, SimpleGraph (W i)) {E : Finset (Sym2 (Σ i, W i))}
    (hE : (E : Set (Sym2 (Σ i, W i))) ⊆ (sigmaGraph C).edgeSet) :
    E.card = ∑ i : ι, (sigmaComponentEdges E i).card := by
  classical
  have hbi : E = Finset.univ.biUnion
      (fun i ↦ (sigmaComponentEdges E i).map (sigmaSym2Embedding W i)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      mem_sigmaComponentEdges, sigmaSym2Embedding_apply]
    refine ⟨fun hz ↦ ?_, fun ⟨i, e, he, hze⟩ ↦ hze ▸ he⟩
    have hedge := hE (Finset.mem_coe.mpr hz)
    induction z with | h x y =>
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    rw [mem_edgeSet, sigmaGraph_adj_mk] at hedge
    rcases hedge with ⟨rfl, _⟩
    exact ⟨i, s(u, v), hz, rfl⟩
  conv_lhs => rw [hbi]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hzi hzj
    rcases Finset.mem_map.mp hzi with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp hzj with ⟨e₂, _, heq⟩
    exact sym2_map_sigma_mk_ne hij.symm e₂ e₁ heq

/-- Lifting a single component's $k$-synchronous bondage set to `sigmaGraph C` yields a
$k$-synchronous bondage set of the same cardinality. -/
theorem syncBondageNumber_sigmaGraph_le_component {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (C : ∀ i, SimpleGraph (W i)) (i : ι) (k : ℕ)
    (hk : (C i).dominationNumber + k ≤ Fintype.card (W i)) :
    syncBondageNumber (sigmaGraph C) k ≤ syncBondageNumber (C i) k := by
  classical
  obtain ⟨Eᵢ, hEᵢ, hcard⟩ := exists_isMinKSyncBondageSet (C i) hk
  let E : Finset (Sym2 (Σ j, W j)) := Eᵢ.map (sigmaSym2Embedding W i)
  have hsub := coe_map_sigmaSym2Embedding_subset_edgeSet C i hEᵢ.subset_edgeSet
  have hdom :
      ((sigmaGraph C).deleteEdges (E : Set (Sym2 (Σ j, W j)))).dominationNumber =
        (sigmaGraph C).dominationNumber + k := by
    rw [deleteEdges_sigmaGraph, dominationNumber_sigmaGraph, dominationNumber_sigmaGraph,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (C j).dominationNumber) (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i,
            ((C j).deleteEdges (sigmaComponentEdges E j : Set (Sym2 (W j)))).dominationNumber =
          ∑ j ∈ Finset.univ.erase i, (C j).dominationNumber :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [sigmaComponentEdges_map_of_ne (Finset.ne_of_mem_erase hj), Finset.coe_empty,
          deleteEdges_empty]
    rw [sigmaComponentEdges_map_self, hEᵢ.dominationNumber_deleteEdges_eq, hrest]; omega
  calc
    syncBondageNumber (sigmaGraph C) k ≤ E.card :=
      syncBondageNumber_le_of_isKSyncBondageSet ((isKSyncBondageSet_iff _ k E).mpr ⟨hsub, hdom⟩)
    _ = syncBondageNumber (C i) k := by rw [Finset.card_map, hcard]

/-- Lifting $1$-synchronous bondage sets from two distinct components $i \ne j$ to `sigmaGraph C`
gives $\mathrm{Sb}_2(\coprod_l C_l) \le b(C_i) + b(C_j)$. -/
theorem syncBondageNumber_two_sigmaGraph_le_add_bondageNumber {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (C : ∀ i, SimpleGraph (W i)) {i j : ι}
    (hij : i ≠ j) (hi : (C i).dominationNumber + 1 ≤ Fintype.card (W i))
    (hj : (C j).dominationNumber + 1 ≤ Fintype.card (W j)) :
    syncBondageNumber (sigmaGraph C) 2 ≤ bondageNumber (C i) + bondageNumber (C j) := by
  classical
  obtain ⟨Eᵢ, hEᵢ, hcardᵢ⟩ := exists_isMinBondageSet (C i) hi
  obtain ⟨Eⱼ, hEⱼ, hcardⱼ⟩ := exists_isMinBondageSet (C j) hj
  let E : Finset (Sym2 (Σ l, W l)) :=
    Eᵢ.map (sigmaSym2Embedding W i) ∪ Eⱼ.map (sigmaSym2Embedding W j)
  have hsub : (E : Set (Sym2 (Σ l, W l))) ⊆ (sigmaGraph C).edgeSet := by
    rw [Finset.coe_union]
    exact Set.union_subset (coe_map_sigmaSym2Embedding_subset_edgeSet C i hEᵢ.subset_edgeSet)
      (coe_map_sigmaSym2Embedding_subset_edgeSet C j hEⱼ.subset_edgeSet)
  have hcomp_i : sigmaComponentEdges E i = Eᵢ := by
    rw [sigmaComponentEdges_union, sigmaComponentEdges_map_self,
      sigmaComponentEdges_map_of_ne hij, Finset.union_empty]
  have hcomp_j : sigmaComponentEdges E j = Eⱼ := by
    rw [sigmaComponentEdges_union, sigmaComponentEdges_map_of_ne hij.symm,
      sigmaComponentEdges_map_self, Finset.empty_union]
  have hcomp_other : ∀ l, l ≠ i → l ≠ j → sigmaComponentEdges E l = ∅ := fun l hli hlj ↦ by
    rw [sigmaComponentEdges_union, sigmaComponentEdges_map_of_ne hli,
      sigmaComponentEdges_map_of_ne hlj, Finset.empty_union]
  have hdom :
      ((sigmaGraph C).deleteEdges (E : Set (Sym2 (Σ l, W l)))).dominationNumber =
        (sigmaGraph C).dominationNumber + 2 := by
    rw [deleteEdges_sigmaGraph, dominationNumber_sigmaGraph, dominationNumber_sigmaGraph]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem,
      ← Finset.add_sum_erase _ (fun l ↦ (C l).dominationNumber) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l ↦ (C l).dominationNumber) hj_mem]
    have hrest :
        ∑ l ∈ (Finset.univ.erase i).erase j,
            ((C l).deleteEdges (sigmaComponentEdges E l : Set (Sym2 (W l)))).dominationNumber =
          ∑ l ∈ (Finset.univ.erase i).erase j, (C l).dominationNumber :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [hcomp_other l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          (Finset.mem_erase.mp hl).1, Finset.coe_empty, deleteEdges_empty]
    rw [hcomp_i, hcomp_j, hEᵢ.dominationNumber_deleteEdges_eq,
      hEⱼ.dominationNumber_deleteEdges_eq, hrest]; omega
  calc
    syncBondageNumber (sigmaGraph C) 2 ≤ E.card :=
      syncBondageNumber_le_of_isKSyncBondageSet ((isKSyncBondageSet_iff _ 2 E).mpr ⟨hsub, hdom⟩)
    _ ≤ (Eᵢ.map (sigmaSym2Embedding W i)).card + (Eⱼ.map (sigmaSym2Embedding W j)).card :=
      Finset.card_union_le _ _
    _ = bondageNumber (C i) + bondageNumber (C j) := by
      rw [Finset.card_map, Finset.card_map, hcardᵢ, hcardⱼ]

private lemma exists_ne_eq_one_of_sum_eq_two {ι : Type*} {s : Finset ι}
    {d : ι → ℕ} (hsum : ∑ i ∈ s, d i = 2) (hle : ∀ i ∈ s, d i ≤ 1) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ d i = 1 ∧ d j = 1 := by
  classical
  have hex₁ : ∃ i ∈ s, d i = 1 := by
    by_contra! hall
    have h0 : ∑ i ∈ s, d i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have := hle i hi; have := hall i hi; omega
    omega
  rcases hex₁ with ⟨i, hi, hdi⟩
  rw [← Finset.add_sum_erase _ _ hi, hdi] at hsum
  have hex₂ : ∃ j ∈ s.erase i, d j = 1 := by
    by_contra! hall
    have h0 : ∑ j ∈ s.erase i, d j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have := hle j (Finset.mem_of_mem_erase hj); have := hall j hj; omega
    omega
  rcases hex₂ with ⟨j, hj, hdj⟩
  exact ⟨i, hi, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm, hdi, hdj⟩

/-- If a graph $G$ consists of $n \ge 2$ disjoint components $C_1, \dots, C_n$ with
$\gamma(C_i) + 2 \le |V(C_i)|$ and $b(C_1) \le b(C_2) \le \dots \le b(C_n)$, then
$\mathrm{Sb}_2(G) = \min\{\mathrm{Sb}_2(C_1), \dots, \mathrm{Sb}_2(C_n), b(C_1) + b(C_2)\}$. -/
theorem syncBondageNumber_two_sigmaGraph {n : ℕ} {W : Fin n → Type*} [∀ i, Fintype (W i)]
    (C : ∀ i : Fin n, SimpleGraph (W i)) (hn : 2 ≤ n)
    (hdom : ∀ i : Fin n, (C i).dominationNumber + 2 ≤ Fintype.card (W i))
    (hmono : Monotone (fun i : Fin n ↦ bondageNumber (C i))) :
    syncBondageNumber (sigmaGraph C) 2 =
      min
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ syncBondageNumber (C i) 2))
        (bondageNumber (C ⟨0, by omega⟩) + bondageNumber (C ⟨1, by omega⟩)) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  refine le_antisymm ?_ ?_
  · refine le_min (Finset.le_inf' _ _ fun i _ ↦ ?_) ?_
    · exact syncBondageNumber_sigmaGraph_le_component C i 2 (hdom i)
    · exact syncBondageNumber_two_sigmaGraph_le_add_bondageNumber C hi₀₁
        (Nat.le_of_succ_le (hdom i₀)) (Nat.le_of_succ_le (hdom i₁))
  · have hsigma_dom : (sigmaGraph C).dominationNumber + 2 ≤ Fintype.card (Σ i : Fin n, W i) := by
      rw [dominationNumber_sigmaGraph, Fintype.card_sigma,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i ↦ Fintype.card (W i)) (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀, (C i).dominationNumber ≤
            ∑ i ∈ Finset.univ.erase i₀, Fintype.card (W i) :=
        Finset.sum_le_sum fun i _ ↦ (C i).dominationNumber_le_card
      have := hdom i₀; omega
    obtain ⟨E, hE, hEcard⟩ := exists_isMinKSyncBondageSet (sigmaGraph C) hsigma_dom
    rw [← hEcard, card_eq_sum_card_sigmaComponentEdges C hE.subset_edgeSet]
    have hsum_dom :
        ∑ i : Fin n,
            ((C i).deleteEdges (sigmaComponentEdges E i : Set (Sym2 (W i)))).dominationNumber =
          (∑ i : Fin n, (C i).dominationNumber) + 2 := by
      have h := hE.dominationNumber_deleteEdges_eq
      rw [deleteEdges_sigmaGraph, dominationNumber_sigmaGraph, dominationNumber_sigmaGraph] at h
      exact h
    let d : Fin n → ℕ := fun i ↦
      ((C i).deleteEdges (sigmaComponentEdges E i : Set (Sym2 (W i)))).dominationNumber -
        (C i).dominationNumber
    have hd_add : ∀ i : Fin n,
        (C i).dominationNumber + d i =
          ((C i).deleteEdges (sigmaComponentEdges E i : Set (Sym2 (W i)))).dominationNumber :=
      fun i ↦ Nat.add_sub_of_le (dominationNumber_le_deleteEdges (C i) _)
    have hd_sum : ∑ i : Fin n, d i = 2 := by
      have h1 : ∑ i : Fin n, ((C i).dominationNumber + d i) =
          (∑ i : Fin n, (C i).dominationNumber) + 2 := by simpa only [hd_add] using hsum_dom
      rw [Finset.sum_add_distrib] at h1; omega
    have hcomp_sub : ∀ i : Fin n,
        (sigmaComponentEdges E i : Set (Sym2 (W i))) ⊆ (C i).edgeSet := fun i e he ↦ by
      rw [Finset.mem_coe, mem_sigmaComponentEdges] at he
      have hedge := hE.subset_edgeSet (Finset.mem_coe.mpr he)
      induction e with | h u v => simpa [sigmaGraph_adj_mk_mk] using hedge
    by_cases hex2 : ∃ i : Fin n, 2 ≤ d i
    · rcases hex2 with ⟨i, hdi⟩
      have hle_i : syncBondageNumber (C i) 2 ≤ (sigmaComponentEdges E i).card := by
        refine syncBondageNumber_le_card_of_dominationNumber_le (hcomp_sub i) ?_
        have := hd_add i; omega
      have hinf :
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
              (fun j : Fin n ↦ syncBondageNumber (C j) 2) ≤
            syncBondageNumber (C i) 2 := Finset.inf'_le _ (Finset.mem_univ i)
      have hcard_le :
          (sigmaComponentEdges E i).card ≤ ∑ j : Fin n, (sigmaComponentEdges E j).card :=
        Finset.single_le_sum (f := fun j : Fin n ↦ (sigmaComponentEdges E j).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact (min_le_left _ _).trans (hinf.trans (hle_i.trans hcard_le))
    · push Not at hex2
      obtain ⟨i, _, j, _, hij, hdi, hdj⟩ :=
        exists_ne_eq_one_of_sum_eq_two hd_sum (fun i _ ↦ by have := hex2 i; omega)
      have hbi : bondageNumber (C i) ≤ (sigmaComponentEdges E i).card :=
        bondageNumber_le_of_isBondageSet
          ((isBondageSet_iff (C i) _).mpr ⟨hcomp_sub i, by have := hd_add i; omega⟩)
      have hbj : bondageNumber (C j) ≤ (sigmaComponentEdges E j).card :=
        bondageNumber_le_of_isBondageSet
          ((isBondageSet_iff (C j) _).mpr ⟨hcomp_sub j, by have := hd_add j; omega⟩)
      have hsum_ij :
          (sigmaComponentEdges E i).card + (sigmaComponentEdges E j).card ≤
            ∑ l : Fin n, (sigmaComponentEdges E l).card := by
        rw [← Finset.sum_pair (f := fun l : Fin n ↦ (sigmaComponentEdges E l).card) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hmono_ij :
          bondageNumber (C i₀) + bondageNumber (C i₁) ≤
            bondageNumber (C i) + bondageNumber (C j) := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Nat.add_le_add (hmono (Fin.le_def.mpr (Nat.zero_le i.1)))
            (hmono (Fin.le_def.mpr (Nat.one_le_of_lt (Fin.lt_def.mp hlt))))
        · exact (Nat.add_le_add (hmono (Fin.le_def.mpr (Nat.zero_le j.1)))
            (hmono (Fin.le_def.mpr (Nat.one_le_of_lt (Fin.lt_def.mp hgt))))).trans_eq (add_comm _ _)
      exact (min_le_right _ _).trans (hmono_ij.trans ((Nat.add_le_add hbi hbj).trans hsum_ij))

/-- For any graph $G$ isomorphic to an $n$-component disjoint union `sigmaGraph C` with
$\gamma(C_i) + 2 \le |V(C_i)|$ and sorted component bondage numbers,
$\mathrm{Sb}_2(G) = \min\{\mathrm{Sb}_2(C_1), \dots, \mathrm{Sb}_2(C_n), b(C_1) + b(C_2)\}$. -/
theorem syncBondageNumber_two_eq_min_of_iso_sigmaGraph [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {W : Fin n → Type*} [∀ i, Fintype (W i)] {C : ∀ i : Fin n, SimpleGraph (W i)}
    (e : G ≃g sigmaGraph C) (hn : 2 ≤ n)
    (hdom : ∀ i : Fin n, (C i).dominationNumber + 2 ≤ Fintype.card (W i))
    (hmono : Monotone (fun i : Fin n ↦ bondageNumber (C i))) :
    syncBondageNumber G 2 =
      min
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ syncBondageNumber (C i) 2))
        (bondageNumber (C ⟨0, by omega⟩) + bondageNumber (C ⟨1, by omega⟩)) := by
  rw [syncBondageNumber_eq_of_iso e 2, syncBondageNumber_two_sigmaGraph C hn hdom hmono]

/-! ### 4. Pendant Vertices and Edges -/

/-- If a vertex $a$ has degree $1$ and is adjacent to $r$, then $r$ is the unique neighbor of $a$
in $G$. -/
theorem adj_iff_eq_of_degree_eq_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r a v : V} (hra : G.Adj r a) (hda : G.degree a = 1) : G.Adj a v ↔ v = r := by
  classical
  have hr_mem : r ∈ G.neighborFinset a := (mem_neighborFinset G a r).mpr hra.symm
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hda : (G.neighborFinset a).card = 1)
  have hr_eq : r = x := Finset.mem_singleton.mp (hx ▸ hr_mem)
  subst hr_eq; rw [← mem_neighborFinset, hx, Finset.mem_singleton]

/-- If $a$ has degree $1$ and is adjacent to $r$, then every dominating set $D$ of $G$ with
$r \notin D$ must contain $a$. -/
theorem mem_of_isDominatingSet_of_degree_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : Set V} (hD : G.IsDominatingSet D) {r a : V} (hra : G.Adj r a)
    (hda : G.degree a = 1) (hr : r ∉ D) : a ∈ D := by
  by_contra ha
  obtain ⟨v, hv, hadj⟩ := hD a ha
  exact hr (((adj_iff_eq_of_degree_eq_one G hra hda).mp hadj) ▸ hv)

/-- Let $G = (V, E)$ be a finite simple graph with vertices $r, a, b \in V$ ($a \ne b$) such that
$ra, rb \in E(G)$ and $\deg(a) = \deg(b) = 1$. Then any minimum dominating set $D$ of $G$ contains
$r$. -/
theorem mem_of_isMinDominatingSet_of_two_pendant [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r a b : V} (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b)
    (hda : G.degree a = 1) (hdb : G.degree b = 1) {D : Finset V} (hD : G.IsMinDominatingSet D) :
    r ∈ D := by
  classical
  by_contra hr
  have ha : a ∈ D := mem_of_isDominatingSet_of_degree_eq_one G hD.isDominatingSet hra hda hr
  have hb : b ∈ D := mem_of_isDominatingSet_of_degree_eq_one G hD.isDominatingSet hrb hdb hr
  have hD'dom : G.IsDominatingSet ((insert r ((D.erase a).erase b) : Finset V) : Set V) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hu
    by_cases hua : u = a
    · exact ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r _), hua ▸ hra.symm⟩
    · by_cases hub : u = b
      · exact ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r _), hub ▸ hrb.symm⟩
      · obtain ⟨v, hvD, hadj⟩ := hD.isDominatingSet u
          (fun h ↦ hu.2 (Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, h⟩⟩))
        have hva : v ≠ a := fun h ↦
          hu.1 ((adj_iff_eq_of_degree_eq_one G hra hda).mp (h ▸ hadj.symm))
        have hvb : v ≠ b := fun h ↦
          hu.1 ((adj_iff_eq_of_degree_eq_one G hrb hdb).mp (h ▸ hadj.symm))
        exact ⟨v, Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvD⟩⟩)),
          hadj⟩
  have := Finset.card_erase_add_one ha
  have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  have := Finset.card_insert_le r ((D.erase a).erase b)
  have := G.dominationNumber_le_of_isDominatingSet hD'dom
  have := hD.card_eq
  omega

/-- If $r$ is adjacent to two distinct pendant vertices $a, b$ ($\deg(a) = \deg(b) = 1$), then
removing the pendant edge $ra$ increases the domination number of $G$ by $1$. -/
theorem dominationNumber_deleteEdges_pendant [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r a b : V} (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b) (hda : G.degree a = 1)
    (hdb : G.degree b = 1) :
    (G.deleteEdges {s(r, a)}).dominationNumber = G.dominationNumber + 1 := by
  classical
  refine le_antisymm (dominationNumber_deleteEdges_singleton_le G s(r, a)) ?_
  obtain ⟨B', hB'min⟩ := (G.deleteEdges {s(r, a)}).exists_isMinDominatingSet
  have ha_iso : ∀ v : V, ¬ (G.deleteEdges {s(r, a)}).Adj a v := fun v ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    rintro ⟨hadj, hne⟩
    exact hne (((adj_iff_eq_of_degree_eq_one G hra hda).mp hadj) ▸ Sym2.eq_swap)
  have ha_mem : a ∈ B' := by
    by_contra ha; obtain ⟨v, _, hadj⟩ := hB'min.isDominatingSet a ha; exact ha_iso v hadj
  have hB'domG : G.IsDominatingSet (B' : Set V) :=
    hB'min.isDominatingSet.of_le (G.deleteEdges_le _)
  have := G.dominationNumber_le_of_isDominatingSet hB'domG
  have := hB'min.card_eq
  by_contra! hlt
  have hB'minG : G.IsMinDominatingSet B' :=
    (isMinDominatingSet_iff G B').mpr ⟨hB'domG, by omega⟩
  have hr_mem : r ∈ B' := mem_of_isMinDominatingSet_of_two_pendant G hab hra hrb hda hdb hB'minG
  have hrB : r ∈ B'.erase a := Finset.mem_erase.mpr ⟨G.ne_of_adj hra, hr_mem⟩
  have hBdom : G.IsDominatingSet ((B'.erase a : Finset V) : Set V) := by
    intro u hu
    by_cases hua : u = a
    · exact ⟨r, Finset.mem_coe.mpr hrB, hua ▸ hra.symm⟩
    · obtain ⟨v, hvB', hadj⟩ := hB'min.isDominatingSet u
        (fun h ↦ hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hua, h⟩)))
      have hva : v ≠ a := fun h ↦ ha_iso u (h ▸ hadj.symm)
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hva, hvB'⟩), G.deleteEdges_le _ hadj⟩
  have := Finset.card_erase_add_one ha_mem
  have := G.dominationNumber_le_of_isDominatingSet hBdom
  omega

/-- Let $G = (V, E)$ be a finite simple graph with vertices $r, a, b \in V$ ($a \ne b$) such that
$ra, rb \in E(G)$ and $\deg(a) = \deg(b) = 1$. Then $\mathrm{Sb}_1(G) = 1$. -/
theorem syncBondageNumber_one_eq_one_of_two_pendant [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r a b : V} (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b)
    (hda : G.degree a = 1) (hdb : G.degree b = 1) :
    syncBondageNumber G 1 = 1 := by
  classical
  have h1sync : IsKSyncBondageSet G 1 {s(r, a)} := by
    rw [isKSyncBondageSet_iff, Finset.coe_singleton, Set.singleton_subset_iff, mem_edgeSet]
    exact ⟨hra, dominationNumber_deleteEdges_pendant G hab hra hrb hda hdb⟩
  have hle : syncBondageNumber G 1 ≤ 1 := by
    simpa using syncBondageNumber_le_of_isKSyncBondageSet h1sync
  exact le_antisymm hle
    (le_syncBondageNumber G ((exists_isKSyncBondageSet_iff G 1).mp ⟨{s(r, a)}, h1sync⟩))

/-- If $r$ is adjacent to two distinct pendant vertices $a, b$ ($\deg(a) = \deg(b) = 1$), then
$b(G) = 1$. -/
theorem bondageNumber_eq_one_of_two_pendant [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r a b : V} (hab : a ≠ b) (hra : G.Adj r a) (hrb : G.Adj r b) (hda : G.degree a = 1)
    (hdb : G.degree b = 1) : bondageNumber G = 1 := by
  rw [bondageNumber_eq_syncBondageNumber_one]
  exact syncBondageNumber_one_eq_one_of_two_pendant G hab hra hrb hda hdb

/-- The finset of pendant neighbors (degree-$1$ neighbors) of $r$ in $G$. -/
def pendantNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Finset V :=
  Finset.univ.filter fun a : V ↦ G.degree a = 1 ∧ G.Adj r a

@[simp]
lemma mem_pendantNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r a : V) :
    a ∈ pendantNeighbors G r ↔ G.degree a = 1 ∧ G.Adj r a := by simp [pendantNeighbors]

lemma pendantNeighbors_subset_neighborFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) : pendantNeighbors G r ⊆ G.neighborFinset r := fun a ha ↦
  (mem_neighborFinset G r a).mpr ((mem_pendantNeighbors G r a).mp ha).2

lemma card_pendantNeighbors_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (pendantNeighbors G r).card ≤ G.degree r :=
  Finset.card_le_card (pendantNeighbors_subset_neighborFinset G r)

lemma disjoint_pendantNeighbors_of_ne [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r₁ r₂ : V} (hne : r₁ ≠ r₂) :
    Disjoint (pendantNeighbors G r₁) (pendantNeighbors G r₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_pendantNeighbors] at ha₁ ha₂
  exact hne ((adj_iff_eq_of_degree_eq_one G ha₁.2 ha₁.1).mp ha₂.2.symm).symm

/-- For a subset $R \subseteq V$, the set
$A = \{a \in V : \deg(a) = 1 \text{ and } \exists r \in R, ra \in E(G)\}$ is the disjoint union of
`pendantNeighbors G r` over $r \in R$. -/
theorem filter_degree_one_adj_eq_biUnion_pendantNeighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    (Finset.univ.filter fun a : V ↦ G.degree a = 1 ∧ ∃ r ∈ R, G.Adj r a) =
      R.biUnion (pendantNeighbors G) := by ext a; simp; aesop

/-- When every $r \in R$ has at least two pendant neighbors, $|A| - |R| = \sum_{r \in R}
(|P(r)| - 1)$. -/
theorem card_pendant_set_sub_card_eq_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Finset V} (hR : ∀ r ∈ R, 2 ≤ (pendantNeighbors G r).card) :
    (Finset.univ.filter fun a : V ↦ G.degree a = 1 ∧ ∃ r ∈ R, G.Adj r a).card - R.card =
      ∑ r ∈ R, ((pendantNeighbors G r).card - 1) := by
  classical
  rw [filter_degree_one_adj_eq_biUnion_pendantNeighbors,
    Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ disjoint_pendantNeighbors_of_ne G hne)]
  have hsum1 : R.card = ∑ r ∈ R, 1 := by simp
  have hsplit :
      (∑ r ∈ R, ((pendantNeighbors G r).card - 1)) + ∑ r ∈ R, 1 =
        ∑ r ∈ R, (pendantNeighbors G r).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := hR r hr; omega
  omega

private lemma pendantNeighbors_deleteEdges_pendant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Finset V} (hR : ∀ r ∈ R, 2 ≤ (pendantNeighbors G r).card)
    {r₀ a b : V} (hr₀ : r₀ ∈ R) (hab : a ≠ b) (ha : a ∈ pendantNeighbors G r₀)
    (hb : b ∈ pendantNeighbors G r₀) {r : V} (hr : r ∈ R) :
    pendantNeighbors (G.deleteEdges {s(r₀, a)}) r = (pendantNeighbors G r).erase a := by
  rcases (mem_pendantNeighbors G r₀ a).mp ha with ⟨hda, hr₀a⟩
  rcases (mem_pendantNeighbors G r₀ b).mp hb with ⟨hdb, hr₀b⟩
  have hdeg_unchanged :
      ∀ x : V, x ≠ a → x ≠ r₀ → (G.deleteEdges {s(r₀, a)}).degree x = G.degree x := by
    intro x hxa hxr₀
    suffices hnb : (G.deleteEdges {s(r₀, a)}).neighborFinset x = G.neighborFinset x by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb]
    ext y
    simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      and_iff_left_iff_imp]
    rintro _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hxr₀ rfl
    · exact hxa rfl
  ext x
  simp only [mem_pendantNeighbors, Finset.mem_erase]
  refine ⟨fun ⟨hdeg', hadj'⟩ ↦ ?_, fun ⟨hxa, hdeg, hadj⟩ ↦ ?_⟩
  · have hxa : x ≠ a := by
      intro hxa; subst x
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj'
      have hrr₀ : r = r₀ := (adj_iff_eq_of_degree_eq_one G hr₀a hda).mp hadj'.1.symm
      subst hrr₀; exact hadj'.2 rfl
    have hxr₀ : x ≠ r₀ := by
      intro hxr₀; subst x
      have hbr : b ≠ r := by
        rintro rfl; have := (hR b hr).trans (card_pendantNeighbors_le_degree G b); omega
      have hb_mem : b ∈ (G.deleteEdges {s(r₀, a)}).neighborFinset r₀ := by
        rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hr₀b, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hab h2.symm
        · exact (G.ne_of_adj hr₀a) h1
      have hr_mem : r ∈ (G.deleteEdges {s(r₀, a)}).neighborFinset r₀ :=
        (mem_neighborFinset (G.deleteEdges {s(r₀, a)}) r₀ r).mpr hadj'.symm
      have h2le : 2 ≤ (G.deleteEdges {s(r₀, a)}).degree r₀ := by
        rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hbr]
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hzr
        · exact hb_mem
        · exact Finset.mem_singleton.mp hzr ▸ hr_mem
      omega
    rw [hdeg_unchanged x hxa hxr₀] at hdeg'
    exact ⟨hxa, hdeg', G.deleteEdges_le _ hadj'⟩
  · have hxr₀ : x ≠ r₀ := by
      intro hxr₀; subst x
      have := (hR r₀ hr₀).trans (card_pendantNeighbors_le_degree G r₀); omega
    rw [hdeg_unchanged x hxa hxr₀]
    refine ⟨hdeg, ?_⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hadj, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact hxa rfl
    · exact hxr₀ rfl

private theorem exists_isKSyncBondageSet_card_eq_of_pendant [Fintype V] :
    ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V),
      (∀ r ∈ R, 2 ≤ (pendantNeighbors G r).card) →
      (∑ r ∈ R, ((pendantNeighbors G r).card - 1)) = k →
      ∃ E : Finset (Sym2 V), IsKSyncBondageSet G k E ∧ E.card = k
  | 0, G, _, R, _, _ => ⟨∅, (isKSyncBondageSet_iff G 0 ∅).mpr ⟨by simp, by simp⟩, by simp⟩
  | k + 1, G, _, R, hR, hsum => by
    classical
    have hRne : R.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hsum
    obtain ⟨r₀, hr₀⟩ := hRne
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hR r₀ hr₀)
    rcases (mem_pendantNeighbors G r₀ a).mp ha with ⟨hda, hr₀a⟩
    rcases (mem_pendantNeighbors G r₀ b).mp hb with ⟨hdb, hr₀b⟩
    let G' := G.deleteEdges {s(r₀, a)}
    have hG'dom : G'.dominationNumber = G.dominationNumber + 1 :=
      dominationNumber_deleteEdges_pendant G hab hr₀a hr₀b hda hdb
    have hP_r₀ : pendantNeighbors G' r₀ = (pendantNeighbors G r₀).erase a :=
      pendantNeighbors_deleteEdges_pendant G hR hr₀ hab ha hb hr₀
    have hP_other : ∀ r ∈ R.erase r₀, pendantNeighbors G' r = pendantNeighbors G r := fun r hr ↦ by
      rw [pendantNeighbors_deleteEdges_pendant G hR hr₀ hab ha hb (Finset.mem_of_mem_erase hr),
        Finset.erase_eq_of_notMem]
      exact fun ha_r ↦
        Finset.disjoint_left.mp (disjoint_pendantNeighbors_of_ne G (Finset.ne_of_mem_erase hr).symm)
          ha ha_r
    let R' : Finset V := if (pendantNeighbors G r₀).card = 2 then R.erase r₀ else R
    have hR' : ∀ r ∈ R', 2 ≤ (pendantNeighbors G' r).card := by
      intro r hr; dsimp [R'] at hr; split_ifs at hr with hcard2
      · rw [hP_other r hr]; exact hR r (Finset.mem_of_mem_erase hr)
      · by_cases hrr₀ : r = r₀
        · subst hrr₀; rw [hP_r₀]
          have := Finset.card_erase_add_one ha; have := hR r hr₀; omega
        · rw [hP_other r (Finset.mem_erase.mpr ⟨hrr₀, hr⟩)]; exact hR r hr
    have hsum' : (∑ r ∈ R', ((pendantNeighbors G' r).card - 1)) = k := by
      rw [← Finset.add_sum_erase _ _ hr₀] at hsum
      have hrest_eq :
          ∑ r ∈ R.erase r₀, ((pendantNeighbors G' r).card - 1) =
            ∑ r ∈ R.erase r₀, ((pendantNeighbors G r).card - 1) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hP_other r hr]
      dsimp [R']; split_ifs with hcard2
      · rw [hrest_eq]; omega
      · rw [← Finset.add_sum_erase _ _ hr₀, hrest_eq, hP_r₀]
        have := Finset.card_erase_add_one ha; have := hR r₀ hr₀; omega
    obtain ⟨E', hE', hE'card⟩ :=
      exists_isKSyncBondageSet_card_eq_of_pendant k G' R' hR' hsum'
    have hsa_notMem : s(r₀, a) ∉ E' := fun hmem ↦ by
      have hedge := hE'.subset_edgeSet (Finset.mem_coe.mpr hmem)
      dsimp [G'] at hedge; rw [edgeSet_deleteEdges] at hedge
      exact hedge.2 (Set.mem_singleton _)
    refine ⟨insert s(r₀, a) E', (isKSyncBondageSet_iff G (k + 1) _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff, mem_edgeSet]
      refine ⟨hr₀a, hE'.subset_edgeSet.trans ?_⟩
      dsimp [G']; rw [edgeSet_deleteEdges]; exact Set.sdiff_subset
    · have hdel :
          G.deleteEdges ((insert s(r₀, a) E' : Finset (Sym2 V)) : Set (Sym2 V)) =
            G'.deleteEdges (E' : Set (Sym2 V)) := by
        dsimp [G']; rw [Finset.coe_insert, Set.insert_eq, ← deleteEdges_deleteEdges]
      rw [hdel, hE'.dominationNumber_deleteEdges_eq, hG'dom]; omega
    · rw [Finset.card_insert_of_notMem hsa_notMem, hE'card]

/-- Let $R \subseteq V$ be such that every $r \in R$ is incident to at least two pendant edges
in $E(G)$. If $A = \{a \in V : \deg(a) = 1 \text{ and } a \text{ is adjacent to a vertex in } R\}$,
then $\mathrm{Sb}_{|A| - |R|}(G) = |A| - |R|$. -/
theorem syncBondageNumber_pendant_set_eq_card_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Finset V}
    (hR : ∀ r ∈ R, 2 ≤ (Finset.univ.filter fun a : V ↦ G.degree a = 1 ∧ G.Adj r a).card) :
    let A : Finset V := Finset.univ.filter fun a : V ↦ G.degree a = 1 ∧ ∃ r ∈ R, G.Adj r a
    syncBondageNumber G (A.card - R.card) = A.card - R.card := by
  intro A
  have hsum : (∑ r ∈ R, ((pendantNeighbors G r).card - 1)) = A.card - R.card :=
    (card_pendant_set_sub_card_eq_sum G hR).symm
  obtain ⟨E, hE, hEcard⟩ :=
    exists_isKSyncBondageSet_card_eq_of_pendant (A.card - R.card) G R hR hsum
  have hle : syncBondageNumber G (A.card - R.card) ≤ A.card - R.card :=
    (syncBondageNumber_le_of_isKSyncBondageSet hE).trans_eq hEcard
  have hk : G.dominationNumber + (A.card - R.card) ≤ Fintype.card V :=
    (exists_isKSyncBondageSet_iff G (A.card - R.card)).mp ⟨E, hE⟩
  exact le_antisymm hle (le_syncBondageNumber G hk)

end Papers.arxiv_2208_07484
