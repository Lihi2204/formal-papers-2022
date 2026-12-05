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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.Domination.Unique

/-!
# Background and Definitions for the $k$-Synchronous Bondage Number

Formalizes the foundational definitions and basic properties of bondage sets, minimum bondage
graphs, and the $k$-synchronous bondage number from Anaya, Belmonte, Shank, Sinani, and Walker,
*Generalized Bondage Number: The $k$-synchronous bondage number of a graph* (`arXiv:2208.07484`).

## Main declarations

- **Edge-deletion domination monotonicity and single-edge step bound**:
  `dominationNumber_anti`, `dominationNumber_le_deleteEdges`,
  `dominationNumber_deleteEdges_singleton_le`, `dominationNumber_deleteEdges_le_add_card`,
  `dominationNumber_bot_eq_card`, `exists_subset_dominationNumber_deleteEdges_eq`.
- **Bondage sets, bondage graphs, and bondage number**:
  `IsBondageSet`, `IsMinBondageSet`, `bondageNumber`, `setBondageNumber`,
  `bondageGraphs`, `minBondageGraphs`, `IsMinBondageSet.dominationNumber_deleteEdges_eq`.
- **$k$-synchronous bondage**:
  `IsKSyncBondageSet`, `IsMinKSyncBondageSet`, `syncBondageNumber`,
  `exists_isKSyncBondageSet_iff`, `exists_isMinKSyncBondageSet`,
  `syncBondageNumber_eq_sInf_isKSyncBondageSet`, `bondageNumber_eq_of_iso`,
  `syncBondageNumber_eq_of_iso`, `bondageNumber_eq_syncBondageNumber_one`,
  `le_syncBondageNumber`.

## Source correspondence

- `KSynchronousBondage.tex`, Section 2 (lines 71–89): `IsBondageSet`, `IsMinBondageSet`,
  `bondageNumber`, `setBondageNumber`, `bondageGraphs`, `minBondageGraphs`,
  `IsMinBondageSet.dominationNumber_deleteEdges_eq`, `exists_isKSyncBondageSet_iff`.
- `KSynchronousBondage.tex`, Definition 2.1 (lines 91–93): `IsKSyncBondageSet`.
- `KSynchronousBondage.tex`, Definition 2.2 (lines 97–99): `IsMinKSyncBondageSet`.
- `KSynchronousBondage.tex`, Definition 2.3 (lines 103–105): `syncBondageNumber`.
- `KSynchronousBondage.tex`, Proposition 2.4 (lines 111–113):
  `bondageNumber_eq_syncBondageNumber_one`.
- `KSynchronousBondage.tex`, Proposition 4.1 (lines 236–238):
  `le_syncBondageNumber`.
-/

public section

namespace Papers.arxiv_2208_07484

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Edge-Deletion Domination Bounds and Discrete Intermediate Value Property -/

/-- If `G ≤ H` (i.e. `G` is a spanning subgraph of `H`), then $\gamma(H) \le \gamma(G)$. -/
theorem dominationNumber_anti [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact (H.dominationNumber_le_of_isDominatingSet (hS.of_le h)).trans_eq hcard

/-- Deleting a set of edges cannot decrease the domination number:
$\gamma(G) \le \gamma(G - s)$. -/
theorem dominationNumber_le_deleteEdges [Fintype V] (G : SimpleGraph V) (s : Set (Sym2 V)) :
    G.dominationNumber ≤ (G.deleteEdges s).dominationNumber :=
  dominationNumber_anti (G.deleteEdges_le s)

/-- The domination number of the edgeless graph $\bot$ on a finite vertex type `V` equals
`|V|`. -/
theorem dominationNumber_bot_eq_card [Fintype V] :
    (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu
    obtain ⟨v, _, hadj⟩ := hS u hu
    exact (bot_adj u v).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

/-- Removing a single edge $e$ increases the domination number by at most $1$:
$\gamma(G - \{e\}) \le \gamma(G) + 1$. -/
theorem dominationNumber_deleteEdges_singleton_le [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).dominationNumber ≤ G.dominationNumber + 1 := by
  classical
  induction e with | h a b =>
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  by_cases ha : a ∈ S
  · have hdom : (G.deleteEdges {s(a, b)}).IsDominatingSet ((insert b S : Finset V) : Set V) := by
      intro u hu
      have hu' : u ≠ b ∧ u ∉ S := by simpa using hu
      obtain ⟨v, hv, hadj⟩ := hS u hu'.2
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv), ?_⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hadj, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hu'.2 ha
      · exact hu'.1 rfl
    exact ((G.deleteEdges {s(a, b)}).dominationNumber_le_of_isDominatingSet hdom).trans
      ((Finset.card_insert_le b S).trans (by omega))
  · have hdom : (G.deleteEdges {s(a, b)}).IsDominatingSet ((insert a S : Finset V) : Set V) := by
      intro u hu
      have hu' : u ≠ a ∧ u ∉ S := by simpa using hu
      obtain ⟨v, hv, hadj⟩ := hS u hu'.2
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv), ?_⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hadj, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hu'.1 rfl
      · exact ha hv
    exact ((G.deleteEdges {s(a, b)}).dominationNumber_le_of_isDominatingSet hdom).trans
      ((Finset.card_insert_le a S).trans (by omega))

/-- Removing a finite set of edges $E$ increases the domination number by at most $|E|$:
$\gamma(G - E) \le \gamma(G) + |E|$. -/
theorem dominationNumber_deleteEdges_le_add_card [Fintype V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    (G.deleteEdges (E : Set (Sym2 V))).dominationNumber ≤ G.dominationNumber + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    have hdel : G.deleteEdges ((insert e E : Finset (Sym2 V)) : Set (Sym2 V)) =
        (G.deleteEdges (E : Set (Sym2 V))).deleteEdges {e} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
    rw [hdel, Finset.card_insert_of_notMem he]
    exact (dominationNumber_deleteEdges_singleton_le (G.deleteEdges (E : Set (Sym2 V))) e).trans
      (by omega)

/-- Discrete intermediate value property for edge deletion: if removing $E$ achieves domination
number at least $\gamma(G) + k$, then there exists a subset $E' \subseteq E$ such that
$\gamma(G - E') = \gamma(G) + k$. -/
theorem exists_subset_dominationNumber_deleteEdges_eq [Fintype V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) {k : ℕ}
    (hk : G.dominationNumber + k ≤ (G.deleteEdges (E : Set (Sym2 V))).dominationNumber) :
    ∃ E' ⊆ E, (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber = G.dominationNumber + k := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, deleteEdges_empty] at hk
    exact ⟨∅, Finset.Subset.refl _, by simp; omega⟩
  | @insert e E he ih =>
    by_cases hE : G.dominationNumber + k ≤ (G.deleteEdges (E : Set (Sym2 V))).dominationNumber
    · obtain ⟨E', hE'sub, hE'eq⟩ := ih hE
      exact ⟨E', hE'sub.trans (Finset.subset_insert e E), hE'eq⟩
    · have hdel : G.deleteEdges ((insert e E : Finset (Sym2 V)) : Set (Sym2 V)) =
          (G.deleteEdges (E : Set (Sym2 V))).deleteEdges {e} := by
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
      have hstep :=
        dominationNumber_deleteEdges_singleton_le (G.deleteEdges (E : Set (Sym2 V))) e
      rw [← hdel] at hstep
      exact ⟨insert e E, Finset.Subset.refl _, by omega⟩

/-- Removing all edges of $G$ produces the edgeless graph $\bot$. -/
theorem deleteEdges_edgeSet_eq_bot (G : SimpleGraph V) :
    G.deleteEdges G.edgeSet = ⊥ := by
  ext u v
  simp

/-- For every finite simple graph $G$, there exists a finite subset $E \subseteq E(G)$
whose deletion produces $\bot$. -/
theorem exists_finset_subset_edgeSet_deleteEdges_eq_bot [Finite V] (G : SimpleGraph V) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
      G.deleteEdges (E : Set (Sym2 V)) = ⊥ := by
  classical
  cases nonempty_fintype V
  refine ⟨G.edgeFinset, by simp, ?_⟩
  rw [coe_edgeFinset, deleteEdges_edgeSet_eq_bot]

/-! ### 2. Bondage Sets, Bondage Number, and Bondage Graphs -/

/-- A subset of edges $E \subseteq E(G)$ is a **bondage set** of $G$ if
$\gamma(G - E) > \gamma(G)$. -/
def IsBondageSet [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
    G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber

lemma isBondageSet_def [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    IsBondageSet G E =
      ((E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber) := by
  rfl

@[simp]
lemma isBondageSet_iff [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    IsBondageSet G E ↔
      (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber := by
  rfl

/-- A subset of edges $E \subseteq E(G)$ is a **minimum bondage set** of $G$ if it is a bondage
set of minimum cardinality among all bondage sets of $G$. -/
def IsMinBondageSet [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  IsBondageSet G E ∧
    ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
      (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber ≤ G.dominationNumber

lemma isMinBondageSet_def [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    IsMinBondageSet G E =
      (IsBondageSet G E ∧
        ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
          (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber ≤ G.dominationNumber) := by
  rfl

@[simp]
lemma isMinBondageSet_iff [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    IsMinBondageSet G E ↔
      IsBondageSet G E ∧
        ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
          (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber ≤ G.dominationNumber := by
  rfl

/-- If $E$ is a minimum bondage set of $G$, then $\gamma(G - E) = \gamma(G) + 1$, since removing
any single edge increases the domination number by at most one. -/
theorem IsMinBondageSet.dominationNumber_deleteEdges_eq [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : IsMinBondageSet G E) :
    (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + 1 := by
  classical
  rcases hE with ⟨⟨hsub, hlt⟩, hmin⟩
  have hne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hlt
  obtain ⟨e, he⟩ := hne
  have hcard : (E.erase e).card < E.card := Finset.card_erase_lt_of_mem he
  have hsub' : ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet :=
    (Finset.coe_subset.mpr (Finset.erase_subset e E)).trans hsub
  have hle := hmin (E.erase e) hsub' hcard
  have hdel : G.deleteEdges (E : Set (Sym2 V)) =
      (G.deleteEdges ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V))).deleteEdges {e} := by
    rw [deleteEdges_deleteEdges, Set.union_comm, ← Set.insert_eq, ← Finset.coe_insert,
      Finset.insert_erase he]
  have hstep :=
    dominationNumber_deleteEdges_singleton_le
      (G.deleteEdges ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V))) e
  rw [← hdel] at hstep
  omega

/-- Every minimum bondage set has positive cardinality ($|E| \ge 1$). -/
theorem IsMinBondageSet.one_le_card [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : IsMinBondageSet G E) : 1 ≤ E.card := by
  have h := dominationNumber_deleteEdges_le_add_card G E
  have heq := hE.dominationNumber_deleteEdges_eq
  omega

/-- The **bondage number** $b(G)$ of a finite graph $G$: the smallest cardinality of a bondage set
of $G$. -/
noncomputable def bondageNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ E.card = m}

lemma bondageNumber_def [Fintype V] (G : SimpleGraph V) :
    bondageNumber G = sInf {m : ℕ | ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ E.card = m} := by
  rfl

/-- Given a set of graphs $\mathcal{G}$, the **minimum bondage number of $\mathcal{G}$** is
$b(\mathcal{G}) = \min\{b(G) : G \in \mathcal{G}\}$. -/
noncomputable def setBondageNumber [Fintype V] (𝒢 : Set (SimpleGraph V)) : ℕ :=
  sInf (bondageNumber '' 𝒢)

lemma setBondageNumber_def [Fintype V] (𝒢 : Set (SimpleGraph V)) :
    setBondageNumber 𝒢 = sInf (bondageNumber '' 𝒢) := by
  rfl

/-- The **bondage graphs** $\mathrm{BG}(G)$ of $G$: the set of all graphs $G' = G - E$ for
some bondage set $E \subseteq E(G)$. -/
def bondageGraphs [Fintype V] (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {G' | ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V))}

lemma bondageGraphs_def [Fintype V] (G : SimpleGraph V) :
    bondageGraphs G =
      {G' | ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V))} := by
  rfl

@[simp]
lemma mem_bondageGraphs_iff [Fintype V] (G G' : SimpleGraph V) :
    G' ∈ bondageGraphs G ↔
      ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V)) := by
  rfl

/-- The **minimum bondage graphs** $\mathrm{MBG}(G)$ of $G$: the set of all graphs
$G' = G - E$ for any minimum bondage set $E \subseteq E(G)$. -/
def minBondageGraphs [Fintype V] (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {G' | ∃ E : Finset (Sym2 V), IsMinBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V))}

lemma minBondageGraphs_def [Fintype V] (G : SimpleGraph V) :
    minBondageGraphs G =
      {G' | ∃ E : Finset (Sym2 V), IsMinBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V))} :=
  by rfl

@[simp]
lemma mem_minBondageGraphs_iff [Fintype V] (G G' : SimpleGraph V) :
    G' ∈ minBondageGraphs G ↔
      ∃ E : Finset (Sym2 V), IsMinBondageSet G E ∧ G' = G.deleteEdges (E : Set (Sym2 V)) := by
  rfl

/-- Every minimum bondage graph of $G$ is a bondage graph of $G$:
$\mathrm{MBG}(G) \subseteq \mathrm{BG}(G)$. -/
theorem minBondageGraphs_subset_bondageGraphs [Fintype V] (G : SimpleGraph V) :
    minBondageGraphs G ⊆ bondageGraphs G := by
  rintro G' ⟨E, ⟨hE, _⟩, rfl⟩
  exact ⟨E, hE, rfl⟩

/-! ### 3. $k$-Synchronous Bondage Sets and $k$-Synchronous Bondage Number -/

/-- Given a graph $G = (V, E)$ and $k \in \mathbb{N}$, a subset of edges $E \subseteq E(G)$ is a
**$k$-synchronous bondage set** if $\gamma(G - E) = \gamma(G) + k$. -/
def IsKSyncBondageSet [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) : Prop :=
  (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + k

lemma isKSyncBondageSet_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) :
    IsKSyncBondageSet G k E =
      ((E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + k) := by
  rfl

@[simp]
lemma isKSyncBondageSet_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) :
    IsKSyncBondageSet G k E ↔
      (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (G.deleteEdges (E : Set (Sym2 V))).dominationNumber = G.dominationNumber + k := by
  rfl

/-- Given a graph $G = (V, E)$ and $k \in \mathbb{N}$, a set $E \subseteq E(G)$ is a **minimum
$k$-synchronous bondage set** if $\gamma(G - E) = \gamma(G) + k$ and for all $E' \subseteq E(G)$
with $|E'| < |E|$, $\gamma(G - E') < \gamma(G) + k$. -/
def IsMinKSyncBondageSet [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) : Prop :=
  IsKSyncBondageSet G k E ∧
    ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
      (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber < G.dominationNumber + k

lemma isMinKSyncBondageSet_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) :
    IsMinKSyncBondageSet G k E =
      (IsKSyncBondageSet G k E ∧
        ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
          (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber < G.dominationNumber + k) := by
  rfl

@[simp]
lemma isMinKSyncBondageSet_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) (E : Finset (Sym2 V)) :
    IsMinKSyncBondageSet G k E ↔
      IsKSyncBondageSet G k E ∧
        ∀ E' : Finset (Sym2 V), (E' : Set (Sym2 V)) ⊆ G.edgeSet → E'.card < E.card →
          (G.deleteEdges (E' : Set (Sym2 V))).dominationNumber < G.dominationNumber + k := by
  rfl

/-- Given a graph $G = (V, E)$ and $k \in \mathbb{N}$, the **$k$-synchronous bondage number**
$\mathrm{Sb}_k(G)$ is the size of a minimum $k$-synchronous bondage set. -/
noncomputable def syncBondageNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ E : Finset (Sym2 V), IsMinKSyncBondageSet G k E ∧ E.card = m}

lemma syncBondageNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    syncBondageNumber G k =
      sInf {m : ℕ | ∃ E : Finset (Sym2 V), IsMinKSyncBondageSet G k E ∧ E.card = m} := by
  rfl

/-- Characterization of minimality among $k$-synchronous bondage sets: a $k$-synchronous bondage
set $E$ is a minimum $k$-synchronous bondage set if and only if no $k$-synchronous bondage set
$E'$ has strictly smaller cardinality. -/
theorem isMinKSyncBondageSet_iff_forall_isKSyncBondageSet_card_le [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (E : Finset (Sym2 V)) :
    IsMinKSyncBondageSet G k E ↔
      IsKSyncBondageSet G k E ∧
        ∀ E' : Finset (Sym2 V), IsKSyncBondageSet G k E' → E.card ≤ E'.card := by
  refine ⟨fun ⟨hE, hmin⟩ ↦ ⟨hE, fun E' ⟨hsub', heq'⟩ ↦ ?_⟩,
    fun ⟨hE, hmin⟩ ↦ ⟨hE, fun E' hsub' hlt ↦ ?_⟩⟩
  · by_contra! hlt
    exact (hmin E' hsub' hlt).ne heq'
  · by_contra! hge
    obtain ⟨E'', hE''sub, hE''eq⟩ := exists_subset_dominationNumber_deleteEdges_eq G E' hge
    have hsub'' : (E'' : Set (Sym2 V)) ⊆ G.edgeSet :=
      (Finset.coe_subset.mpr hE''sub).trans hsub'
    have hle : E.card ≤ E''.card := hmin E'' ⟨hsub'', hE''eq⟩
    have hcard'' : E''.card ≤ E'.card := Finset.card_le_card hE''sub
    omega

/-- A $k$-synchronous bondage set exists in $G$ if and only if $\gamma(G) + k \le |V|$. -/
theorem exists_isKSyncBondageSet_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (∃ E : Finset (Sym2 V), IsKSyncBondageSet G k E) ↔ G.dominationNumber + k ≤ Fintype.card V := by
  refine ⟨fun ⟨E, _, heq⟩ ↦ heq ▸ (G.deleteEdges (E : Set (Sym2 V))).dominationNumber_le_card,
    fun hk ↦ ?_⟩
  obtain ⟨Eall, hsub, hbot⟩ := exists_finset_subset_edgeSet_deleteEdges_eq_bot G
  have hge : G.dominationNumber + k ≤ (G.deleteEdges (Eall : Set (Sym2 V))).dominationNumber := by
    rw [hbot, dominationNumber_bot_eq_card]
    exact hk
  obtain ⟨E', hE'sub, hE'eq⟩ := exists_subset_dominationNumber_deleteEdges_eq G Eall hge
  exact ⟨E', (Finset.coe_subset.mpr hE'sub).trans hsub, hE'eq⟩

/-- The infimum over minimum $k$-synchronous bondage sets coincides with the infimum over all
$k$-synchronous bondage sets. -/
theorem syncBondageNumber_eq_sInf_isKSyncBondageSet [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    syncBondageNumber G k =
      sInf {m : ℕ | ∃ E : Finset (Sym2 V), IsKSyncBondageSet G k E ∧ E.card = m} := by
  rw [syncBondageNumber_def]
  let S₁ := {m : ℕ | ∃ E : Finset (Sym2 V), IsMinKSyncBondageSet G k E ∧ E.card = m}
  let S₂ := {m : ℕ | ∃ E : Finset (Sym2 V), IsKSyncBondageSet G k E ∧ E.card = m}
  change sInf S₁ = sInf S₂
  by_cases hne : S₂.Nonempty
  · have hmem₂ : sInf S₂ ∈ S₂ := Nat.sInf_mem hne
    obtain ⟨E, hE, hcard⟩ := hmem₂
    have hminE : IsMinKSyncBondageSet G k E := by
      rw [isMinKSyncBondageSet_iff_forall_isKSyncBondageSet_card_le]
      refine ⟨hE, fun E' hE' ↦ ?_⟩
      rw [hcard]
      exact Nat.sInf_le ⟨E', hE', rfl⟩
    have hmem₁ : sInf S₂ ∈ S₁ := ⟨E, hminE, hcard⟩
    refine le_antisymm (Nat.sInf_le hmem₁) ?_
    exact le_csInf ⟨sInf S₂, hmem₁⟩ fun m ⟨E', ⟨hE', _⟩, hm⟩ ↦ Nat.sInf_le ⟨E', hE', hm⟩
  · have hemp₂ : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp₁ : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m ⟨E, ⟨hE, _⟩, hm⟩ ↦
      hne ⟨m, E, hE, hm⟩
    rw [hemp₁, hemp₂]

/-- Under the standing assumption $\gamma(G) + k \le |V|$, there exists a minimum $k$-synchronous
bondage set $E$ of cardinality $\mathrm{Sb}_k(G)$. -/
theorem exists_isMinKSyncBondageSet [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.dominationNumber + k ≤ Fintype.card V) :
    ∃ E : Finset (Sym2 V), IsMinKSyncBondageSet G k E ∧ E.card = syncBondageNumber G k := by
  obtain ⟨E₀, hE₀⟩ := (exists_isKSyncBondageSet_iff G k).mpr hk
  have hne : {m : ℕ | ∃ E : Finset (Sym2 V), IsKSyncBondageSet G k E ∧ E.card = m}.Nonempty :=
    ⟨E₀.card, E₀, hE₀, rfl⟩
  rw [syncBondageNumber_eq_sInf_isKSyncBondageSet]
  obtain ⟨E, hE, hcard⟩ := Nat.sInf_mem hne
  refine ⟨E, ?_, hcard⟩
  rw [isMinKSyncBondageSet_iff_forall_isKSyncBondageSet_card_le]
  refine ⟨hE, fun E' hE' ↦ ?_⟩
  rw [hcard]
  exact Nat.sInf_le ⟨E', hE', rfl⟩

/-- If $E$ is a $k$-synchronous bondage set of $G$, then $\mathrm{Sb}_k(G) \le |E|$. -/
theorem syncBondageNumber_le_of_isKSyncBondageSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (hE : IsKSyncBondageSet G k E) :
    syncBondageNumber G k ≤ E.card := by
  rw [syncBondageNumber_eq_sInf_isKSyncBondageSet]
  exact Nat.sInf_le ⟨E, hE, rfl⟩

/-- More generally, if $E \subseteq E(G)$ satisfies $\gamma(G - E) \ge \gamma(G) + k$, then
$\mathrm{Sb}_k(G) \le |E|$. -/
theorem syncBondageNumber_le_card_of_dominationNumber_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    (hdom : G.dominationNumber + k ≤ (G.deleteEdges (E : Set (Sym2 V))).dominationNumber) :
    syncBondageNumber G k ≤ E.card := by
  obtain ⟨E', hE'sub, hE'eq⟩ := exists_subset_dominationNumber_deleteEdges_eq G E hdom
  have hsub' : (E' : Set (Sym2 V)) ⊆ G.edgeSet := (Finset.coe_subset.mpr hE'sub).trans hsub
  exact (syncBondageNumber_le_of_isKSyncBondageSet ⟨hsub', hE'eq⟩).trans
    (Finset.card_le_card hE'sub)

/-- Every minimum $k$-synchronous bondage set $E$ has cardinality $\mathrm{Sb}_k(G)$. -/
theorem IsMinKSyncBondageSet.card_eq_syncBondageNumber [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} (hE : IsMinKSyncBondageSet G k E) :
    E.card = syncBondageNumber G k := by
  rw [isMinKSyncBondageSet_iff_forall_isKSyncBondageSet_card_le] at hE
  refine le_antisymm ?_ (syncBondageNumber_le_of_isKSyncBondageSet hE.1)
  have hk : G.dominationNumber + k ≤ Fintype.card V :=
    (exists_isKSyncBondageSet_iff G k).mp ⟨E, hE.1⟩
  obtain ⟨E', hE', hcard⟩ := exists_isMinKSyncBondageSet G hk
  rw [← hcard]
  exact hE.2 E' hE'.1

/-- A $k$-synchronous bondage set $E$ is a minimum $k$-synchronous bondage set if and only if
$|E| = \mathrm{Sb}_k(G)$. -/
theorem isMinKSyncBondageSet_iff_card_eq_syncBondageNumber [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (E : Finset (Sym2 V)) :
    IsMinKSyncBondageSet G k E ↔ IsKSyncBondageSet G k E ∧ E.card = syncBondageNumber G k := by
  refine ⟨fun h ↦ ⟨h.1, h.card_eq_syncBondageNumber⟩, fun ⟨hE, hcard⟩ ↦ ?_⟩
  rw [isMinKSyncBondageSet_iff_forall_isKSyncBondageSet_card_le]
  refine ⟨hE, fun E' hE' ↦ ?_⟩
  rw [hcard]
  exact syncBondageNumber_le_of_isKSyncBondageSet hE'

/-! ### 4. Comparison with Bondage Number and Basic Lower Bound -/

/-- Equivalence between minimum bondage sets and minimum $1$-synchronous bondage sets. -/
theorem isMinBondageSet_iff_isMinKSyncBondageSet_one [Fintype V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    IsMinBondageSet G E ↔ IsMinKSyncBondageSet G 1 E := by
  refine ⟨fun h ↦ ⟨⟨h.1.1, h.dominationNumber_deleteEdges_eq⟩, fun E' hsub' hlt ↦ ?_⟩,
    fun ⟨⟨hsub, heq⟩, hmin⟩ ↦ ⟨⟨hsub, by omega⟩, fun E' hsub' hlt ↦ ?_⟩⟩
  · have hle := h.2 E' hsub' hlt
    omega
  · have hlt' := hmin E' hsub' hlt
    omega

/-- For any finite simple graph $G$, the bondage number equals the $1$-synchronous bondage
number: $b(G) = \mathrm{Sb}_1(G)$. -/
theorem bondageNumber_eq_syncBondageNumber_one [Fintype V] (G : SimpleGraph V) :
    bondageNumber G = syncBondageNumber G 1 := by
  rw [bondageNumber_def, syncBondageNumber_eq_sInf_isKSyncBondageSet]
  let S₁ := {m : ℕ | ∃ E : Finset (Sym2 V), IsBondageSet G E ∧ E.card = m}
  let S₂ := {m : ℕ | ∃ E : Finset (Sym2 V), IsKSyncBondageSet G 1 E ∧ E.card = m}
  change sInf S₁ = sInf S₂
  have hsub : S₂ ⊆ S₁ := by
    rintro m ⟨E, ⟨hEsub, hEeq⟩, rfl⟩
    exact ⟨E, ⟨hEsub, by omega⟩, rfl⟩
  by_cases hne : S₁.Nonempty
  · obtain ⟨m, E, ⟨hEsub, hElt⟩, rfl⟩ := hne
    have hne₁ : S₁.Nonempty := ⟨E.card, E, ⟨hEsub, hElt⟩, rfl⟩
    obtain ⟨E', hE'sub, hE'eq⟩ := exists_subset_dominationNumber_deleteEdges_eq G E (k := 1) hElt
    have hE' : IsKSyncBondageSet G 1 E' :=
      ⟨(Finset.coe_subset.mpr hE'sub).trans hEsub, hE'eq⟩
    have hne₂ : S₂.Nonempty := ⟨E'.card, E', hE', rfl⟩
    refine le_antisymm (csInf_le_csInf (OrderBot.bddBelow S₁) hne₂ hsub) ?_
    refine le_csInf hne₁ fun m ⟨F, ⟨hFsub, hFlt⟩, hm⟩ ↦ ?_
    obtain ⟨F', hF'sub, hF'eq⟩ := exists_subset_dominationNumber_deleteEdges_eq G F (k := 1) hFlt
    have hF' : IsKSyncBondageSet G 1 F' :=
      ⟨(Finset.coe_subset.mpr hF'sub).trans hFsub, hF'eq⟩
    have hle : sInf S₂ ≤ F'.card := Nat.sInf_le ⟨F', hF', rfl⟩
    exact hle.trans ((Finset.card_le_card hF'sub).trans_eq hm)
  · have hemp₁ : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp₂ : S₂ = ∅ := Set.eq_empty_of_subset hsub hemp₁
    rw [hemp₁, hemp₂]

/-- Under $\gamma(G) + 1 \le |V|$, there exists a minimum bondage set of $G$ of cardinality
$b(G)$. -/
theorem exists_isMinBondageSet [Fintype V] (G : SimpleGraph V)
    (h : G.dominationNumber + 1 ≤ Fintype.card V) :
    ∃ E : Finset (Sym2 V), IsMinBondageSet G E ∧ E.card = bondageNumber G := by
  obtain ⟨E, hE, hcard⟩ := exists_isMinKSyncBondageSet G h
  exact ⟨E, (isMinBondageSet_iff_isMinKSyncBondageSet_one G E).mpr hE,
    hcard.trans (bondageNumber_eq_syncBondageNumber_one G).symm⟩

/-- Every minimum bondage set of $G$ has cardinality $b(G)$. -/
theorem IsMinBondageSet.card_eq_bondageNumber [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : IsMinBondageSet G E) :
    E.card = bondageNumber G := by
  rw [bondageNumber_eq_syncBondageNumber_one]
  exact ((isMinBondageSet_iff_isMinKSyncBondageSet_one G E).mp hE).card_eq_syncBondageNumber

/-- If $E$ is a bondage set of $G$, then $b(G) \le |E|$. -/
theorem bondageNumber_le_of_isBondageSet [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : IsBondageSet G E) :
    bondageNumber G ≤ E.card := by
  rw [bondageNumber_def]
  exact Nat.sInf_le ⟨E, hE, rfl⟩

/-- For any finite simple graph $G$ and any $k \in \mathbb{N}$ with $\gamma(G) + k \le |V|$,
$\mathrm{Sb}_k(G) \ge k$. -/
theorem le_syncBondageNumber [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.dominationNumber + k ≤ Fintype.card V) :
    k ≤ syncBondageNumber G k := by
  obtain ⟨E, ⟨⟨_, heq⟩, _⟩, hcard⟩ := exists_isMinKSyncBondageSet G hk
  have hle := dominationNumber_deleteEdges_le_add_card G E
  omega

/-- For any graph $G$ with $\gamma(G) + 1 \le |V|$, $1 \le b(G)$. -/
theorem one_le_bondageNumber [Fintype V] (G : SimpleGraph V)
    (h : G.dominationNumber + 1 ≤ Fintype.card V) :
    1 ≤ bondageNumber G := by
  rw [bondageNumber_eq_syncBondageNumber_one]
  exact le_syncBondageNumber G h

/-! ### 5. Isomorphism Invariance of Bondage Numbers -/

/-- Embedding `Sym2 V ↪ Sym2 W` induced by an equivalence `V ≃ W`. -/
def sym2MapEmbedding (e : V ≃ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map e, Sym2.map.injective e.injective⟩

@[simp]
lemma sym2MapEmbedding_apply (e : V ≃ W) (z : Sym2 V) :
    sym2MapEmbedding e z = Sym2.map e z := by
  rfl

/-- Graph isomorphism induces an isomorphism between edge-deleted graphs when the edge finset is
mapped along `sym2MapEmbedding e.toEquiv`. -/
def isoDeleteEdgesMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (E : Finset (Sym2 V)) :
    G.deleteEdges (E : Set (Sym2 V)) ≃g
      H.deleteEdges ((E.map (sym2MapEmbedding e.toEquiv) : Finset (Sym2 W)) : Set (Sym2 W)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, RelIso.coe_fn_toEquiv, e.map_rel_iff, Finset.mem_coe,
      Finset.mem_map, sym2MapEmbedding_apply]
    refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨z, hz, hze⟩ ↦ ?_, fun h ↦ ⟨s(u, v), h, rfl⟩⟩
    have hze' : Sym2.map e z = Sym2.map e s(u, v) := hze
    exact (Sym2.map.injective e.injective hze') ▸ hz

/-- A finset $E$ is a $k$-synchronous bondage set of $G$ iff its image under $e : G \simeq_g H$ is
a $k$-synchronous bondage set of $H$. -/
theorem isKSyncBondageSet_map_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (E : Finset (Sym2 V)) :
    IsKSyncBondageSet H k (E.map (sym2MapEmbedding e.toEquiv)) ↔
      IsKSyncBondageSet G k E := by
  simp only [isKSyncBondageSet_iff]
  have hdom := (isoDeleteEdgesMap e E).dominationNumber_eq
  rw [← hdom, ← e.dominationNumber_eq]
  refine and_congr_left fun _ ↦ ⟨fun hsub z hz ↦ ?_, fun hsub z hz ↦ ?_⟩
  · have hmem : sym2MapEmbedding e.toEquiv z ∈
        ((E.map (sym2MapEmbedding e.toEquiv) : Finset (Sym2 W)) : Set (Sym2 W)) := by
      exact Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hz)
    have hedge := hsub hmem
    induction z with | h u v =>
    simpa [e.map_rel_iff] using hedge
  · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hedge := hsub hw
    induction w with | h u v =>
    simpa [e.map_rel_iff] using hedge

/-- The $k$-synchronous bondage number is invariant under graph isomorphism. -/
theorem syncBondageNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    syncBondageNumber G k = syncBondageNumber H k := by
  rw [syncBondageNumber_eq_sInf_isKSyncBondageSet, syncBondageNumber_eq_sInf_isKSyncBondageSet]
  congr 1
  ext m
  refine ⟨fun ⟨E, hE, hm⟩ ↦ ⟨E.map (sym2MapEmbedding e.toEquiv),
    (isKSyncBondageSet_map_iff_of_iso e k E).mpr hE, by simpa using hm⟩,
    fun ⟨F, hF, hm⟩ ↦ ⟨F.map (sym2MapEmbedding e.symm.toEquiv),
      (isKSyncBondageSet_map_iff_of_iso e.symm k F).mpr hF, by simpa using hm⟩⟩

/-- The bondage number is invariant under graph isomorphism. -/
theorem bondageNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    bondageNumber G = bondageNumber H := by
  rw [bondageNumber_eq_syncBondageNumber_one, bondageNumber_eq_syncBondageNumber_one]
  exact syncBondageNumber_eq_of_iso e 1

end Papers.arxiv_2208_07484
