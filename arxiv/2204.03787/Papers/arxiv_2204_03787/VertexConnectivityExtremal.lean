module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2204_03787.EigenvalueMonotonicity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Extremal Graphs for Generalized Reciprocal Distance Spectral Radius with Fixed Vertex Connectivity

This module constructs the split clique-union family $K_r \vee (K_a \cup K_b)$ and the extremal
connectivity graph $K_r \vee (K_1 \cup K_{n - r - 1})$, establishes the boundary connectivity
characterizations $\kappa(G) = n - 1 \iff G = K_n$ and $\kappa'(G) = n - 1 \iff G = K_n$, and
proves that $K_r \vee (K_1 \cup K_{n - r - 1})$ uniquely maximizes the generalized reciprocal
distance spectral radius $\rho(RD_\alpha(G))$ for $0 \le \alpha < 1$ (and hence $\rho(RQ(G))$)
among all graphs of order $n$ with vertex connectivity $r$ ($1 \le r \le n - 2$), under standard
Lean axioms.

## Main declarations

- **Canonical split clique-union, partition, and extremal connectivity graphs**:
  `splitCliqueUnionGraph`, `extremalConnectivityGraph`, `connected_splitCliqueUnionGraph`,
  `connected_extremalConnectivityGraph`, `vertexConnectivity_splitCliqueUnionGraph`,
  `vertexConnectivity_extremalConnectivityGraph`, `edgeConnectivity_extremalConnectivityGraph`,
  `vertexConnectivity_eq_card_sub_one_iff`, `edgeConnectivity_eq_card_sub_one_iff`,
  `partitionCliqueUnionGraph`, `dist_partitionCliqueUnionGraph`,
  `nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph`.
- **Extremal theorem for fixed vertex connectivity**:
  `max_spectralRadius_of_vertexConnectivity_eq`,
  `genReciprocalDistSpectralRadius_le_of_vertexConnectivity_eq`,
  `genReciprocalDistSpectralRadius_eq_of_vertexConnectivity_eq_iff`.
- **Reciprocal distance signless Laplacian specialization**:
  `max_reciprocalSignlessLapSpectralRadius_of_vertexConnectivity_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 4
(Lines 598–677) and Section 5 (Line 870):
- Section 4 opening boundary remark $\mathcal{G}_n^{n-1} = \overline{\mathcal{G}}_n^{n-1} = \{K_n\}$
  (Line 602): `vertexConnectivity_eq_card_sub_one_iff`, `edgeConnectivity_eq_card_sub_one_iff`.
- Section 4 opening quadratic-form difference (Lines 604–615):
  reuses `dotProduct_genReciprocalDistMatrix_sub` from `Defs.lean` and
  `dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum` from `EigenvalueMonotonicity.lean`.
- Theorem 4.1 (Lines 616–677): `extremalConnectivityGraph`,
  `max_spectralRadius_of_vertexConnectivity_eq`,
  `genReciprocalDistSpectralRadius_le_of_vertexConnectivity_eq`,
  `genReciprocalDistSpectralRadius_eq_of_vertexConnectivity_eq_iff`.
- Theorem 5.1 (Line 870): `max_reciprocalSignlessLapSpectralRadius_of_vertexConnectivity_eq`.

## Formalization Notes

None in Lines 598–677 or Line 870.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Split Clique-Union Graphs and Canonical Extremal Connectivity Graph -/

section SplitAndExtremalGraphs

/-- The complete join $K_r \vee (K_a \cup K_b)$ on `Fin r ⊕ (Fin a ⊕ Fin b)`. -/
@[nolint defsWithUnderscore]
def splitCliqueUnionGraph (r a b : ℕ) : SimpleGraph (Fin r ⊕ (Fin a ⊕ Fin b)) :=
  (⊤ : SimpleGraph (Fin r)).join ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))

theorem splitCliqueUnionGraph_def (r a b : ℕ) :
    splitCliqueUnionGraph r a b =
      (⊤ : SimpleGraph (Fin r)).join
        ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))) := by rfl

@[simp, grind =]
theorem splitCliqueUnionGraph_adj (r a b : ℕ) (x y : Fin r ⊕ (Fin a ⊕ Fin b)) :
    (splitCliqueUnionGraph r a b).Adj x y ↔
      ((⊤ : SimpleGraph (Fin r)).join
        ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))).Adj x y := by rfl

/-- The extremal connectivity graph $K_r \vee (K_1 \cup K_{n - r - 1})$ on
`Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1))`. -/
@[nolint defsWithUnderscore]
def extremalConnectivityGraph (n r : ℕ) :
    SimpleGraph (Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1))) :=
  splitCliqueUnionGraph r 1 (n - r - 1)

theorem extremalConnectivityGraph_def (n r : ℕ) :
    extremalConnectivityGraph n r = splitCliqueUnionGraph r 1 (n - r - 1) := by rfl

@[simp, grind =]
theorem extremalConnectivityGraph_adj (n r : ℕ)
    (x y : Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1))) :
    (extremalConnectivityGraph n r).Adj x y ↔
      ((⊤ : SimpleGraph (Fin r)).join
        ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - r - 1))))).Adj x y := by rfl

/-- `splitCliqueUnionGraph r a b` is connected when `1 ≤ r` and at least one of `a, b` is
positive. -/
theorem connected_splitCliqueUnionGraph {r a b : ℕ} (hr : 1 ≤ r) (hab : 1 ≤ a ∨ 1 ≤ b) :
    (splitCliqueUnionGraph r a b).Connected := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin a ⊕ Fin b) :=
    hab.elim (fun ha ↦ ⟨Sum.inl ⟨0, ha⟩⟩) (fun hb ↦ ⟨Sum.inr ⟨0, hb⟩⟩)
  rw [splitCliqueUnionGraph_def]; exact connected_join _ _

/-- `extremalConnectivityGraph n r` is connected whenever `1 ≤ r`. -/
theorem connected_extremalConnectivityGraph {n r : ℕ} (hr : 1 ≤ r) :
    (extremalConnectivityGraph n r).Connected :=
  connected_splitCliqueUnionGraph hr (Or.inl le_rfl)

/-- For `1 ≤ a` and `1 ≤ b`, `splitCliqueUnionGraph r a b` has vertex connectivity `r`. -/
theorem vertexConnectivity_splitCliqueUnionGraph {r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (splitCliqueUnionGraph r a b).vertexConnectivity = (r : ℕ∞) := by
  let G := splitCliqueUnionGraph r a b
  let S₁ : Finset (Fin r ⊕ (Fin a ⊕ Fin b)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have : Nonempty (Fin r ⊕ (Fin a ⊕ Fin b)) := ⟨Sum.inr (Sum.inl ⟨0, ha⟩)⟩
  have hS₁_card : S₁.card = r := by simp [S₁]
  have hle_r : G.vertexConnectivity ≤ (r : ℕ∞) := by
    have hnot : ¬ G.IsVertexConnected (r + 1 : ℕ) := by
      intro hvc
      have hreach := hvc.isVertexReachable (Sum.inr (Sum.inl ⟨0, ha⟩))
        (Sum.inr (Sum.inr ⟨0, hb⟩))
      rw [SimpleGraph.isVertexReachable_iff_exists_walk] at hreach
      let S₁_set : Set (Fin r ⊕ (Fin a ⊕ Fin b)) := (S₁ : Set _)
      have hs : S₁_set.encard < ((r + 1 : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, hS₁_card]
        exact_mod_cast Nat.lt_succ_self r
      obtain ⟨p, hp⟩ := hreach hs (by simp [S₁_set, S₁]) (by simp [S₁_set, S₁])
      have hp' : ∀ x ∈ p.support, ∀ k : Fin r, x ≠ Sum.inl k := fun x hx k hk ↦
        hp x hx (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk.symm⟩))
      have hstay : ∀ {w z : Fin r ⊕ (Fin a ⊕ Fin b)} (q : G.Walk w z),
          (∀ x ∈ q.support, ∀ k : Fin r, x ≠ Sum.inl k) →
          (∃ i : Fin a, w = Sum.inr (Sum.inl i)) → ∃ i : Fin a, z = Sum.inr (Sum.inl i) := by
        intro w z q hq hw
        induction q with
        | nil => exact hw
        | @cons w u z hadj q' ih =>
          obtain ⟨i, rfl⟩ := hw
          have hu_nin := hq u (List.mem_cons_of_mem _ q'.start_mem_support)
          rcases u with k | (i' | j')
          · exact absurd rfl (hu_nin k)
          · exact ih (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)) ⟨i', rfl⟩
          · simp [G, splitCliqueUnionGraph_adj] at hadj
      obtain ⟨i, hi⟩ := hstay p hp' ⟨⟨0, ha⟩, rfl⟩
      exact Sum.inl_ne_inr (Sum.inr.inj hi).symm
    rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity] at hnot
    exact ENat.lt_natCast_add_one_iff.mp (lt_of_not_ge hnot)
  have hr_le : (r : ℕ∞) ≤ G.vertexConnectivity := by
    rw [← SimpleGraph.isVertexConnected_iff_le_vertexConnectivity,
      SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact_mod_cast (by omega : r + 1 ≤ r + (a + b))
    · have hk : ∃ k : Fin r, Sum.inl k ∉ s := by
        by_contra hnone; push Not at hnone
        have hsub : (S₁ : Set (Fin r ⊕ (Fin a ⊕ Fin b))) ⊆ s := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_map] at hx
          obtain ⟨k, -, rfl⟩ := hx
          exact hnone k
        have hle := Set.encard_le_encard hsub
        rw [Set.encard_coe_eq_coe_finsetCard, hS₁_card] at hle
        exact absurd (hle.trans_lt hs) (lt_irrefl _)
      obtain ⟨k, hk⟩ := hk
      intro u v
      let mid : ↑(sᶜ : Set (Fin r ⊕ (Fin a ⊕ Fin b))) := ⟨Sum.inl k, hk⟩
      have reach_mid : ∀ w : ↑(sᶜ : Set (Fin r ⊕ (Fin a ⊕ Fin b))),
          (G.induce sᶜ).Reachable w mid := fun w ↦ by
        rcases eq_or_ne w mid with rfl | hw
        · exact .rfl
        · refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr ?_)
          have hne_val : w.1 ≠ Sum.inl k := fun h ↦ hw (Subtype.ext h)
          dsimp only [mid]
          rcases hw1 : w.1 with k' | x
          · have hk' : k' ≠ k := fun h ↦ hne_val (hw1.trans (congrArg Sum.inl h))
            simp [G, splitCliqueUnionGraph_adj, hk']
          · simp [G, splitCliqueUnionGraph_adj]
      exact (reach_mid u).trans (reach_mid v).symm
  exact le_antisymm hle_r hr_le

/-- `extremalConnectivityGraph n r` has vertex connectivity `r` when `1 ≤ r` and `r + 2 ≤ n`. -/
theorem vertexConnectivity_extremalConnectivityGraph {n r : ℕ} (_hr1 : 1 ≤ r) (hr2 : r + 2 ≤ n) :
    (extremalConnectivityGraph n r).vertexConnectivity = (r : ℕ∞) := by
  rw [extremalConnectivityGraph_def]
  exact vertexConnectivity_splitCliqueUnionGraph le_rfl (by omega)

/-- `extremalConnectivityGraph n r` has edge connectivity `r` when `1 ≤ r` and `r + 2 ≤ n`. -/
theorem edgeConnectivity_extremalConnectivityGraph {n r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ n) :
    (extremalConnectivityGraph n r).edgeConnectivity = (r : ℕ∞) := by
  classical
  let G := extremalConnectivityGraph n r
  have hcard : 2 ≤ Fintype.card (Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1))) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have : Nontrivial (Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlo : (r : ℕ∞) ≤ G.edgeConnectivity := by
    rw [← vertexConnectivity_extremalConnectivityGraph hr1 hr2]
    exact SimpleGraph.vertexConnectivity_le_edgeConnectivity
  let v₀ : Fin r ⊕ (Fin 1 ⊕ Fin (n - r - 1)) := Sum.inr (Sum.inl 0)
  have hdeg : G.degree v₀ = r := by
    have hnbr : G.neighborFinset v₀ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and, G, extremalConnectivityGraph_adj, v₀]
      rcases x with k | (i | j)
      · exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ SimpleGraph.join_adj_inr_inl _ _⟩
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi; simp
      · simp
    rw [SimpleGraph.degree, hnbr, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hhi : G.edgeConnectivity ≤ (r : ℕ∞) :=
    (G.edgeConnectivity_le_degree v₀).trans_eq (by rw [hdeg])
  exact le_antisymm hhi hlo

private lemma eq_top_of_forall_degree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    (hdeg : ∀ u : V, n - 1 ≤ G.degree u) : G = ⊤ := by
  classical
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
  by_contra hnadj
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnadj (h ▸ hw),
      Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩⟩
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hle := (Finset.card_le_card hsub).trans_eq
    ((Finset.card_erase_of_mem hv_mem).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]))
  have hge := hdeg u
  rw [SimpleGraph.degree] at hge
  omega

/-- On a vertex type of cardinality `n ≥ 2`, a graph `G` has vertex connectivity `n - 1` if and
only if `G = ⊤`. -/
theorem vertexConnectivity_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) :
    G.vertexConnectivity = ((n - 1 : ℕ) : ℕ∞) ↔ G = ⊤ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun hconn ↦ eq_top_of_forall_degree_ge hcard hn fun u ↦ ?_, fun htop ↦ ?_⟩
  · have hle : ((n - 1 : ℕ) : ℕ∞) ≤ (G.degree u : ℕ∞) := by
      rw [← hconn]
      exact SimpleGraph.vertexConnectivity_le_edgeConnectivity.trans
        (G.edgeConnectivity_le_degree u)
    exact_mod_cast hle
  · subst htop
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [SimpleGraph.vertexConnectivity_top, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
      hcard]
    simp

/-- On a vertex type of cardinality `n ≥ 2`, a graph `G` has edge connectivity `n - 1` if and
only if `G = ⊤`. -/
theorem edgeConnectivity_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) :
    G.edgeConnectivity = ((n - 1 : ℕ) : ℕ∞) ↔ G = ⊤ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun hconn ↦ eq_top_of_forall_degree_ge hcard hn fun u ↦ ?_, fun htop ↦ ?_⟩
  · have hle : ((n - 1 : ℕ) : ℕ∞) ≤ (G.degree u : ℕ∞) := by
      rw [← hconn]
      exact G.edgeConnectivity_le_degree u
    exact_mod_cast hle
  · subst htop
    obtain ⟨u₀⟩ : Nonempty V := inferInstance
    have hlo : ((n - 1 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph V).edgeConnectivity := by
      rw [← (vertexConnectivity_eq_card_sub_one_iff hcard hn).mpr rfl]
      exact SimpleGraph.vertexConnectivity_le_edgeConnectivity
    have hdeg_top : (⊤ : SimpleGraph V).degree u₀ = n - 1 := by
      have hnbr : (⊤ : SimpleGraph V).neighborFinset u₀ = Finset.univ.erase u₀ := by
        ext w; simp [eq_comm]
      rw [SimpleGraph.degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ u₀),
        Finset.card_univ, hcard]
    have hhi : (⊤ : SimpleGraph V).edgeConnectivity ≤ ((n - 1 : ℕ) : ℕ∞) :=
      ((⊤ : SimpleGraph V).edgeConnectivity_le_degree u₀).trans_eq (by rw [hdeg_top])
    exact le_antisymm hhi hlo

/-- The graph on `V` obtained from the complete graph by deleting all edges between `S₂` and `S₃`.
When `S₁, S₂, S₃` partition `V`, this realizes $K_{|S_1|} \vee (K_{|S_2|} \cup K_{|S_3|})$ on
`V`. -/
@[nolint defsWithUnderscore]
def partitionCliqueUnionGraph {V : Type*} (S₂ S₃ : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ ((u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem partitionCliqueUnionGraph_adj {V : Type*} (S₂ S₃ : Finset V) (u v : V) :
    (partitionCliqueUnionGraph S₂ S₃).Adj u v ↔
      u ≠ v ∧ ¬ ((u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂)) := by rfl

/-- Symmetry of `partitionCliqueUnionGraph` in its two non-adjacent clique subsets. -/
theorem partitionCliqueUnionGraph_comm {V : Type*} (S₂ S₃ : Finset V) :
    partitionCliqueUnionGraph S₂ S₃ = partitionCliqueUnionGraph S₃ S₂ := by
  ext u v; simp only [partitionCliqueUnionGraph_adj]; tauto

/-- `splitCliqueUnionGraph r a b` coincides with `partitionCliqueUnionGraph` on the two right-hand
summands `Fin a` and `Fin b`. -/
theorem splitCliqueUnionGraph_eq_partitionCliqueUnionGraph (r a b : ℕ) :
    splitCliqueUnionGraph r a b =
      partitionCliqueUnionGraph
        (Finset.univ.image (fun i : Fin a ↦ (Sum.inr (Sum.inl i) : Fin r ⊕ (Fin a ⊕ Fin b))))
        (Finset.univ.image (fun j : Fin b ↦ (Sum.inr (Sum.inr j) : Fin r ⊕ (Fin a ⊕ Fin b)))) := by
  ext u v
  rw [splitCliqueUnionGraph_adj, partitionCliqueUnionGraph_adj]
  rcases u with k₁ | (i₁ | j₁) <;> rcases v with k₂ | (i₂ | j₂) <;> simp

/-- Closed-form graph distance in `partitionCliqueUnionGraph S₂ S₃` whenever `V \ (S₂ ∪ S₃)` is
nonempty. -/
theorem dist_partitionCliqueUnionGraph {V : Type*} [DecidableEq V] {S₂ S₃ : Finset V}
    (hk : ∃ k : V, k ∉ S₂ ∧ k ∉ S₃) (u v : V) :
    (partitionCliqueUnionGraph S₂ S₃).dist u v =
      if u = v then 0 else if (u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂) then 2 else 1 := by
  let H := partitionCliqueUnionGraph S₂ S₃
  obtain ⟨k, hk2, hk3⟩ := hk
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hcross : (u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂)
    · simp only [hcross, ↓reduceIte]
      have hnadj : ¬ H.Adj u v := fun h ↦ h.2 hcross
      have huk : u ≠ k := by
        rintro rfl; rcases hcross with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hk2 h; exact hk3 h]
      have hkv : k ≠ v := by
        rintro rfl; rcases hcross with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hk3 h; exact hk2 h]
      have hadj1 : H.Adj u k := ⟨huk, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hk3 h; exact hk2 h]⟩
      have hadj2 : H.Adj k v := ⟨hkv, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hk2 h; exact hk3 h]⟩
      have hle2 : H.dist u v ≤ 2 := H.dist_le (.cons hadj1 (.cons hadj2 .nil))
      have hpos : 0 < H.dist u v :=
        SimpleGraph.Reachable.pos_dist_of_ne ⟨.cons hadj1 (.cons hadj2 .nil)⟩ huv
      have hne1 : H.dist u v ≠ 1 := fun h1 ↦ hnadj (H.dist_eq_one_iff_adj.mp h1)
      change H.dist u v = 2
      omega
    · simp only [hcross, ↓reduceIte]
      exact H.dist_eq_one_iff_adj.mpr ⟨huv, hcross⟩

/-- Any partition `S₁ ⊔ S₂ ⊔ S₃ = univ` of cardinalities `r, a, b` induces a graph isomorphism
`partitionCliqueUnionGraph S₂ S₃ ≃g splitCliqueUnionGraph r a b`. -/
theorem nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph
    {V : Type*} [Fintype V] [DecidableEq V] {S₁ S₂ S₃ : Finset V}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (hcov : S₁ ∪ S₂ ∪ S₃ = Finset.univ)
    {r a b : ℕ} (hr : S₁.card = r) (ha : S₂.card = a) (hb : S₃.card = b) :
    Nonempty (partitionCliqueUnionGraph S₂ S₃ ≃g splitCliqueUnionGraph r a b) := by
  have mem3 : ∀ v : V, v ∉ S₁ → v ∉ S₂ → v ∈ S₃ := fun v h1 h2 ↦ by
    have hv : v ∈ S₁ ∪ S₂ ∪ S₃ := hcov ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    rcases hv with (hv | hv) | hv <;> first | exact absurd hv h1 | exact absurd hv h2 | exact hv
  let f : V → ↥S₁ ⊕ (↥S₂ ⊕ ↥S₃) := fun v ↦
    if h1 : v ∈ S₁ then Sum.inl ⟨v, h1⟩
    else if h2 : v ∈ S₂ then Sum.inr (Sum.inl ⟨v, h2⟩)
    else Sum.inr (Sum.inr ⟨v, mem3 v h1 h2⟩)
  let e₀ : V ≃ ↥S₁ ⊕ (↥S₂ ⊕ ↥S₃) :=
    { toFun := f, invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      left_inv := fun v ↦ by dsimp [f]; split_ifs <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [f, hv]
        · simp [f, Finset.disjoint_right.mp h12 hv, hv]
        · simp [f, Finset.disjoint_right.mp h13 hv, Finset.disjoint_right.mp h23 hv] }
  let e : V ≃ Fin r ⊕ (Fin a ⊕ Fin b) := e₀.trans (Equiv.sumCongr (S₁.equivFin.trans (finCongr hr))
    (Equiv.sumCongr (S₂.equivFin.trans (finCongr ha)) (S₃.equivFin.trans (finCongr hb))))
  have he_S₂ : ∀ u : V, (∃ i : Fin a, e u = Sum.inr (Sum.inl i)) ↔ u ∈ S₂ := fun u ↦ by
    dsimp [e, e₀, f]; split_ifs with h1 h2
    · simp [Finset.disjoint_left.mp h12 h1]
    · simp [h2]
    · simp [h2]
  have he_S₃ : ∀ u : V, (∃ j : Fin b, e u = Sum.inr (Sum.inr j)) ↔ u ∈ S₃ := fun u ↦ by
    dsimp [e, e₀, f]; split_ifs with h1 h2
    · simp [Finset.disjoint_left.mp h13 h1]
    · simp [Finset.disjoint_left.mp h23 h2]
    · simp [mem3 u h1 h2]
  have hadj : ∀ x y : Fin r ⊕ (Fin a ⊕ Fin b),
      (splitCliqueUnionGraph r a b).Adj x y ↔
        x ≠ y ∧ ¬ (((∃ i, x = Sum.inr (Sum.inl i)) ∧ (∃ j, y = Sum.inr (Sum.inr j))) ∨
          ((∃ j, x = Sum.inr (Sum.inr j)) ∧ (∃ i, y = Sum.inr (Sum.inl i)))) := by
    rintro (k₁ | (i₁ | j₁)) (k₂ | (i₂ | j₂)) <;> simp
  refine ⟨⟨e, @fun u v ↦ ?_⟩⟩
  rw [hadj, partitionCliqueUnionGraph_adj, e.injective.ne_iff, he_S₂ u, he_S₃ v, he_S₃ u, he_S₂ v]

end SplitAndExtremalGraphs

/-! ### 2. Extremal Graph for Fixed Vertex Connectivity -/

section VertexConnectivityExtremal

private def topIsoOfEquiv {V : Type*} (σ : V ≃ V) :
    (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) where
  toEquiv := σ
  map_rel_iff' := by simp [σ.injective.ne_iff]

private lemma splitCliqueUnionGraph_perron_const_inr_inl {r a b : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i₁ i₂ : Fin a) :
    let hG : (splitCliqueUnionGraph r a b).Connected :=
      connected_splitCliqueUnionGraph hr (Or.inl ha)
    Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inr (Sum.inl i₁)) =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inr (Sum.inl i₂)) := by
  intro hG
  let φ : splitCliqueUnionGraph r a b ≃g splitCliqueUnionGraph r a b :=
    SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl
      (SimpleGraph.Iso.sumCongr (topIsoOfEquiv (Equiv.swap i₁ i₂)) SimpleGraph.Iso.refl)
  have hcomp := Connected.genReciprocalDistPerronVec_comp_aut hG φ hα0 hα1 (Sum.inr (Sum.inl i₁))
  have hφ : φ (Sum.inr (Sum.inl i₁)) = Sum.inr (Sum.inl i₂) := by
    change Sum.inr (Sum.inl (Equiv.swap i₁ i₂ i₁)) = _; simp
  exact (hφ ▸ hcomp).symm

private lemma splitCliqueUnionGraph_perron_const_inr_inr {r a b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (j₁ j₂ : Fin b) :
    let hG : (splitCliqueUnionGraph r a b).Connected :=
      connected_splitCliqueUnionGraph hr (Or.inr hb)
    Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inr (Sum.inr j₁)) =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inr (Sum.inr j₂)) := by
  intro hG
  let φ : splitCliqueUnionGraph r a b ≃g splitCliqueUnionGraph r a b :=
    SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl
      (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl (topIsoOfEquiv (Equiv.swap j₁ j₂)))
  have hcomp := Connected.genReciprocalDistPerronVec_comp_aut hG φ hα0 hα1 (Sum.inr (Sum.inr j₁))
  have hφ : φ (Sum.inr (Sum.inr j₁)) = Sum.inr (Sum.inr j₂) := by
    change Sum.inr (Sum.inr (Equiv.swap j₁ j₂ j₁)) = _; simp
  exact (hφ ▸ hcomp).symm

private lemma splitCliqueUnionGraph_perron_const_inl {r a b : ℕ} (hr : 1 ≤ r)
    (hab : 1 ≤ a ∨ 1 ≤ b) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k₁ k₂ : Fin r) :
    let hG : (splitCliqueUnionGraph r a b).Connected :=
      connected_splitCliqueUnionGraph hr hab
    Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inl k₁) =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 (Sum.inl k₂) := by
  intro hG
  let φ : splitCliqueUnionGraph r a b ≃g splitCliqueUnionGraph r a b :=
    SimpleGraph.Iso.joinCongr (topIsoOfEquiv (Equiv.swap k₁ k₂)) SimpleGraph.Iso.refl
  have hcomp := Connected.genReciprocalDistPerronVec_comp_aut hG φ hα0 hα1 (Sum.inl k₁)
  have hφ : φ (Sum.inl k₁) = Sum.inl k₂ := by
    change Sum.inl (Equiv.swap k₁ k₂ k₁) = _; simp
  exact (hφ ▸ hcomp).symm

private lemma sum_partitionCliqueUnionGraph_mul_left {V : Type*} [Fintype V] [DecidableEq V]
    {S₁ S₂ S₃ : Finset V} (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (hcov : S₁ ∪ S₂ ∪ S₃ = Finset.univ) (hS₁ : S₁.Nonempty)
    {y : V → ℝ} {c₁ c₂ c₃ : ℝ}
    (hy₁ : ∀ u ∈ S₁, y u = c₁) (hy₂ : ∀ u ∈ S₂, y u = c₂) (hy₃ : ∀ u ∈ S₃, y u = c₃)
    {v : V} (hv : v ∈ S₂) :
    ∑ u : V, reciprocalDistMatrix (partitionCliqueUnionGraph S₂ S₃) v u * y u =
      (S₁.card : ℝ) * c₁ + ((S₂.card - 1 : ℕ) : ℝ) * c₂ + (S₃.card : ℝ) / 2 * c₃ := by
  let H := partitionCliqueUnionGraph S₂ S₃
  obtain ⟨k₀, hk₀⟩ := hS₁
  have hdist := dist_partitionCliqueUnionGraph
    ⟨k₀, Finset.disjoint_left.mp h12 hk₀, Finset.disjoint_left.mp h13 hk₀⟩
  have hsplit : ∑ u : V, reciprocalDistMatrix H v u * y u =
      (∑ u ∈ S₁, reciprocalDistMatrix H v u * y u) +
        (∑ u ∈ S₂, reciprocalDistMatrix H v u * y u) +
        (∑ u ∈ S₃, reciprocalDistMatrix H v u * y u) := by
    rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.sum_union h12]
  have hv_n3 : v ∉ S₃ := Finset.disjoint_left.mp h23 hv
  have hs1 : ∑ u ∈ S₁, reciprocalDistMatrix H v u * y u = (S₁.card : ℝ) * c₁ := by
    have ht : ∀ u ∈ S₁, reciprocalDistMatrix H v u * y u = c₁ := fun u hu ↦ by
      have hne : v ≠ u := fun h ↦ Finset.disjoint_right.mp h12 hv (h ▸ hu)
      rw [reciprocalDistMatrix_apply, hdist, hy₁ u hu]
      simp [hne, Finset.disjoint_left.mp h12 hu, Finset.disjoint_left.mp h13 hu, hv_n3]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ u ∈ S₂, reciprocalDistMatrix H v u * y u = ((S₂.card - 1 : ℕ) : ℝ) * c₂ := by
    rw [← Finset.add_sum_erase S₂ _ hv, reciprocalDistMatrix_apply_self, zero_mul, zero_add]
    have ht : ∀ u ∈ S₂.erase v, reciprocalDistMatrix H v u * y u = c₂ := fun u hu ↦ by
      have hne : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      have hu2 : u ∈ S₂ := (Finset.mem_erase.mp hu).2
      rw [reciprocalDistMatrix_apply, hdist, hy₂ u hu2]
      simp [hne, hv_n3, Finset.disjoint_left.mp h23 hu2]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem hv, nsmul_eq_mul]
  have hs3 : ∑ u ∈ S₃, reciprocalDistMatrix H v u * y u = (S₃.card : ℝ) / 2 * c₃ := by
    have ht : ∀ u ∈ S₃, reciprocalDistMatrix H v u * y u = (1 / 2 : ℝ) * c₃ := fun u hu ↦ by
      have hne : v ≠ u := fun h ↦ hv_n3 (h ▸ hu)
      rw [reciprocalDistMatrix_apply, hdist, hy₃ u hu]; simp [hne, hv, hu]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsplit, hs1, hs2, hs3]

private lemma splitCliqueUnionGraph_perron_le_of_le {r a b : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hab : a ≤ b) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let hG : (splitCliqueUnionGraph r a b).Connected :=
      connected_splitCliqueUnionGraph hr (Or.inl ha)
    let x := Connected.genReciprocalDistPerronVec hG hα0 hα1
    x (Sum.inr (Sum.inl ⟨0, ha⟩)) ≤ x (Sum.inr (Sum.inr ⟨0, by omega⟩)) := by
  classical
  intro hG x
  have hb : 1 ≤ b := ha.trans hab
  let G := splitCliqueUnionGraph r a b
  let S₁ : Finset (Fin r ⊕ (Fin a ⊕ Fin b)) := Finset.univ.image Sum.inl
  let S₂ : Finset (Fin r ⊕ (Fin a ⊕ Fin b)) := Finset.univ.image fun i ↦ Sum.inr (Sum.inl i)
  let S₃ : Finset (Fin r ⊕ (Fin a ⊕ Fin b)) := Finset.univ.image fun j ↦ Sum.inr (Sum.inr j)
  have h12 : Disjoint S₁ S₂ := by simp [Finset.disjoint_left, S₁, S₂]
  have h13 : Disjoint S₁ S₃ := by simp [Finset.disjoint_left, S₁, S₃]
  have h23 : Disjoint S₂ S₃ := by simp [Finset.disjoint_left, S₂, S₃]
  have hcov : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
    ext u; rcases u with k | (i | j) <;> simp [S₁, S₂, S₃]
  have hS₁_card : S₁.card = r := by
    dsimp [S₁]
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hS₂_card : S₂.card = a := by
    dsimp [S₂]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hS₃_card : S₃.card = b := by
    dsimp [S₃]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hG_eq : G = partitionCliqueUnionGraph S₂ S₃ :=
    splitCliqueUnionGraph_eq_partitionCliqueUnionGraph r a b
  let v₁ : Fin r ⊕ (Fin a ⊕ Fin b) := Sum.inr (Sum.inl ⟨0, ha⟩)
  let v₂ : Fin r ⊕ (Fin a ⊕ Fin b) := Sum.inr (Sum.inr ⟨0, hb⟩)
  have hv₁_S₂ : v₁ ∈ S₂ := Finset.mem_image.mpr ⟨⟨0, ha⟩, Finset.mem_univ _, rfl⟩
  have hv₂_S₃ : v₂ ∈ S₃ := Finset.mem_image.mpr ⟨⟨0, hb⟩, Finset.mem_univ _, rfl⟩
  let x₁ : ℝ := x v₁
  let x₂ : ℝ := x v₂
  let x₃ : ℝ := x (Sum.inl ⟨0, hr⟩)
  have hx₁ : ∀ u ∈ S₂, x u = x₁ := fun u hu ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    exact splitCliqueUnionGraph_perron_const_inr_inl hr ha hα0 hα1 i ⟨0, ha⟩
  have hx₂ : ∀ u ∈ S₃, x u = x₂ := fun u hu ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    exact splitCliqueUnionGraph_perron_const_inr_inr hr hb hα0 hα1 j ⟨0, hb⟩
  have hx₃ : ∀ u ∈ S₁, x u = x₃ := fun u hu ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu
    exact splitCliqueUnionGraph_perron_const_inl hr (Or.inl ha) hα0 hα1 k ⟨0, hr⟩
  have hS₁_ne : S₁.Nonempty :=
    ⟨Sum.inl ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩
  have hcov' : S₁ ∪ S₃ ∪ S₂ = Finset.univ := by
    rw [Finset.union_assoc, Finset.union_comm S₃ S₂, ← Finset.union_assoc]; exact hcov
  have hrtr₁ : reciprocalTransmission G v₁ = (r : ℝ) + ((a : ℝ) - 1) + (b : ℝ) / 2 := by
    have h1 := sum_partitionCliqueUnionGraph_mul_left h12 h13 h23 hcov hS₁_ne (y := fun _ ↦ 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hv₁_S₂
    simp only [mul_one, hS₁_card, hS₂_card, hS₃_card, Nat.cast_sub ha, Nat.cast_one] at h1
    rw [reciprocalTransmission_def, hG_eq, h1]
  have hrtr₂ : reciprocalTransmission G v₂ = (r : ℝ) + (a : ℝ) / 2 + ((b : ℝ) - 1) := by
    have h2 := sum_partitionCliqueUnionGraph_mul_left h13 h12 h23.symm hcov' hS₁_ne
      (y := fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hv₂_S₃
    simp only [mul_one, hS₁_card, hS₂_card, hS₃_card, Nat.cast_sub hb, Nat.cast_one] at h2
    rw [reciprocalTransmission_def, hG_eq, partitionCliqueUnionGraph_comm, h2]; ring
  have hmul₁ : ∑ u, reciprocalDistMatrix G v₁ u * x u =
      (r : ℝ) * x₃ + ((a : ℝ) - 1) * x₁ + (b : ℝ) / 2 * x₂ := by
    rw [hG_eq, sum_partitionCliqueUnionGraph_mul_left h12 h13 h23 hcov hS₁_ne hx₃ hx₁ hx₂ hv₁_S₂,
      hS₁_card, hS₂_card, hS₃_card, Nat.cast_sub ha, Nat.cast_one]
  have hmul₂ : ∑ u, reciprocalDistMatrix G v₂ u * x u =
      (r : ℝ) * x₃ + (a : ℝ) / 2 * x₁ + ((b : ℝ) - 1) * x₂ := by
    rw [hG_eq, partitionCliqueUnionGraph_comm, sum_partitionCliqueUnionGraph_mul_left h13 h12
      h23.symm hcov' hS₁_ne hx₃ hx₂ hx₁ hv₂_S₃,
      hS₁_card, hS₂_card, hS₃_card, Nat.cast_sub hb, Nat.cast_one]; ring
  have row_eq : ∀ w, (genReciprocalDistMatrix α G *ᵥ x) w =
      α * reciprocalTransmission G w * x w + (1 - α) * ∑ u, reciprocalDistMatrix G w u * x u :=
    fun w ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ w),
        genReciprocalDistMatrix_apply_self]
      have hoff : ∑ u ∈ Finset.univ.erase w, genReciprocalDistMatrix α G w u * x u =
          (1 - α) * ∑ u ∈ Finset.univ.erase w, reciprocalDistMatrix G w u * x u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by
          rw [genReciprocalDistMatrix_apply_ne α G (Finset.mem_erase.mp hu).1.symm, mul_assoc]
      have hfull : ∑ u ∈ Finset.univ.erase w, reciprocalDistMatrix G w u * x u =
          ∑ u, reciprocalDistMatrix G w u * x u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
          reciprocalDistMatrix_apply_self, zero_mul, zero_add]
      rw [hoff, hfull]
  set ρ := genReciprocalDistSpectralRadius α G
  have heig := Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1
  have heig₁ : ρ * x₁ = α * ((r : ℝ) + ((a : ℝ) - 1) + (b : ℝ) / 2) * x₁ +
      (1 - α) * ((r : ℝ) * x₃ + ((a : ℝ) - 1) * x₁ + (b : ℝ) / 2 * x₂) := by
    have h := (congrFun heig v₁).symm; rw [Pi.smul_apply, smul_eq_mul, row_eq, hrtr₁, hmul₁] at h
    exact h
  have heig₂ : ρ * x₂ = α * ((r : ℝ) + (a : ℝ) / 2 + ((b : ℝ) - 1)) * x₂ +
      (1 - α) * ((r : ℝ) * x₃ + (a : ℝ) / 2 * x₁ + ((b : ℝ) - 1) * x₂) := by
    have h := (congrFun heig v₂).symm; rw [Pi.smul_apply, smul_eq_mul, row_eq, hrtr₂, hmul₂] at h
    exact h
  have hx₁_pos : 0 < x₁ := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1 v₁
  have hx₂_pos : 0 < x₂ := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1 v₂
  have hx₃_pos : 0 < x₃ := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1 (Sum.inl ⟨0, hr⟩)
  let C₁ : ℝ := ρ - α * (r : ℝ) - α * ((a : ℝ) + (b : ℝ)) / 2 + 1 - (a : ℝ) / 2
  let C₂ : ℝ := ρ - α * (r : ℝ) - α * ((a : ℝ) + (b : ℝ)) / 2 + 1 - (b : ℝ) / 2
  let R : ℝ := (1 - α) * ((a : ℝ) / 2 * x₁ + (b : ℝ) / 2 * x₂ + (r : ℝ) * x₃)
  have hC₁ : C₁ * x₁ = R := by dsimp [C₁, R]; linarith
  have hC₂ : C₂ * x₂ = R := by dsimp [C₂, R]; linarith
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < a := Nat.cast_pos.mpr ha; have : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr; have : 0 < 1 - α := sub_pos.mpr hα1
    dsimp [R]; positivity
  have hC₂_pos : 0 < C₂ := by nlinarith
  have hC₂_le_C₁ : C₂ ≤ C₁ := by
    have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; dsimp [C₁, C₂]; linarith
  exact (mul_le_mul_iff_of_pos_left hC₂_pos).mp
    ((mul_le_mul_of_nonneg_right hC₂_le_C₁ hx₁_pos.le).trans (hC₁.trans hC₂.symm).le)

private lemma genReciprocalDistSpectralRadius_splitCliqueUnionGraph_lt_swap
    {r a b : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a) (hab : a ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α (splitCliqueUnionGraph r a b) <
      genReciprocalDistSpectralRadius α (splitCliqueUnionGraph r (a - 1) (b + 1)) := by
  classical
  let V := Fin r ⊕ (Fin a ⊕ Fin b)
  let G := splitCliqueUnionGraph r a b
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hG : G.Connected := connected_splitCliqueUnionGraph hr (Or.inl ha1)
  let x := Connected.genReciprocalDistPerronVec hG hα0 hα1
  let S₁ : Finset V := Finset.univ.image Sum.inl
  let S₂ : Finset V := Finset.univ.image fun i : Fin a ↦ Sum.inr (Sum.inl i)
  let S₃ : Finset V := Finset.univ.image fun j : Fin b ↦ Sum.inr (Sum.inr j)
  let v₁ : V := Sum.inr (Sum.inl ⟨0, ha1⟩)
  have hv₁_S₂ : v₁ ∈ S₂ := Finset.mem_image.mpr ⟨⟨0, ha1⟩, Finset.mem_univ _, rfl⟩
  let S₂' := S₂.erase v₁
  let S₃' := insert v₁ S₃
  let G' : SimpleGraph V := partitionCliqueUnionGraph S₂' S₃'
  have h12 : Disjoint S₁ S₂' := by simp [Finset.disjoint_left, S₁, S₂', S₂]
  have h13 : Disjoint S₁ S₃' := by simp [Finset.disjoint_left, S₁, S₃', S₃, v₁]
  have h23 : Disjoint S₂' S₃' := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase v₁ S₂, Finset.disjoint_left.mpr fun u hu h3 ↦ by
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hu).2 with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨j, -, hj⟩
      exact Sum.inl_ne_inr (Sum.inr.inj hj).symm⟩
  have hcov : S₁ ∪ S₂' ∪ S₃' = Finset.univ := by
    ext u; rcases u with k | (i | j)
    · simp [S₁]
    · by_cases hi : Sum.inr (Sum.inl i) = v₁ <;> simp [S₂', S₂, S₃', hi]
    · simp [S₃', S₃]
  have hS₁_card : S₁.card = r := by
    dsimp [S₁]
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hS₂'_card : S₂'.card = a - 1 := by
    rw [Finset.card_erase_of_mem hv₁_S₂]; dsimp [S₂]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hv₁_nS₃ : v₁ ∉ S₃ := by
    rintro h; rcases Finset.mem_image.mp h with ⟨j, -, hj⟩
    exact Sum.inl_ne_inr (Sum.inr.inj hj).symm
  have hS₃'_card : S₃'.card = b + 1 := by
    rw [Finset.card_insert_of_notMem hv₁_nS₃]; dsimp [S₃]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨iso⟩ := nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph h12 h13 h23 hcov
    hS₁_card hS₂'_card hS₃'_card
  have hG_eq : G = partitionCliqueUnionGraph S₂ S₃ :=
    splitCliqueUnionGraph_eq_partitionCliqueUnionGraph r a b
  have hk0 : ∃ k : V, k ∉ S₂ ∧ k ∉ S₃ := ⟨Sum.inl ⟨0, hr⟩, by simp [S₂], by simp [S₃]⟩
  have hk0' : ∃ k : V, k ∉ S₂' ∧ k ∉ S₃' :=
    ⟨Sum.inl ⟨0, hr⟩, by simp [S₂', S₂], by simp [S₃', S₃, v₁]⟩
  have hdistG : ∀ u v, G.dist u v =
      if u = v then 0 else if (u ∈ S₂ ∧ v ∈ S₃) ∨ (u ∈ S₃ ∧ v ∈ S₂) then 2 else 1 := by
    rw [hG_eq]; exact dist_partitionCliqueUnionGraph hk0
  have hdistG' : ∀ u v, G'.dist u v =
      if u = v then 0 else if (u ∈ S₂' ∧ v ∈ S₃') ∨ (u ∈ S₃' ∧ v ∈ S₂') then 2 else 1 :=
    dist_partitionCliqueUnionGraph hk0'
  let d : V → V → ℝ := fun u v ↦ reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v
  let Q : V → V → ℝ := fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * x u * x v
  have hd_off : ∀ u v, u ≠ v₁ → v ≠ v₁ → d u v = 0 := fun u v hu hv ↦ by
    have h2 : ∀ w, w ≠ v₁ → (w ∈ S₂' ↔ w ∈ S₂) :=
      fun w hw ↦ Finset.mem_erase.trans (and_iff_right hw)
    have h3 : ∀ w, w ≠ v₁ → (w ∈ S₃' ↔ w ∈ S₃) :=
      fun w hw ↦ Finset.mem_insert.trans (or_iff_right hw)
    simp [d, reciprocalDistMatrix_apply, hdistG', hdistG, h2 u hu, h2 v hv, h3 u hu, h3 v hv]
  have hsum_single :
      x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
        ∑ v : V, d v₁ v * Q v₁ v := by
    rw [dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun u ↦ ∑ v : V, d u v * Q u v)
      (Finset.mem_univ v₁)).symm
    have hrest : ∑ u ∈ Finset.univ.erase v₁, ∑ v : V, d u v * Q u v =
        ∑ u : V, d v₁ u * Q v₁ u := by
      have ht : ∀ u ∈ Finset.univ.erase v₁, ∑ v : V, d u v * Q u v = d v₁ u * Q v₁ u :=
        fun u hu ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁)]
          have h0 : ∑ v ∈ Finset.univ.erase v₁, d u v * Q u v = 0 := Finset.sum_eq_zero fun v hv ↦
            by rw [hd_off u v (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1, zero_mul]
          have hd_sym : d u v₁ = d v₁ u := by simp [d, G'.dist_comm, G.dist_comm]
          have hQ_sym : Q u v₁ = Q v₁ u := by dsimp [Q]; ring
          rw [h0, add_zero, hd_sym, hQ_sym]
      rw [Finset.sum_congr rfl ht, ← Finset.add_sum_erase Finset.univ (fun u ↦ d v₁ u * Q v₁ u)
        (Finset.mem_univ v₁)]
      simp [d]
    rw [hsplit, hrest]; ring
  let x₁ : ℝ := x v₁
  let x₂ : ℝ := x (Sum.inr (Sum.inr ⟨0, hb1⟩))
  have hx₁ : ∀ i : Fin a, x (Sum.inr (Sum.inl i)) = x₁ := fun i ↦
    splitCliqueUnionGraph_perron_const_inr_inl hr ha1 hα0 hα1 i ⟨0, ha1⟩
  have hx₂ : ∀ j : Fin b, x (Sum.inr (Sum.inr j)) = x₂ := fun j ↦
    splitCliqueUnionGraph_perron_const_inr_inr hr hb1 hα0 hα1 j ⟨0, hb1⟩
  have hv₁_3' : v₁ ∈ S₃' := Finset.mem_insert_self _ _
  have hv₁_n2' : v₁ ∉ S₂' := Finset.notMem_erase v₁ S₂
  have hdot :
      x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
        (1 / 2 : ℝ) * ((b : ℝ) * (α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂) -
          ((a - 1 : ℕ) : ℝ) * Q v₁ v₁) := by
    rw [hsum_single, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : ∑ k : Fin r, d v₁ (Sum.inl k) * Q v₁ (Sum.inl k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [d, reciprocalDistMatrix_apply, hdistG', hdistG, show v₁ ≠ Sum.inl k by simp [v₁],
          S₂, S₃, S₂', S₃', v₁]
    have s2 : ∑ i : Fin a, d v₁ (Sum.inr (Sum.inl i)) * Q v₁ (Sum.inr (Sum.inl i)) =
        -((a - 1 : ℕ) : ℝ) / 2 * Q v₁ v₁ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, ha1⟩ : Fin a))]
      have h0 : d v₁ (Sum.inr (Sum.inl ⟨0, ha1⟩)) * Q v₁ (Sum.inr (Sum.inl ⟨0, ha1⟩)) = 0 := by
        simp [d, v₁]
      have htail : ∀ i ∈ Finset.univ.erase (⟨0, ha1⟩ : Fin a),
          d v₁ (Sum.inr (Sum.inl i)) * Q v₁ (Sum.inr (Sum.inl i)) = -(1 / 2 : ℝ) * Q v₁ v₁ :=
        fun i hi ↦ by
          have hne : v₁ ≠ Sum.inr (Sum.inl i) :=
            fun h ↦ (Finset.mem_erase.mp hi).1 (Sum.inl.inj (Sum.inr.inj h)).symm
          have hi2 : Sum.inr (Sum.inl i) ∈ S₂' := Finset.mem_erase.mpr
            ⟨hne.symm, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          have hi2_old : Sum.inr (Sum.inl i) ∈ S₂ :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hi3 : Sum.inr (Sum.inl i) ∉ S₃ := by simp [S₃]
          have hQ : Q v₁ (Sum.inr (Sum.inl i)) = Q v₁ v₁ := by dsimp [Q]; rw [hx₁ i]
          rw [hQ, show d v₁ (Sum.inr (Sum.inl i)) = -(1 / 2 : ℝ) by
            simp only [d, reciprocalDistMatrix_apply, hdistG', hdistG, hne, ↓reduceIte,
              hv₁_n2', hv₁_3', hi2, hv₁_S₂, hv₁_nS₃, hi2_old, hi3, false_and, true_and, or_true];
              norm_num]
      rw [h0, zero_add, Finset.sum_congr rfl htail, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    have s3 : ∑ j : Fin b, d v₁ (Sum.inr (Sum.inr j)) * Q v₁ (Sum.inr (Sum.inr j)) =
        (b : ℝ) / 2 * (α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂) := by
      have hterm : ∀ j : Fin b, d v₁ (Sum.inr (Sum.inr j)) * Q v₁ (Sum.inr (Sum.inr j)) =
          (1 / 2 : ℝ) * (α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂) := fun j ↦ by
        have hne : v₁ ≠ Sum.inr (Sum.inr j) := fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
        have hj3 : Sum.inr (Sum.inr j) ∈ S₃ := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hj3' : Sum.inr (Sum.inr j) ∈ S₃' := Finset.mem_insert_of_mem hj3
        have hj2' : Sum.inr (Sum.inr j) ∉ S₂' := by simp [S₂', S₂]
        have hQ : Q v₁ (Sum.inr (Sum.inr j)) = α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂ :=
          by dsimp [Q]; rw [hx₂ j]
        rw [hQ, show d v₁ (Sum.inr (Sum.inr j)) = (1 / 2 : ℝ) by
            simp only [d, reciprocalDistMatrix_apply, hdistG', hdistG, hne, ↓reduceIte,
              hv₁_n2', hv₁_3', hj2', hv₁_S₂, hv₁_nS₃, hj3, hj3', false_and, and_false, or_self,
              true_and]; norm_num]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    rw [s1, s2, s3]; ring
  have hx₁_pos : 0 < x₁ := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1 v₁
  have hx₁_le_x₂ : x₁ ≤ x₂ := splitCliqueUnionGraph_perron_le_of_le hr ha1 hab hα0 hα1
  have hQ₁_pos : 0 < Q v₁ v₁ := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have h1 : 0 < 2 * (1 - α) * x₁ * x₁ := by positivity
    have h2 : 0 ≤ α * (x₁ ^ 2 + x₁ ^ 2) := by positivity
    dsimp [Q]; linarith
  have hQ₁_le_Q₂ : Q v₁ v₁ ≤ α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂ := by
    have hsq : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
    have h1 : α * (x₁ ^ 2 + x₁ ^ 2) ≤ α * (x₁ ^ 2 + x₂ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    have h2 : 2 * (1 - α) * x₁ * x₁ ≤ 2 * (1 - α) * x₁ * x₂ :=
      mul_le_mul_of_nonneg_left hx₁_le_x₂ (by positivity)
    dsimp [Q]; linarith
  have hab_real : ((a - 1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast (by omega : (a - 1) + 1 ≤ b)
  have hpos : 0 < x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) -
      x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) := by
    rw [hdot]
    have hmain : Q v₁ v₁ ≤
        (b : ℝ) * (α * (x₁ ^ 2 + x₂ ^ 2) + 2 * (1 - α) * x₁ * x₂) -
          ((a - 1 : ℕ) : ℝ) * Q v₁ v₁ := by
      nlinarith [mul_le_mul_of_nonneg_left hQ₁_le_Q₂ (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    linarith
  have hlt := genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos hα0 hα1.le
    (Connected.genReciprocalDistPerronVec_dotProduct_self hG hα0 hα1)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1) hpos
  rwa [Iso.genReciprocalDistSpectralRadius_eq iso α] at hlt

private lemma genReciprocalDistSpectralRadius_splitCliqueUnionGraph_le_extremal
    {n r a b : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hab : a ≤ b) (hsum : a + b = n - r)
    (hr2 : r + 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α (splitCliqueUnionGraph r a b) ≤
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ∧
      (2 ≤ a → genReciprocalDistSpectralRadius α (splitCliqueUnionGraph r a b) <
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
  subst hk
  induction k generalizing b with
  | zero =>
    have hb : b = n - r - 1 := by omega
    subst hb; rw [extremalConnectivityGraph_def]
    exact ⟨le_rfl, fun h2 ↦ by omega⟩
  | succ k ih =>
    have hlt := genReciprocalDistSpectralRadius_splitCliqueUnionGraph_lt_swap hr
      (by omega : 2 ≤ k + 1 + 1) hab hα0 hα1
    have ih_res := ih (b := b + 1) (by omega) (by omega) (by omega)
    exact ⟨hlt.le.trans ih_res.1, fun _ ↦ hlt.trans_le ih_res.1⟩

private lemma exists_partition_of_vertexConnectivity_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ n)
    (hconn : G.vertexConnectivity = (r : ℕ∞)) :
    ∃ (S A B : Finset V), Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧ S.card = r ∧ 1 ≤ A.card ∧ A.card ≤ B.card ∧
      A.card + B.card = n - r ∧ G ≤ partitionCliqueUnionGraph A B := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot : ¬ G.IsVertexConnected (r + 1 : ℕ) := by
    rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity, hconn]
    exact_mod_cast (by omega : ¬ r + 1 ≤ r)
  rw [SimpleGraph.isVertexConnected_iff] at hnot
  have hcard_enat : ((r + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcard]; exact_mod_cast hr2
  have hex : ∃ s : Set V, s.encard < ((r + 1 : ℕ) : ℕ∞) ∧ ¬ (G.induce sᶜ).Preconnected := by
    by_contra hnone; push Not at hnone; exact hnot ⟨hcard_enat, hnone⟩
  obtain ⟨s, hs_lt, hs_npre⟩ := hex
  let S : Finset V := s.toFinset
  have hS_coe : (S : Set V) = s := Set.coe_toFinset s
  have hS_card_le : S.card ≤ r := by
    have hs_enc : (S.card : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := by
      simpa only [← Set.encard_coe_eq_coe_finsetCard, hS_coe] using hs_lt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hs_enc)
  have hS_card_ge : r ≤ S.card := by
    by_contra hlt; push Not at hlt
    have hvc : G.IsVertexConnected (r : ℕ) :=
      (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity r).mpr hconn.ge
    rw [SimpleGraph.isVertexConnected_iff] at hvc
    have hs_r : s.encard < (r : ℕ∞) := by
      rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
    exact hs_npre (hvc.2 hs_r)
  have hS_card : S.card = r := le_antisymm hS_card_le hS_card_ge
  rw [SimpleGraph.Preconnected] at hs_npre; push Not at hs_npre
  obtain ⟨u₀, v₀, hnot_reach⟩ := hs_npre
  let A₀ : Finset V := (Finset.univ \ S).filter fun w ↦
    ∃ hw : w ∈ (sᶜ : Set V), (G.induce sᶜ).Reachable u₀ ⟨w, hw⟩
  let B₀ : Finset V := (Finset.univ \ S) \ A₀
  have hSA : Disjoint S A₀ :=
    Finset.disjoint_left.mpr fun x hx hA ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).2 hx
  have hSB : Disjoint S B₀ :=
    Finset.disjoint_left.mpr fun x hx hB ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hB).1).2 hx
  have hAB : Disjoint A₀ B₀ := Finset.disjoint_sdiff
  have hcov : S ∪ A₀ ∪ B₀ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, A₀, B₀, Finset.mem_sdiff,
      Finset.mem_filter, true_and]
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inl hxS)
    · by_cases hxA : ∃ hw : x ∈ (sᶜ : Set V), (G.induce sᶜ).Reachable u₀ ⟨x, hw⟩
      · exact Or.inl (Or.inr ⟨hxS, hxA⟩)
      · exact Or.inr ⟨hxS, fun h ↦ hxA h.2⟩
  have huS : u₀.1 ∉ S := by simpa [← hS_coe] using u₀.2
  have hvS : v₀.1 ∉ S := by simpa [← hS_coe] using v₀.2
  have hu₀_mem : u₀.1 ∈ A₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩, u₀.2, .rfl⟩
  have hv₀_mem : v₀.1 ∈ B₀ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩, fun hA ↦
      hnot_reach (Finset.mem_filter.mp hA).2.2⟩
  have hno_edge : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b := fun a ha b hb hadj ↦ by
    obtain ⟨haS, ha_reach⟩ := (Finset.mem_filter.mp ha).2
    have hb_nS : b ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    have hbS : b ∈ (sᶜ : Set V) := by simpa [← hS_coe] using hb_nS
    have hbA : b ∈ A₀ := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb_nS⟩, hbS,
        ha_reach.trans (SimpleGraph.induce_adj.mpr hadj).reachable⟩
    exact (Finset.disjoint_left.mp hAB hbA) hb
  have hsum : S.card + A₀.card + B₀.card = n := by
    rw [← Finset.card_union_of_disjoint hSA,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
      hcov, Finset.card_univ, hcard]
  rcases le_or_gt A₀.card B₀.card with hle | hlt
  · refine ⟨S, A₀, B₀, hSA, hSB, hAB, hcov, hS_card, Finset.card_pos.mpr ⟨u₀.1, hu₀_mem⟩,
      hle, by omega, fun {x y} hadj ↦ ⟨hadj.ne, ?_⟩⟩
    rintro (⟨hxA, hyB⟩ | ⟨hxB, hyA⟩)
    · exact hno_edge x hxA y hyB hadj
    · exact hno_edge y hyA x hxB hadj.symm
  · refine ⟨S, B₀, A₀, hSB, hSA, hAB.symm, ?_, hS_card, Finset.card_pos.mpr ⟨v₀.1, hv₀_mem⟩,
      hlt.le, by omega, fun {x y} hadj ↦ ⟨hadj.ne, ?_⟩⟩
    · rw [Finset.union_assoc, Finset.union_comm B₀ A₀, ← Finset.union_assoc]; exact hcov
    · rintro (⟨hxB, hyA⟩ | ⟨hxA, hyB⟩)
      · exact hno_edge y hyA x hxB hadj.symm
      · exact hno_edge x hxA y hyB hadj

/-- Among all graphs of order `n` and vertex connectivity `r` (`1 ≤ r ≤ n - 2`),
`extremalConnectivityGraph n r` is the unique graph maximizing `ρ(RD_α(G))` for `0 ≤ α < 1`. -/
theorem max_spectralRadius_of_vertexConnectivity_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ n)
    (hconn : G.vertexConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ∧
      (genReciprocalDistSpectralRadius α G =
          genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ↔
        Nonempty (G ≃g extremalConnectivityGraph n r)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hG : G.Connected :=
    ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 1).mpr
      (by rw [hconn]; exact_mod_cast hr1)).connected (by decide)
  obtain ⟨S, A, B, hSA, hSB, hAB, hcov, hS_card, hA_pos, hAB_le, hsum, hGH⟩ :=
    exists_partition_of_vertexConnectivity_eq hcard hr1 hr2 hconn
  let H := partitionCliqueUnionGraph A B
  obtain ⟨isoH⟩ := nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph hSA hSB hAB hcov
    hS_card rfl rfl
  have hle_H := Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGH hα0 hα1.le
  have hle_ext := genReciprocalDistSpectralRadius_splitCliqueUnionGraph_le_extremal hr1 hA_pos
    hAB_le hsum hr2 hα0 hα1
  rw [← Iso.genReciprocalDistSpectralRadius_eq isoH α] at hle_ext
  refine ⟨hle_H.trans hle_ext.1, ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦
    Iso.genReciprocalDistSpectralRadius_eq iso α⟩⟩
  have hA_eq : A.card = 1 := by
    by_contra hne; have hlt := hle_ext.2 (by omega : 2 ≤ A.card); linarith
  have hB_eq : B.card = n - r - 1 := by omega
  have hGH_eq : G = H :=
    (Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGH hα0 hα1).mp
      (le_antisymm hle_H (heq ▸ hle_ext.1))
  obtain ⟨iso_ext⟩ := nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph hSA hSB hAB
    hcov hS_card hA_eq hB_eq
  rw [← extremalConnectivityGraph_def] at iso_ext
  exact ⟨hGH_eq ▸ iso_ext⟩

/-- Upper-bound projection for fixed vertex connectivity. -/
theorem genReciprocalDistSpectralRadius_le_of_vertexConnectivity_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ n) (hconn : G.vertexConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
      genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) :=
  (max_spectralRadius_of_vertexConnectivity_eq hcard hr1 hr2 hconn hα0 hα1).1

/-- Equality characterization projection for fixed vertex connectivity. -/
theorem genReciprocalDistSpectralRadius_eq_of_vertexConnectivity_eq_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ n) (hconn : G.vertexConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ↔
      Nonempty (G ≃g extremalConnectivityGraph n r) :=
  (max_spectralRadius_of_vertexConnectivity_eq hcard hr1 hr2 hconn hα0 hα1).2

end VertexConnectivityExtremal

/-! ### 3. Reciprocal Distance Signless Laplacian Extremal Graph -/

section ReciprocalSignlessLaplacianExtremal

/-- Among all graphs of order `n` and vertex connectivity `r` (`1 ≤ r ≤ n - 2`),
`extremalConnectivityGraph n r` is the unique graph maximizing the reciprocal distance signless
Laplacian spectral radius `ρ(RQ(G))`. -/
theorem max_reciprocalSignlessLapSpectralRadius_of_vertexConnectivity_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ n) (hconn : G.vertexConnectivity = (r : ℕ∞)) :
    reciprocalSignlessLapSpectralRadius G ≤
        reciprocalSignlessLapSpectralRadius (extremalConnectivityGraph n r) ∧
      (reciprocalSignlessLapSpectralRadius G =
          reciprocalSignlessLapSpectralRadius (extremalConnectivityGraph n r) ↔
        Nonempty (G ≃g extremalConnectivityGraph n r)) := by
  have h41 := max_spectralRadius_of_vertexConnectivity_eq hcard hr1 hr2 hconn
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [genReciprocalDistSpectralRadius_half G,
    genReciprocalDistSpectralRadius_half (extremalConnectivityGraph n r)] at h41
  refine ⟨by linarith [h41.1], ⟨fun heq ↦ h41.2.mp (by rw [heq]), fun ⟨iso⟩ ↦ ?_⟩⟩
  have heq' := h41.2.mpr ⟨iso⟩; linarith

end ReciprocalSignlessLaplacianExtremal

end Papers.arxiv_2204_03787
