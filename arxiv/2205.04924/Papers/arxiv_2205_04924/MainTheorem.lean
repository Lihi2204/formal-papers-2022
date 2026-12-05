/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng, Xian'an Jin,
   "Arithmetic-Geometric spectral radii of Unicyclic graphs", arXiv:2205.04924,
   https://arxiv.org/abs/2205.04924. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04924.Defs
public import Papers.arxiv_2205_04924.Lemmas
public import Papers.arxiv_2205_04924.CandidateGraphs
public import Papers.arxiv_2205_04924.Structure
public import Papers.arxiv_2205_04924.UpperBounds

/-!
# Main Theorem 3.1: Extremal Arithmetic-Geometric Spectral Radii of Unicyclic Graphs

This module combines the structural maximum-degree classification (`Structure.lean`), the
spectral radius orderings of $S_n + e, G_1, G_2, G_3$ (`CandidateGraphs.lean`), and the upper
bounds for unicyclic graphs with $\Delta \le n - 3$ (`UpperBounds.lean`) to prove the main result
(Theorem 3.1, §3, p. 8) of:

* Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*,
  `arXiv:2205.04924v1` (2022).

## Main Results

1. `theorem_3_1_smallest_agSpectralRadius`: Among all unicyclic graphs $G$ of order $n \ge 3$, the
   cycle graph $C_n$ uniquely minimizes the arithmetic-geometric spectral radius:
   $\rho_{ag}(C_n) = 2 \le \rho_{ag}(G)$, with equality if and only if $G \cong C_n$.
2. `maxDegree_le_sub_three_of_not_iso_top_four`: Any unicyclic graph $G$ of order $n \ge 5$ not
   isomorphic to $S_n + e, G_1, G_2,$ or $G_3$ has maximum degree $\Delta \le n - 3$.
3. `theorem_3_1_i_largest_four`: For $5 \le n \le 7$, any unicyclic graph $G$ not isomorphic to
   $S_n + e, G_1, G_2, G_3$ satisfies
   $\rho_{ag}(G) < \rho_{ag}(G_1) < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(S_n + e)$.
4. `theorem_3_1_ii_largest_four`: For $8 \le n \le 15$, any unicyclic graph $G$ not isomorphic to
   $S_n + e, G_1, G_2, G_3$ satisfies
   $\rho_{ag}(G) < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \rho_{ag}(S_n + e)$.
5. `theorem_3_1_iii_largest_four`: For $16 \le n$, any unicyclic graph $G$ not isomorphic to
   $S_n + e, G_1, G_2, G_3$ satisfies
   $\rho_{ag}(G) < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(G_1) < \rho_{ag}(S_n + e)$.
6. `theorem_3_1_main`: Combined full statement of Theorem 3.1 across all orders $n \ge 5$.
7. `problem_4_2_bicyclic_apex_compl_degree_sum`: Degree-sum identity for bicyclic graphs of order
   $n$ with maximum degree $\Delta = n - 1$ (§4, Problem 4.2, p. 9), showing that the vertices
   outside an apex of degree $n - 1$ have excess degree sum $\sum_{u \ne v_0} (d_u - 1) = 4$.
-/

public section

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Smallest Arithmetic-Geometric Spectral Radius Among Unicyclic Graphs -/

/-- **Theorem 3.1 (Smallest AG Spectral Radius, §3, p. 8, lines 502, 513–516)**:
Among all unicyclic graphs $G$ of order $n \ge 3$, the cycle $C_n$ has the smallest
arithmetic-geometric spectral radius $\rho_{ag}(C_n) = 2 \le \rho_{ag}(G)$, with equality
$\rho_{ag}(G) = \rho_{ag}(C_n)$ if and only if $G \cong C_n$. -/
theorem theorem_3_1_smallest_agSpectralRadius {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn : 3 ≤ Fintype.card V) :
    agSpectralRadius (cycleGraph (Fintype.card V)) ≤ agSpectralRadius G ∧
      (agSpectralRadius G = agSpectralRadius (cycleGraph (Fintype.card V)) ↔
        Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  have hC : agSpectralRadius (cycleGraph (Fintype.card V)) = 2 := agSpectralRadius_cycleGraph hn
  have h2_adj : 2 ≤ G.adjSpectralRadius := lemma_2_3_two_le_adjSpectralRadius_of_isUnicyclic hG hn
  have hadj_ag : G.adjSpectralRadius ≤ agSpectralRadius G := adjSpectralRadius_le_agSpectralRadius G
  refine ⟨by linarith, ?_⟩
  rw [hC, ← lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph hG hn]
  constructor
  · intro hag
    linarith
  · intro hadj
    have hIso : Nonempty (G ≃g cycleGraph (Fintype.card V)) :=
      (lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph hG hn).mp hadj
    rcases hIso with ⟨e⟩
    rw [Iso.agSpectralRadius_eq e, hC]

/-! ### 2. Maximum Degree Trichotomy for Non-Extremal Unicyclic Graphs -/

/-- Any unicyclic graph $G$ of order $n \ge 5$ that is not isomorphic to $S_n + e, G_1, G_2,$ or
$G_3$ has maximum degree $\Delta(G) \le n - 3$ (§3, proof of Theorem 3.1, line 518). -/
theorem maxDegree_le_sub_three_of_not_iso_top_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn : 5 ≤ Fintype.card V)
    (hS : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)))
    (h1 : ¬ Nonempty (G ≃g unicyclicG1 (Fintype.card V)))
    (h2 : ¬ Nonempty (G ≃g unicyclicG2 (Fintype.card V)))
    (h3 : ¬ Nonempty (G ≃g unicyclicG3 (Fintype.card V))) :
    G.maxDegree ≤ Fintype.card V - 3 := by
  have hle : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G (by omega)
  have hne1 : G.maxDegree ≠ Fintype.card V - 1 := by
    intro hΔ
    exact hS (nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq_sub_one hG (by omega) hΔ)
  have hne2 : G.maxDegree ≠ Fintype.card V - 2 := by
    intro hΔ
    rcases nonempty_iso_unicyclicG_of_maxDegree_eq_sub_two hG hn hΔ with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  omega

/-! ### 3. Theorem 3.1(i), (ii), (iii): First Four Largest AG Spectral Radii -/

/-- **Theorem 3.1(i) (§3, p. 8, lines 505, 520–521)**:
For $n \in \{5, 6, 7\}$, the first four largest arithmetic-geometric spectral radii among
unicyclic graphs of order $n$ are uniquely attained by $S_n + e, G_2, G_3,$ and $G_1$ in the strict
order $\rho_{ag}(G) < \rho_{ag}(G_1) < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(S_n + e)$ for
every unicyclic graph $G$ of order $n$ not isomorphic to $S_n + e, G_1, G_2,$ or $G_3$. -/
theorem theorem_3_1_i_largest_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn5 : 5 ≤ Fintype.card V)
    (hn7 : Fintype.card V ≤ 7)
    (hS : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)))
    (h1 : ¬ Nonempty (G ≃g unicyclicG1 (Fintype.card V)))
    (h2 : ¬ Nonempty (G ≃g unicyclicG2 (Fintype.card V)))
    (h3 : ¬ Nonempty (G ≃g unicyclicG3 (Fintype.card V))) :
    agSpectralRadius G < agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG1 (Fintype.card V)) <
        agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG3 (Fintype.card V)) <
        agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG2 (Fintype.card V)) <
        agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) := by
  have hΔ : G.maxDegree ≤ Fintype.card V - 3 :=
    maxDegree_le_sub_three_of_not_iso_top_four hG hn5 hS h1 h2 h3
  have hord := agSpectralRadius_ordering_five_to_seven hn5 hn7
  exact ⟨agSpectralRadius_lt_unicyclicG1_of_maxDegree_le_sub_three hG hn5 hn7 hΔ,
    hord.2.1, hord.2.2.1, hord.2.2.2⟩

/-- **Theorem 3.1(ii) (§3, p. 8, lines 506, 523)**:
For $8 \le n \le 15$, the first four largest arithmetic-geometric spectral radii among unicyclic
graphs of order $n$ are uniquely attained by $S_n + e, G_2, G_1,$ and $G_3$ in the strict order
$\rho_{ag}(G) < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \rho_{ag}(S_n + e)$ for every
unicyclic graph $G$ of order $n$ not isomorphic to $S_n + e, G_1, G_2,$ or $G_3$. -/
theorem theorem_3_1_ii_largest_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn8 : 8 ≤ Fintype.card V)
    (hn15 : Fintype.card V ≤ 15)
    (hS : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)))
    (h1 : ¬ Nonempty (G ≃g unicyclicG1 (Fintype.card V)))
    (h2 : ¬ Nonempty (G ≃g unicyclicG2 (Fintype.card V)))
    (h3 : ¬ Nonempty (G ≃g unicyclicG3 (Fintype.card V))) :
    agSpectralRadius G < agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG3 (Fintype.card V)) <
        agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG1 (Fintype.card V)) <
        agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG2 (Fintype.card V)) <
        agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) := by
  have hΔ : G.maxDegree ≤ Fintype.card V - 3 :=
    maxDegree_le_sub_three_of_not_iso_top_four hG (by omega) hS h1 h2 h3
  have h33 := lemma_3_3_i_repaired hn8 hn15
  have h34 := (lemma_3_4_agSpectralRadius_starPlusEdgeGraph_bounds hn8).1
  exact ⟨agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three hG hn8 hΔ,
    h33.2.2.1, h33.2.2.2.1, lt_trans h33.2.2.2.2 h34⟩

/-- **Theorem 3.1(iii) (§3, p. 8, lines 507, 525–539)**:
For $16 \le n$, the first four largest arithmetic-geometric spectral radii among unicyclic graphs
of order $n$ are uniquely attained by $S_n + e, G_1, G_2,$ and $G_3$ in the strict order
$\rho_{ag}(G) < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(G_1) < \rho_{ag}(S_n + e)$ for every
unicyclic graph $G$ of order $n$ not isomorphic to $S_n + e, G_1, G_2,$ or $G_3$. -/
theorem theorem_3_1_iii_largest_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn16 : 16 ≤ Fintype.card V)
    (hS : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)))
    (h1 : ¬ Nonempty (G ≃g unicyclicG1 (Fintype.card V)))
    (h2 : ¬ Nonempty (G ≃g unicyclicG2 (Fintype.card V)))
    (h3 : ¬ Nonempty (G ≃g unicyclicG3 (Fintype.card V))) :
    agSpectralRadius G < agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG3 (Fintype.card V)) <
        agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG2 (Fintype.card V)) <
        agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
      agSpectralRadius (unicyclicG1 (Fintype.card V)) <
        agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) := by
  have hΔ : G.maxDegree ≤ Fintype.card V - 3 :=
    maxDegree_le_sub_three_of_not_iso_top_four hG (by omega) hS h1 h2 h3
  have h34 :=
    (lemma_3_4_agSpectralRadius_starPlusEdgeGraph_bounds (by omega : 8 ≤ Fintype.card V)).1
  have hGG3 := agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three hG (by omega) hΔ
  by_cases hn21 : Fintype.card V ≤ 21
  · have h33 := lemma_3_3_ii hn16 hn21
    exact ⟨hGG3, h33.2.1, h33.2.2.1, lt_trans h33.2.2.2 h34⟩
  · have hn22 : 22 ≤ Fintype.card V := by omega
    have h33 := lemma_3_3_iii hn22
    exact ⟨hGG3, lt_trans h33.2.1 h33.2.2.1, lt_trans h33.2.2.2.1 h33.2.2.2.2.1,
      lt_trans h33.2.2.2.2.2 h34⟩

/-- **Theorem 3.1 (Combined Full Statement, §3, p. 8, lines 502–510)**:
For every unicyclic graph $G$ of order $n \ge 5$, the cycle $C_n$ uniquely minimizes
$\rho_{ag}(G)$ ($\rho_{ag}(C_n) = 2 \le \rho_{ag}(G)$ with equality iff $G \cong C_n$), and either
$G$ is isomorphic to one of the four extremal graphs $S_n + e, G_1, G_2, G_3$, or $\rho_{ag}(G)$ is
strictly smaller than all four of them according to the three order regimes $5 \le n \le 7$,
$8 \le n \le 15$, and $16 \le n$. -/
theorem theorem_3_1_main {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn : 5 ≤ Fintype.card V) :
    (agSpectralRadius (cycleGraph (Fintype.card V)) ≤ agSpectralRadius G ∧
      (agSpectralRadius G = agSpectralRadius (cycleGraph (Fintype.card V)) ↔
        Nonempty (G ≃g cycleGraph (Fintype.card V)))) ∧
    (Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) ∨
     Nonempty (G ≃g unicyclicG1 (Fintype.card V)) ∨
     Nonempty (G ≃g unicyclicG2 (Fintype.card V)) ∨
     Nonempty (G ≃g unicyclicG3 (Fintype.card V)) ∨
     ((Fintype.card V ≤ 7 →
        agSpectralRadius G < agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG1 (Fintype.card V)) <
            agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG3 (Fintype.card V)) <
            agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG2 (Fintype.card V)) <
            agSpectralRadius (starPlusEdgeGraph (Fintype.card V))) ∧
      (8 ≤ Fintype.card V → Fintype.card V ≤ 15 →
        agSpectralRadius G < agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG3 (Fintype.card V)) <
            agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG1 (Fintype.card V)) <
            agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG2 (Fintype.card V)) <
            agSpectralRadius (starPlusEdgeGraph (Fintype.card V))) ∧
      (16 ≤ Fintype.card V →
        agSpectralRadius G < agSpectralRadius (unicyclicG3 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG3 (Fintype.card V)) <
            agSpectralRadius (unicyclicG2 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG2 (Fintype.card V)) <
            agSpectralRadius (unicyclicG1 (Fintype.card V)) ∧
          agSpectralRadius (unicyclicG1 (Fintype.card V)) <
            agSpectralRadius (starPlusEdgeGraph (Fintype.card V))))) := by
  refine ⟨theorem_3_1_smallest_agSpectralRadius hG (by omega), ?_⟩
  by_cases hS : Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))
  · exact Or.inl hS
  · by_cases h1 : Nonempty (G ≃g unicyclicG1 (Fintype.card V))
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : Nonempty (G ≃g unicyclicG2 (Fintype.card V))
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : Nonempty (G ≃g unicyclicG3 (Fintype.card V))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
          · intro hn7
            exact theorem_3_1_i_largest_four hG hn hn7 hS h1 h2 h3
          · intro hn8 hn15
            exact theorem_3_1_ii_largest_four hG hn8 hn15 hS h1 h2 h3
          · intro hn16
            exact theorem_3_1_iii_largest_four hG hn16 hS h1 h2 h3

/-! ### 4. Section 4, Problem 4.2: Bicyclic Graphs of Maximum Degree $n - 1$ -/

/-- **Section 4, Problem 4.2 Structural Identity (§4, p. 9, line 561)**:
For any bicyclic graph $G$ of order $n \ge 4$ (`G.edgeFinset.card = Fintype.card V + 1`) having a
vertex $v_0$ of maximum degree $G.\mathrm{degree}(v_0) = n - 1$, every vertex $u \ne v_0$ is
adjacent to $v_0$ (`1 ≤ G.degree u`) and the excess degrees in $\{v_0\}^c$ sum to $4$:
$\sum_{u \in \{v_0\}^c} (G.\mathrm{degree}(u) - 1) = 4$ (corresponding to the two remaining edges in
$\{v_0\}^c$, which form either a path $P_3$ or two disjoint edges $2 K_2$, yielding the two
bicyclic graphs of order $n$ with maximum degree $n - 1$). -/
theorem problem_4_2_bicyclic_apex_compl_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbicyc : G.edgeFinset.card = Fintype.card V + 1) (hn : 4 ≤ Fintype.card V) {v₀ : V}
    (hv₀ : G.degree v₀ = Fintype.card V - 1) :
    (∀ u ∈ ({v₀} : Finset V)ᶜ, 1 ≤ G.degree u) ∧
      ∑ u ∈ ({v₀} : Finset V)ᶜ, (G.degree u - 1) = 4 := by
  have hsub : G.neighborFinset v₀ ⊆ ({v₀} : Finset V)ᶜ := by
    intro u hu
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact fun h ↦ G.loopless.irrefl v₀ ((mem_neighborFinset G v₀ v₀).mp (h ▸ hu))
  have hcard_compl : (({v₀} : Finset V)ᶜ).card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hN_eq : G.neighborFinset v₀ = ({v₀} : Finset V)ᶜ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_compl, card_neighborFinset_eq_degree, hv₀])
  have hdeg1 : ∀ u ∈ ({v₀} : Finset V)ᶜ, 1 ≤ G.degree u := by
    intro u hu
    have huv₀ : v₀ ∈ G.neighborFinset u := by
      rw [mem_neighborFinset]
      exact ((mem_neighborFinset G v₀ u).mp (hN_eq.symm ▸ hu)).symm
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v₀, huv₀⟩
  refine ⟨hdeg1, ?_⟩
  have hsum_all : ∑ v : V, G.degree v = 2 * (Fintype.card V + 1) := by
    rw [G.sum_degrees_eq_twice_card_edges, hbicyc]
  have hsum_compl : ∑ u ∈ ({v₀} : Finset V)ᶜ, G.degree u = Fintype.card V + 3 := by
    have hsplit : ∑ u ∈ ({v₀} : Finset V)ᶜ, G.degree u + G.degree v₀ = ∑ v : V, G.degree v := by
      simpa using Finset.sum_compl_add_sum ({v₀} : Finset V) (fun v ↦ G.degree v)
    omega
  have hadd :
      ∑ u ∈ ({v₀} : Finset V)ᶜ, (G.degree u - 1) + (({v₀} : Finset V)ᶜ).card =
        ∑ u ∈ ({v₀} : Finset V)ᶜ, G.degree u := by
    have h1 : (({v₀} : Finset V)ᶜ).card = ∑ _u ∈ ({v₀} : Finset V)ᶜ, 1 := by
      simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have := hdeg1 u hu
    omega
  omega

end Papers.arxiv_2205_04924

end
