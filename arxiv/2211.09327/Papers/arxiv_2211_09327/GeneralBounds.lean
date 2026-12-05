module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09327.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Bounds, Universal-Vertex Formulas, Graph Products, and Sharp Repairs

This module formalizes the general bounds, universal-vertex characterizations, tree degree/size
bounds, and corona and join product theorems of Section 5 (`\label{sec5}`) of `arXiv:2211.09327v1`
under standard Lean axioms, together with explicit counterexamples and sharp repaired
statements where compiled claims require additional hypotheses:

- **Edge-resolving complements and 2-packing bounds**:
  `isEdgeMetricGenerator_compl_of_isIndepSet_disjoint_neighborSet`,
  `edgeMetricDim_le_card_sub_card_of_isIndepSet_disjoint_neighborSet`,
  `isEdgeMetricGenerator_compl_singleton`, `edgeMetricDim_le_card_sub_one`, counterexamples
  `thm13SevenGraph` ($n = 7$) and `(cycleGraph 11)ᶜ` ($n = 11$, $\gamma_{ve} = 2$, $\beta_e = 10$),
  and universal-negation disproofs `not_forall_isEdgeMetricGenerator_compl_of_no_falseTwin` and
  `not_forall_edgeMetricDim_le_card_sub_veDomNum`.
- **Order, size, and maximum-degree bounds on general graphs and trees**:
  `isVEDomEdgeGenerator_compl_singleton`, `veDomEdgeMetricDim_le_card_sub_one`,
  `isDominatingSet_compl_neighborSet`, `dominationNumber_le_card_sub_maxDegree`,
  `veDomNum_le_card_sub_maxDegree`, `veDomNum_le_card_sub_maxDegree_of_isTree`, lower-bound
  counterexamples `starGraph (0 : Fin 6)` and `spider10Graph`, universal-negation disproofs
  `not_forall_floor_card_add_two_div_four_le_veDomEdgeMetricDim`,
  `not_forall_ceil_card_edgeFinset_div_four_le_veDomNum_of_isTree`, and
  `not_forall_ceil_card_edgeFinset_div_four_le_veDomEdgeMetricDim_of_isTree`, and sharp
  $\Delta(G) \le 2$ and general $\lceil m / \Delta(G)^2 \rceil$ lower bounds.
- **Universal-vertex formulas**: `card_sub_two_le_edgeMetricDim_of_isUniversal`,
  `edgeMetricDim_eq_of_exists_degree_eq_card_sub_one`,
  `veDomEdgeMetricDim_eq_of_maxDegree_eq_card_sub_one`,
  `edgeMetricDim_eq_card_sub_one_of_two_universal`, and
  `veDomEdgeMetricDim_eq_card_sub_one_of_two_universal`.
- **Corona product**: `veDomNum_corona_of_ne_bot`, `veDomNum_corona`,
  `isIsolatingSet_of_isEdgeMetricGenerator_corona`, and `veDomEdgeMetricDim_corona`.
- **Join product**: `connected_join`, `veDomNum_join_eq_one_or_two`, `veDomNum_join_eq_one_iff`,
  `isIsolatingSet_of_isEdgeMetricGenerator_join`, `veDomEdgeMetricDim_join`, and boundary
  witnesses `veDomNum_pathGraph_four_join_pathGraph_four` and
  `veDomEdgeMetricDim_join_fin_one_ne_edgeMetricDim`.

## Source correspondence

- Section 2 (`\label{prelim}`): `edgeMetricDim_eq_card_sub_one_of_two_universal`
  (`\label{thm:lemma}`), `edgeMetricDim_eq_of_exists_degree_eq_card_sub_one`
  (`\label{thm:edimn-1}`), `edgeMetricDim_eq_card_sub_one_of_common_adj_nonmutual`
  (`\label{thm:theorem}`).
- Section 5 (`\label{sec5}`):
  - Complement and $\beta_e \le n - \gamma_{ve}$ analysis: `thm13SevenGraph_counterexample`,
    `not_forall_isEdgeMetricGenerator_compl_of_no_falseTwin`,
    `edgeMetricDim_compl_cycleGraph_eleven_gt`, `not_forall_edgeMetricDim_le_card_sub_veDomNum`,
    `edgeMetricDim_le_card_sub_one`,
    `isEdgeMetricGenerator_compl_of_isIndepSet_disjoint_neighborSet`,
    `edgeMetricDim_le_card_sub_card_of_isIndepSet_disjoint_neighborSet`.
  - Order and tree bounds (`\label{vegammaT}`): `veDomEdgeMetricDim_le_card_sub_one`,
    `veDomNum_le_card_sub_maxDegree_of_isTree`, `starGraph_fin_six_prop13_counterexample`,
    `not_forall_ceil_card_edgeFinset_div_four_le_veDomNum_of_isTree`,
    `spider10Graph_lower_bound_counterexample`,
    `not_forall_floor_card_add_two_div_four_le_veDomEdgeMetricDim`,
    `not_forall_ceil_card_edgeFinset_div_four_le_veDomEdgeMetricDim_of_isTree`,
    `ceil_card_edgeFinset_div_maxDegree_sq_le_veDomEdgeMetricDim`,
    `ceil_card_edgeFinset_div_four_le_veDomNum_of_maxDegree_le_two`,
    `ceil_card_edgeFinset_div_four_le_veDomEdgeMetricDim_of_maxDegree_le_two`,
    `floor_card_add_two_div_four_le_veDomEdgeMetricDim_of_connected_maxDegree_le_two`.
  - Universal vertices (`\label{thm:theorem2}`):
    `veDomEdgeMetricDim_eq_of_maxDegree_eq_card_sub_one`,
    `veDomEdgeMetricDim_eq_card_sub_one_of_two_universal`.
  - Corona product (`\label{pro:corona}`): `veDomNum_corona`, `veDomEdgeMetricDim_corona`.
  - Join product (`\label{pro:join}`): `veDomNum_join_eq_one_or_two`, `veDomNum_join_eq_one_iff`,
    `veDomEdgeMetricDim_join`.

## Formalization notes

- In Section 5 (`arXiv:2211.09327v1`, lines 834–838), neither $\beta_e(\Gamma) \le n -
  \gamma_{ve}(\Gamma)$ nor edge-resolvability of $V(\Gamma) \setminus T$ for a false-twin-free
  minimum ve-dominating set $T$ holds on all connected graphs: `thm13SevenGraph` ($n = 7$) has a
  false-twin-free $\gamma_{ve}$-basis $\{3, 4\}$ whose complement fails to distinguish $s(1, 3)$
  and $s(1, 4)$, and `(cycleGraph 11)ᶜ` ($n = 11$) satisfies $\gamma_{ve} = 2$ and $\beta_e = 10 >
  11 - 2$. Adding pairwise disjoint open neighborhoods on an independent set $T$ restores
  `G.IsEdgeMetricGenerator Tᶜ` and $\beta_e(G) \le n - |T|$.
- In Section 5 (`arXiv:2211.09327v1`, lines 877–880, 933–936, and 950–953), the upper bounds
  $\gamma_{emd}(\Gamma) \le n - 1$ and $\gamma_{ve}(T_n) \le n - \Delta(T_n)$ hold unconditionally,
  whereas the lower bounds $\lfloor (n + 2) / 4 \rfloor \le \gamma_{emd}(\Gamma)$,
  $\lceil m / 4 \rceil \le \gamma_{ve}(T_n)$, and $\lceil m / 4 \rceil \le \gamma_{emd}(T_n)$
  require $\Delta \le 2$: `starGraph (0 : Fin 6)` ($m = 5$) has $\gamma_{ve} = 1 < \lceil 5 / 4
  \rceil = 2$, and the 10-vertex tree `spider10Graph` ($n = 10, m = 9, \Delta = 3$) has
  $\gamma_{emd} = 2 < 3 = \lfloor (10 + 2) / 4 \rfloor = \lceil 9 / 4 \rceil$. For general
  maximum degree $\Delta > 0$, $\lceil m / \Delta^2 \rceil \le \gamma_{ve} \le \gamma_{emd}$ holds;
  when $\Delta \le 2$, all three lower bounds hold sharply.
- In Proposition 15 (`\label{pro:join}`, lines 993–1008), $\gamma_{ve}(\Gamma \vee \Omega) \in
  \{1, 2\}$ holds for all nonempty graphs, while $\gamma_{ve}(\Gamma \vee \Omega) = 1$ holds iff
  $\gamma_{ve}(\Gamma) \le 1$ or $\gamma_{ve}(\Omega) \le 1$ (e.g. $P_4 \vee P_4$ has
  $\gamma_{ve} = 1$ with neither factor complete). In the join theorem (lines 1011–1014), under
  empty-set vacuity on single-edge graphs, $K_1 \vee K_1 \cong K_2$ (`|V| + |W| = 2`) has
  $\beta_e = 0$ and $\gamma_{emd} = 1$, while $\gamma_{emd}(\Gamma \vee \Omega) =
  \beta_e(\Gamma \vee \Omega)$ holds unconditionally whenever $|V(\Gamma)| + |V(\Omega)| \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Edge-Resolving Complements, Counterexamples, and 2-Packing Repairs -/

section ComplementBoundsAndCounterexamples

variable {V : Type*}

private lemma eq_of_mem_compl_and_unique_neighbor {G : SimpleGraph V} {T : Set V}
    (hDisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v))
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (heq : ∀ w ∉ T, (w ∈ s(a, b) ↔ w ∈ s(c, d)))
    (ha : a ∉ T) (hb : b ∈ T) (hnot_both : ¬ (c ∈ T ∧ d ∈ T)) : s(a, b) = s(c, d) := by
  have hacd : a ∈ s(c, d) := (heq a ha).mp (Sym2.mem_mk_left a b)
  have hmatch : ∀ {x y : V}, G.Adj x y → a = x → ¬ (x ∈ T ∧ y ∈ T) →
      (∀ w ∉ T, (w ∈ s(a, b) ↔ w ∈ s(x, y))) → b = y := by
    intro x y hxy hax _ hiff
    subst hax
    have hyT : y ∈ T := by
      by_contra hy
      rcases Sym2.mem_iff.mp ((hiff y hy).mpr (Sym2.mem_mk_right a y)) with rfl | rfl
      · exact hxy.ne rfl
      · exact hy hb
    by_contra hby
    exact Set.disjoint_left.mp (hDisj b hb y hyT hby) hab.symm hxy.symm
  rcases Sym2.mem_iff.mp hacd with hac | had
  · rw [← hac, hmatch hcd hac hnot_both heq]
  · rw [Sym2.eq_swap (a := c)]
    have heq' : ∀ w ∉ T, (w ∈ s(a, b) ↔ w ∈ s(d, c)) := fun w hw ↦ by
      rw [Sym2.eq_swap (a := d)]; exact heq w hw
    rw [← had, hmatch hcd.symm had (fun ⟨hd, hc⟩ ↦ hnot_both ⟨hc, hd⟩) heq']

/-- If `T` is an independent set in `G` whose vertices have pairwise disjoint open neighborhoods,
then `Tᶜ` is an edge metric generator of `G`. -/
theorem isEdgeMetricGenerator_compl_of_isIndepSet_disjoint_neighborSet {G : SimpleGraph V}
    {T : Set V} (hInd : G.IsIndepSet T)
    (hDisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v)) :
    G.IsEdgeMetricGenerator Tᶜ := by
  rw [isEdgeMetricGenerator_iff]
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
  have hmem : ∀ w ∉ T, (w ∈ e₁ ↔ w ∈ e₂) := fun w hw ↦ by
    rw [← G.edgeEDist_eq_zero_iff, ← G.edgeEDist_eq_zero_iff, heq w hw]
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      dsimp only
      have hab : G.Adj a b := G.mem_edgeSet.mp he₁
      have hcd : G.Adj c d := G.mem_edgeSet.mp he₂
      have hnot_ab : ¬ (a ∈ T ∧ b ∈ T) := fun ⟨ha, hb⟩ ↦ hInd ha hb hab.ne hab
      have hnot_cd : ¬ (c ∈ T ∧ d ∈ T) := fun ⟨hc, hd⟩ ↦ hInd hc hd hcd.ne hcd
      by_cases ha : a ∈ T
      · have hb : b ∉ T := fun hb ↦ hnot_ab ⟨ha, hb⟩
        rw [Sym2.eq_swap (a := a)]
        exact eq_of_mem_compl_and_unique_neighbor hDisj hab.symm hcd
          (fun w hw ↦ by rw [Sym2.eq_swap (a := b)]; exact hmem w hw) hb ha hnot_cd
      · by_cases hb : b ∈ T
        · exact eq_of_mem_compl_and_unique_neighbor hDisj hab hcd hmem ha hb hnot_cd
        · have hacd : a ∈ s(c, d) := (hmem a ha).mp (Sym2.mem_mk_left a b)
          have hbcd : b ∈ s(c, d) := (hmem b hb).mp (Sym2.mem_mk_right a b)
          rcases Sym2.mem_iff.mp hacd with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hbcd with rfl | rfl
          · exact (hab.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab.ne rfl).elim

/-- For any finite independent set `T` with pairwise disjoint open neighborhoods in `G`,
`G.edgeMetricDim ≤ Fintype.card V - T.card`. -/
theorem edgeMetricDim_le_card_sub_card_of_isIndepSet_disjoint_neighborSet [Fintype V]
    {G : SimpleGraph V} {T : Finset V} (hInd : G.IsIndepSet (T : Set V))
    (hDisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v)) :
    G.edgeMetricDim ≤ Fintype.card V - T.card := by
  classical
  have hgen : G.IsEdgeMetricGenerator ((Tᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl]
    exact isEdgeMetricGenerator_compl_of_isIndepSet_disjoint_neighborSet hInd
      (fun u hu v hv ↦ hDisj u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))
  exact (G.edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq (Finset.card_compl T)

/-- Removing any single vertex `v₀` leaves an edge metric generator `({v₀} : Set V)ᶜ` of `G`. -/
theorem isEdgeMetricGenerator_compl_singleton (G : SimpleGraph V) (v₀ : V) :
    G.IsEdgeMetricGenerator ({v₀} : Set V)ᶜ :=
  isEdgeMetricGenerator_compl_of_isIndepSet_disjoint_neighborSet (Set.pairwise_singleton v₀ _)
    (fun _ hu _ hv hne ↦ (hne (hu.trans hv.symm)).elim)

/-- On any nonempty finite graph `G`, `G.edgeMetricDim ≤ Fintype.card V - 1`. -/
theorem edgeMetricDim_le_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.edgeMetricDim ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  simpa using edgeMetricDim_le_card_sub_card_of_isIndepSet_disjoint_neighborSet (G := G)
    (T := {v₀}) (by simp) (by simp)

/-- Seven-vertex connected graph refuting the claim that the complement of every false-twin-free
minimum vertex-edge dominating set is edge-resolving. -/
def thm13SevenGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (0, 3), (0, 6), (1, 3), (1, 4), (1, 6), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6)] :
      List (Fin 7 × Fin 7)).any
      (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem thm13SevenGraph_def (u v : Fin 7) :
    thm13SevenGraph.Adj u v ↔
      ([(0, 1), (0, 3), (0, 6), (1, 3), (1, 4), (1, 6), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6)] :
        List (Fin 7 × Fin 7)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true := Iff.rfl

instance instDecidableRelThm13SevenGraphAdj : DecidableRel thm13SevenGraph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

private def thm13SevenDist (u v : Fin 7) : ℕ :=
  if u = v then 0 else if thm13SevenGraph.Adj u v then 1 else 2

private lemma thm13SevenGraph_connected_and_dist :
    thm13SevenGraph.Connected ∧ ∀ u v : Fin 7, thm13SevenGraph.dist u v = thm13SevenDist u v :=
  connected_and_dist_eq_of_spec thm13SevenDist (by decide) (by decide) (by decide)

/-- `thm13SevenGraph` is connected. -/
theorem connected_thm13SevenGraph : thm13SevenGraph.Connected :=
  thm13SevenGraph_connected_and_dist.1

private lemma isIsolatingSet_thm13SevenGraph_three_four :
    thm13SevenGraph.IsIsolatingSet (({3, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change thm13SevenGraph.Adj x y at he
    suffices VEDominatesEdge thm13SevenGraph 3 s(x, y) ∨
        VEDominatesEdge thm13SevenGraph 4 s(x, y) by
      rcases this with h3 | h4
      · exact ⟨3, by simp, h3⟩
      · exact ⟨4, by simp, h4⟩
    revert x y he; decide

private lemma not_isIsolatingSet_thm13SevenGraph_singleton (x : Fin 7) :
    ¬ thm13SevenGraph.IsIsolatingSet ({x} : Set (Fin 7)) := by
  intro hiso
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge] at hiso
  have hex : ∃ a b : Fin 7,
      thm13SevenGraph.Adj a b ∧ ¬ VEDominatesEdge thm13SevenGraph x s(a, b) := by
    revert x; decide
  obtain ⟨a, b, hab, hnot⟩ := hex
  obtain ⟨w, hw, hdom⟩ := hiso ⟨s(a, b), hab⟩
  rw [Set.mem_singleton_iff] at hw; subst hw
  exact hnot hdom

/-- `thm13SevenGraph` has vertex-edge domination number `2`. -/
theorem veDomNum_thm13SevenGraph : veDomNum thm13SevenGraph = 2 := by
  refine le_antisymm ?_ ?_
  · exact (veDomNum_le_of_isIsolatingSet isIsolatingSet_thm13SevenGraph_three_four).trans_eq
      (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum thm13SevenGraph
    by_contra hlt
    have hne0 : S.card ≠ 0 := by
      intro h0
      rw [h0] at hcard
      have hbot := (veDomNum_eq_zero_iff thm13SevenGraph).mp hcard.symm
      have hadj : thm13SevenGraph.Adj 0 1 := by decide
      rw [hbot] at hadj; exact hadj
    have hcard1 : S.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact not_isIsolatingSet_thm13SevenGraph_singleton x (by simpa using hS)

/-- `{3, 4}` is a minimum vertex-edge dominating basis of `thm13SevenGraph`. -/
theorem isVEDomBasis_thm13SevenGraph_three_four :
    IsVEDomBasis thm13SevenGraph ({3, 4} : Set (Fin 7)) := by
  have hcoe : (({3, 4} : Finset (Fin 7)) : Set (Fin 7)) = ({3, 4} : Set (Fin 7)) := by simp
  rw [← hcoe, isVEDomBasis_coe_finset_iff]
  exact ⟨isIsolatingSet_thm13SevenGraph_three_four,
    by rw [veDomNum_thm13SevenGraph]; decide⟩

/-- `{3, 4}` contains no pair of false twin vertices in `thm13SevenGraph`. -/
theorem not_isFalseTwin_thm13SevenGraph_three_four :
    ∀ u ∈ ({3, 4} : Set (Fin 7)), ∀ v ∈ ({3, 4} : Set (Fin 7)),
      ¬ thm13SevenGraph.IsFalseTwin u v :=
  fun _ hu _ hv ↦ isVEDomBasis_thm13SevenGraph_three_four.not_isFalseTwin hu hv

/-- The complement `{3, 4}ᶜ` is not an edge metric generator of `thm13SevenGraph` because the
distinct edges `s(1, 3)` and `s(1, 4)` have identical edge distances to all vertices in
`{3, 4}ᶜ`. -/
theorem not_isEdgeMetricGenerator_thm13SevenGraph_compl :
    ¬ thm13SevenGraph.IsEdgeMetricGenerator ({3, 4} : Set (Fin 7))ᶜ := by
  rw [connected_thm13SevenGraph.isEdgeMetricGenerator_iff_dist]
  intro hgen
  let e₁ : thm13SevenGraph.edgeSet := ⟨s(1, 3), by decide⟩
  let e₂ : thm13SevenGraph.edgeSet := ⟨s(1, 4), by decide⟩
  have hne : e₁ ≠ e₂ := by decide
  obtain ⟨v, hv, hdiff⟩ := hgen hne
  have heq : ∀ w : Fin 7, w ≠ 3 → w ≠ 4 →
      min (thm13SevenDist w 1) (thm13SevenDist w 3) =
        min (thm13SevenDist w 1) (thm13SevenDist w 4) := by decide
  have hv3 : v ≠ 3 := fun h ↦ hv (by simp [h])
  have hv4 : v ≠ 4 := fun h ↦ hv (by simp [h])
  apply hdiff
  simp only [e₁, e₂, edgeDist_mk, thm13SevenGraph_connected_and_dist.2]
  exact heq v hv3 hv4

/-- Combined counterexample showing `thm13SevenGraph` is connected and `{3, 4}` is a
false-twin-free minimum vertex-edge dominating set whose complement is not edge-resolving. -/
theorem thm13SevenGraph_counterexample :
    thm13SevenGraph.Connected ∧
      IsVEDomBasis thm13SevenGraph ({3, 4} : Set (Fin 7)) ∧
      (∀ u ∈ ({3, 4} : Set (Fin 7)), ∀ v ∈ ({3, 4} : Set (Fin 7)),
        ¬ thm13SevenGraph.IsFalseTwin u v) ∧
      ¬ thm13SevenGraph.IsEdgeMetricGenerator ({3, 4} : Set (Fin 7))ᶜ :=
  ⟨connected_thm13SevenGraph, isVEDomBasis_thm13SevenGraph_three_four,
    not_isFalseTwin_thm13SevenGraph_three_four, not_isEdgeMetricGenerator_thm13SevenGraph_compl⟩

/-- Universal-negation refutation of the claim that for every finite connected graph `G` and
false-twin-free minimum vertex-edge dominating basis `T`, `Tᶜ` is an edge metric generator of `G`.
-/
theorem not_forall_isEdgeMetricGenerator_compl_of_no_falseTwin :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V),
      G.Connected → IsVEDomBasis G T →
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.IsFalseTwin u v) → G.IsEdgeMetricGenerator Tᶜ := by
  intro hall
  obtain ⟨hconn, hbasis, htwin, hnot⟩ := thm13SevenGraph_counterexample
  exact hnot (hall (Fin 7) thm13SevenGraph {3, 4} hconn hbasis htwin)

/-- Sufficient condition of Zubrilina for maximum edge metric dimension `n - 1`: on a connected
graph of diameter at most `2`, if every distinct pair `v₁ ≠ v₂` has a common neighbor `u` adjacent
to all non-mutual neighbors of `v₁` and `v₂`, then `G.edgeMetricDim = Fintype.card V - 1`. -/
theorem edgeMetricDim_eq_card_sub_one_of_common_adj_nonmutual [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hdiam : ∀ x y : V, G.dist x y ≤ 2)
    (hzub : ∀ v₁ v₂ : V, v₁ ≠ v₂ → ∃ u : V, G.Adj v₁ u ∧ G.Adj v₂ u ∧
      ∀ w : V, (G.Adj v₁ w ↔ ¬ G.Adj v₂ w) → G.Adj u w) :
    G.edgeMetricDim = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  refine le_antisymm (edgeMetricDim_le_card_sub_one G) ?_
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hScard]
  suffices hcompl : (Sᶜ : Finset V).card ≤ 1 by
    have hsum := Finset.card_add_card_compl S
    omega
  rw [Finset.card_le_one_iff]
  intro v₁ v₂ hv₁ hv₂
  by_contra hne
  obtain ⟨u, huv₁, huv₂, hnonmut⟩ := hzub v₁ v₂ hne
  let e₁ : G.edgeSet := ⟨s(u, v₁), huv₁.symm⟩
  let e₂ : G.edgeSet := ⟨s(u, v₂), huv₂.symm⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨huv, _⟩
    · exact hne rfl
    · exact huv₂.ne huv.symm
  rw [hconn.isEdgeMetricGenerator_iff_dist] at hS
  obtain ⟨w, hwS, hdiff⟩ := hS he_ne
  have hw₁ : w ≠ v₁ := fun h ↦ (Finset.mem_compl.mp hv₁) (h ▸ hwS)
  have hw₂ : w ≠ v₂ := fun h ↦ (Finset.mem_compl.mp hv₂) (h ▸ hwS)
  apply hdiff
  simp only [e₁, e₂, edgeDist_mk]
  by_cases hwu : w = u
  · subst hwu; simp
  · have hpos₁ : 1 ≤ G.dist w v₁ := (hconn w v₁).pos_dist_of_ne hw₁
    have hpos₂ : 1 ≤ G.dist w v₂ := (hconn w v₂).pos_dist_of_ne hw₂
    by_cases hadj_uw : G.Adj u w
    · have h1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj_uw.symm
      rw [h1, min_eq_left hpos₁, min_eq_left hpos₂]
    · have hiff : G.Adj v₁ w ↔ G.Adj v₂ w := by
        by_contra hnot
        exact hadj_uw (hnonmut w (by tauto))
      have hge2_u : 2 ≤ G.dist w u := by
        have hpos_u : 1 ≤ G.dist w u := (hconn w u).pos_dist_of_ne hwu
        have hne1_u : G.dist w u ≠ 1 := fun h1 ↦ hadj_uw (dist_eq_one_iff_adj.mp h1).symm
        omega
      by_cases hadj₁ : G.Adj v₁ w
      · have hadj₂ : G.Adj v₂ w := hiff.mp hadj₁
        rw [dist_eq_one_iff_adj.mpr hadj₁.symm, dist_eq_one_iff_adj.mpr hadj₂.symm,
          min_eq_right (le_trans (by decide : 1 ≤ 2) hge2_u)]
      · have hadj₂ : ¬ G.Adj v₂ w := fun h2 ↦ hadj₁ (hiff.mpr h2)
        have hdu : G.dist w u = 2 := le_antisymm (hdiam w u) hge2_u
        have hdv₁ : G.dist w v₁ = 2 := by
          have hne1 : G.dist w v₁ ≠ 1 := fun h1 ↦ hadj₁ (dist_eq_one_iff_adj.mp h1).symm
          have := hdiam w v₁; omega
        have hdv₂ : G.dist w v₂ = 2 := by
          have hne1 : G.dist w v₂ ≠ 1 := fun h1 ↦ hadj₂ (dist_eq_one_iff_adj.mp h1).symm
          have := hdiam w v₂; omega
        rw [hdu, hdv₁, hdv₂]

private def cycle11ComplDist (u v : Fin 11) : ℕ :=
  if u = v then 0 else if ((cycleGraph 11)ᶜ).Adj u v then 1 else 2

private lemma compl_cycleGraph_eleven_connected_and_dist :
    ((cycleGraph 11)ᶜ).Connected ∧
      ∀ u v : Fin 11, ((cycleGraph 11)ᶜ).dist u v = cycle11ComplDist u v :=
  connected_and_dist_eq_of_spec cycle11ComplDist (by decide) (by decide) (by decide)

/-- The complement `(cycleGraph 11)ᶜ` of the 11-cycle is connected. -/
theorem connected_compl_cycleGraph_eleven : ((cycleGraph 11)ᶜ).Connected :=
  compl_cycleGraph_eleven_connected_and_dist.1

/-- Every pair of vertices in `(cycleGraph 11)ᶜ` lies at distance at most `2`. -/
theorem dist_compl_cycleGraph_eleven_le_two (x y : Fin 11) :
    ((cycleGraph 11)ᶜ).dist x y ≤ 2 := by
  rw [compl_cycleGraph_eleven_connected_and_dist.2]
  dsimp [cycle11ComplDist]
  split_ifs <;> omega

/-- `(cycleGraph 11)ᶜ` has vertex-edge domination number `2`. -/
theorem veDomNum_compl_cycleGraph_eleven : veDomNum ((cycleGraph 11)ᶜ) = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : ((cycleGraph 11)ᶜ).IsDominatingSet (({0, 1} : Finset (Fin 11)) : Set (Fin 11)) := by
      rw [isDominatingSet_iff]
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hu
      have hex : ∀ x : Fin 11, x ≠ 0 → x ≠ 1 →
          ((cycleGraph 11)ᶜ).Adj x 0 ∨ ((cycleGraph 11)ᶜ).Adj x 1 := by decide
      rcases hex u hu.1 hu.2 with h0 | h1
      · exact ⟨0, by simp, h0⟩
      · exact ⟨1, by simp, h1⟩
    exact (veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet hdom)).trans_eq
      (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum ((cycleGraph 11)ᶜ)
    by_contra hlt
    have hne0 : S.card ≠ 0 := by
      intro h0
      rw [h0] at hcard
      have hbot := (veDomNum_eq_zero_iff ((cycleGraph 11)ᶜ)).mp hcard.symm
      have hadj : ((cycleGraph 11)ᶜ).Adj 0 2 := by decide
      rw [hbot] at hadj; exact hadj
    have hcard1 : S.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge] at hS
    have hadj : ∀ y : Fin 11, ((cycleGraph 11)ᶜ).Adj (y - 1) (y + 1) := by decide
    have hnot : ∀ y : Fin 11, ¬ VEDominatesEdge ((cycleGraph 11)ᶜ) y s(y - 1, y + 1) := by decide
    obtain ⟨w, hw, hdom⟩ := hS ⟨s(x - 1, x + 1), hadj x⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw; exact hnot w hdom

/-- `(cycleGraph 11)ᶜ` has edge metric dimension `10`. -/
theorem edgeMetricDim_compl_cycleGraph_eleven : ((cycleGraph 11)ᶜ).edgeMetricDim = 10 := by
  have hzub : ∀ v₁ v₂ : Fin 11, v₁ ≠ v₂ → ∃ u : Fin 11,
      ((cycleGraph 11)ᶜ).Adj v₁ u ∧ ((cycleGraph 11)ᶜ).Adj v₂ u ∧
      ∀ w : Fin 11, (((cycleGraph 11)ᶜ).Adj v₁ w ↔ ¬ ((cycleGraph 11)ᶜ).Adj v₂ w) →
        ((cycleGraph 11)ᶜ).Adj u w := by decide
  simpa using edgeMetricDim_eq_card_sub_one_of_common_adj_nonmutual
    connected_compl_cycleGraph_eleven dist_compl_cycleGraph_eleven_le_two hzub

/-- Counterexample refuting $\beta_e(G) \le n - \gamma_{ve}(G)$ on connected graphs:
`(cycleGraph 11)ᶜ` satisfies `11 - veDomNum = 9 < 10 = edgeMetricDim`. -/
theorem edgeMetricDim_compl_cycleGraph_eleven_gt :
    Fintype.card (Fin 11) - veDomNum ((cycleGraph 11)ᶜ) < ((cycleGraph 11)ᶜ).edgeMetricDim := by
  rw [veDomNum_compl_cycleGraph_eleven, edgeMetricDim_compl_cycleGraph_eleven]
  decide

/-- Universal-negation refutation of the upper bound `G.edgeMetricDim ≤ Fintype.card V - veDomNum G`
across all finite connected graphs `G`. -/
theorem not_forall_edgeMetricDim_le_card_sub_veDomNum :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → G.edgeMetricDim ≤ Fintype.card V - veDomNum G := by
  intro hall
  have hle := hall (Fin 11) ((cycleGraph 11)ᶜ) connected_compl_cycleGraph_eleven
  have hgt := edgeMetricDim_compl_cycleGraph_eleven_gt
  omega

end ComplementBoundsAndCounterexamples

/-! ### 2. Order, Size, and Maximum-Degree Bounds on General Graphs and Trees -/

section OrderDegreeTreeBounds

variable {V : Type*}

/-- Removing any single vertex `v₀` leaves an isolating set `({v₀} : Set V)ᶜ` of `G`. -/
theorem isIsolatingSet_compl_singleton (G : SimpleGraph V) (v₀ : V) :
    G.IsIsolatingSet ({v₀} : Set V)ᶜ := by
  intro x y hxy
  by_cases hx : x = v₀
  · right
    exact (G.mem_setClosedNeighborSet _ y).mpr (Or.inl (hx ▸ hxy.ne.symm))
  · left
    exact (G.mem_setClosedNeighborSet _ x).mpr (Or.inl hx)

/-- Removing any single vertex `v₀` leaves a vertex-edge dominant edge metric generator of `G`. -/
theorem isVEDomEdgeGenerator_compl_singleton (G : SimpleGraph V) (v₀ : V) :
    IsVEDomEdgeGenerator G ({v₀} : Set V)ᶜ :=
  ⟨isIsolatingSet_compl_singleton G v₀, isEdgeMetricGenerator_compl_singleton G v₀⟩

/-- On any nonempty finite graph `G`, `veDomEdgeMetricDim G ≤ Fintype.card V - 1`. -/
theorem veDomEdgeMetricDim_le_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    veDomEdgeMetricDim G ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hgen : IsVEDomEdgeGenerator G ((({v₀} : Finset V)ᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl, Finset.coe_singleton]
    exact isVEDomEdgeGenerator_compl_singleton G v₀
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq
    (by simp [Finset.card_compl])

/-- For every vertex `w` in `G`, `(G.neighborSet w)ᶜ` is a dominating set of `G` (since `w` itself
lies in `(G.neighborSet w)ᶜ` and is adjacent to every vertex of `G.neighborSet w`). -/
theorem isDominatingSet_compl_neighborSet (G : SimpleGraph V) (w : V) :
    G.IsDominatingSet (G.neighborSet w)ᶜ :=
  fun _ hu ↦ ⟨w, G.notMem_neighborSet_self, (Set.notMem_compl_iff.mp hu).symm⟩

/-- Ore–Berge complement-neighborhood bound: `G.dominationNumber ≤ Fintype.card V - G.maxDegree`
on every finite simple graph. -/
theorem dominationNumber_le_card_sub_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.dominationNumber ≤ Fintype.card V - G.maxDegree := by
  classical
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have hdom : G.IsDominatingSet (((G.neighborFinset w)ᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, coe_neighborFinset]
      exact isDominatingSet_compl_neighborSet G w
    exact (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq
      (by rw [Finset.card_compl, card_neighborFinset_eq_degree, hw])

/-- On every finite simple graph, `veDomNum G ≤ Fintype.card V - G.maxDegree`. -/
theorem veDomNum_le_card_sub_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    veDomNum G ≤ Fintype.card V - G.maxDegree :=
  (veDomNum_le_dominationNumber G).trans (dominationNumber_le_card_sub_maxDegree G)

/-- Upper bound for the vertex-edge domination number of a finite tree:
`veDomNum G ≤ Fintype.card V - G.maxDegree`. -/
theorem veDomNum_le_card_sub_maxDegree_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : veDomNum G ≤ Fintype.card V - G.maxDegree := by
  classical
  have hcard := hT.card_edgeFinset
  have hpet := veDomNum_le_card_edgeFinset_sub G
  have hmax := maxDegree_add_half_le_card_edgeFinset G
  omega

/-- On the 6-vertex star `starGraph (0 : Fin 6)`, `veDomNum = 1`. -/
theorem veDomNum_starGraph_fin_six : veDomNum (starGraph (0 : Fin 6)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hdom : (starGraph (0 : Fin 6)).IsDominatingSet
        (({0} : Finset (Fin 6)) : Set (Fin 6)) := by
      rw [isDominatingSet_iff]
      intro u hu
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
      exact ⟨0, by simp, (starGraph_center_adj (Ne.symm hu)).symm⟩
    exact (veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet hdom)).trans_eq rfl
  · refine one_le_veDomNum_of_ne_bot fun hbot ↦ ?_
    have hadj : (starGraph (0 : Fin 6)).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj

/-- Counterexample on `starGraph (0 : Fin 6)` ($n = 6$, $m = 5$): `starGraph (0 : Fin 6)` is a tree
with `veDomNum = 1 < 2 = ⌈m / 4⌉`, showing $\lceil m / 4 \rceil \le \gamma_{ve}(T_n)$ fails when
$\Delta(T_n) \ge 3$. -/
theorem starGraph_fin_six_prop13_counterexample :
    (starGraph (0 : Fin 6)).IsTree ∧
      veDomNum (starGraph (0 : Fin 6)) <
        Nat.ceil (((starGraph (0 : Fin 6)).edgeFinset.card : ℚ) / 4) := by
  have hT : (starGraph (0 : Fin 6)).IsTree := isTree_starGraph 0
  have hm : (starGraph (0 : Fin 6)).edgeFinset.card = 5 := by
    have := hT.card_edgeFinset
    have hcard : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    omega
  refine ⟨hT, ?_⟩
  rw [veDomNum_starGraph_fin_six, hm, Nat.lt_ceil]
  norm_num

/-- Universal-negation refutation of the lower bound `⌈m / 4⌉ ≤ veDomNum G` across all finite
trees `G` of order at least `2`. -/
theorem not_forall_ceil_card_edgeFinset_div_four_le_veDomNum_of_isTree :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V →
      Nat.ceil ((G.edgeFinset.card : ℚ) / 4) ≤ veDomNum G := by
  intro hall
  obtain ⟨hT, hlt⟩ := starGraph_fin_six_prop13_counterexample
  have hle := hall (Fin 6) (starGraph (0 : Fin 6)) hT (by decide)
  omega

/-- Ten-vertex tree ($n = 10$, $m = 9$, $\Delta = 3$) obtained by attaching pendant vertex `9` to
vertex `3` of the path `0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 8`. -/
def spider10Graph : SimpleGraph (Fin 10) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (3, 9)] :
      List (Fin 10 × Fin 10)).any
      (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem spider10Graph_def (u v : Fin 10) :
    spider10Graph.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (3, 9)] :
        List (Fin 10 × Fin 10)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true := Iff.rfl

instance instDecidableRelSpider10GraphAdj : DecidableRel spider10Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

private def spider10Dist (u v : Fin 10) : ℕ :=
  let px (x : Fin 10) : ℤ := if x.val = 9 then 3 else x.val
  let py (x : Fin 10) : ℤ := if x.val = 9 then 1 else 0
  (px u - px v).natAbs + (py u - py v).natAbs

private lemma spider10Graph_connected_and_dist :
    spider10Graph.Connected ∧ ∀ u v : Fin 10, spider10Graph.dist u v = spider10Dist u v :=
  connected_and_dist_eq_of_spec spider10Dist (by decide) (by decide) (by decide)

/-- `spider10Graph` has exactly `9` edges. -/
theorem card_edgeFinset_spider10Graph : spider10Graph.edgeFinset.card = 9 := by decide

/-- `spider10Graph` is a tree. -/
theorem isTree_spider10Graph : spider10Graph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨spider10Graph_connected_and_dist.1, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_spider10Graph,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private def spider10EdgeDist (v : Fin 10) (e : Sym2 (Fin 10)) : ℕ :=
  e.lift ⟨fun x y ↦ min (spider10Dist v x) (spider10Dist v y), fun _ _ ↦ min_comm _ _⟩

private lemma spider10Graph_edgeDist_eq (v : Fin 10) (e : Sym2 (Fin 10)) :
    spider10Graph.edgeDist v e = spider10EdgeDist v e := by
  induction e using Sym2.ind with
  | _ x y => simp [spider10EdgeDist, spider10Graph_connected_and_dist.2]

private def spider10Edges : List (Sym2 (Fin 10)) :=
  [s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(3, 9)]

private lemma mem_spider10Graph_edgeSet_iff (e : Sym2 (Fin 10)) :
    e ∈ spider10Graph.edgeSet ↔ e ∈ spider10Edges := by
  induction e using Sym2.ind with
  | _ x y => change spider10Graph.Adj x y ↔ s(x, y) ∈ spider10Edges; revert x y; decide

private def spider10CheckList (L : List (Fin 10)) : Bool :=
  (spider10Edges.all fun e ↦ L.any fun w ↦ decide (VEDominatesEdge spider10Graph w e)) &&
    (spider10Edges.all fun e₁ ↦ spider10Edges.all fun e₂ ↦
      (e₁ == e₂) || L.any fun v ↦ spider10EdgeDist v e₁ != spider10EdgeDist v e₂)

private lemma isVEDomEdgeGenerator_spider10Graph_of_list_iff (L : List (Fin 10)) :
    IsVEDomEdgeGenerator spider10Graph {x : Fin 10 | x ∈ L} ↔ spider10CheckList L = true := by
  rw [isVEDomEdgeGenerator_def, isIsolatingSet_iff_forall_edgeSet_veDominatesEdge,
    spider10Graph_connected_and_dist.1.isEdgeMetricGenerator_iff_dist]
  simp only [spider10CheckList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Subtype.forall,
    mem_spider10Graph_edgeSet_iff, Set.mem_ofPred_eq, spider10Graph_edgeDist_eq]
  refine and_congr Iff.rfl (forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦ ?_)
  refine ⟨fun h ↦ ?_, fun h hne ↦ h.resolve_left fun heq ↦ hne (Subtype.ext heq)⟩
  by_cases heq : e₁ = e₂
  · exact Or.inl heq
  · exact Or.inr (h fun hsub ↦ heq (congrArg Subtype.val hsub))

/-- `{2, 6}` is a vertex-edge dominant edge metric generator of `spider10Graph`. -/
theorem isVEDomEdgeGenerator_spider10Graph_two_six :
    IsVEDomEdgeGenerator spider10Graph ({2, 6} : Set (Fin 10)) := by
  have hset : ({2, 6} : Set (Fin 10)) = {x : Fin 10 | x ∈ ([2, 6] : List (Fin 10))} := by
    ext x; simp
  rw [hset, isVEDomEdgeGenerator_spider10Graph_of_list_iff]
  decide

/-- `spider10Graph` has exact vertex-edge dominant edge metric dimension `2`. -/
theorem veDomEdgeMetricDim_spider10Graph : veDomEdgeMetricDim spider10Graph = 2 := by
  refine le_antisymm ?_ ?_
  · have hgen : IsVEDomEdgeGenerator spider10Graph
        (({2, 6} : Finset (Fin 10)) : Set (Fin 10)) := by
      simpa [-isVEDomEdgeGenerator_iff] using isVEDomEdgeGenerator_spider10Graph_two_six
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim spider10Graph
    by_contra hlt
    have hno1 : ¬ ∃ T : Finset (Fin 10),
        T.card = 1 ∧ IsVEDomEdgeGenerator spider10Graph (T : Set (Fin 10)) := by
      have hall : ∀ a : Fin 10, spider10CheckList [a] = false := by decide
      rintro ⟨T, hTcard, hTgen⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hTcard
      have hset : (({a} : Finset (Fin 10)) : Set (Fin 10)) =
          {x : Fin 10 | x ∈ ([a] : List (Fin 10))} := by ext x; simp
      rw [hset, isVEDomEdgeGenerator_spider10Graph_of_list_iff, hall a] at hTgen
      exact Bool.false_ne_true hTgen
    rcases Nat.lt_or_eq_of_le (show S.card ≤ 1 by omega) with hlt1 | heq1
    · exact not_isVEDomEdgeGenerator_of_card_lt (by decide : 1 ≤ Fintype.card (Fin 10))
        hno1 hlt1 hS
    · exact hno1 ⟨S, heq1, hS⟩

/-- Counterexample on the 10-vertex tree `spider10Graph` ($n = 10$, $m = 9$, $\Delta = 3$):
`veDomEdgeMetricDim = 2`, strictly below both `⌊(n + 2) / 4⌋ = 3` and `⌈m / 4⌉ = 3`. -/
theorem spider10Graph_lower_bound_counterexample :
    spider10Graph.IsTree ∧
      veDomEdgeMetricDim spider10Graph < Nat.floor (((Fintype.card (Fin 10) : ℚ) + 2) / 4) ∧
      veDomEdgeMetricDim spider10Graph <
        Nat.ceil ((spider10Graph.edgeFinset.card : ℚ) / 4) := by
  refine ⟨isTree_spider10Graph, ?_, ?_⟩
  · rw [veDomEdgeMetricDim_spider10Graph, Fintype.card_fin]
    have hcast : (((10 : ℕ) : ℚ) + 2) / 4 = ((12 : ℕ) : ℚ) / (4 : ℕ) := by norm_num
    rw [hcast, Rat.natFloor_natCast_div_natCast]
    decide
  · rw [veDomEdgeMetricDim_spider10Graph, card_edgeFinset_spider10Graph, Nat.lt_ceil]
    norm_num

/-- Universal-negation refutation of the lower bound `⌊(n + 2) / 4⌋ ≤ veDomEdgeMetricDim G`
across all finite connected graphs `G`. -/
theorem not_forall_floor_card_add_two_div_four_le_veDomEdgeMetricDim :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → Nat.floor (((Fintype.card V : ℚ) + 2) / 4) ≤ veDomEdgeMetricDim G := by
  intro hall
  have hle := hall (Fin 10) spider10Graph spider10Graph_connected_and_dist.1
  have hlt := spider10Graph_lower_bound_counterexample.2.1
  omega

/-- Universal-negation refutation of the lower bound `⌈m / 4⌉ ≤ veDomEdgeMetricDim G` across all
finite trees `G` of order at least `2`. -/
theorem not_forall_ceil_card_edgeFinset_div_four_le_veDomEdgeMetricDim_of_isTree :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V →
      Nat.ceil ((G.edgeFinset.card : ℚ) / 4) ≤ veDomEdgeMetricDim G := by
  intro hall
  obtain ⟨hT, _, hlt⟩ := spider10Graph_lower_bound_counterexample
  have hle := hall (Fin 10) spider10Graph hT (by decide)
  omega

/-- General degree-based lower bound: when `0 < G.maxDegree`,
`⌈m / Δ(G)²⌉ ≤ veDomEdgeMetricDim G`. -/
theorem ceil_card_edgeFinset_div_maxDegree_sq_le_veDomEdgeMetricDim [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree) :
    Nat.ceil ((G.edgeFinset.card : ℚ) / (G.maxDegree : ℚ) ^ 2) ≤ veDomEdgeMetricDim G :=
  (ceil_card_edgeFinset_div_maxDegree_sq_le_veDomNum hΔ).trans (veDomNum_le_veDomEdgeMetricDim G)

/-- Sharp repaired size lower bound for `veDomNum` when `G.maxDegree ≤ 2`:
`⌈m / 4⌉ ≤ veDomNum G`. -/
theorem ceil_card_edgeFinset_div_four_le_veDomNum_of_maxDegree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) :
    Nat.ceil ((G.edgeFinset.card : ℚ) / 4) ≤ veDomNum G := by
  have hmul : G.edgeFinset.card ≤ veDomNum G * 4 := by
    calc G.edgeFinset.card ≤ veDomNum G * G.maxDegree ^ 2 :=
        card_edgeFinset_le_veDomNum_mul_maxDegree_sq G
      _ ≤ veDomNum G * 4 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast hmul

/-- Sharp repaired size lower bound for `veDomEdgeMetricDim` when `G.maxDegree ≤ 2`:
`⌈m / 4⌉ ≤ veDomEdgeMetricDim G`. -/
theorem ceil_card_edgeFinset_div_four_le_veDomEdgeMetricDim_of_maxDegree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) :
    Nat.ceil ((G.edgeFinset.card : ℚ) / 4) ≤ veDomEdgeMetricDim G :=
  (ceil_card_edgeFinset_div_four_le_veDomNum_of_maxDegree_le_two hΔ).trans
    (veDomNum_le_veDomEdgeMetricDim G)

/-- Sharp repaired order lower bound in `ℕ` for connected graphs with `G.maxDegree ≤ 2`:
`(Fintype.card V + 2) / 4 ≤ veDomNum G`. -/
theorem div_four_add_two_le_veDomNum_of_connected_maxDegree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    (Fintype.card V + 2) / 4 ≤ veDomNum G := by
  have : Nonempty V := hconn.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hvert : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    simpa [Nat.card_eq_fintype_card, edgeFinset_card] using
      hconn.card_vert_le_card_edgeSet_add_one
  have hmul : G.edgeFinset.card ≤ veDomNum G * 4 :=
    (card_edgeFinset_le_veDomNum_mul_maxDegree_sq G).trans (Nat.mul_le_mul_left _ (by nlinarith))
  omega

/-- Sharp repaired order lower bound for `veDomEdgeMetricDim` on connected graphs with
`G.maxDegree ≤ 2`: `⌊(n + 2) / 4⌋ ≤ veDomEdgeMetricDim G`. -/
theorem floor_card_add_two_div_four_le_veDomEdgeMetricDim_of_connected_maxDegree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    Nat.floor (((Fintype.card V : ℚ) + 2) / 4) ≤ veDomEdgeMetricDim G := by
  have hcast : ((Fintype.card V : ℚ) + 2) / 4 = (((Fintype.card V + 2 : ℕ) : ℚ) / (4 : ℕ)) := by
    push_cast; ring
  rw [hcast, Rat.natFloor_natCast_div_natCast]
  exact (div_four_add_two_le_veDomNum_of_connected_maxDegree_le_two hconn hΔ).trans
    (veDomNum_le_veDomEdgeMetricDim G)

end OrderDegreeTreeBounds

/-! ### 3. Universal-Vertex Characterizations -/

section UniversalVertices

variable {V : Type*}

private lemma isUniversal_of_degree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = Fintype.card V - 1) : G.IsUniversal v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
  have heq : G.neighborFinset v = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hv])
  intro u huv
  exact (G.mem_neighborFinset v u).mp (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩)

private lemma eq_of_notMem_insert_of_isUniversal {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) {S : Set V} (hS : G.IsEdgeMetricGenerator S) {a b : V}
    (ha : a ∉ insert v S) (hb : b ∉ insert v S) : a = b := by
  by_contra hne
  have hconn : G.Connected := .of_isUniversal hv
  rw [hconn.isEdgeMetricGenerator_iff_dist] at hS
  simp only [Set.mem_insert_iff, not_or] at ha hb
  let e₁ : G.edgeSet := ⟨s(v, a), hv (Ne.symm ha.1)⟩
  let e₂ : G.edgeSet := ⟨s(v, b), hv (Ne.symm hb.1)⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨hva, _⟩
    · exact hne rfl
    · exact hb.1 hva.symm
  obtain ⟨w, hwS, hdiff⟩ := hS he_ne
  apply hdiff
  simp only [e₁, e₂, edgeDist_mk]
  by_cases hwv : w = v
  · subst hwv; simp
  · have h1 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr (hv (Ne.symm hwv)).symm
    have hwa : 1 ≤ G.dist w a := (hconn w a).pos_dist_of_ne (fun h ↦ ha.2 (h ▸ hwS))
    have hwb : 1 ≤ G.dist w b := (hconn w b).pos_dist_of_ne (fun h ↦ hb.2 (h ▸ hwS))
    rw [h1, min_eq_left hwa, min_eq_left hwb]

/-- If `v` is a universal vertex in a finite graph `G`, then
`Fintype.card V - 2 ≤ G.edgeMetricDim`. -/
theorem card_sub_two_le_edgeMetricDim_of_isUniversal [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : Fintype.card V - 2 ≤ G.edgeMetricDim := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hScard]
  have hcompl : ((insert v S)ᶜ : Finset V).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    exact eq_of_notMem_insert_of_isUniversal hv hS
      (by simpa [Set.mem_insert_iff] using Finset.mem_compl.mp ha)
      (by simpa [Set.mem_insert_iff] using Finset.mem_compl.mp hb)
  have hsum := Finset.card_add_card_compl (insert v S)
  have hins := Finset.card_insert_le v S
  omega

/-- Kelenc's proposition: if a nonempty finite graph `G` has a vertex of degree
`Fintype.card V - 1`, then `G.edgeMetricDim = Fintype.card V - 1` or
`G.edgeMetricDim = Fintype.card V - 2`. -/
theorem edgeMetricDim_eq_of_exists_degree_eq_card_sub_one [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hv : ∃ v : V, G.degree v = Fintype.card V - 1) :
    G.edgeMetricDim = Fintype.card V - 1 ∨ G.edgeMetricDim = Fintype.card V - 2 := by
  obtain ⟨v, hv⟩ := hv
  have hle := edgeMetricDim_le_card_sub_one G
  have hge :=
    card_sub_two_le_edgeMetricDim_of_isUniversal (isUniversal_of_degree_eq_card_sub_one hv)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- On a 2-vertex graph with maximum degree `1`, `veDomEdgeMetricDim G = 1`. -/
theorem veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 2)
    (hΔ : G.maxDegree = 1) : veDomEdgeMetricDim G = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : veDomEdgeMetricDim G ≤ 1 := by simpa [hcard] using veDomEdgeMetricDim_le_card_sub_one G
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    have h0 := G.maxDegree_eq_zero_iff.mpr hbot; omega
  have hge : 1 ≤ veDomEdgeMetricDim G :=
    (one_le_veDomNum_of_ne_bot hne_bot).trans (veDomNum_le_veDomEdgeMetricDim G)
  omega

/-- If a nonempty finite graph `G` has maximum degree `G.maxDegree = Fintype.card V - 1`, then
`veDomEdgeMetricDim G = Fintype.card V - 1` or `veDomEdgeMetricDim G = Fintype.card V - 2`. -/
theorem veDomEdgeMetricDim_eq_of_maxDegree_eq_card_sub_one [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = Fintype.card V - 1) :
    veDomEdgeMetricDim G = Fintype.card V - 1 ∨ veDomEdgeMetricDim G = Fintype.card V - 2 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hv_deg : G.degree v = Fintype.card V - 1 := hv.symm.trans hΔ
  have hle := veDomEdgeMetricDim_le_card_sub_one G
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases h2 : Fintype.card V = 2
  · left
    rw [veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one h2 (by omega), h2]
  · have hge : Fintype.card V - 2 ≤ veDomEdgeMetricDim G :=
      (card_sub_two_le_edgeMetricDim_of_isUniversal
        (isUniversal_of_degree_eq_card_sub_one hv_deg)).trans
        (edgeMetricDim_le_veDomEdgeMetricDim G)
    omega

/-- Kelenc's lemma: on a finite graph of order `n ≥ 3`, if at least two distinct vertices have
degree `n - 1`, then `G.edgeMetricDim = n - 1`. -/
theorem edgeMetricDim_eq_card_sub_one_of_two_universal [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (hv₁ : G.degree v₁ = Fintype.card V - 1) (hv₂ : G.degree v₂ = Fintype.card V - 1) :
    G.edgeMetricDim = Fintype.card V - 1 := by
  classical
  have : Nonempty V := ⟨v₁⟩
  have hu₁ := isUniversal_of_degree_eq_card_sub_one hv₁
  have hu₂ := isUniversal_of_degree_eq_card_sub_one hv₂
  have hconn : G.Connected := .of_isUniversal hu₁
  have htwin : G.IsTwin v₁ v₂ := by
    refine Or.inr ⟨hne, ?_⟩
    ext x
    simp only [mem_closedNeighborSet]
    exact ⟨fun _ ↦ by_cases Or.inl (fun hxv₂ ↦ Or.inr (hu₂ (Ne.symm hxv₂))),
      fun _ ↦ by_cases Or.inl (fun hxv₁ ↦ Or.inr (hu₁ (Ne.symm hxv₁)))⟩
  refine le_antisymm (edgeMetricDim_le_card_sub_one G) ?_
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hScard]
  suffices hcompl : (Sᶜ : Finset V).card ≤ 1 by
    have hsum := Finset.card_add_card_compl S
    omega
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  by_contra hab
  have haS : a ∉ (S : Set V) := Finset.mem_compl.mp ha
  have hbS : b ∉ (S : Set V) := Finset.mem_compl.mp hb
  have hv₁_ab : v₁ = a ∨ v₁ = b := by
    by_contra hnot; push Not at hnot
    exact hab (eq_of_notMem_insert_of_isUniversal hu₁ hS
      (by simp [Ne.symm hnot.1, haS]) (by simp [Ne.symm hnot.2, hbS]))
  have hv₂_ab : v₂ = a ∨ v₂ = b := by
    by_contra hnot; push Not at hnot
    exact hab (eq_of_notMem_insert_of_isUniversal hu₂ hS
      (by simp [Ne.symm hnot.1, haS]) (by simp [Ne.symm hnot.2, hbS]))
  have hv₁S : v₁ ∉ (S : Set V) := by rcases hv₁_ab with rfl | rfl <;> assumption
  have hv₂S : v₂ ∉ (S : Set V) := by rcases hv₂_ab with rfl | rfl <;> assumption
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  obtain ⟨z, hzS, hzv⟩ :=
    hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin ⟨p, q, r, hpq, hqr, hpr⟩ hS htwin
  rcases hzv with rfl | rfl
  · exact hv₁S hzS
  · exact hv₂S hzS

/-- If a finite graph `G` has at least two distinct vertices `v₁ ≠ v₂` of degree
`Fintype.card V - 1`, then `veDomEdgeMetricDim G = Fintype.card V - 1`. -/
theorem veDomEdgeMetricDim_eq_card_sub_one_of_two_universal [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (hv₁ : G.degree v₁ = Fintype.card V - 1) (hv₂ : G.degree v₂ = Fintype.card V - 1) :
    veDomEdgeMetricDim G = Fintype.card V - 1 := by
  have : Nonempty V := ⟨v₁⟩
  have h2 : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨v₁, v₂, hne⟩⟩
  by_cases h3 : 3 ≤ Fintype.card V
  · refine le_antisymm (veDomEdgeMetricDim_le_card_sub_one G) ?_
    rw [← edgeMetricDim_eq_card_sub_one_of_two_universal h3 hne hv₁ hv₂]
    exact edgeMetricDim_le_veDomEdgeMetricDim G
  · have hcard2 : Fintype.card V = 2 := by omega
    have hmax : G.maxDegree = 1 :=
      le_antisymm (by have := G.maxDegree_lt_card_verts; omega)
        (by have := G.degree_le_maxDegree v₁; omega)
    rw [veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one hcard2 hmax, hcard2]

end UniversalVertices

/-! ### 4. Corona Product Formulas -/

section CoronaProduct

variable {V W : Type*}

private def coronaProj : V ⊕ (V × W) → V
  | .inl u => u
  | .inr p => p.1

private lemma coronaProj_eq_of_veDominatesEdge_fiber {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {w₁ w₂ : W} {z : V ⊕ (V × W)}
    (hdom : VEDominatesEdge (G.corona H) z s(Sum.inr (u, w₁), Sum.inr (u, w₂))) :
    coronaProj z = u := by
  rw [veDominatesEdge_mk] at hdom
  rcases z with v | ⟨v, w⟩ <;> simp only [Sum.inr.injEq, Prod.mk.injEq,
    corona_adj_inl_inr, corona_adj_inr_inr, reduceCtorEq, false_or] at hdom
  · exact hdom.elim id id
  · rcases hdom with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl

/-- When the fiber graph `H` has at least one edge (`H ≠ ⊥`), the corona `G.corona H` has
vertex-edge domination number `Fintype.card V`. -/
theorem veDomNum_corona_of_ne_bot [Fintype V] [Fintype W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H ≠ ⊥) : veDomNum (G.corona H) = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · let T : Finset (V ⊕ (V × W)) := Finset.univ.image Sum.inl
    have hdom : (G.corona H).IsDominatingSet (T : Set (V ⊕ (V × W))) := by
      rw [isDominatingSet_iff]
      rintro (u | ⟨u, w⟩) hu
      · exact (hu (by simp [T])).elim
      · exact ⟨Sum.inl u, by simp [T], (corona_adj_inr_inl (G := G) (H := H)).mpr rfl⟩
    exact (veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet hdom)).trans_eq
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ])
  · have hex_edge : ∃ w₁ w₂ : W, H.Adj w₁ w₂ := by
      by_contra hno; push Not at hno
      exact hH (SimpleGraph.ext (funext fun a ↦ funext fun b ↦ propext ⟨hno a b, False.elim⟩))
    obtain ⟨w₁, w₂, hw⟩ := hex_edge
    obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_veDomNum (G.corona H)
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge] at hS
    have hcov : (Finset.univ : Finset V) ⊆ S.image coronaProj := by
      intro u _
      have hadj : (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inr (u, w₂)) := ⟨rfl, hw⟩
      obtain ⟨z, hzS, hdom⟩ := hS ⟨s(Sum.inr (u, w₁), Sum.inr (u, w₂)), hadj⟩
      exact Finset.mem_image.mpr ⟨z, hzS, coronaProj_eq_of_veDominatesEdge_fiber hdom⟩
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ (S.image coronaProj).card := Finset.card_le_card hcov
      _ ≤ S.card := Finset.card_image_le
      _ = veDomNum (G.corona H) := hScard

/-- For any finite graph `G` and any connected graph `H` of order at least `2`,
`veDomNum (G.corona H) = Fintype.card V`. -/
theorem veDomNum_corona [Fintype V] [Fintype W] (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H.Connected) (hW : 2 ≤ Fintype.card W) : veDomNum (G.corona H) = Fintype.card V := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne W
  obtain ⟨p⟩ := hH w₁ w₂
  let z := p.snd
  have hadj : H.Adj w₁ z := p.adj_snd (Walk.not_nil_of_ne hne)
  have hne_bot : H ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hadj; exact hadj
  exact veDomNum_corona_of_ne_bot G hne_bot

private lemma corona_walk_to_base_of_proj_ne {G : SimpleGraph V} {H : SimpleGraph W} {u : V}
    {w : W} : ∀ {z : V ⊕ (V × W)} (p : (G.corona H).Walk z (Sum.inr (u, w))),
    coronaProj z ≠ u → ∃ q : (G.corona H).Walk z (Sum.inl u), q.length ≤ p.length
  | _, Walk.nil, hne => (hne rfl).elim
  | z, @Walk.cons _ _ _ y _ hadj r, hne => by
    by_cases hy : y = Sum.inl u
    · subst hy
      exact ⟨Walk.cons hadj Walk.nil, by simp⟩
    · have hy_proj : coronaProj y ≠ u := by
        rcases y with v | ⟨v, w'⟩
        · exact fun hvu ↦ hy (congrArg Sum.inl hvu)
        · intro hvu
          dsimp [coronaProj] at hvu; subst hvu
          rcases z with v₀ | ⟨v₀, w₀⟩
          · exact hne hadj
          · exact hne hadj.1
      obtain ⟨q, hq⟩ := corona_walk_to_base_of_proj_ne r hy_proj
      exact ⟨Walk.cons hadj q, Nat.succ_le_succ hq⟩

private lemma corona_edist_inl_le_edist_inr_of_proj_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {z : V ⊕ (V × W)} (hne : coronaProj z ≠ u) (w : W) :
    (G.corona H).edist z (Sum.inl u) ≤ (G.corona H).edist z (Sum.inr (u, w)) := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := corona_walk_to_base_of_proj_ne p hne
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

private lemma corona_mem_fiber_pair_of_isEdgeMetricGenerator {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsEdgeMetricGenerator S)
    (u : V) {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    Sum.inr (u, w₁) ∈ S ∨ Sum.inr (u, w₂) ∈ S := by
  by_contra hnot; push Not at hnot
  let e₁ : (G.corona H).edgeSet :=
    ⟨s(Sum.inl u, Sum.inr (u, w₁)), (corona_adj_inl_inr (G := G) (H := H)).mpr rfl⟩
  let e₂ : (G.corona H).edgeSet :=
    ⟨s(Sum.inl u, Sum.inr (u, w₂)), (corona_adj_inl_inr (G := G) (H := H)).mpr rfl⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hinr⟩ | ⟨hinl, _⟩
    · exact hne (Prod.mk.inj (Sum.inr.inj hinr)).2
    · exact Sum.inl_ne_inr hinl
  obtain ⟨z, hzS, hdiff⟩ := hS he_ne
  apply hdiff
  simp only [e₁, e₂, edgeEDist_mk]
  by_cases hproj : coronaProj z = u
  · rcases z with v | ⟨v, w⟩
    · dsimp [coronaProj] at hproj; subst hproj; simp
    · dsimp [coronaProj] at hproj; subst hproj
      have hw₁ : (G.corona H).edist (Sum.inr (v, w)) (Sum.inl v) = 1 :=
        edist_eq_one_iff_adj.mpr ((corona_adj_inr_inl (G := G) (H := H)).mpr rfl)
      have hge₁ : 1 ≤ (G.corona H).edist (Sum.inr (v, w)) (Sum.inr (v, w₁)) :=
        Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun h ↦ hnot.1 (h ▸ hzS)))
      have hge₂ : 1 ≤ (G.corona H).edist (Sum.inr (v, w)) (Sum.inr (v, w₂)) :=
        Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun h ↦ hnot.2 (h ▸ hzS)))
      rw [hw₁, min_eq_left hge₁, min_eq_left hge₂]
  · rw [min_eq_left (corona_edist_inl_le_edist_inr_of_proj_ne hproj w₁),
      min_eq_left (corona_edist_inl_le_edist_inr_of_proj_ne hproj w₂)]

/-- When `W` has at least two vertices, every edge metric generator of `G.corona H` is
automatically an isolating (vertex-edge dominating) set of `G.corona H`. -/
theorem isIsolatingSet_of_isEdgeMetricGenerator_corona [Nontrivial W] {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsEdgeMetricGenerator S) :
    (G.corona H).IsIsolatingSet S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  have hinl_dom : ∀ u : V, Sum.inl u ∈ (G.corona H).setClosedNeighborSet S := fun u ↦ by
    rcases corona_mem_fiber_pair_of_isEdgeMetricGenerator hS u hab with ha | hb
    · exact ((G.corona H).mem_setClosedNeighborSet S _).mpr
        (Or.inr ⟨Sum.inr (u, a), ha, (corona_adj_inr_inl (G := G) (H := H)).mpr rfl⟩)
    · exact ((G.corona H).mem_setClosedNeighborSet S _).mpr
        (Or.inr ⟨Sum.inr (u, b), hb, (corona_adj_inr_inl (G := G) (H := H)).mpr rfl⟩)
  intro x y hxy
  rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
  · exact Or.inl (hinl_dom u)
  · exact Or.inl (hinl_dom u)
  · exact Or.inr (hinl_dom v)
  · obtain ⟨rfl, hw⟩ := corona_adj_inr_inr.mp hxy
    rcases corona_mem_fiber_pair_of_isEdgeMetricGenerator hS u hw.ne with h1 | h2
    · exact Or.inl (((G.corona H).mem_setClosedNeighborSet S _).mpr (Or.inl h1))
    · exact Or.inr (((G.corona H).mem_setClosedNeighborSet S _).mpr (Or.inl h2))

/-- For any finite graphs `G` and `H` with `2 ≤ Fintype.card W`,
`veDomEdgeMetricDim (G.corona H) = (G.corona H).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_corona [Finite V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (hW : 2 ≤ Fintype.card W) :
    veDomEdgeMetricDim (G.corona H) = (G.corona H).edgeMetricDim := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm ?_ (edgeMetricDim_le_veDomEdgeMetricDim (G.corona H))
  obtain ⟨S, hScard, hS⟩ := (G.corona H).exists_finset_card_eq_edgeMetricDim
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    ⟨isIsolatingSet_of_isEdgeMetricGenerator_corona hS, hS⟩).trans_eq hScard

end CoronaProduct

/-! ### 5. Join Product Formulas -/

section JoinProduct

variable {V W : Type*}

/-- The complete join `G.join H` of any two graphs on nonempty vertex types is connected. -/
theorem connected_join [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Connected := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hreach : ∀ z : V ⊕ W, (G.join H).Reachable z (Sum.inl u₀)
    | .inl u => (Adj.reachable (join_adj_inl_inr u w₀)).trans
        (Adj.reachable (join_adj_inr_inl w₀ u₀))
    | .inr w => Adj.reachable (join_adj_inr_inl w u₀)
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

private lemma isIsolatingSet_join_singleton_inl_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) :
    (G.join H).IsIsolatingSet ({Sum.inl u} : Set (V ⊕ W)) ↔ G.IsIsolatingSet {u} := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge,
    isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  simp only [Set.mem_singleton_iff, exists_eq_left, Subtype.forall]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ v₁ v₂ =>
      have hadj : (G.join H).Adj (Sum.inl v₁) (Sum.inl v₂) := G.mem_edgeSet.mp he
      have hdom := h s(Sum.inl v₁, Sum.inl v₂) hadj
      rw [veDominatesEdge_mk] at hdom
      rw [veDominatesEdge_mk]
      simpa using hdom
  · induction e using Sym2.ind with
    | _ x y =>
      rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
      · have hdom := h s(v₁, v₂) he
        rw [veDominatesEdge_mk] at hdom
        rw [veDominatesEdge_mk]
        simpa using hdom
      · exact (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inr trivial))
      · exact (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inl trivial))
      · exact (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inl trivial))

private lemma isIsolatingSet_join_singleton_inr_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) :
    (G.join H).IsIsolatingSet ({Sum.inr w} : Set (V ⊕ W)) ↔ H.IsIsolatingSet {w} := by
  have himg : (Iso.joinComm : H.join G ≃g G.join H) '' ({Sum.inl w} : Set (W ⊕ V)) =
      ({Sum.inr w} : Set (V ⊕ W)) := by simp
  rw [← himg, Iso.joinComm.isIsolatingSet_image_iff, isIsolatingSet_join_singleton_inl_iff]

private lemma veDomNum_le_one_iff_exists_singleton [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    veDomNum G ≤ 1 ↔ ∃ u : V, G.IsIsolatingSet {u} := by
  refine ⟨fun hle ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_veDomNum G
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0] at hScard
      rw [(veDomNum_eq_zero_iff G).mp hScard.symm]
      obtain ⟨u⟩ := ‹Nonempty V›
      exact ⟨u, isIsolatingSet_bot _⟩
    · have h1 : S.card = 1 := by omega
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨u, by simpa using hS⟩
  · exact (veDomNum_le_of_isIsolatingSet (S := {u}) (by simpa using hu)).trans_eq
      (Finset.card_singleton u)

/-- Exact characterization of `veDomNum (G.join H) = 1` on nonempty finite graphs:
`veDomNum (G.join H) = 1` iff `veDomNum G ≤ 1` or `veDomNum H ≤ 1`. -/
theorem veDomNum_join_eq_one_iff [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    veDomNum (G.join H) = 1 ↔ veDomNum G ≤ 1 ∨ veDomNum H ≤ 1 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hne_bot : G.join H ≠ ⊥ := fun hbot ↦ by
    have hadj : (G.join H).Adj (Sum.inl u₀) (Sum.inr w₀) := trivial
    rw [hbot] at hadj; exact hadj
  have hge1 : 1 ≤ veDomNum (G.join H) := one_le_veDomNum_of_ne_bot hne_bot
  have hle1 : veDomNum (G.join H) = 1 ↔ veDomNum (G.join H) ≤ 1 :=
    ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hle1, veDomNum_le_one_iff_exists_singleton, veDomNum_le_one_iff_exists_singleton,
    veDomNum_le_one_iff_exists_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨u | w, hiso⟩
    · exact Or.inl ⟨u, (isIsolatingSet_join_singleton_inl_iff G H u).mp hiso⟩
    · exact Or.inr ⟨w, (isIsolatingSet_join_singleton_inr_iff G H w).mp hiso⟩
  · rintro (⟨u, hu⟩ | ⟨w, hw⟩)
    · exact ⟨Sum.inl u, (isIsolatingSet_join_singleton_inl_iff G H u).mpr hu⟩
    · exact ⟨Sum.inr w, (isIsolatingSet_join_singleton_inr_iff G H w).mpr hw⟩

/-- On any two nonempty finite graphs `G` and `H`, `veDomNum (G.join H) = 1` or
`veDomNum (G.join H) = 2`. -/
theorem veDomNum_join_eq_one_or_two [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    veDomNum (G.join H) = 1 ∨ veDomNum (G.join H) = 2 := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hne_bot : G.join H ≠ ⊥ := fun hbot ↦ by
    have hadj : (G.join H).Adj (Sum.inl u₀) (Sum.inr w₀) := trivial
    rw [hbot] at hadj; exact hadj
  have hge1 : 1 ≤ veDomNum (G.join H) := one_le_veDomNum_of_ne_bot hne_bot
  let D : Finset (V ⊕ W) := {Sum.inl u₀, Sum.inr w₀}
  have hdom : (G.join H).IsDominatingSet (D : Set (V ⊕ W)) := by
    rw [isDominatingSet_iff]
    rintro (u | w) _
    · exact ⟨Sum.inr w₀, by simp [D], join_adj_inl_inr u w₀⟩
    · exact ⟨Sum.inl u₀, by simp [D], join_adj_inr_inl w u₀⟩
  have hle2 : veDomNum (G.join H) ≤ 2 :=
    (veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet hdom)).trans
      Finset.card_le_two
  omega

/-- Concrete witness on connected non-complete factors: `(pathGraph 4).join (pathGraph 4)` has
`veDomNum = 1` even though neither factor is a complete graph. -/
theorem veDomNum_pathGraph_four_join_pathGraph_four :
    veDomNum ((pathGraph 4).join (pathGraph 4)) = 1 := by
  rw [veDomNum_join_eq_one_iff]
  left
  rw [veDomNum_le_one_iff_exists_singleton]
  refine ⟨1, ?_⟩
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (pathGraph 4).Adj x y at he
    revert x y he; decide

private lemma isIsolatingSet_join_of_forall_inr_notMem [Fintype V] [Fintype W] [Nonempty V]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card V + Fintype.card W) {S : Set (V ⊕ W)}
    (hS : (G.join H).IsEdgeMetricGenerator S) (hno_inr : ∀ w : W, Sum.inr w ∉ S) :
    (G.join H).IsIsolatingSet S := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hconn := connected_join G H
  have hS_dist := (hconn.isEdgeMetricGenerator_iff_dist S).mp hS
  have hsubW : Subsingleton W := ⟨fun w₁ w₂ ↦ by
    by_contra hne
    let e₁ : (G.join H).edgeSet := ⟨s(Sum.inl u₀, Sum.inr w₁), trivial⟩
    let e₂ : (G.join H).edgeSet := ⟨s(Sum.inl u₀, Sum.inr w₂), trivial⟩
    have he_ne : e₁ ≠ e₂ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact hne (Sum.inr.inj hr)
      · exact Sum.inl_ne_inr hl
    obtain ⟨z, hzS, hdiff⟩ := hS_dist he_ne
    rcases z with v | w
    · apply hdiff
      simp only [e₁, e₂, edgeDist_mk, dist_eq_one_iff_adj.mpr (join_adj_inl_inr v w₁),
        dist_eq_one_iff_adj.mpr (join_adj_inl_inr v w₂)]
    · exact hno_inr w hzS⟩
  have hcardW : Fintype.card W = 1 := Fintype.card_eq_one_iff.mpr ⟨w₀, fun w ↦ hsubW.elim w w₀⟩
  have h2V : 2 ≤ Fintype.card V := by omega
  have hpairV : ∀ v₁ v₂ : V, v₁ ≠ v₂ → Sum.inl v₁ ∈ S ∨ Sum.inl v₂ ∈ S := by
    intro v₁ v₂ hne
    by_contra hnot; push Not at hnot
    let e₁ : (G.join H).edgeSet := ⟨s(Sum.inl v₁, Sum.inr w₀), trivial⟩
    let e₂ : (G.join H).edgeSet := ⟨s(Sum.inl v₂, Sum.inr w₀), trivial⟩
    have he_ne : e₁ ≠ e₂ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hl, _⟩ | ⟨hl, _⟩
      · exact hne (Sum.inl.inj hl)
      · exact Sum.inl_ne_inr hl
    obtain ⟨z, hzS, hdiff⟩ := hS_dist he_ne
    rcases z with v | w
    · apply hdiff
      simp only [e₁, e₂, edgeDist_mk, dist_eq_one_iff_adj.mpr (join_adj_inl_inr v w₀)]
      have hpos₁ : 1 ≤ (G.join H).dist (Sum.inl v) (Sum.inl v₁) :=
        (hconn _ _).pos_dist_of_ne (fun h ↦ hnot.1 (h ▸ hzS))
      have hpos₂ : 1 ≤ (G.join H).dist (Sum.inl v) (Sum.inl v₂) :=
        (hconn _ _).pos_dist_of_ne (fun h ↦ hnot.2 (h ▸ hzS))
      rw [min_eq_right hpos₁, min_eq_right hpos₂]
    · exact hno_inr w hzS
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hex_inl : ∃ u₁ : V, Sum.inl u₁ ∈ S :=
    (hpairV a b hab).elim (fun ha ↦ ⟨a, ha⟩) (fun hb ↦ ⟨b, hb⟩)
  obtain ⟨u₁, hu₁S⟩ := hex_inl
  have hinr_dom : ∀ w : W, Sum.inr w ∈ (G.join H).setClosedNeighborSet S := fun w ↦
    ((G.join H).mem_setClosedNeighborSet S _).mpr
      (Or.inr ⟨Sum.inl u₁, hu₁S, join_adj_inl_inr u₁ w⟩)
  intro x y hxy
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
  · rcases hpairV v₁ v₂ (G.join_adj_inl.mp hxy).ne with h1 | h2
    · exact Or.inl (((G.join H).mem_setClosedNeighborSet S _).mpr (Or.inl h1))
    · exact Or.inr (((G.join H).mem_setClosedNeighborSet S _).mpr (Or.inl h2))
  · exact Or.inr (hinr_dom w₂)
  · exact Or.inl (hinr_dom w₁)
  · exact Or.inl (hinr_dom w₁)

/-- On any two nonempty finite graphs `G` and `H` with `3 ≤ Fintype.card V + Fintype.card W`,
every edge metric generator of `G.join H` is automatically an isolating set of `G.join H`. -/
theorem isIsolatingSet_of_isEdgeMetricGenerator_join [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card V + Fintype.card W) {S : Set (V ⊕ W)}
    (hS : (G.join H).IsEdgeMetricGenerator S) : (G.join H).IsIsolatingSet S := by
  by_cases hexW : ∃ w : W, Sum.inr w ∈ S
  · by_cases hexV : ∃ u : V, Sum.inl u ∈ S
    · obtain ⟨u, hu⟩ := hexV
      obtain ⟨w, hw⟩ := hexW
      refine IsIsolatingSet.of_isDominatingSet (fun z _ ↦ ?_)
      rcases z with v | z'
      · exact ⟨Sum.inr w, hw, join_adj_inl_inr v w⟩
      · exact ⟨Sum.inl u, hu, join_adj_inr_inl z' u⟩
    · push Not at hexV
      have hS' : (H.join G).IsEdgeMetricGenerator ((Iso.joinComm : G.join H ≃g H.join G) '' S) :=
        Iso.joinComm.isEdgeMetricGenerator_iff.mpr hS
      have hno_inr' : ∀ u : V, Sum.inr u ∉ (Iso.joinComm : G.join H ≃g H.join G) '' S := by
        rintro u ⟨z, hzS, heq⟩
        rcases z with v | w
        · exact hexV v hzS
        · exact Sum.inl_ne_inr heq
      exact Iso.joinComm.isIsolatingSet_image_iff _ |>.mp
        (isIsolatingSet_join_of_forall_inr_notMem (by omega) hS' hno_inr')
  · push Not at hexW
    exact isIsolatingSet_join_of_forall_inr_notMem hcard hS hexW

/-- For any two nonempty finite graphs `G` and `H` with `3 ≤ Fintype.card V + Fintype.card W`,
`veDomEdgeMetricDim (G.join H) = (G.join H).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hcard : 3 ≤ Fintype.card V + Fintype.card W) :
    veDomEdgeMetricDim (G.join H) = (G.join H).edgeMetricDim := by
  refine le_antisymm ?_ (edgeMetricDim_le_veDomEdgeMetricDim (G.join H))
  obtain ⟨S, hScard, hS⟩ := (G.join H).exists_finset_card_eq_edgeMetricDim
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    ⟨isIsolatingSet_of_isEdgeMetricGenerator_join hcard hS, hS⟩).trans_eq hScard

/-- Degenerate `|V| + |W| = 2` boundary witness:
`(completeGraph (Fin 1)).join (completeGraph (Fin 1))` ($K_1 \vee K_1 \cong K_2$) has
`veDomEdgeMetricDim = 1` whereas `edgeMetricDim = 0` under empty-set vacuity on single-edge
graphs. -/
theorem veDomEdgeMetricDim_join_fin_one_ne_edgeMetricDim :
    veDomEdgeMetricDim ((completeGraph (Fin 1)).join (completeGraph (Fin 1))) = 1 ∧
      ((completeGraph (Fin 1)).join (completeGraph (Fin 1))).edgeMetricDim = 0 := by
  let J := (completeGraph (Fin 1)).join (completeGraph (Fin 1))
  have hcard : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by decide
  have hmax : J.maxDegree = 1 := by decide
  have hsub : Subsingleton J.edgeSet := ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext <| by
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have h1 : J.Adj a b := J.mem_edgeSet.mp he₁
        have h2 : J.Adj c d := J.mem_edgeSet.mp he₂
        revert a b c d h1 h2; decide⟩
  exact ⟨veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one hcard hmax,
    edgeMetricDim_eq_zero_of_subsingleton_edgeSet J⟩

end JoinProduct

end Papers.arxiv_2211_09327
