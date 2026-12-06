module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249v1, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import Papers.arxiv_2210_15249.JohnsonSix

import Papers.arxiv_2210_15249.ManyTriangles

/-!
# Some Conditions Implying Stability of Graphs

This module exports the unified Johnson-graph stability classification from Ademir Hujdurović and
Đorđe Mitrović, *Some conditions implying stability of graphs* (`arXiv:2210.15249v1`, *Journal of
Graph Theory*, DOI: `10.1002/jgt.23018`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or open-conjecture
hypotheses.

## Scope and Section Mapping

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries of
`arXiv:2210.15249v1` are formalized inside `namespace Papers.arxiv_2210_15249` on `SimpleGraph`:

* **Section 2 — Preliminaries** (`Papers.arxiv_2210_15249.Preliminaries`,
  `Papers.arxiv_2210_15249.TriangleFree`):
  * Fiber-preservation criterion for expected automorphisms and stability of connected
    non-bipartite graphs (`mem_canonicalDoubleCoverAut_iff_forall_fiber`,
    `isStable_iff_forall_aut_fiber`).
  * Cycle stability parity dichotomy (`not_isStable_cycleGraph_iff_even`) and complete-graph
    stability characterization $K_n$ unstable iff $n = 2$ (`not_isStable_completeGraph_iff`,
    `not_isStable_completeGraph_fin_iff`).
  * Connected diameter-$2$ strongly regular graph conventions (`IsStronglyRegularGraph`,
    `IsStronglyRegularGraph.mu_pos`, `IsStronglyRegularGraph.isTwinFree_iff`).
* **Section 3 — Stability of Graphs with Many Triangles**
  (`Papers.arxiv_2210_15249.Preliminaries`, `Papers.arxiv_2210_15249.DistanceCriteria`,
  `Papers.arxiv_2210_15249.ManyTriangles`, `Papers.arxiv_2210_15249.JohnsonSix`, and the
  unified classification below):
  * Counterexample on $H = K_2$ (`isStable_cycleGraph_eight_lexProd_completeGraph_fin_two`,
    `not_lms_counterexample_unrepaired`) and sharp repaired Lauri–Mizzi–Scapellato
    lexicographic-product construction $C_m \wr H$ for $m \ge 8$ and $H \neq \top$ / $|V(H)| \ge 3$
    (`lms_counterexample_repaired`, `lms_counterexample_of_three_le_card`,
    `isGraphNontriviallyUnstable_cycleGraph_lexProd_iff`, and concrete $C_8 \wr C_6$ witness
    `cycleGraph_eight_lexProd_cycleGraph_six_lms`).
  * Surowski's updated distance-$2$/$3$ stability criterion without vertex-transitivity
    (`isStable_of_everyEdgeInTriangle_of_dist_two_three`) and its distance-regular corollary for
    $d \ge 4$, $b_0 > b_1 + 1$, $b_2, b_3 \ge 1$ (`isStable_of_isDistanceRegular`, witnessed on
    $J(8, 4)$).
  * Vertex-stabilizer coincidence (`stabilizer_inl_eq_stabilizer_inr_of_isStable`), common-neighbor
    edge/distance-$2$ inequality criterion (`isStable_of_commonNeighbors_adj_ne_dist_two`), and
    Surowski's strongly regular graph stability criterion for $k > \mu \neq \lambda \ge 1$
    (`isStable_of_isStronglyRegularGraph`, `isStable_of_isSRGWith_pos_mu`, witnessed on $J(5, 2)$).
  * Complete classification of unstable Johnson graphs $J(n, k)$ (`1 \le k \le n`) together with
    trivial vs non-trivial instability and exact indices of instability $28$ for $J(6, 2) \cong
    J(6, 4)$ and $2$ for $J(6, 3)$ (`not_isStable_johnsonGraph_iff`,
    `isGraphNontriviallyUnstable_johnsonGraph_iff`, `johnsonGraph_unstable_classification`,
    `instabilityIndex_johnsonGraph_six_two`, `instabilityIndex_johnsonGraph_six_four`,
    `instabilityIndex_johnsonGraph_six_three`).
* **Section 4 — A Stability Condition for Triangle-Free Graphs**
  (`Papers.arxiv_2210_15249.TriangleFree`, `Papers.arxiv_2210_15249.ManyTriangles`):
  * Stability of finite connected, non-bipartite, twin-free, triangle-free graphs of diameter $2$
    (`isStable_of_cliqueFree_three_of_diam_eq_two`,
    `not_isGraphNontriviallyUnstable_of_cliqueFree_three_of_diam_eq_two`), stability of
    $(n, k, 0, \mu)$-strongly regular graphs with $k > \mu$
    (`isStable_of_isStronglyRegularGraph_zero`, `isStable_of_isSRGWith_zero`, witnessed on the
    Petersen graph $KG(5, 2)$), and the necessary condition $\lambda = \mu > 0$ for non-trivially
    unstable strongly regular graphs
    (`lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable`,
    `lam_eq_mu_and_pos_of_isSRGWith_nontriviallyUnstable`).
* **Section 5 — Construction of Non-Trivially Unstable Graphs**
  (`Papers.arxiv_2210_15249.Construction`):
  * The four-vertex extension $X(A, B)$ (`constructionGraph`), unconditional instability of
    $X(A, B)$ via the involution $\gamma^*$ (`not_isStable_constructionGraph`), non-trivial
    instability when $X$ is connected, non-bipartite, and twin-free and $A \cup B \neq \emptyset$
    (`isGraphNontriviallyUnstable_constructionGraph`), and induced-subgraph embedding of every
    order-$n$ connected non-bipartite twin-free graph into an order-$(n + 4)$ non-trivially
    unstable graph (`exists_induced_nontriviallyUnstable_add_four`). Empirical enumeration counts
    in Table 1 up to $10$ vertices and open problems are documented in `README.md` (with the sharp
    order threshold $n \ge 5$ proved via `not_isGraphNontriviallyUnstable_of_card_le_four` and
    `isGraphNontriviallyUnstable_bowtie`).

## Source correspondence

* `arXiv:2210.15249v1` (`StabilityConditions2.tex`):
  * Lemma 2.1 (`StabilityConditions2.tex:231-236`): `mem_canonicalDoubleCoverAut_iff_forall_fiber`,
    `isStable_iff_forall_aut_fiber`.
  * Example 2.2 (`StabilityConditions2.tex:240-242`): `not_isStable_completeGraph_iff`,
    `not_isStable_completeGraph_fin_iff`.
  * Proposition 3.1 (`StabilityConditions2.tex:254-256`):
    `completeGraph_fin_two_satisfies_lms_hypotheses`,
    `isStable_cycleGraph_eight_lexProd_completeGraph_fin_two`,
    `not_lms_counterexample_unrepaired`, `lms_counterexample_repaired`,
    `lms_counterexample_of_three_le_card`, `isGraphNontriviallyUnstable_cycleGraph_lexProd_iff`,
    `cycleGraph_eight_lexProd_cycleGraph_six_lms`.
  * Proposition 3.2 (`StabilityConditions2.tex:268-314`):
    `isStable_of_everyEdgeInTriangle_of_dist_two_three`.
  * Corollary 3.3 (`StabilityConditions2.tex:320-325`): `isStable_of_isDistanceRegular`.
  * Proposition 3.4 (`StabilityConditions2.tex:328-330`): `isStable_of_isStronglyRegularGraph`,
    `isStable_of_isSRGWith_pos_mu`, `stabilizer_inl_eq_stabilizer_inr_of_isStable`.
  * Proposition 3.5 (`StabilityConditions2.tex:343-369`):
    `isStable_of_commonNeighbors_adj_ne_dist_two`.
  * Definition 3.6 and Theorem 3.7 (`StabilityConditions2.tex:385-407`):
    `johnsonGraph_adj_iff_card_inter_eq_sub`,
    `not_isStable_johnsonGraph_iff`, `isGraphNontriviallyUnstable_johnsonGraph_iff`,
    `johnsonGraph_unstable_classification`, `instabilityIndex_johnsonGraph_six_two`,
    `instabilityIndex_johnsonGraph_six_four`, `instabilityIndex_johnsonGraph_six_three`.
  * Theorem 4.1 (`StabilityConditions2.tex:417-440`):
    `isStable_of_cliqueFree_three_of_diam_eq_two`.
  * Corollary 4.2 (`StabilityConditions2.tex:444-458`):
    `isStable_of_isStronglyRegularGraph_zero`, `isStable_of_isSRGWith_zero`.
  * Proposition 4.3 (`StabilityConditions2.tex:464-470`):
    `lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable`,
    `lam_eq_mu_and_pos_of_isSRGWith_nontriviallyUnstable`,
    `johnsonGraph_fin_six_two_srg_witness`.
  * Construction 5.1 and Proposition 5.2 (`StabilityConditions2.tex:487-512`): `constructionGraph`,
    `not_isStable_constructionGraph`, `isGraphNontriviallyUnstable_constructionGraph`,
    `exists_induced_nontriviallyUnstable_add_four`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers.arxiv_2210_15249.Preliminaries` for the
boundary case $H = K_2$ in Proposition 3.1 (`StabilityConditions2.tex:254-256`, repaired via
$H \neq \top$ / $|V(H)| \ge 3$ on finite graphs).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_15249

/-- Complete classification of unstable Johnson graphs: for integers `1 ≤ k` and `k ≤ n`,
`SimpleGraph.johnsonGraph (Fin n) k` is unstable if and only if `(n, k)` is one of `(2, 1)`,
`(4, 2)`, `(6, 2)`, `(6, 4)`, or `(6, 3)`. -/
theorem not_isStable_johnsonGraph_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ¬ (johnsonGraph (Fin n) k).IsStable ↔
      (n = 2 ∧ k = 1) ∨ (n = 4 ∧ k = 2) ∨ (n = 6 ∧ k = 2) ∨
        (n = 6 ∧ k = 4) ∨ (n = 6 ∧ k = 3) := by
  refine ⟨fun hns ↦ ?_, ?_⟩
  · by_contra hnone
    exact hns (isStable_johnsonGraph_of_not_exceptional hk1 hkn
      (fun h ↦ hnone (Or.inl h))
      (fun h ↦ hnone (Or.inr (Or.inl h)))
      (fun h ↦ hnone (Or.inr (Or.inr (Or.inl h))))
      (fun h ↦ hnone (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun h ↦ hnone (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isGraphTriviallyUnstable_johnsonGraph_two_one.1
    · exact isGraphTriviallyUnstable_johnsonGraph_four_two.1
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_two.1
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_four.1
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_three.1

/-- Complete classification of non-trivially unstable Johnson graphs: for integers `1 ≤ k` and
`k ≤ n`, `SimpleGraph.johnsonGraph (Fin n) k` is non-trivially unstable if and only if `(n, k)` is
`(6, 2)`, `(6, 4)`, or `(6, 3)`. -/
theorem isGraphNontriviallyUnstable_johnsonGraph_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (johnsonGraph (Fin n) k).IsGraphNontriviallyUnstable ↔
      (n = 6 ∧ k = 2) ∨ (n = 6 ∧ k = 4) ∨ (n = 6 ∧ k = 3) := by
  refine ⟨fun hntu ↦ ?_, ?_⟩
  · rcases (not_isStable_johnsonGraph_iff hk1 hkn).mp hntu.1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h62 | h64 | h63
    · exact (isGraphTriviallyUnstable_johnsonGraph_two_one.2 hntu).elim
    · exact (isGraphTriviallyUnstable_johnsonGraph_four_two.2 hntu).elim
    · exact Or.inl h62
    · exact Or.inr (Or.inl h64)
    · exact Or.inr (Or.inr h63)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_two
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_four
    · exact isGraphNontriviallyUnstable_johnsonGraph_six_three

/-- Unified bundle of all conclusions of the Johnson-graph stability classification: exact
characterization of unstable `J(n, k)` (`1 ≤ k ≤ n`), bipartite trivial instability of
`J(2, 1) ≃g K_2`, twin-admitting trivial instability of `J(4, 2)`, complement isomorphism
`J(6, 2) ≃g J(6, 4)`, and non-trivial instability of `J(6, 2)` and `J(6, 3)` with exact indices of
instability `28` and `2`, respectively. -/
theorem johnsonGraph_unstable_classification :
    (∀ ⦃n k : ℕ⦄, 1 ≤ k → k ≤ n →
      (¬ (johnsonGraph (Fin n) k).IsStable ↔
        (n = 2 ∧ k = 1) ∨ (n = 4 ∧ k = 2) ∨ (n = 6 ∧ k = 2) ∨
          (n = 6 ∧ k = 4) ∨ (n = 6 ∧ k = 3))) ∧
    Nonempty (johnsonGraph (Fin 2) 1 ≃g completeGraph (Fin 2)) ∧
    (johnsonGraph (Fin 2) 1).IsBipartite ∧
    (johnsonGraph (Fin 2) 1).IsGraphTriviallyUnstable ∧
    ¬ (johnsonGraph (Fin 4) 2).IsTwinFree ∧
    (johnsonGraph (Fin 4) 2).IsGraphTriviallyUnstable ∧
    Nonempty (johnsonGraph (Fin 6) 2 ≃g johnsonGraph (Fin 6) 4) ∧
    (johnsonGraph (Fin 6) 2).IsGraphNontriviallyUnstable ∧
    instabilityIndex (johnsonGraph (Fin 6) 2) = 28 ∧
    (johnsonGraph (Fin 6) 3).IsGraphNontriviallyUnstable ∧
    instabilityIndex (johnsonGraph (Fin 6) 3) = 2 :=
  ⟨fun _ _ hk1 hkn ↦ not_isStable_johnsonGraph_iff hk1 hkn,
   ⟨johnsonGraphOneIsoTop (Fin 2)⟩,
   isBipartite_johnsonGraph_two_one,
   isGraphTriviallyUnstable_johnsonGraph_two_one,
   not_isTwinFree_johnsonGraph_four_two,
   isGraphTriviallyUnstable_johnsonGraph_four_two,
   ⟨johnsonGraphSixTwoIsoSixFour⟩,
   isGraphNontriviallyUnstable_johnsonGraph_six_two,
   instabilityIndex_johnsonGraph_six_two,
   isGraphNontriviallyUnstable_johnsonGraph_six_three,
   instabilityIndex_johnsonGraph_six_three⟩

end Papers.arxiv_2210_15249
