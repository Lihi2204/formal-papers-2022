# Counting arcs in $\mathbb F_q^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting arcs in $\mathbb F_q^2$* (`arXiv:2209.03064`) by Krishnendu Bhowmick and Oliver Roche-Newton.

## Source & Attribution

- **Title**: *Counting arcs in $\mathbb F_q^2$*
- **Author(s)**: Krishnendu Bhowmick, Oliver Roche-Newton
- **Copyright**: Copyright © 2022 Krishnendu Bhowmick, Oliver Roche-Newton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03064 (`arXiv:2209.03064v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, claim, and theorem in the compiled manuscript `arXiv:2209.03064` is formalized and proved without placeholders.

## Module Structure

- [`Papers/arxiv_2209_03064.lean`](Papers/arxiv_2209_03064/): Top-level module re-exporting all definitions and theorems of the formalization.
- [`Papers/arxiv_2209_03064/Basic.lean`](Papers/arxiv_2209_03064/Basic.lean) (Sections 1 and 3.1):
  - Planar arcs (`IsArc`), the family $\mathcal A(q)$ of all arcs (`arcs`), and the family $\mathcal A(q, k)$ of $k$-arcs (`arcsCard`) in $\mathbb F_q^2$.
  - The parabola arc $C = \{(x, x^2) : x \in \mathbb F_q\}$ (`parabolaArc`, `card_parabolaArc`, `isArc_parabolaArc`) and the lower bounds $2^q \le |\mathcal A(q)|$ (`two_pow_card_le_card_arcs`) and $\binom{q}{k} \le |\mathcal A(q, k)|$ (`choose_card_le_card_arcsCard`).
  - Collinear triples (`collinearTriples`, `collinearTripleCount`), the $3$-uniform collinearity hypergraph $\mathcal H$ (`collinearHypergraph`) and its induced subhypergraphs $\mathcal H[A]$ (`inducedCollinearHypergraph`), the total triple bound $T(\mathbb F_q^2) < q^5$ (`collinearTripleCount_univ_lt_pow_five`), average degree (`avgDegree_inducedCollinearHypergraph`), and maximum co-degree bounds $\Delta_2(\mathcal H[A]) \le q - 2$ (`maxCodegree_two_inducedCollinearHypergraph_le_sub_two`) and $\Delta_2(\mathcal H[A]) \le 2\,T(A)^{1/3}$ (`maxCodegree_two_inducedCollinearHypergraph_le_two_rpow`).
- [`Papers/arxiv_2209_03064/Supersaturation.lean`](Papers/arxiv_2209_03064/Supersaturation.lean) (Sections 2.2 and 3.1):
  - Majorization (`IsMajorizedBy`) and Karamata's inequality (`karamata_inequality`, Lemma 2.5).
  - Point-weight decomposition $T(P) = \sum_{v \in P} W(v)$ (`three_mul_collinearTripleCount_eq_sum_points`), lower bound per point (`weight_ge_of_card_eq`, Claim 2.6), and general collinear triple supersaturation for point sets of size $k(q+1) + x + 1$ (`collinearTripleCount_ge_of_card_eq`, Lemma 2.2).
  - Supersaturation corollaries for near-$q$ sets (`card_le_of_collinearTripleCount_le`, Corollary 2.3) and sets of size $\ge 2q$ (`collinearTripleCount_ge_cube_div`, Corollary 2.4), together with the induced hypergraph size and average degree bounds (`card_le_max_two_mul_or_four_rpow`, `avgDegree_inducedCollinearHypergraph_ge`).
- [`Papers/arxiv_2209_03064/Containers.lean`](Papers/arxiv_2209_03064/Containers.lean) (Sections 2.1, 3.2, and 3.3):
  - Three-uniform hypergraph container theorem (`three_uniform_container_theorem`, Theorem 2.1), instantiated from `TauCeti.UniformHypergraph.exists_three_uniform_container_family_rpow_two` in [`PaperLib/Combinatorics/HypergraphRegularity/ThreeUniformContainers.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HypergraphRegularity/ThreeUniformContainers.lean).
  - First iterative container lemma (`exists_first_arc_containers`, Lemma 3.1), producing a container family $\mathcal C^1$ of size at most $2^{q^{2/3 + \delta}}$ whose containers have at most $q^3$ collinear triples.
  - Second iterative container lemma (`exists_second_arc_containers`, Lemma 3.2), refining $\mathcal C^1$ to a container family $\mathcal C^2$ of size at most $2^{\gamma^{-2/3} q^{2/3 + 2\delta}}$ whose containers have cardinality at most $(1 + \gamma) q$.
- [`Papers/arxiv_2209_03064/Counting.lean`](Papers/arxiv_2209_03064/Counting.lean) (Sections 1 and 4):
  - Upper bounds on the total number of arcs: $|\mathcal A(q)| \le 2^{q + 2 q^{4/5 + \delta}}$ (`card_arcs_le`, Theorem 1.1), $|\mathcal A(q)| \le 2^{q + 2 q^{4/5 + 2\delta}}$ (`card_arcs_le_two_delta`, Theorem 4.1), and $|\mathcal A(q)| \le 2^{(1 + \varepsilon) q}$ (`card_arcs_le_one_add`).
  - Upper bounds on the number of large $k$-arcs for $k = q^t$ with $2/3 + 2\delta < t \le 1$: $|\mathcal A(q, k)| \le \binom{\lfloor (1 + 2\gamma) q \rfloor}{k}$ with $\gamma = q^{2/5 - 3t/5 + \delta}$ (`card_arcsCard_le_choose_two_gamma`, Theorem 4.2) and $|\mathcal A(q, k)| \le \binom{\lfloor (1 + \varepsilon) q \rfloor}{k}$ (`card_arcsCard_le_choose_one_add`, Theorem 1.2), plus exponent realization (`exists_rpow_exponent_of_Ioc`).
- [`Papers/arxiv_2209_03064/RandomArcs.lean`](Papers/arxiv_2209_03064/RandomArcs.lean) (Section 4):
  - Largest arc size $a(P)$ (`largestArcSize`, `le_largestArcSize_iff`) and the $p$-random subset model $Q_p \subseteq \mathbb F_q^2$ (`pRandomPMF`, `pRandomMeasure`, `prob_subset_pRandomMeasure`, `prob_mem_pRandomMeasure`, `iIndepSet_mem_pRandomMeasure`).
  - Asymptotic upper bound $\lim_{q \to \infty} \mathbb P[a(Q_p) \ge q p f(q)] = 0$ for $p = q^a$ with $-1/3 < a < 0$ and $f(q) \to \infty$ (`tendsto_prob_largestArcSize_ge_zero`, Theorem 4.3).
