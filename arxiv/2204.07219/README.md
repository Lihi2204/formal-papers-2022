# Formalization of `arXiv:2204.07219` — *A combinatorial proof of the Burdzy–Pitman conjecture*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Stanisław Cichomski and Fedor Petrov  
**Informal source:** `BiPv2.tex` (`arXiv:2204.07219v1`)  
**Umbrella module:** `Papers.arxiv_2204_07219` (`Papers/arxiv-2204.07219.lean`)

## Source & Attribution

- **Title**: *A combinatorial proof of the Burdzy-Pitman conjecture*
- **Author(s)**: Stanisław Cichomski, Fedor Petrov
- **Copyright**: Copyright © 2022 Stanisław Cichomski, Fedor Petrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07219 (`arXiv:2204.07219`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Cichomski and Petrov's
combinatorial proof of the Burdzy–Pitman conjecture, with every declaration scoped inside
`namespace Papers.arxiv_2204_07219` on canonical `Mathlib` and `TauCeti` carriers:

1. **Core definitions (`Defs.lean`):** Simplex weight embedding (`simplexOfReal`), coherent pairs
   $\mathcal{C}$ (`IsCoherentPair`), coherent independent pairs $\mathcal{C}_{\mathcal{I}}$
   (`IsCoherentIndepPair`), finite-valued coherent independent pairs $\mathcal{C}_{\mathcal{I}}(n)$
   (`IsFiniteCoherentIndepPair`), joint laws on $\mathbb{R} \times \mathbb{R}$ (`IsCoherentDist`,
   `IsCoherentIndepDist`), and universe-polymorphic tail-probability spread sets
   (`coherentIndepSpreadSet`, `finiteCoherentIndepSpreadSet`, `condExpIndepSpreadSet`).
2. **Bipartite degree-spread bound (`BipartiteDegreeSpread.lean`):** For any locally finite
   bipartite graph $G$ with equal-sized parts $U, V$ of cardinality $n$ and any integer $k$
   satisfying $n / 2 < k \le n$, at most $2 k (n - k)$ pairs $(u, v) \in U \times V$ satisfy
   $\lvert \deg(u) - \deg(v) \rvert \ge k$ (`bipartite_card_filter_degree_sub_ge_le`,
   `bipartite_sum_ite_degree_sub_ge_le`), with equality attained on `extremalBipartiteGraph n k` and
   boundary counterexample at $n / 2 = k$ (`exists_bipartite_card_degree_sub_gt_of_two_mul_le`).
3. **Coherent and independent random pairs (`CoherentPair.lean`):** Equivalence between
   `IsCoherentIndepPair` and conditional expectations of a common event indicator on independent
   sub-$\sigma$-algebras (`isCoherentIndepPair_iff_exists_indep`), positive-atom conditional
   density decompositions (`IsFiniteCoherentIndepPair.exists_positive_partition`), almost-sure
   $1 / n$ discretization into $\mathcal{C}_{\mathcal{I}}(n)$
   (`IsCoherentIndepPair.exists_isFiniteCoherentIndepPair_ae_abs_sub_le`), and the limit reduction
   from $\mathcal{C}_{\mathcal{I}}$ to $\bigcup_{n \ge 1} \mathcal{C}_{\mathcal{I}}(n)$
   (`measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair`).
4. **Attainment and sharpness witnesses (`CoherentWitnesses.lean`):** Explicit two-valued coherent
   independent pairs attaining $2\delta(1 - \delta)$ (`exists_isFiniteCoherentIndepPair_measureReal_eq`),
   boundary sharpness at $\delta \le 1 / 2$ (`exists_isCoherentIndepPair_measureReal_gt_of_le_half`),
   dependent coherent counterexample (`exists_isCoherentPair_not_indep_measureReal_gt`), and joint
   extremal/interior non-vacuity at $\delta = 3 / 4$
   (`exists_extremal_and_interior_isCoherentIndepPair_three_quarters`).
5. **Random bipartite graph sampling and Hoeffding concentration (`RandomBipartiteSampling.lean`):**
   Two-sided Hoeffding concentration for independent $[0, 1]$-valued sums from Mathlib's
   sub-Gaussian MGF machinery (`measureReal_abs_sum_sub_integral_ge_le_two_mul_exp`), i.i.d.
   categorical label samples (`sampledLabelMeasure`, `labelCount`), conditional inhomogeneous
   Bernoulli bipartite graphs on `Fin n ⊕ Fin n` (`sampledBipartiteGraph`,
   `sampledBipartiteMeasure`), $O(n^{3/4})$ conditional degree expectation and $2 e^{-2\sqrt{n}}$
   Hoeffding concentration bounds, and uniform approximating bipartite graph sequences for all
   $n \ge 1$ (`exists_sampled_bipartiteGraph_seq`).
6. **Confirmation of the Burdzy–Pitman conjecture (`BurdzyPitman.lean`,
   `CoherentDistributions.lean`):** Combines the bipartite degree-spread bound with the
   concentrated graph sequence and discretization reduction to prove
   $\mathbb{P}(\lvert X - Y \rvert \ge \delta) \le 2\delta(1 - \delta)$ and
   $\sup_{(X, Y) \in \mathcal{C}_{\mathcal{I}}} \mathbb{P}(\lvert X - Y \rvert \ge \delta) =
   2\delta(1 - \delta)$ for every $\delta \in (1 / 2, 1]$ across universe-polymorphic coherent
   independent pairs, independent sub-$\sigma$-algebra conditional expectations, and coherent
   independent joint distributions on $\mathbb{R} \times \mathbb{R}$.

## Source Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2204_07219`:

| Source item (`BiPv2.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, lines 62–78: $\mathcal{C}$, $\mathcal{C}_{\mathcal{I}}$, joint laws on $[0, 1]^2$, independent sub-$\sigma$-algebras | `IsCoherentPair`, `IsCoherentIndepPair`, `isCoherentIndepPair_iff_exists_indep`, `IsCoherentDist`, `IsCoherentIndepDist`, `IsCoherentDist.ae_mem_Icc_prod`, `IsCoherentIndepDist.eq_prod_marginals` | `Defs.lean`, `CoherentPair.lean`, `CoherentDistributions.lean` |
| Conjecture 1.1 (Burdzy–Pitman conjecture, equation (1)) | `IsCoherentIndepPair.measureReal_abs_sub_ge_le`, `measureReal_abs_sub_condExp_indicator_ge_le`, `isGreatest_coherentIndepSpreadSet`, `sSup_coherentIndepSpreadSet`, `sSup_condExpIndepSpreadSet`, `sSup_measureReal_abs_sub_ge_isCoherentIndepPair`, `sSup_measureReal_abs_sub_condExp_indicator_ge`, `sSup_measureReal_abs_sub_ge_isCoherentIndepDist` | `BurdzyPitman.lean`, `CoherentDistributions.lean`, `CoherentWitnesses.lean` |
| Theorem 1.1 (bipartite degree-difference bound, equation (2)) | `bipartite_card_filter_degree_sub_ge_le`, `bipartite_sum_ite_degree_sub_ge_le`, `bipartite_sum_ite_degree_sub_ge_le_of_embedding`, `bipartite_card_filter_real_degree_sub_ge_le`, `bipartite_card_filter_natDist_degree_ge_le`, `bipartite_card_filter_degree_sub_ge_le_sum` | `BipartiteDegreeSpread.lean` |
| Lemma 2.1 (shifted degree-spread indices) | `bipartite_exists_degree_spread_indices`, `bipartite_exists_degree_spread_indices_antitone`, `bipartite_exists_degree_spread_indices_of_div_two_lt` | `BipartiteDegreeSpread.lean` |
| Example 2.1 (lines 146–148) | `extremalBipartiteGraph`, `card_filter_degree_sub_ge_extremalBipartiteGraph`, `sum_ite_degree_sub_ge_extremalBipartiteGraph` | `BipartiteDegreeSpread.lean` |
| Proposition 3.1 (almost-sure $1 / n$ discretization) | `IsCoherentIndepPair.exists_isFiniteCoherentIndepPair_ae_abs_sub_le` | `CoherentPair.lean` |
| Proposition 3.2 (reduction to finite-valued pairs) | `measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair`, `sSup_coherentIndepSpreadSet_eq_of_sSup_finiteCoherentIndepSpreadSet` | `CoherentPair.lean`, `BurdzyPitman.lean` |
| Section 3, conditional expectation identities for $x_i$ and $y_j$ | `IsFiniteCoherentIndepPair.exists_positive_partition` | `CoherentPair.lean` |
| Section 3, expected degrees, Hoeffding degree concentration, and graph sequence $G_n$ | `abs_integral_degree_sampledBipartiteGraph_inl_sub_le`, `abs_integral_degree_sampledBipartiteGraph_inr_sub_le`, `measureReal_abs_degree_sampledBipartiteGraph_inl_sub_ge_le`, `measureReal_abs_degree_sampledBipartiteGraph_inr_sub_ge_le`, `exists_sampled_bipartiteGraph_seq` | `RandomBipartiteSampling.lean` |
| Section 3, empirical tail-probability limit & finite-valued bound | `tendsto_labelCount_tail_sum`, `IsFiniteCoherentIndepPair.measureReal_abs_sub_ge_le` | `BurdzyPitman.lean` |
