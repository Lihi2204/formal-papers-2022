# An Existence Criterion for a Cycle Whose Complement Vertex Set Is Independent

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Nikolai Karol**, *An existence criterion
for a cycle such that the vertex set beyond this cycle is independent* (`arXiv:2203.13549v3`).

## Formalization Notes

None. Every theorem, lemma, intermediate claim, and sharpness construction in the compiled source
(`arXiv:2203.13549v3`) holds as stated without requiring any statement modifications.

## Source & Attribution

- **Title**: *An existence criterion for a cycle such that the vertex set beyond this cycle is
  independent*
- **Author**: Nikolai Karol
- **Copyright**: Copyright © 2020 Nikolai Karol (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: https://arxiv.org/abs/2203.13549 (`arXiv:2203.13549v3`, submitted 2022-03-25,
  updated 2022-11-21; Russian journal publication: *Zap. Nauchn. Sem. POMI*, 497, pp. 53–79, 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed and provided "as-is" without
  warranties or representations of any kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2203_13549/`, the
  umbrella module `Papers/arxiv_2203_13549.lean`, and `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2203.13549v3`, translating its mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the
  original author or copyright holder is implied.

## Mathematical Scope & Overview

This directory formalizes the complete mathematical content of `arXiv:2203.13549v3` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, zero external axiom
extensions, and zero conditional conjecture hypotheses:

1. **Main Degree Criterion (`MainTheorem.lean`, Section 1, Theorem 1)**:
   Every finite `2`-vertex-connected simple graph $G$ on $n$ vertices with minimum degree
   $$\delta(G) \ge \frac{n + 2}{3}$$
   contains a cycle $W$ whose complementary vertex set $V(G) \setminus V(W)$ is an independent set
   (`Papers.arxiv_2203_13549.hasIndepComplementCycle_of_minDegree_real` and
   `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_three_mul_minDegree`).
2. **Sharpness Family (`Sharpness.lean`, Section 3, Claim 6)**:
   For every $n \ge 8$ and every integer $\nu$ satisfying $2 < \nu < \frac{n + 2}{3}$, the explicit
   graph `Papers.arxiv_2203_13549.sharpnessGraph n ν` on `Fin n` (consisting of two non-adjacent
   hub vertices joined to three vertex-disjoint cliques of sizes $\nu - 1$, $\nu - 1$, and
   $n - 2\nu$) is `2`-vertex-connected with minimum degree $\nu$ and admits no cycle whose
   complement is independent (`Papers.arxiv_2203_13549.exists_sharpness_graph`,
   `Papers.arxiv_2203_13549.exists_sharpness_graph_real`, and the smallest concrete instance
   `Papers.arxiv_2203_13549.sharpnessGraph_eight_three_witness` for $n = 8, \nu = 3$).
3. **Non-Hamiltonian Intended-Domain Benchmark (`MainTheorem.lean`)**:
   The unbalanced complete bipartite graph $K_{4, 6}$ on `Fin 10`
   (`Papers.arxiv_2203_13549.completeBipartiteFourSix`) is `2`-vertex-connected with minimum degree
   $4 = \frac{10 + 2}{3}$ and is non-Hamiltonian
   (`Papers.arxiv_2203_13549.completeBipartiteFourSix_not_isHamiltonian`), demonstrating the
   criterion at exact equality outside the regime of Hamiltonian graphs
   (`Papers.arxiv_2203_13549.completeBipartiteFourSix_hasIndepComplementCycle`).

*Note on introductory background*: N. Linial's 1975 circumference bound is quoted in Section 1 of
the paper solely as historical context and is neither proved nor invoked in the paper's arguments.

## Section-to-Module Mapping

| Source section / statement (`publicationeng21.11.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Core predicates, small orders $n < 6$, edge-maximal supergraph reduction, & Lemma 1 | `Defs.lean` | `Papers.arxiv_2203_13549.HasIndepComplementCycle`, `Papers.arxiv_2203_13549.HasCyclePathDecomp`, `Papers.arxiv_2203_13549.exists_cycle_of_maximal_path`, `Papers.arxiv_2203_13549.exists_cycle_length_of_maximal_path`, `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_card_lt_six`, `Papers.arxiv_2203_13549.exists_maximal_supergraph_not_hasIndepComplementCycle` |
| Walk/`Fin` parametrizations, path/cycle surgery, & cyclic gap counting | `WalkSurgery.lean` | `Papers.arxiv_2203_13549.Walk.IsPath.exists_fin_param`, `Papers.arxiv_2203_13549.Walk.IsCycle.exists_fin_param`, `Papers.arxiv_2203_13549.fin_path_insert`, `Papers.arxiv_2203_13549.fin_cycle_insert`, `Papers.arxiv_2203_13549.fin_cycle_two_arcs`, `Papers.arxiv_2203_13549.cyclic_three_type_gap_bound`, `Papers.arxiv_2203_13549.path_two_step_mark_bound` |
| Section 2, Claim 1 & Claim 2 | `ClaimsOneTwo.lean` | `Papers.arxiv_2203_13549.exists_hamiltonian_path_of_maximal_counterexample`, `Papers.arxiv_2203_13549.exists_cyclePathDecomp_of_hamiltonian_path`, `Papers.arxiv_2203_13549.exists_max_cyclePathDecomp`, `Papers.arxiv_2203_13549.card_le_two_mul_max_cyclePathDecomp` |
| Section 2, Case 1 (Subcases 1.1 & 1.2) | `CaseOne.lean` | `Papers.arxiv_2203_13549.not_exists_distinct_endpoint_neighbors_on_cycle` |
| Section 2, Case 2 inequality `(2)`, Claim 3, & Claim 4 | `CaseTwoClaims.lean` | `Papers.arxiv_2203_13549.caseTwo_three_mul_length_le_two_mul_card`, `Papers.arxiv_2203_13549.claimThree_a`, `Papers.arxiv_2203_13549.claimThree_b`, `Papers.arxiv_2203_13549.claimFour` |
| Section 2, Claim 5 & shortest-distance cross pair | `ClaimFive.lean` | `Papers.arxiv_2203_13549.claimFive`, `Papers.arxiv_2203_13549.exists_cross_hamiltonian_path_of_caseTwo` |
| Section 1, Theorem 1, Case 2 conclusion, & $K_{4, 6}$ benchmark | `MainTheorem.lean` | `Papers.arxiv_2203_13549.caseTwo_contradiction`, `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_three_mul_minDegree`, `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_minDegree_real`, `Papers.arxiv_2203_13549.completeBipartiteFourSix_hasIndepComplementCycle` |
| Section 3, Claim 6 (sharpness) | `Sharpness.lean` | `Papers.arxiv_2203_13549.sharpnessGraph`, `Papers.arxiv_2203_13549.exists_sharpness_graph`, `Papers.arxiv_2203_13549.exists_sharpness_graph_real`, `Papers.arxiv_2203_13549.sharpnessGraph_eight_three_witness` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2203_13549'
```
