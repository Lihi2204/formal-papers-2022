# Formalization of *On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source
`Turan.tex` (`arXiv:2207.10052v2`).

### 1. Boundary Condition `k ≥ 1` in 

- **Source location:** `Turan.tex`, Section 1 (lines 123–128) and
  Section 5 (lines 372–379).
- **Discrepancy:** The theorem states that for integers $r \ge 3$, $k \ge 1$, and
  $n \ge (r - 1)k + 1 + \binom{(r-1)k-1}{r-1}$ with $k \mid n$, there exists an integer $m < k$
  such that $T(n, K_{(r-1)k+1}^{(r)}; k) \ge T(n, K_{(r-1)k+1}^{(r)}; m)$. However, the paper's
  parameter convention requires $m \ge 1$ (Abstract, line 55, and every nonempty finite hypergraph
  has at least one connected component). At $k = 1$, no positive integer $m < 1$ exists, no
  $3$-graph on $n$ vertices has $0$ connected components, and Case 2 of the proof constructs
  $m = 1 < k$, which requires $k \ge 2$. (In Case 1 of the proof at line 376, the strict
  inequality $T(n, K_{(r-1)k+1}^{(r)}; k) > T(n, K_{(r-1)k+1}^{(r)}; k - 1)$ is also written
  where Lemma  and Theorem  directly yield
  $T(n, K_{(r-1)k+1}^{(r)}; k) > T(n, K_{(r-1)k+1}^{(r)}; m)$ for the component count $1 \le m < k$
  of a global optimal solution.)
- **Compiling counterexample (`r = 3, k = 1, n = 3`):**
  `Papers.arxiv_2207_10052.dualTuranComp_not_better_counterexample_k_one` in
  [Disconnected.lean](Papers/arxiv_2207_10052/Disconnected.lean) verifies that all standing and arithmetic hypotheses hold
  and that a $1$-component $3$-subset edge cover exists on `Fin 3`, while giving a counterexample to the existence
  of any `m` with `1 ≤ m ∧ m < 1` or any hypergraph on `Fin 3` with `m < 1` connected components.
- **Sharp amended statement:** `Papers.arxiv_2207_10052.dualTuranComp_lt_le_of_dvd` in
  [Disconnected.lean](Papers/arxiv_2207_10052/Disconnected.lean) replaces `k ≥ 1` with `hk : 2 ≤ k` and proves the
  existence of `m` satisfying `1 ≤ m ∧ m < k` and
  `dualTuranComp r n ((r - 1) * k + 1) m ≤ dualTuranComp r n ((r - 1) * k + 1) k`.

### 2. Value of `t_{3,5}(2)` in Section 3

- **Source location:** `Turan.tex`, Section 3 (line 338).
- **Discrepancy:** The prose remark after  writes
  $3/4 = t_{3,5}(2) \le t_{3,5}(m)$ for $m \ge 2$. Here $3/4$ is the complementary primal Turán
  density $1 - t_{3,5}(2) = \lim_{m\to\infty} m^2(m - 1)/\binom{2m}{3} = 3/4$, whereas the dual
  Turán density defined in Section 1 satisfies
  $t_{3,5}(2) = \lim_{m\to\infty} 2\binom{m}{3}/\binom{2m}{3} = 1/4$ (which also agrees with
   at $m = 2$, giving $t_{3,5}(2) = 1/2^2 = 1/4$). Moreover, by
  , for $n \ge 6$ only $m \in \{2, 3\}$ are realizable disconnected
  component counts for $K_5^{(3)}$-covering $3$-graphs.
- **Compiling counterexample:** `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_two`,
  `Papers.arxiv_2207_10052.one_sub_dualTuranCompDensity_three_five_two`, and
  `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_two_ne_three_fourths` in
  [Disconnected.lean](Papers/arxiv_2207_10052/Disconnected.lean) prove `dualTuranCompDensity 3 5 2 = 1 / 4`,
  `1 - dualTuranCompDensity 3 5 2 = 3 / 4`, and `dualTuranCompDensity 3 5 2 ≠ 3 / 4`.
- **Sharp amended statements:** `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_two`
  (`dualTuranCompDensity 3 5 2 = 1 / 4`),
  `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_three`
  (`dualTuranCompDensity 3 5 3 = 1`), and
  `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_two_le_of_le_three`
  (`dualTuranCompDensity 3 5 2 ≤ dualTuranCompDensity 3 5 m` for `2 ≤ m ≤ 3`) in
  [Disconnected.lean](Papers/arxiv_2207_10052/Disconnected.lean), together with
  `Papers.arxiv_2207_10052.not_exists_componentCount_and_isSubsetEdgeCover_five_of_four_le` in
  [ThreeFive.lean](Papers/arxiv_2207_10052/ThreeFive.lean).

## Source & Attribution

- **Title**: *On Tur\'an numbers for disconnected hypergraphs*
- **Author(s)**: Raffaella Mulas, Jiaxi Nie
- **Copyright**: Copyright © 2022 Raffaella Mulas, Jiaxi Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10052 (`arXiv:2207.10052v2`); DOI: https://doi.org/10.1007/s10474-023-01340-8; Acta Mathematica Hungarica (2023) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Compiled TeX source:** `Turan.tex`
- **Umbrella module:** `Papers/arxiv_2207_10052.lean` (`Papers.arxiv_2207_10052`)

## Scope

All definitions, lemmas, and theorems in Sections 1–5 of `arXiv:2207.10052v2` are formalized
directly in Lean 4 on canonical `TauCeti.UniformHypergraph` and `Hypergraph` types inside
`namespace Papers.arxiv_2207_10052` with zero `sorry`s and under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). In particular:

- De Caen's (1983) hypergraph Turán inequality and finite/asymptotic clique-complement duality are
  proved in [PaperLib/Combinatorics/Hypergraph/DeCaen.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/DeCaen.lean).
- Sidorenko's cyclic Raney hypergraph construction (Construction 4 in Section 4.2 of Sidorenko
  1995) and both upper bounds cited in Section 5 are proved directly in
  [Raney.lean](Papers/arxiv_2207_10052/Raney.lean) and [Sidorenko.lean](Papers/arxiv_2207_10052/Sidorenko.lean).
- Section 6 poses three open questions and contains no formalizable
  theorems.
- Two statement discrepancies in `arXiv:2207.10052v2` ( at
  `k = 1`, and Section 3 line 338 stating `3/4 = t_{3,5}(2)`) are recorded with compiling
  counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Prerequisite: independence number, clique-complement duality, de Caen bound | [DeCaen.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/DeCaen.lean) | `Hypergraph.indepNum`, `indepNum_eq_sum_components_induce`, `not_embeds_complete_iff_compl_indepNum_lt`, `singleTuranDensity_complete_le_one_sub_inv_choose` |
| Section 1 (`\eqref{complement-condition}`), Section 2 defs, ,  | [Defs.lean](Papers/arxiv_2207_10052/Defs.lean) | `eraseVertex`, `IsNonEdge`, `componentCount`, `IsConnected`, `IsIsolated`, `IsSubsetEdgeCover`, `dualTuranNumber`, `dualTuranDensity`, `dualTuranComp`, `dualTuranCompDensity`, `IsDisjointCompleteTwo`, `choose_add_choose_lt_of_le`, `weighted_jensen_rpow_le`, `weighted_jensen_rpow_eq_iff` |
| Section 2 (, lines 160–174): `S(H)`, realizability, `\tilde{T}`, `\tilde{t}` | [IndepSequence.lean](Papers/arxiv_2207_10052/IndepSequence.lean) | `indepSeq`, `disjointUnion`, `disjointUnionFin`, `disjointUnionPair`, `exists_split_of_indepSeq_add`, `IsAdmissibleSeq`, `exists_indepSeq_eq_of_isAdmissibleSeq`, `dualTuranSeq`, `dualTuranSeqDensity` |
| Section 2 (, lines 165–170 and 232–258) | [SequenceBounds.lean](Papers/arxiv_2207_10052/SequenceBounds.lean) | `modBlowup`, `tendsto_dualTuranSeq_singleton_div_choose`, `one_div_choose_le_dualTuranSeqDensity_singleton`, `tendsto_dualTuranSeq_sum_singleton_div_choose`, `dualTuranSeqDensity_eq_sum_rpow` |
| Section 2 (, line 172 identity) | [CompDensity.lean](Papers/arxiv_2207_10052/CompDensity.lean) | `dualTuranSeq_add_replicate_one_eq`, `tendsto_dualTuranSeq_div_choose`, `dualTuranSeqDensity_add_le_of_le`, `dualTuranSeqDensity_add_lt_of_lt`, `dualTuranSeqDensity_singleton_antitone`, `tendsto_dualTuranComp_div_choose`, `isLeast_dualTuranCompDensity` |
| Section 3: ,  | [ThreeFive.lean](Papers/arxiv_2207_10052/ThreeFive.lean) | `compl_componentCount_le_three`, `exists_two_isIsolated_compl_of_componentCount_eq_three`, `exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two`, `two_mul_choose_le_card_compl_edges_of_even`, `choose_add_choose_le_card_compl_edges_of_odd`, `dualTuranComp_three_five_two_even`, `dualTuranComp_three_five_two_odd`, `dualTuranComp_three_five_three` |
| Section 4: , , line 120 corollary | [Connected.lean](Papers/arxiv_2207_10052/Connected.lean) | `compl_not_isIsolated_of_card_edges_eq_singleTuranNumber`, `not_isIsolated_of_card_edges_eq_dualTuranNumber`, `componentCount_le_of_card_edges_eq_dualTuranNumber`, `le_div_of_dualTuranNumber_eq_dualTuranComp`, `dualTuranNumber_eq_dualTuranComp_one`, `dualTuranDensity_eq_dualTuranCompDensity_one` |
| Section 5 (lines 378, 399–405): discrete Raney shifts and cyclic Raney hypergraph | [Raney.lean](Papers/arxiv_2207_10052/Raney.lean) | `exists_forall_sum_filter_pos_of_pos_sum`, `IsRaneyComposition`, `existsUnique_shift_isRaneyComposition`, `cyclicRaneyHypergraph`, `isSubsetEdgeCover_cyclicRaneyHypergraph`, `indepNum_cyclicRaneyHypergraph`, `isConnected_cyclicRaneyHypergraph` |
| Section 5 (lines 378, 399–405): Sidorenko edge counts and upper bounds | [Sidorenko.lean](Papers/arxiv_2207_10052/Sidorenko.lean) | `compositions`, `raneyCompositions`, `card_edges_cyclicRaneyHypergraph_periodic`, `card_edges_cyclicRaneyHypergraph_balanced_le`, `dualTuranComp_one_le_mul_choose`, `exists_isConnected_indepNum_eq_eventually_card_le_sq` |
| Section 5: , line 338 densities, `\eqref{equation:general}`, ,  | [Disconnected.lean](Papers/arxiv_2207_10052/Disconnected.lean) | `dualTuranComp_lt_le_of_dvd`, `dualTuranComp_not_better_counterexample_k_one`, `dualTuranCompDensity_three_five_two`, `dualTuranCompDensity_three_five_three`, `inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq`, `dualTuranSeqDensity_replicate_two_lt_add_replicate_one`, `dualTuranSeqDensity_three_add_replicate_two_lt_add_replicate_one`, `dualTuranCompDensity_three_two_mul_add_one`, `dualTuranCompDensity_three_two_mul_add_two` |

## Verification

```bash
lake build PaperLib.Combinatorics.Hypergraph.DeCaen
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2207_10052'
```
