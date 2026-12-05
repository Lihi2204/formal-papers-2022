# The Complexity of the Co-Occurrence Problem (`arXiv:2206.10383`)

Lean 4 (`v4.36.0`) formalization of **Philip Bille, Inge Li Gørtz, and Tord Stordalen**,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`), proving every compiled
definition, combinatorial property, data structure, preprocessing algorithm, space lower bound,
time–space tradeoff reduction, and cell-probe query-time lower bound unconditionally under standard
Lean axioms (with a verified sharp repair of the single-pass working-space sub-claim in Theorem 1(a)
and Appendix A; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The Complexity of the Co-Occurrence Problem*
- **Author(s)**: Philip Bille, Inge Li Gørtz, Tord Stordalen
- **Copyright**: Copyright © 2022 Philip Bille, Inge Li Gørtz, Tord Stordalen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10383 (`arXiv:2206.10383v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Conditional conjecture axioms**: None (`0`).
- **Unfinished proofs (`sorry` / `admit` / `native_decide`)**: None (`0`).

In particular, all cited algorithmic and lower-bound prerequisites—Carter–Wegman 2-universal
hashing, Willard's (1983) static Y-fast trie on FKS perfect hashing, and the Pătrașcu–Thorup
(`PT2007`) $\Omega(\log\log u)$ static predecessor cell-probe lower bound—are proved
unconditionally under standard Lean axioms.

## Module Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2206_10383` and are exported via
`Papers/arxiv_2206_10383.lean`. The formalization directly reuses upstream `Cslib` / `CslibFrontier`
and `Mathlib` definitions:

- `Cslib.DataStructure.OrderedSet.predecessor` (`CslibFrontier.DataStructure.OrderedSet.Basic`)
- `Cslib.DataStructure.Dictionary.PerfectHashing.{Table, Construction}` (`CslibFrontier.DataStructure.Dictionary.PerfectHashing`)
- `Cslib.Probability.IsTwoUniversal` (`CslibFrontier.Probability.TwoUniversal`)
- `Cslib.DataStructure.ListUpdate.moveToFront` (`CslibFrontier.DataStructure.ListUpdate.MoveToFront`)
- `Cslib.CellProbe.{Mem, ProbeTree}` (`CslibFrontier.Computability.CellProbe.Defs`)

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core objects (`IsCoOccurrence`, `IsLeftMinimal`, `IsMinimal`, `co`, `lmco`, `delta`, `nonzeroSet`, `paramD`, `minimalList`, `predIdx`, `predVal`, `runningLm`) and Section 1 example. |
| `Combinatorics.lean` | Property 1, Lemmas 1–4, Equation (1), $d^2 \le 5nq$ upper bound, $\mathrm{lmco}$-from-$\mathrm{co}$ reduction, and Appendix A `runningLm` detection criterion. |
| `DataStructure.lean` | Carter–Wegman 2-universal family, FKS X-fast / Willard Y-fast trie, and `CoOccurrenceDS` (`O(d)` words, `O(log log n)` probes for `lmco` and `co`). |
| `Preprocessing.lean` | Appendix A move-to-front scanner, 2-pass base-$\lceil\sqrt{n}\rceil$ radix sort, hybrid sort bound, and sharp repaired Theorem 1(a) (`singlePass_preprocessing_sharp`). |
| `SinglePassDisproof.lean` | Unconditional disproof of the single-pass $O(d + q)$ working-space sub-claim (`det_singlePass_space_lower_bound`, `lasVegas_singlePass_space_lower_bound`, `refute_singlePass_O_d_plus_q_space`). |
| `IncrementGadget.lean` | Lemma 5 (`incGadget`, `increment_gadget_lemma`) and Section 4.2 $\Omega(d)$ words space lower bound (`space_lower_bound_d`). |
| `SpaceNQ.lean` | Section 4.3 $\Omega(\sqrt{nq})$ bits space lower bound (`nqBlock`, `nqConcat_delta_on_universe`, `space_lower_bound_sqrt_nq`). |
| `PredecessorReduction.lean` | Theorem 2 / Appendix B cell-probe reductions from static predecessor to `lmco` and `co` (`predReductionString_spec`, `predecessor_reduction_lmco`, `predecessor_reduction_co`). |
| `CellProbeHelpers.lean` | Read-only decision trees (`ReadOnlyTree`), greedy hitting set (`exists_hitting_set`), Chernoff bound (`card_few_good_le`), and averaging/pigeonhole lemmas. |
| `CellProbeRoundElim.lean` | Recursive top/bottom colored-predecessor family `RecDB`, `RoundState`, base-case contradiction (`roundState_zero_contra`), and round-elimination step (`roundState_step`). |
| `PredecessorLowerBound.lean` | `RecDB.encodePred_spec`, unconditional Pătrașcu–Thorup $\Omega(\log\log u)$ lower bound (`predecessor_cellProbe_omega_loglog`), and Theorem 1(b) $\Omega(\log\log n)$ query bounds (`query_time_lower_bound_lmco`, `query_time_lower_bound_co`). |
| `MainResults.lean` | Packaged Theorem 1(a)–(c), Theorem 2, single-pass disproofs, and unconditional non-degenerate joint-hypothesis witnesses. |

## Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2206_10383.*`) |
| --- | --- |
| Section 1 Example (`main.tex:102-105`) | `example_co_values` |
| Theorem 1(a) (`thm:overall_results`, `main.tex:127`) | `theorem_1_a`, `CoOccurrenceDS.exists_for_string`, `singlePass_preprocessing_sharp` (see Formalization Notes) |
| Theorem 1(b) space bound (`main.tex:129`) | `theorem_1_b_space`, `space_lower_bound_d` |
| Theorem 1(b) query bound (`main.tex:129,137-140`) | `theorem_1_b_query_lmco`, `theorem_1_b_query_co`, `query_time_lower_bound_lmco`, `query_time_lower_bound_co` |
| Theorem 1(c) (`main.tex:131`) | `theorem_1_c_upper`, `paramD_sq_le`, `theorem_1_c_lower`, `space_lower_bound_sqrt_nq` |
| Theorem 2 (`thm:time_space_tradeoff`, `main.tex:138-139`) | `theorem_2_lmco`, `theorem_2_co`, `predecessor_reduction_lmco`, `predecessor_reduction_co` |
| Property 1 (`prop:minimal_match_order`, `main.tex:163-169`) | `minimal_order`, `minLeft_strictMono`, `minRight_strictMono` |
| Lemma 1 (`lem:lmm_start`, `main.tex:172-186`) | `no_leftMinimal_ending_lt_firstRight`, `isLeftMinimal_of_between_minRight` |
| Section 2.1 `lmco`/`delta` formulas (`main.tex:212-221`) | `lmco_eq_card_minimal`, `delta_eq_sum_minimal` |
| Lemma 2 (`lem:sparse_lmm_evaluation`, `main.tex:224-235`) | `lmco_eq_sum_nonzeroSet_le`, `lmco_eq_lmco_predVal`, `lmco_eq_zero_of_predVal_none` |
| Lemma 3 (`lem:minimal_match_crossing_index`, `main.tex:242-254`) | `card_minimal_containing_le`, `sum_minimal_len_le` |
| Section 2.2 $d = O(\sqrt{nq})$ (`main.tex:255-266`) | `sum_nonzeroSet_le`, `paramD_mul_succ_le`, `paramD_sq_le`, `candLengths_card_sq_le` |
| Lemma 4 & Equation (1) (`lem:coocc_eval_lmm`, `eq:lmm_sum_rewrite`, `main.tex:271-294`) | `co_eq_sum_lmco_sub`, `sum_lmco_eq_pred_formula`, `co_eq_pred_formula` |
| Section 4 `lmco`-from-`co` reduction (`main.tex:299-304`) | `co_sub_co_eq_lmco_sub`, `lmco_eq_co_sub_add_indicator` |
| Lemma 5 (`lem:increment_gadget`, `main.tex:314-346`) | `increment_gadget_lemma`, `incStringPad_delta_and_paramD` |
| Section 4.2 $\Omega(d)$ space (`main.tex:348-359`) | `spaceDString`, `space_lower_bound_d` |
| Section 4.3 $\Omega(\sqrt{nq})$ bits (`main.tex:361-422`) | `nqBlock`, `nqConcat_delta_on_universe`, `space_lower_bound_sqrt_nq` |
| Appendix A preprocessing (`app:preprocessing`, `main.tex:427-446`) | `mtfRun_lm_eq_runningLm`, `radixSort2Pass_sorted`, `hybridSort_time_space_bound`, `singlePass_preprocessing_sharp` |
| Appendix B predecessor reduction (`app:lower_bound_on_time`, `main.tex:447-459`) | `predReductionString_spec`, `predecessor_reduction_lmco`, `predecessor_reduction_co` |
| Cited Pătrașcu–Thorup `[PT2007]` predecessor bound (`main.tex:137`) | `predecessor_cellProbe_lower_bound_of_bound`, `predecessor_cellProbe_omega_loglog` |

## Formalization Notes

### Single-Pass Working Space in Theorem 1(a) and Appendix A

In Theorem 1(a) (`main.tex:127`) and Appendix A (`main.tex:436-443`) of `arXiv:2206.10383`, the
preprocessing algorithm maintains a dictionary `D` storing nonzero entries of $\delta$ during a
single left-to-right pass over $S$, and states that the dictionary uses $O(d)$ space—hence
$O(d + q)$ working space overall in addition to the input.

During formalization, we observed that intermediate entries of `D` that cancel back to zero later in
the pass can accumulate before cancellation. Specifically, for every integer $M \ge 5$, there is a
family of $2^{M-2}$ strings $S(x, x)$ of length $n = 8 M (M - 2)$ over $Q = \{A, B\}$ ($q = 2$)
whose final difference sequence telescopes to $d = 5$, yet any two distinct prefixes $S_1(x)$ and
$S_1(y)$ are distinguished on both `lmco` and `co` when followed by the suffix $S_2(x)$. By a
one-way communication / pigeonhole argument (and Yao's principle for randomized Las Vegas
algorithms), every single-pass preprocessing algorithm computing `lmco` or `co` requires
$\Omega(\sqrt{n})$ working bits on some input with $d = 5$ and $q = 2$, even though $O((d + q) \log n) = O(\log n)$.

- **Verified disproofs** (unconditional under standard Lean axioms in `SinglePassDisproof.lean`):
  - `Papers.arxiv_2206_10383.det_singlePass_space_lower_bound`
  - `Papers.arxiv_2206_10383.lasVegas_singlePass_space_lower_bound`
  - `Papers.arxiv_2206_10383.refute_singlePass_O_d_plus_q_space`
- **Sharp repair** (in `Preprocessing.lean` and `MainResults.lean`):
  - `Papers.arxiv_2206_10383.singlePass_preprocessing_sharp` and
    `Papers.arxiv_2206_10383.theorem_1_a` retain all other claims of Theorem 1(a) unchanged:
    single-pass scan in expected $O(n)$ time, $O(d)$ final data-structure words, and
    $O(\log\log n)$ query time for both `lmco` and `co`, with sharp peak single-pass working space
    $O(d_{\mathrm{cand}} + q) \subseteq O(\sqrt{nq})$, where $d_{\mathrm{cand}} = |\mathrm{candLengths}(S, Q)|$
    counts distinct candidate lengths encountered during the pass (`candLengths_card_sq_le`:
    $d_{\mathrm{cand}}^2 \le 5 n q$).
