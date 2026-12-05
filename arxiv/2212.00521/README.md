# Unexpected Scaling in Path Copying Trees (`arXiv:2212.00521`)

Lean 4 (`v4.36.0`) formalization of the concurrent universal construction, path-copying cache
reuse mechanism, and analytical `Ω(log N)` scaling model from *Unexpected Scaling in Path Copying
Trees* (`arXiv:2212.00521`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Unexpected Scaling in Path Copying Trees*
- **Author(s)**: Ilya Kokorin, Alexander Fedorov, Trevor Brown, Vitaly Aksenov
- **Copyright**: Copyright © 2022 Ilya Kokorin, Alexander Fedorov, Trevor Brown, Vitaly Aksenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00521 (`arXiv:2212.00521`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, concurrent-object correctness and progress
claims, path-copying BST caching analyses, probabilistic cache-miss calculations, round-robin
retry counts, and asymptotic `Ω(log N)` speedup bounds appearing in Sections 1–3 and Appendix A of
`main.tex`. Section 4 (`main.tex:406-521`) and Appendix B
(`main.tex:603-646`) present empirical Java treap benchmarks on multicore processors and contain
no mathematical theorems.

## Modules

- `Papers/arxiv_2212_00521.lean` — Top-level public re-export umbrella.
- `Papers/arxiv_2212_00521/UniversalConstruction.lean` — Section 2 (`main.tex:242-311`):
  `Read/CAS` universal construction for persistent data structures (`persistentUCSystem`), built
  on `Cslib.Distributed.ConcurrentObjects.ProgressSystem` and `IsLinearizable`.
- `Papers/arxiv_2212_00521/PathCopyingBST.lean` — Section 3 (`main.tex:313-381`) and Appendix A
  (`main.tex:529-594`): address-tagged persistent BST (`AddrBST`), sequential vs. concurrent
  uncached-load example (`7` vs. `5`), and height-`h` persistent external binary trees (`ExtTree`)
  with exact path-copying cache-miss characterization.
- `Papers/arxiv_2212_00521/ExpectedModifiedNodes.lean` — Section 3.1 (`main.tex:401-402`) and
  Appendix A (`main.tex:581-594`): arithmetico-geometric series evaluation
  `∑_{k=1}^h k / 2^k ≤ ∑_{k=1}^∞ k / 2^k = 2`, exact uniform probability distribution and
  expectation (`< 2`) of modified nodes on a random root-to-leaf path, and the expected retry cost
  bound `2R + log₂ N - 2`.
- `Papers/arxiv_2212_00521/ScalingModel.lean` — Section 3.1 (`main.tex:383-404`) and Appendix A
  (`main.tex:526-602`): synchronous round-robin retry counts, exact speedup formula, quantitative
  and asymptotic `Ω(log N)` scaling theorems, large-`P` limit, matching `O(log N)` upper bound,
  hypothesis sharpness, and end-to-end integration with `ExtTree.pathCopy`.

## Main Results

| Source location (`main.tex`) | Mathematical claim | Lean declaration(s) (`Papers.arxiv_2212_00521`) |
| :--- | :--- | :--- |
| §2 (`L255-271`) | Persistent `Read/CAS` UC is lock-free and obstruction-free | `persistentUC_isLockFree`, `persistentUC_isObstructionFree` |
| §2 (`L266-268, L282-284`) | Read-only queries execute on immutable versions and complete in 3 steps | `persistentUC_readOnly_completes_in_three_steps` |
| §2 (`L268, L271`) | Persistent `Read/CAS` UC is linearizable w.r.t. `ucSeqSpec` | `persistentUC_isLinearizable` |
| §2 (`L270, L288-289, L307`) | Failed `CAS` witnesses an intervening successful modifying `CAS`; not wait-free; 2-process `insert(2)`/`remove(5)` trace | `persistentUC_cas_fail_witnesses_intervening_cas`, `persistentUC_not_isWaitFree`, `setContention_example_reachable` |
| §3 (`L318-377`, Fig. `tree-new`) | Path-copying BST preserves BST invariant and structural sharing; sequential `insert 5` then `insert 75` incurs `7` uncached loads vs. `5` serialized concurrent uncached loads | `AddrBST.pathCopyInsert_isBST`, `AddrBST.pathCopyInsert_shares_right`, `example_sequential_uncached_loads`, `example_concurrent_uncached_loads` |
| App. A (`L572-594`, Fig. `modified-levels-pic`) | Exact cache-miss counts along `x` after one concurrent `ExtTree.pathCopy` along `y` (`commonPrefixLen x y + 1` full, `min (commonPrefixLen x y + 1) h` internal) | `ExtTree.uncachedLoads_pathCopy_full`, `ExtTree.uncachedLoads_pathCopy_internal` |
| App. A (`L583-592`) | Modified-node probabilities `1 / 2^k`, series `∑_{k=1}^h k / 2^k ≤ ∑_{k=1}^∞ k / 2^k = 2`, and exact expected modified node counts (`< 2`) | `prob_fullModified_eq`, `prob_internalModified_eq`, `finite_arith_geom_sum`, `tsum_arith_geom_eq_two`, `finite_arith_geom_sum_le_tsum`, `expected_fullModified_lt_two`, `expected_internalModified_lt_two` |
| §3.1 (`L402`), App. A (`L594`) | Expected subsequent-retry fetch cost is at most `2R + h - 2` | `expected_pathCopy_retry_cost_eq`, `expected_pathCopy_retry_cost_le` |
| App. A (`L550-568`, Figs. `p-failures-1-succes-pic`, `retries-diagram-pic`) | Round-robin schedule: `P - 1` failures per round; first `P - 1` ops have `< P - 1` retries, all subsequent ops have exactly `P - 1` unsuccessful retries + `1` successful try | `rr_failures_per_round`, `rr_winner_prior_failures`, `rr_steady_state_retries` |
| §3.1 (`L403`), App. A (`L601`) | Exact speedup simplification and quantitative / asymptotic `Ω(log N)` speedup under `M = O(N^{1 - ε})`, `R = Ω(log N)`, `P = Ω(min(R, log N))` | `speedup_eq_modelSpeedup`, `highLevelSpeedup_lower_bound`, `highLevelSpeedup_isOmega_log`, `modelSpeedup_lower_bound`, `modelSpeedup_isOmega_log` |
| §3.1 (`L403`), App. A (`L601`) | Large-`P` limit connecting Appendix A to Section 3.1, monotonicity in `P`, matching `O(log N)` upper bound, hypothesis sharpness, and end-to-end `ExtTree` speedup bound | `modelSpeedup_tendsto_highLevelSpeedup`, `modelSpeedup_mono_P`, `modelSpeedup_le_P`, `highLevelSpeedup_le_half_log`, `highLevelSpeedup_le_of_bounded_R`, `highLevelSpeedup_le_one_of_full_cache`, `end_to_end_pathCopy_speedup_lower_bound` |

## Formalization Notes

1. **Boundary probability term in the expected modified-node sum (`main.tex:583-592`)**:
   In Appendix A (`main.tex:583-590`), the paper lists probabilities `1 / 2^k` for `1 ≤ k ≤ log₂ N`
   and estimates the expectation by `∑_{k=1}^{log₂ N} k / 2^k ≤ ∑_{k=1}^∞ k / 2^k = 2`. In a
   perfect external binary tree of height `h = log₂ N` (`2^h` leaves), the sum of `1 / 2^k` over
   `1 ≤ k ≤ h` equals `1 - 1 / 2^h`; the remaining probability mass `1 / 2^h` corresponds to the
   event that the concurrent operation modifies the exact same leaf (`y = x`). Including this
   exact boundary term gives `E[fullModified] = 2 - 1 / 2^h < 2` (for all `h + 1` nodes root to
   leaf, where `k = h + 1` occurs with probability `1 / 2^h`) and
   `E[internalModified] = 2 - 1 / 2^(h - 1) < 2` (for the `h` internal routing nodes, where `k = h`
   occurs for both `x` and its sibling with combined probability `1 / 2^(h - 1)`). Thus the
   paper's upper bound `≤ 2` and the resulting expected retry cost bound `≤ 2R + log₂ N - 2` hold
   strictly in both models, and we formalize both the exact expectations and the displayed
   arithmetico-geometric series inequality.
2. **Domain conventions**:
   Logarithms in the binary-tree height model are taken in base `2` (`Real.logb 2`). To avoid
   degenerate or negative path-length terms, the quantitative bounds take `N ≥ 4` (so `log₂ N ≥ 2`
   and `log₂ N - 2 ≥ 0`), `M ≥ 1` (so `log₂ M ≥ 0`), `R ≥ 1` (uncached RAM fetch is at least as
   expensive as a cache hit), `P ≥ 1`, and `T > 0`. Lock-freedom (`persistentUC_isLockFree`) is
   proved over any finite process type `[Finite P]`, matching the standard `Cslib` progress model.
3. **Empirical sections**:
   Section 4 (`main.tex:406-521`) and Appendix B (`main.tex:603-646`) report experimental throughput
   and speedup measurements of a Java treap implementation on three multicore servers and are
   outside formal proof scope.
