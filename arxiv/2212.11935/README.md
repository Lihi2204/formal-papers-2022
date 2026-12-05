# GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates and Analysis

Lean 4 formalization of the data structures, algebraic thresholds, operational invariants,
amortized complexity guarantees, cache-friendly open-addressing hashing analysis, power-of-two LIFO
memory pool, and false-sharing elimination results in Sections 3–5 of *GraphTango: A Hybrid
Representation Format for Efficient Streaming Graph Updates and Analysis* (`arXiv:2212.11935`).

## Source & Attribution

- **Title**: *GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates and Analysis*
- **Author(s)**: Alif Ahmed, Farzana Ahmed Siddique, Kevin Skadron
- **Copyright**: Copyright © 2022 Alif Ahmed, Farzana Ahmed Siddique, Kevin Skadron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11935 (`arXiv:2212.11935`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`main.tex`, `arXiv:2212.11935`) is a streaming-graph
data-structures paper containing no numbered `theorem`/`lemma` LaTeX environments. All mathematical
definitions, equations, data-structure invariants, operational correctness properties, amortized
`O(1)` resizing guarantees, cache-friendly two-level open-addressing probe and uniform-hashing
bounds, memory-pool safety/LIFO theorems, and false-sharing characterizations in Sections 3–5
(`main.tex:265-465`) are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2212_11935`.

Section 6 (`main.tex:474-910`) reports empirical hardware performance benchmarks (AMD Ryzen 9 3900x,
SAGA-Bench workloads, DZiG and RisGraph runtime breakdowns) and is outside the scope of formal
mathematical proof.

## Module Overview & Source Correspondence

| Source (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §3 `TH₀` inline threshold (`main.tex:272-275`), §5.4 `TH₁` Eq. (1) (`main.tex:457-463`), §3 `Type1`/`Type2`/`Type3` (`main.tex:270-290`), §5.3 false-sharing elimination (`main.tex:452`) | `Papers.arxiv_2212_11935.Thresholds` | `thresholdTH0`, `thresholdTH0_fits_cacheLine`, `thresholdTH0_maximal`, `thresholdTH0_unweighted_64`, `thresholdTH0_weighted_64`, `strictNextPow2`, `thresholdTH1`, `thresholdTH1_bounds`, `thresholdTH1_unweighted_64`, `thresholdTH1_weighted_64`, `VertexType`, `vertexTypeOf`, `vertexTypeOf_trichotomy`, `no_false_sharing_iff_dvd`, `paper_partition_no_false_sharing`, `paper_thresholds_witness` |
| §5.1 Two-level probe `h(key,i)` (`main.tex:388-396`), cache-line footprint `⌈d/N⌉`, double hashing + linear probing, shift/mask identities, uniform-hashing bounds `1/(1-α)=2` & `(1/α)ln(1/(1-α))<1.39` at `α ≤ 1/2` (`main.tex:401`) | `Papers.arxiv_2212_11935.CacheFriendlyHash` | `cacheFriendlyProbe`, `cacheFriendlyProbe_same_cacheLine`, `cacheFriendlyPerm`, `bijective_cacheFriendlyProbe`, `touchedCacheLines`, `card_touchedCacheLines_eq`, `card_touchedCacheLines_eq_one`, `linearOffsetPerm`, `graphTangoPerm`, `pow_two_div_mod_bitwise`, `unsuccessful_expected_probes_le`, `unsuccessful_expected_probes_half_load`, `unsuccessful_expected_probes_table_half_load`, `successfulProbeBound`, `successfulProbeBound_half_bounds`, `successful_expected_probes_le_log`, `successful_expected_probes_half_load_lt`, `paper_cache_friendly_probe_witness` |
| §5.1 Open-addressing table with `.empty`/`.deleted` tombstones, first-tombstone reuse, rehash (`main.tex:398`) | `Papers.arxiv_2212_11935.OpenAddrTable` | `Slot`, `OpenAddrTable`, `OpenAddrTable.WF`, `OpenAddrTable.lookup`, `OpenAddrTable.insert`, `OpenAddrTable.delete`, `OpenAddrTable.rehash`, `OpenAddrTable.lookup_eq_some_iff`, `OpenAddrTable.wf_insert`, `OpenAddrTable.lookup_insert`, `OpenAddrTable.wf_delete`, `OpenAddrTable.lookup_delete`, `OpenAddrTable.rehash_spec`, `OpenAddrTable.paper_openAddrTable_witness` |
| §4.1–4.2 Preemptive doubling, quarter-load halving, compaction, Type3 rehashing amortized `O(1)` (`main.tex:346-358`, Table 1) | `Papers.arxiv_2212_11935.AmortizedResizing` | `ResizeOp`, `degreeSpec`, `ResizeState`, `resizeStep`, `ResizeInv`, `resizeInv_load_factor_and_space`, `resizePotential`, `resizeImpl`, `resizeImpl_amortized`, `resizeImpl_client_totalCost_le`, `paper_amortized_resizing_witness` |
| §5.2 Thread-local power-of-two LIFO memory pool, `max(4MB, newSz)` page-aligned block splitting (`main.tex:420-445`) | `Papers.arxiv_2212_11935.MemoryPool` | `sizeClass`, `chunkSize`, `le_chunkSize`, `chunkSize_lt_two_mul`, `blockBytes`, `numSplitChunks`, `numSplitChunks_mul_eq_blockBytes`, `Chunk`, `Chunk.Disjoint`, `MemoryPool`, `MemoryPool.alloc`, `MemoryPool.dealloc`, `MemoryPool.WF`, `MemoryPool.alloc_wf`, `MemoryPool.dealloc_wf`, `MemoryPool.alloc_after_dealloc_lifo`, `MemoryPool.paper_memoryPool_witness` |
| §3–4 Per-vertex three-tier `VertexStorage`, `O(1)` swap-with-last compaction, Type3 adjacency-list/hash-table sync, Table 1 transitions (`main.tex:272-358`) | `Papers.arxiv_2212_11935.VertexStorage` | `HybridConfig`, `paperUnweightedConfig`, `paperWeightedConfig`, `EdgeEntry`, `swapRemoveAt`, `swapRemoveAt_spec`, `buildIndexTable`, `buildIndexTable_spec`, `VertexStorage`, `VertexStorage.HashSync`, `VertexStorage.WF`, `VertexStorage.WF.vertexType_eq`, `VertexStorage.WF.type3_half_load`, `VertexStorage.insertEdge`, `VertexStorage.deleteEdge`, `VertexStorage.wf_insertEdge`, `VertexStorage.lookupEdge_insertEdge`, `VertexStorage.wf_deleteEdge`, `VertexStorage.lookupEdge_deleteEdge` |
| §3–4 Multi-vertex `HybridGraph`, `StateTransitionImpl` refinement, hash-free contiguous traversal (`main.tex:268-290, 360-361`) | `Papers.arxiv_2212_11935.HybridGraph` | `GraphState`, `GraphOp`, `graphOutDeg`, `graphNeighbors`, `graphStep`, `graphSpec`, `HybridGraph`, `HybridGraph.Rep`, `HybridGraph.traverse_spec`, `HybridGraph.impl`, `paper_hybridGraph_lifecycle_witness` |

## Upstream Libraries Reused

- **`CslibFrontier.DataStructure.Dictionary.DoubleHashing`**: `Cslib.DataStructure.Dictionary.DoubleHashing.oddStridePerm` is instantiated directly inside `graphTangoPerm` to build GraphTango's cache-line double-hashing outer permutation `h₁`.
- **`CslibFrontier.DataStructure.Dictionary.UniformProbing`**: `Cslib.DataStructure.Dictionary.UniformProbing.expectedProbes_eq_of_perm`, `Cslib.DataStructure.Dictionary.UniformProbing.expectedProbes_eq_div_sub`, and `Cslib.DataStructure.Dictionary.UniformProbing.unsuccessfulProbes` back the uniform-hashing expected probe theorems (`unsuccessful_expected_probes_le`, `successful_expected_probes_le_log`, `successful_expected_probes_half_load_lt`).
- **`CslibFrontier.DataStructure.StateTransition.Impl` & `CslibFrontier.DataStructure.StateTransition.Amortized`**: `Cslib.DataStructure.StateTransitionSpec.ofFn`, `Cslib.DataStructure.StateTransitionImpl.ofFn`, `Cslib.DataStructure.Amortized`, and `Cslib.DataStructure.Amortized.client_totalCost_le` back both the amortized `O(1)` resizing certificate (`resizeImpl`, `resizeImpl_amortized`, `resizeImpl_client_totalCost_le`) and the full multi-vertex `HybridGraph` refinement (`HybridGraph.impl`).
- **`Mathlib`**: real logarithm concavity/bounds (`Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Analysis.Convex.SpecificFunctions.Basic`), `Nat.clog`, finite-set cardinality, `Equiv.Perm`, and `ENNReal` probability sums.

## Modeling & Operational Notes

- **Strict degree-to-type classification vs. quarter-load halving hysteresis (`main.tex:272-290, 329-339, 357`)**: Section 3 classifies every vertex strictly by out-degree (`Type1`: `deg ≤ TH₀`, `Type2`: `TH₀ < deg ≤ TH₁`, `Type3`: `deg > TH₁`), Table 1(b) records `Type3 → Type2` at `deg = TH₁` and `Type2 → Type1` at `deg = TH₀`, and Section 4.2 specifies halving capacity at `deg = cap / 4` to obtain amortized `O(1)` resizing. Both properties are formalized cleanly: `VertexStorage.lean` / `HybridGraph.lean` maintain the exact degree-to-type classification and Table 1 transitions on every operation, while `AmortizedResizing.lean` proves the exact potential-function amortized `O(1)` certificate (`1 + 2 * rCost`) for capacity doubling (including preemptive doubling before duplicate search) and quarter-load halving with rehashing.
- **Strict next power of two (`main.tex:318`)**: On a `Type1 → Type2` promotion at `deg = TH₀`, the incoming edge brings the degree to `TH₀ + 1`, so `strictNextPow2 TH₀ = 2 ^ Nat.clog 2 (TH₀ + 1)` ensures `TH₀ < strictNextPow2 TH₀` (yielding `8` for `TH₀ = 7` and `4` for `TH₀ = 3`).
- **Tombstone-clearing rehash (`main.tex:398`)**: Under arbitrary mixed sequences of insertions and deletions at fixed capacity, tombstones can accumulate and exhaust `.empty` slots; `VertexStorage.insertEdge` and `VertexStorage.deleteEdge` proactively trigger `OpenAddrTable.rehash` whenever fewer than `2` `.empty` slots remain, preserving the open-addressing probe-chain termination invariant (`HashSync.ht_room`) unconditionally.
