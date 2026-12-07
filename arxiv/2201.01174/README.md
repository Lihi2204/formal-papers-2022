# Binary Fuse Filters: Fast and Smaller Than Xor Filters (`arXiv:2201.01174`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, construction algorithm,
soundness and probabilistic guarantees, information-theoretic space lower bound, and sizing
asymptotics of **3-wise and 4-wise binary fuse filters** from Thomas Mueller Graf and Daniel
Lemire, *Binary Fuse Filters: Fast and Smaller Than Xor Filters* (`arXiv:2201.01174`).

## Source & Attribution

- **Title**: *Binary Fuse Filters: Fast and Smaller Than Xor Filters*
- **Author(s)**: Thomas Mueller Graf, Daniel Lemire
- **Copyright**: Copyright © 2022 Thomas Mueller Graf, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01174 (`arXiv:2201.01174v1`); DOI: https://doi.org/10.1145/3510449
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, invariants, probabilistic and information-theoretic guarantees, Table 1
sizing formulas, asymptotic limits, and theoretical space comparisons in Sections 1–3 (and the
64-bit pre-hashing analysis in Section 4) of `main.tex` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The empirical C++ benchmark measurements on Intel Skylake and AMD EPYC Rome hardware in Section 4
and Appendix A (timings, cache behavior, and simulation-estimated failure probabilities) are
experimental system measurements rather than mathematical theorems and are outside the scope of
formal proof.

## Module Overview

- [`Papers/arxiv_2201_01174.lean`](Papers/arxiv_2201_01174/): thin public umbrella re-exporting
  all modules under `namespace Papers.arxiv_2201_01174`.
- [`Papers/arxiv_2201_01174/Defs.lean`](Papers/arxiv_2201_01174/Defs.lean): segmented power-of-two array configurations
  (`FuseConfig`), consecutive-segment `r`-wise hash functions (`FuseHash`) with automatic location
  distinctness, window locality, and reduction to xor filters when `segmentCount = arity`,
  filter structure (`BinaryFuseFilter`), counter-and-XOR-mask sets (`XorSetSlot`), and hypergraph
  incidence / peeling-order / 2-core predicates (`incidentSet`, `IsPeelingOrder`, `IsTwoCore`,
  `IsPeelable`).
- [`Papers/arxiv_2201_01174/Construction.lean`](Papers/arxiv_2201_01174/Construction.lean): Algorithm 1, linear-time bucket partial sort by starting segment
  (`sortByStartSegment`), computable terminating peeling (`peelLoop`, `peel`) with linear step
  bound (`peelSteps_le`), exact characterization of peeling success via empty 2-cores and peeling
  orders (`peel_succeeds_iff`), bit-for-bit equivalence with the counter-and-XOR-mask
  implementation (`peelWithXorSlots_eq_peel`), reverse back-substitution (`assignStep`,
  `assignTable`, `buildFilter`), and zero-false-negative soundness (`buildFilter_no_false_negatives`,
  `buildFilter_three_wise_sound`, `buildFilter_four_wise_sound`).
- [`Papers/arxiv_2201_01174/Probability.lean`](Papers/arxiv_2201_01174/Probability.lean): `𝔽₂^k`-linearity of the
  fingerprint table (`assignCoeff`, `assignTable_eq_fold_assignCoeff`), key-restriction
  independence (`assignTable_eq_of_eqOn`), exact false-positive probability `1 / 2 ^ k` under
  uniform fingerprints (`falsePositive_prob_uniform`) and conditional-uniformity generalization
  (`falsePositive_prob_of_cond_le`), Carter–Wegman 2-universal collision and 64-bit pre-hashing
  bounds (`twoUniversal_bitVec_collision_le`, `prehash64_collision_le`,
  `prehash64_total_falsePositive_le`), exact expected retry count `1 / p` (`expectedTrials_eq_inv`),
  information-theoretic space lower bound `n * log₂(1 / ε) ≤ M` (`staticFilter_card_lower_bound`,
  `staticFilter_bits_lower_bound`), and static bridge to
  `Cslib.DataStructure.ApproximateMembership` (`staticTranscript_noFalseNegatives`,
  `staticTranscript_falsePositiveAt_prob`).
- [`Papers/arxiv_2201_01174/Parameters.lean`](Papers/arxiv_2201_01174/Parameters.lean): Table 1
  capacity and segment-length formulas (`initialCapacity3`, `initialCapacity4`, `segmentLength3`,
  `segmentLength4`, `roundUpSegments`, `fuseConfig3`, `fuseConfig4`), lower bounds and large-`n`
  simplifications, power-law segment-length envelopes, asymptotic space ratios converging to
  `1.125` (3-wise) and `1.075` (4-wise), divergence of segment counts (Figure 2), and theoretical
  space comparisons against xor+, xor, and Bloom filters (`fuse4_lt_xorPlus`,
  `space_overhead_ordering`, `eightBit_asymptotic_bits_per_key`).
- [`Papers/arxiv_2201_01174/Witnesses.lean`](Papers/arxiv_2201_01174/Witnesses.lean): unconditional non-degenerate
  intended-domain witnesses for 3-wise and 4-wise cascading peeling (`witness3_peelable_and_sound`,
  `witness4_peelable_and_sound`), a 4-key distinct-triple 2-core sharpness witness
  (`witness3_twoCore_unpeelable`), and a linear 2-universal hash sharpness witness
  (`witness_twoUniversal_linearHash_fp_one`).

## Correspondence to `main.tex`

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2201_01174` |
| :--- | :--- |
| Information-theoretic lower bound `log₂(1/ε)` bits/key (§1 L125, §2 L151, L176) | `staticFilter_card_lower_bound`, `staticFilter_bits_lower_bound` |
| Universal hashing collision bound `≤ 1/2^k` (§2 L176) | `twoUniversal_bitVec_collision_le` |
| Consecutive power-of-two segment hashing, distinctness, locality & xor-filter reduction (§3 L239–249, L290, L312–313) | `FuseConfig`, `FuseHash`, `FuseHash.loc_injective`, `FuseHash.loc_mem_window`, `FuseHash.loc_dist_lt`, `FuseHash.loc_val_of_segmentCount_eq_arity` |
| Counter + XOR-mask set representation and singleton recovery (§3 L292–295) | `XorSetSlot`, `XorSetSlot.represents_add`, `XorSetSlot.represents_remove`, `XorSetSlot.eq_singleton_mask_of_represents`, `peelWithXorSlots_eq_peel` |
| Peeling order, injective primary assignment & 2-core characterization (§3 L216–225, Alg. 1 L315–326) | `IsPeelingOrder`, `IsPeelingOrder.primary_nodup`, `IsTwoCore`, `IsPeelable`, `peel_succeeds_iff`, `peelSteps_le` |
| Partial sort by starting segment (§3 L284, Alg. 1 L314) | `sortByStartSegment`, `sortByStartSegment_perm`, `sortByStartSegment_sorted` |
| Algorithm 1 back-substitution, zero wasted slots & zero false negatives for `r`-wise, 3-wise, 4-wise filters (§3 L187, L230–233, L248, Alg. 1 L304–336) | `assignStep`, `assignTable`, `buildFilter`, `assignTable_zero_of_notMem`, `buildFilter_isSome_iff`, `buildFilter_no_false_negatives`, `buildFilter_three_wise_sound`, `buildFilter_four_wise_sound` |
| Exact false-positive probability `ε = 1 / 2^k` (§2 L176, §3 L212, L308) | `assignTable_eq_fold_assignCoeff`, `falsePositive_prob_uniform`, `falsePositive_prob_of_cond_le`, `staticTranscript_falsePositiveAt_prob` |
| Expected number of retry trials at `90%` and `> 99%` success rates (§3 L229, L341) | `expectedTrials_eq_inv`, `expectedTrials_le_of_success_ge_nine_tenths`, `expectedTrials_lt_of_failure_lt_one_percent` |
| Table 1 array & segment sizing, rounding up, and asymptotic limits `1.125` / `1.075` (§3 L339–361, Fig. 2 L298–301) | `initialCapacity3`, `initialCapacity4`, `segmentLength3`, `segmentLength4`, `fuseConfig3`, `fuseConfig4`, `initialCapacity3_ge_floor`, `initialCapacity4_ge_floor`, `segmentLength3_bounds`, `segmentLength4_bounds`, `tendsto_arrayLength3_div`, `tendsto_arrayLength4_div`, `tendsto_segmentCount3_atTop`, `tendsto_segmentCount4_atTop` |
| Theoretical space comparisons (`4`-wise fuse vs. xor+, `3`-wise fuse, xor, Bloom; 8-bit numbers; §1 L128–143, §3 L254–256, §4 L464) | `fuse4_lt_xorPlus`, `space_overhead_ordering`, `eightBit_asymptotic_bits_per_key` |
| 64-bit pre-hashing collision contribution `|S| / 2^64` (§4 L437) | `prehash64_collision_le`, `prehash64_total_falsePositive_le` |

## Upstream Libraries Reused

- **`Mathlib`**: `Mathlib.Data.LawfulXor.Basic` (`LawfulXor`), `Mathlib.Data.FinEnum`
  (`FinEnum (BitVec k)`, `FinEnum.card_bitVec`), `Mathlib.Data.Finset.Fold`,
  `Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb`),
  `Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Probability.PMF` (`uniformOfFintype`),
  `CslibFrontier.Probability.UniversalHash` (`Cslib.Probability.IsTwoUniversal`,
  `Cslib.Probability.IsTwoUniversal.collision_with_set_le`),
  `CslibFrontier.Probability.BitString.LinearHash` (`Cslib.BitString.LinearHash.hash`,
  `Cslib.BitString.LinearHash.isTwoUniversal`),
  `CslibFrontier.Foundations.Data.BitString.BitVec` (`Cslib.BitString.equivBitVec`),
  `CslibFrontier.DataStructure.ApproximateMembership.Spec` (`Op`, `Label`, `NoFalseNegatives`,
  `FalsePositiveAt`).

## Formalization Notes

1. **Universal hashing vs. conditional uniformity for XOR-aggregated queries (`main.tex`, line 176, `arXiv:2201.01174`):**
   Section 2 notes informally that drawing the fingerprint function `F` from a Carter–Wegman
   universal family bounds the collision probability between two distinct keys by `1 / 2 ^ k`
   (formalized directly in `Papers.arxiv_2201_01174.twoUniversal_bitVec_collision_le`). Because
   xor and binary fuse filter queries compare `F(x)` against an XOR sum of fingerprints of a subset
   of `S` (which may be empty, yielding `0`, or contain multiple keys), bare 2-universality alone
   does not force `Pr[eval(x) = F(x)] ≤ 1 / 2 ^ k`: the compiling witness
   `Papers.arxiv_2201_01174.witness_twoUniversal_linearHash_fp_one` exhibits a genuine
   2-universal linear hash family (`Cslib.BitString.LinearHash.isTwoUniversal`) on a peelable
   3-wise filter whose false-positive probability at the absent key `0#8` is `1`. The formal
   false-positive guarantees are therefore stated for uniformly random fingerprint functions
   (`falsePositive_prob_uniform`, giving exact probability `1 / 2 ^ k`) and more generally for any
   fingerprint distribution whose value at `x` is conditionally bounded given `F|_S`
   (`falsePositive_prob_of_cond_le`).
2. **Table 1 4-wise segment-length exponent at `n = 1` (`main.tex`, line 359, `arXiv:2201.01174`):**
   For `n = 1`, `log_{2.91}(1) - 0.5 = -0.5 < 0`, so the integer floor is `-1` (giving `2^{-1}`
   rather than a positive integer segment length), whereas for all `n ≥ 2` we have
   `log_{2.91}(n) - 0.5 > 0` (`logb_291_sub_half_pos`). Defining `segmentLog4` via `Nat.floor`
   agrees with `Int.floor` for every `n ≥ 2` and clamps `n = 1` to `0` (`segmentLength4 1 = 1`,
   recorded in `segmentLog4_one_edge`).
3. **Per-key floor notation in Section 4 (`main.tex`, line 462, `arXiv:2201.01174`):**
   The inline display expression `⌊0.875 + 0.25 max(1, log_n 10^6)⌋` bytes per key wraps the floor
   around the per-key factor rather than around the total array size divided by `n`, which evaluates
   to `1` at `n = 10^6` instead of `1.125`; the intended Table 1 ratio
   `(initialCapacity3 (10^6) : ℝ) / 10^6 = 1.125` is verified in `line462_per_key_floor_note`.
