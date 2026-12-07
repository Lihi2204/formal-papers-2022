# Designing a Parallel Suffix Sort (`arXiv:2210.01475`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kunal Chowdhury, *"Designing a parallel suffix sort"* (`arXiv:2210.01475`).
All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), targeting the canonical suffix-array and counting-sort
interfaces in `CslibFrontier`.

## Source & Attribution

- **Title**: *Designing a parallel suffix sort*
- **Author(s)**: Kunal Chowdhury
- **Copyright**: Copyright © 2022 Kunal Chowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01475 (`arXiv:2210.01475v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical model, sorting proposition, algorithms, bitwise buffer
encoding, and worked examples of `arXiv:2210.01475` (`paper.md`),
while recording sharp repairs and compiling counterexamples where the preprint's informal
comparisons or pseudocode require refinement (see `## Formalization Notes` below). Hardware-level
GPU thread-block tuning and schematic flowcharts (Section 7) are implementation commentary rather
than mathematical theorems and are modeled abstractly via parallel counting-sort bucket scatter
(`Cslib.Algorithms.CountingSort`) and parallel minimum differing index (`firstDiffIdx_le_of_ne`).

### Upstream Interfaces Reused

- `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray` and `suffixArray`
  (`CslibFrontier.Algorithms.Lean.SuffixArray.Basic`)
- `Cslib.Algorithms.CountingSort.position`, `position_bijective`, `position_lt_key`, and
  `scatter_span_image` (`CslibFrontier.Algorithms.Sorting.Counting`)

### Module Organization

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2210_01475/Defs.lean` | Alphabet rank encoding, RLE polynomials, greedy factorization, bucket suffix sort, two-stack + queue algorithms, 32-bit buffers, XOR division, bitwise comparators |
| `Papers/arxiv_2210_01475/PolynomialOrder.lean` | Rank-compression invariance, RLE bijection, Section 2 ordering counterexamples and sharp repair, Section 2.1 factorization properties, Section 3 extreme-case bucket counts |
| `Papers/arxiv_2210_01475/BucketSort.lean` | Left-division, cross-bucket monotonicity, intra-bucket equivalence, Proposition 3.1 suffix-array correctness, counting-sort scatter, Section 4.1 residue reuse, Section 5 stack-queue equivalence |
| `Papers/arxiv_2210_01475/BitBuffer.lean` | 32-bit factor/buffer round-trip, Section 6.3 XOR division, Section 6.4 `firstDiffIdx` and `n & ~(n - 1)`, Step 4 counterexamples, non-prefix regime, full repaired buffer comparator |
| `Papers/arxiv_2210_01475/Examples.lean` | Formal verification of Examples 4.1, 4.2, 4.3, and 6.5 plus joint non-vacuity witness |
| `Papers/arxiv_2210_01475.lean` | Umbrella re-exporting all submodules |

## Main Results

| Source section (`paper.md`) | Lean declaration(s) in `Papers.arxiv_2210_01475` | Summary |
| :--- | :--- | :--- |
| §2 & §5 Step 1 (`paper.md:29,257`) | `rankEncode_lt_iff`, `isSuffixArray_rankEncode_iff` | Order-preserving compression of distinct alphabet symbols to `0, 1, ...` preserves lexicographic order and `IsSuffixArray`. |
| §2 (`paper.md:29-41,57`) | `rleDecode_rleEncode`, `isCanonicalRle_rleEncode`, `rleLexLt_rleEncode_iff_lt`, `paperPolyLt_iff_lt_of_decreasing`, `paperPolyLt_counterexample_aa_ab`, `paperPolyLt_counterexample_suffixes_aaab`, `no_coeff_monotone_order_on_bucket_aaaba` | Canonical RLE bijection; counterexamples to direct coefficient comparison (`c_a < c_b`); exact lexicographic repair `rleLexLt` and decreasing-run sufficiency regime. |
| §2.1 & §3 (`paper.md:45-61`) | `polyDecode_factorize`, `factorize_valid`, `factorize_drop_eq`, `quotientTail_head_le_bucketKey_getLast`, `distinctBuckets_length_of_nodup`, `all_same_single_bucket_distinct_coeffs` | Lossless greedy factorization into strictly increasing and repeated factors; all-distinct strings yield `n` distinct buckets; all-equal strings yield 1 bucket with `n` distinct coefficients. |
| §3 (`paper.md:64`) | `leftDiv_eq_some_iff`, `leftDiv_append`, `leftDiv_bucketKey`, `concat_not_comm`, `polyFactor_concat_not_comm` | Non-commutative left-division `X.Y / X = Y` and non-commutativity of concatenation. |
| §3.1 Proposition (`paper.md:66-71`) | `lt_of_bucketKey_lt`, `bucketEntryLt_iff_lt`, `residueString_lt_iff_of_long_bucket`, `isSuffixArray_bucketSuffixSort`, `bucketSuffixSort_eq_suffixArray`, `countingSort_bucket_scatter`, `not_isSuffixArray_naiveBucketSuffixSort` | Unconditional cross-bucket monotonicity (`bucketKey u < bucketKey v → u < v`), exact intra-bucket order on `(coeff, residue)`, full proof of `IsSuffixArray s (bucketSuffixSort s)`, and parallel counting-sort scatter. |
| §4.1–4.3 (`paper.md:76-253`) | `residueString_eq_drop_add`, `residue_order_from_suffix_order`, `example_4_1_babaabcbabaa`, `example_4_2_twinstwins`, `example_4_3_aacaagtttacaagc` | Residue suffixes reuse already-sorted suffix ranks; exact verification of Tables 1.1–1.2, 2.1–2.2, and 3.1–3.2. |
| §5 (`paper.md:255-272`) | `paperStackQueueFactorize_mixed_counterexample_aab`, `paperStackQueueFactorize_mixed_counterexample_abb`, `stackQueueFactorize_eq_factorize` | Discrepancy witnesses where literal Step 4 mixes coefficients with multi-character factors, and full equivalence of the repaired two-stack + queue algorithm with `factorize`. |
| §6.1–6.2 (`paper.md:273-289`) | `decodeKey32_encodeKey32`, `decodeFactor32_encodeFactor32`, `encodePolyBuffer_decode_roundtrip` | Lossless 32-bit packing (26 character bits + 6 coefficient bits) for `Fin 26` strings with `AllRunsFit6Bit`. |
| §6.3 (`paper.md:290-295`) | `isPerfectXorDivision_iff_key_eq`, `xorDivide_eq_zero_iff`, `xorDivide_coeff_extract` | XOR division yields `0` or only top-6-bit remainder iff the factor's bucket key matches, recovering the coefficient from bits `26..31`. |
| §6.4–6.5 (`paper.md:296-341`) | `firstDiffIdx_eq_some_iff`, `firstDiffIdx_le_of_ne`, `rightmostSetBit_getLsbD_iff`, `rightmostSetBit_xor_least_diff`, `paperBitCmpLt_prefix_counterexample`, `paperBitCmpLt_coeff_counterexample`, `paperBitCmpLt_iff_lt_of_not_prefix`, `repairedMaskLt_iff_lt`, `repairedBufferLt_iff_lt`, `example_6_5_comparison`, `joint_nonvacuity_witness` | Exact bit-level correctness of `n & ~(n - 1)`; prefix and coefficient counterexamples to literal Step 4; exact non-prefix sufficiency theorem; 4-operation bitwise mask repair and full repaired buffer comparison; verification of Example 6.5 and joint non-vacuity. |

## Formalization Notes

During formalization of `arXiv:2210.01475` (`paper.md`), several
statement discrepancies and minor notational slips were identified and addressed with compiling
counterexamples and sharp repairs under standard Lean axioms:

1. **Direct coefficient comparison in Section 2 and intra-bucket ordering (`paper.md:31-41,57,68`)**:
   Section 2 defines the polynomial order at the first differing term by comparing degrees
   (`a < b`), or when degrees agree by comparing coefficients directly (`c_a < c_b → P < Q`), and
   asserts agreement with lexicographic string order. When a repeated character is followed by a
   strictly larger character, a longer run is lexicographically smaller rather than larger:
   - `Papers.arxiv_2210_01475.paperPolyLt_counterexample_aa_ab` shows `"aa" < "ab"` while
     `paperPolyLt` orders `"ab"` before `"aa"`.
   - `Papers.arxiv_2210_01475.paperPolyLt_counterexample_suffixes_aaab` and
     `Papers.arxiv_2210_01475.not_isSuffixArray_naiveBucketSuffixSort` show that on `"aaab"`,
     sorting bucket `[a]` by ascending `(coeff, residue)` puts `"aab"` before `"aaab"`, violating
     `IsSuffixArray`.
   - `Papers.arxiv_2210_01475.no_coeff_monotone_order_on_bucket_aaaba` shows that on `"aaaba"`,
     the three suffixes in bucket `[a]` appear in lexicographic order `"a"` (coeff 1) `<`
     `"aaaba"` (coeff 3) `<` `"aaba"` (coeff 2), so neither ascending nor descending coefficient
     order suffices inside singleton buckets.
   - **Sharp repair**: `Papers.arxiv_2210_01475.rleLexLt_rleEncode_iff_lt` and
     `Papers.arxiv_2210_01475.bucketEntryLt_iff_lt` compare the character immediately following
     the shorter run against the shared run character (treating termination as smaller), yielding
     an unconditional equivalence with lexicographic order and establishing Proposition 3.1 in full
     generality (`Papers.arxiv_2210_01475.isSuffixArray_bucketSuffixSort`). In addition,
     `Papers.arxiv_2210_01475.paperPolyLt_iff_lt_of_decreasing` shows that the literal rule
     agrees with lexicographic order on weakly decreasing runs (such as the maximum character `t`
     in Example 4.3).

2. **Section 6.4 Step 4 bitwise comparison on prefix factors and 6-bit coefficients
   (`paper.md:304-308`)**:
   While `n & ~(n - 1)` isolates the exact least differing bit for every nonzero word
   (`Papers.arxiv_2210_01475.rightmostSetBit_getLsbD_iff`), literal Step 4 (*"If this bit
   position is not present in the first string, then it is the larger of the two else second"*)
   assumes both operands have a set bit at or above that position:
   - **Prefix factors**: `Papers.arxiv_2210_01475.paperBitCmpLt_prefix_counterexample` shows on
     `1.x` (`"ab"`, from Table 1.1 `"abaa"`) vs `1.x.x^2` (`"abc"`, from Table 1.1 `"abcbabaa"`)
     that literal Step 4 reverses the order (`paperBitCmpLt` reports `"abc" < "ab"`), contradicting
     Table 1.2.
   - **Top-6-bit coefficients**: `Papers.arxiv_2210_01475.paperBitCmpLt_coeff_counterexample`
     shows that applying the least-set-bit rule directly to the 6-bit binary coefficient field
     orders `3 < 2 < 4` instead of numerical order.
   - **Exact sufficiency regime & repair**:
     `Papers.arxiv_2210_01475.paperBitCmpLt_iff_lt_of_not_prefix` proves that literal Step 4
     is exact on strictly increasing factor bitmasks whenever neither factor is a prefix of the
     other (which covers Example 6.5, `x` vs `x^2.x^3`). For general strictly increasing masks
     including prefixes, the 4-operation bitwise comparator `repairedMaskLt` (`if w₁ &&& lsb != 0
     then lsb < w₂ else w₁ < lsb`) is proved exact in
     `Papers.arxiv_2210_01475.repairedMaskLt_iff_lt`, and extends via top-6-bit coefficient
     extraction and 1-word lookahead `rightmostSetBit` to the full buffer comparator
     `Papers.arxiv_2210_01475.repairedBufferLt_iff_lt` on all `Fin 26` strings with consecutive
     runs `< 64` (the 6-bit capacity of Section 6.1).

3. **Section 5 two-stack + queue algorithm (`paper.md:255-272`)**:
   The informal loop omits the final flush of the primary stack after scanning the last character
   and allows Step 4 (`t.degree = c`) and Step 4a (`t.degree < c`) to coexist on the same stack,
   producing mixed multi-character/multi-coefficient factors such as `[⟨0, 2⟩, ⟨1, 1⟩]` on `"aab"`
   and `[⟨0, 1⟩, ⟨1, 2⟩]` on `"abb"` (`paperStackQueueFactorize_mixed_counterexample_aab`,
   `paperStackQueueFactorize_mixed_counterexample_abb`), which cannot fit into Section 6.1's single
   6-bit coefficient slot and disagree with Tables 1.1 and 3.1. Flushing on transitions between
   repeated runs and strictly increasing runs (`stackQueueFactorize`) matches `factorize` on every
   input (`Papers.arxiv_2210_01475.stackQueueFactorize_eq_factorize`).

4. **Minor notational and typographical slips in `paper.md`**:
   - Section 2.1 (`paper.md:54`): the multiplicity of `c_p = c_{p+1} = ... = c_q` (`p < q`) is
     written `q - p`, whereas inclusive run length is `q - p + 1` (as used throughout Tables 1.1
     and 3.1, e.g. `aa ↦ 2` and `ttt ↦ 3x^3`).
   - Section 3 (`paper.md:64`): after noting *"this operation is not commutative"*, the displayed
     formula prints `s = X. Y = Y. X` with `≠` rendered as `=`; non-commutativity is proved in
     `concat_not_comm` and `polyFactor_concat_not_comm`.
   - Section 4.2 (`paper.md:179-180,191,193`): in Table 2.1/2.2 for `"twinstwins"`, the suffixes
     `ins` (`1.x.x^2`) and `ns` (`x.x^2`) are listed under single-character buckets `1` and `x`
     rather than `1.x.x^2` and `x.x^2`; both placements yield the exact same sorted suffix array
     verified in `example_4_2_twinstwins`.
