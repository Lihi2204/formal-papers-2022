# A Simple Coding-Decoding Algorithm for the Hamming Code (`arXiv:2201.02066v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Omar Khadir, *"A simple coding-decoding algorithm for the Hamming code"* (`arXiv:2201.02066v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *A simple coding-decoding algorithm for the Hamming code*
- **Author**: Omar Khadir
- **Copyright**: Copyright © 2022 Omar Khadir (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2201.02066](https://arxiv.org/abs/2201.02066) (`arXiv:2201.02066v1`, submitted 2022-01-06, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [canonical license](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2201.02066.lean`, `Papers/arxiv-2201.02066/*.lean`, and `Papers/arxiv-2201.02066/README.md`) is an AI-generated adaptation in which the mathematical definitions, theorems, algorithms, and examples of the preprint were translated and proved in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

The formalization covers all formalizable mathematical definitions, propositions, theorems, corollaries, algorithms, and worked examples in the compiled preprint (`arXiv:2201.02066v1`):

1. **1-Based Coordinates and Binary Hamming Code Bridge (`Papers/arxiv-2201.02066/CodeBridge.lean`)**:
   - Subtype `Papers.arxiv_2201_02066.posIcc k` of 1-based bit positions `{1, …, 2^k - 1}` and canonical bijections `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec k : posIcc k ≃ NonzeroBitVec k` and `Papers.arxiv_2201_02066.finEquivNonzeroBitVec k : Fin (2 ^ k - 1) ≃ NonzeroBitVec k` mapping parity positions `2 ^ j` to standard basis vectors `Pi.single j 1`.
   - Word embedding `Papers.arxiv_2201_02066.toNonzeroBitVecWord`, parity-check identity `Papers.arxiv_2201_02066.hammingParityCheck_toNonzeroBitVecWord`, codeword characterization `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_sum_testBit_eq_zero`, and single-error syndrome decoding `Papers.arxiv_2201_02066.syndrome_eq_errorPos_of_hammingDist_eq_one`.

2. **Parity-Check Index Sets (`Papers/arxiv-2201.02066/Sets.lean`)**:
   - Binary bit-support sets $S(j, n)$ (`Papers.arxiv_2201_02066.hammingSupportSet`, Section 3, Eq. (1)), block-indexed sets $T(j, 2^k - 1)$ (`Papers.arxiv_2201_02066.hammingBlockSet`, Proposition 3.1 and Theorem 3.1), and stride-indexed sets $U(j, 2^k - 1)$ (`Papers.arxiv_2201_02066.hammingStrideSet`, Theorem 3.2).
   - Equality $U(j, 2^k - 1) = T(j, 2^k - 1) = S(j, 2^k - 1)$ for $k \ge 1$ and $0 \le j < k$ (`Papers.arxiv_2201_02066.hammingBlockSet_eq_hammingSupportSet`, `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingBlockSet`, `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingSupportSet`), cardinality $|S(j, 2^k - 1)| = 2^{k-1}$ (`Papers.arxiv_2201_02066.card_hammingSupportSet`), and full and punctured sum reindexings.

3. **Coding/Decoding Formulas and Worked Examples (`Papers/arxiv-2201.02066/CodingFormulas.lean`)**:
   - Parity-check bits `Papers.arxiv_2201_02066.parityCheckBit`, syndrome bits `Papers.arxiv_2201_02066.syndromeBit`, and decimal error location `Papers.arxiv_2201_02066.errorLocation`, with bit extraction `Papers.arxiv_2201_02066.testBit_errorLocation` and upper bound `< 2^k`.
   - Block double-sum formulas (Corollary 3.1, Eqs. (4)–(5)), stride-sum formulas (Corollary 3.2, Eqs. (7)–(8)), and quotient-remainder formulas (Corollary 3.3, Eqs. (10)–(11)).
   - Bridges to `ZMod 2` and `TauCeti.binaryHammingCode k` (`Papers.arxiv_2201_02066.cast_syndromeBit_eq_hammingParityCheck`, `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_syndromeBit_eq_zero`, `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_errorLocation_eq_zero`, `Papers.arxiv_2201_02066.mem_binaryHammingCode_iff_parityCheckBit`, `Papers.arxiv_2201_02066.errorLocation_eq_of_hammingDist_eq_one`).
   - Worked examples: the 15-bit decoding example (`Papers.arxiv_2201_02066.example21Word`, `Papers.arxiv_2201_02066.example21_syndromes`, `Papers.arxiv_2201_02066.example21_errorLocation`, `Papers.arxiv_2201_02066.example21_corrected_mem_code`, Example 2.1 / Table 1) and the Minitel `n = 127`, `j = 4` block decomposition (`Papers.arxiv_2201_02066.minitel_table2_blocks`, `Papers.arxiv_2201_02066.minitel_coding_bit16`, `Papers.arxiv_2201_02066.minitel_decoding_bit4`, Example 3.1 / Table 2).

4. **Iterative Coding and Decoding Algorithms (`Papers/arxiv-2201.02066/Algorithms.lean`)**:
   - Algorithm 1 (`Papers.arxiv_2201_02066.hammingInnerSum`, `Papers.arxiv_2201_02066.hammingBlockSum`, `Papers.arxiv_2201_02066.encodeStep`, `Papers.arxiv_2201_02066.encodeHammingAlg`), loop invariants (`Papers.arxiv_2201_02066.encodeHammingAlg_two_pow`, `Papers.arxiv_2201_02066.encodeHammingAlg_of_ne_two_pow`), codeword membership `Papers.arxiv_2201_02066.encodeHammingAlg_mem_binaryHammingCode`, and idempotence `Papers.arxiv_2201_02066.encodeHammingAlg_idempotent_of_mem_code`.
   - Algorithm 2 (`Papers.arxiv_2201_02066.decodeStep`, `Papers.arxiv_2201_02066.decodeHammingAlg`, `Papers.arxiv_2201_02066.correctHammingWord`), equivalence `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorLocation`, unique single-error recovery `Papers.arxiv_2201_02066.decodeHammingAlg_eq_errorPos_of_hammingDist_eq_one`, and end-to-end single-error correction (`Papers.arxiv_2201_02066.correctHammingWord_eq_of_hammingDist_le_one`, `Papers.arxiv_2201_02066.correctHammingWord_info_eq_of_hammingDist_le_one`, `Papers.arxiv_2201_02066.toNonzeroBitVecWord_correctHammingWord_eq`).
   - Explicit verification of the 15-bit encoding and decoding examples in Section 4 (`Papers.arxiv_2201_02066.algo1ExampleWord`, `Papers.arxiv_2201_02066.algo1Example_encoded`, `Papers.arxiv_2201_02066.algo2Example_decoded`).

Subsection 2.4 of the preprint provides an informal asymptotic operation-count comparison with generator and parity-check matrix multiplication and contains no formal theorems.

## Module Structure

| Compiled Source Section | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Subsections 2.1–2.2) | [CodeBridge.lean](Papers/arxiv_2201_02066/CodeBridge.lean) | `Papers.arxiv_2201_02066.posIcc`, `Papers.arxiv_2201_02066.posIccEquivNonzeroBitVec`, `Papers.arxiv_2201_02066.toNonzeroBitVecWord`, `Papers.arxiv_2201_02066.syndrome_eq_errorPos_of_hammingDist_eq_one` |
| Section 3 (Eq. (1), Prop. 3.1, Thms. 3.1–3.2) | [Sets.lean](Papers/arxiv_2201_02066/Sets.lean) | `Papers.arxiv_2201_02066.hammingSupportSet`, `Papers.arxiv_2201_02066.hammingBlockSet`, `Papers.arxiv_2201_02066.hammingStrideSet`, `Papers.arxiv_2201_02066.hammingBlockSet_eq_hammingSupportSet`, `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingSupportSet` |
| Section 2 (Ex. 2.1) & Section 3 (Cors. 3.1–3.3, Ex. 3.1) | [CodingFormulas.lean](Papers/arxiv_2201_02066/CodingFormulas.lean) | `Papers.arxiv_2201_02066.parityCheckBit`, `Papers.arxiv_2201_02066.syndromeBit`, `Papers.arxiv_2201_02066.errorLocation`, `Papers.arxiv_2201_02066.parityCheckBit_eq_doubleSum_of_zero`, `Papers.arxiv_2201_02066.parityCheckBit_eq_strideSum`, `Papers.arxiv_2201_02066.parityCheckBit_eq_divSum`, `Papers.arxiv_2201_02066.example21_errorLocation`, `Papers.arxiv_2201_02066.minitel_table2_blocks` |
| Section 4 (Algorithms 1–2 & 15-bit examples) | [Algorithms.lean](Papers/arxiv_2201_02066/Algorithms.lean) | `Papers.arxiv_2201_02066.encodeHammingAlg`, `Papers.arxiv_2201_02066.decodeHammingAlg`, `Papers.arxiv_2201_02066.correctHammingWord`, `Papers.arxiv_2201_02066.encodeHammingAlg_mem_binaryHammingCode`, `Papers.arxiv_2201_02066.correctHammingWord_eq_of_hammingDist_le_one`, `Papers.arxiv_2201_02066.algo1Example_encoded`, `Papers.arxiv_2201_02066.algo2Example_decoded` |
| Umbrella module | [arxiv-2201.02066.lean](Papers/arxiv_2201_02066/) | Re-exports all four modules |
