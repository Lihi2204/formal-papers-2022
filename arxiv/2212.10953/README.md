# Formalization of `arXiv:2212.10953v1` — *Quaternary Legendre Pairs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quaternary Legendre Pairs*
- **Author(s)**: Ilias S. Kotsireas and Arne Winterhof
- **Source**: [arXiv:2212.10953v1](https://arxiv.org/abs/2212.10953v1) (submitted `2022-12-21`; compiled
  LaTeX source in `main.tex`)
- **Copyright**: Copyright © 2022 the authors, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated
  Lean 4 formalization adapted from the source preprint; all definitions, theorems, proofs,
  algebraic compression criteria, and explicit combinatorial tables have been translated and
  formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the open conjectures
  `Papers.arxiv_2212_10953.QuaternaryLegendrePairConjecture` and
  `Papers.arxiv_2212_10953.QuaternaryHadamardConjecture` are defined as `Prop` predicates, and
  `Papers.arxiv_2212_10953.quaternaryHadamardConjecture_of_quaternaryLegendrePairConjecture`
  proves the implication unconditionally under standard Lean axioms).

## Scope

- **Root umbrella**: `Papers/arxiv_2212_10953.lean` (`Papers.arxiv_2212_10953`), with all paper
  declarations strictly encapsulated inside `namespace Papers.arxiv_2212_10953` and built on
  canonical `Mathlib` and `PaperLib` carriers.
- **Completeness**: 100% of mathematical definitions, lemmas, propositions, theorems, remarks,
  counting formulas, and explicit combinatorial tables in Sections 1–5 are formalized `sorry`-free
  under standard Lean axioms; no main theorem is refuted or omitted. The Maple meta-program / C
  computer search implementation described in Section 5 is outside the scope of a mathematical
  formalization, while every mathematical formula in Section 5 and every explicit sequence
  produced by those searches in Sections 3 and 4 is independently kernel-verified in Lean.

## Mathematical Summary

1. **Core Definitions, Canonical Carrier Bridges, Fourier Theory, and Computable Checker
   (`Defs.lean`, `FourierBalance.lean`, `ListChecker.lean`)**:
   - Periodic autocorrelation `paf` (`Combinatorics.periodicAutocorr`), positive-exponent DFT
     `dftPos` (`ZMod.posDFT`), power spectral density `psd` (`ZMod.powerSpectralDensity`),
     Wiener–Khinchin identities, Fourier inversion and converse PSD characterization, Legendre pair
     equivalence across lags `1 .. ⌊ℓ/2⌋`, `1 .. ℓ - 1`, and `ZMod ℓ \ {0}`, constant-PSD law
     `PSD(A, s) + PSD(B, s) = 2ℓ + 2`, binary even-length obstruction, Lemma 1 (`|α|^2 + |β|^2 =
     2` and exact odd/even sum classifications), balance normalizations (Eq. (2)), the `ℓ = 2` and
     `ℓ = 3` examples, canonical `PaperLib` carrier bridges, and the sound Gaussian-integer list
     verifier `checkQuatLPList`.
2. **Hadamard Matrix Constructions (`Hadamard.lean`)**:
   - Row-circulant block constructions (`oddLegendreHadamard`, `evenLegendreHadamard`, built on
     `Matrix.rowCirculant`) for Theorem 2.1 (order `2ℓ + 2` quaternary Hadamard matrices from odd-
     and even-length quaternary Legendre pairs, with concrete witnesses for both parity cases),
     bridge to `Combinatorics.IsBinaryHadamard` (`2` or `4 ∣ n`) and `Matrix.IsQuaternaryHadamard`
     (`1 < n → Even n`), Cohn's 1965 doubling construction (`cohnBinaryHadamard`, order `4ℓ + 4`
     binary Hadamard matrices), and the conjecture implication.
3. **Prime Seeds, 2-Decompression, and Counting (`SeedSequences.lean`, `SeedDecompression.lean`)**:
   - Definition 1 seed pairs `(seedA p, seedB p)` for odd primes `p`, Theorem 3.1 parts 1–5
     (Jacobsthal PAF sums, quadratic Gauss-sum evaluations of `DFT(A_p, s)` via `ZMod.quadGaussSum`,
     exact count `4` of quaternary 2-decompressions of `A_p` with identical PAF/PSD invariants,
     exact count `2 * 4^(p-1) = 2^(2p-1)` of quaternary 2-decompressions of `B_p`, odd-frequency
     PSD `4p - 2`, and `a^2 + b^2 = 4p - 2` with `a ≡ b ≡ 1 (mod 2)`), Remark 1 antisymmetric
     cosine reduction (count `4^((p-1)/2) = 2^(p-1)` and `a ≡ -b ≡ 1 (mod 4)`), and Remark 2
     prime-power obstructions instantiated at `p = 11, 17, 29, 47`.
4. **General Compression Criteria, Remarks, and Explicit Tables (`CompressionCriteria.lean`,
   `CompressionRemarks.lean`, `SeedWitnesses.lean`, `SmallEvenWitnesses.lean`, `EvenRange.lean`)**:
   - General `ℓ / k`-compression (`compress`, built on `ZMod.cyclicPeriodize`), exact
     `(ℓ / k + 1)^2` alphabet classification, Theorem 4.1 (`2 ∣ ℓ` and `4 ∣ ℓ` modular and
     two-squares PSD criteria using `Nat.sqfreeCore` and `Rat.squarefreePart`), complete
     classification of eligible `(PSD(A, ℓ/2), PSD(B, ℓ/2))` pairs for
     `ℓ ∈ {2, 4, 8, 12, 16, 18, 20, 22, 24}`, Section 4 Remarks 1–3, full kernel verification of
     all 7 prime constructions (`p ∈ {3, 5, 7, 13, 19, 31, 41}`) and all 9 small even constructions
     (`ℓ ≤ 24`), unified existence for all even `2 ≤ ℓ ≤ 26`, quaternary Hadamard matrices for all
     even orders `2 ≤ n ≤ 54`, and binary Hadamard matrices for all orders `8k + 4` (`1 ≤ k ≤ 13`).

## Source-to-Lean Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2212_10953`.

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Eq. (1) (Legendre pair definition), lines 66–78 | `Defs.lean` | `paf`, `IsLegendrePair`, `isLegendrePair_iff_forall_ne_zero` |
| Sec. 1, binary obstruction & `ℓ = 2` ex., lines 80–102 | `FourierBalance.lean`, `ListChecker.lean` | `not_isLegendrePair_of_isBinarySeq_of_even`, `isLegendrePair_exTwo` |
| Sec. 1, quaternary Hadamard & Conj., lines 104–118 | `Defs.lean`, `FourierBalance.lean`, `Hadamard.lean` | `isQuaternaryHadamard_even_card`, `quaternaryHadamardConjecture_of_quaternaryLegendrePairConjecture` |
| Sec. 2, Lemma 1, lines 133–145 | `FourierBalance.lean` | `lemma_one`, `IsLegendrePair.norm_sq_sum_add_eq`, `IsLegendrePair.sum_mem_quaternary_of_odd`, `IsLegendrePair.sum_cases_of_even` |
| Sec. 2, Eq. (2) (balance normalization), lines 147–156 | `FourierBalance.lean` | `IsLegendrePair.exists_normalized_of_odd`, `IsLegendrePair.exists_balanced_of_even` |
| Sec. 2, Theorem 2.1, lines 158–202 | `Hadamard.lean` | `circSeq_mul_comm`, `oddLegendreHadamard`, `evenLegendreHadamard`, `isQuaternaryHadamard_oddLegendreHadamard`, `isQuaternaryHadamard_oddLegendreHadamard_three`, `isQuaternaryHadamard_evenLegendreHadamard` |
| Sec. 2, Cohn `[C1965]` doubling, lines 204–205 | `Hadamard.lean` | `cohnBinaryHadamard`, `isBinaryHadamard_cohnBinaryHadamard`, `exists_isBinaryHadamard_of_isLegendrePair` |
| Sec. 3, Def. 1 (seed sequences) & Eq. (3) (PSD criterion) | `SeedSequences.lean`, `FourierBalance.lean` | `seedA`, `seedB`, `IsLegendrePair.psd_le` |
| Sec. 3, Theorem 3.1, lines 260–329 | `SeedSequences.lean`, `SeedDecompression.lean` | `paf_seedA_of_ne_zero`, `dftPos_seedA`, `ncard_quaternary_decompression_seedA`, `psd_decompressedB_two_mul_sub_one`, `dftPos_decompressedB_half_eq_add_mul_I` |
| Sec. 3, Remarks 1–2 (Eqs. (4)–(6)) | `SeedDecompression.lean` | `psd_decompressedB_symm`, `dftPos_decompressedB_half_b0_modEq`, `not_exists_decompression_legendrePair_of_odd_padicVal` |
| Sec. 3, Prime Table (`p = 3, 5, 7, 13, 19, 31, 41`) | `SeedWitnesses.lean` | `seedWitnessB3` .. `seedWitnessB41`, `isLegendrePair_seedWitness_3` .. `_41` |
| Sec. 4, Compression & Alphabet, lines 387–395 | `CompressionCriteria.lean` | `compress`, `psd_compress`, `compressionAlphabet`, `compressionAlphabet_card` |
| Sec. 4, Theorem 4.1, lines 398–436 | `CompressionCriteria.lean` | `psd_compress_two_eq_natCast`, `psd_compress_four_eq_natCast` |
| Sec. 4, Eligible PSD Table, lines 441–457 | `CompressionRemarks.lean` | `IsEligibleHalfPSD`, `isEligibleHalfPSD_two_iff` .. `isEligibleHalfPSD_twentyFour_iff` |
| Sec. 4, Even `ℓ ≤ 24` & PSD Tables, lines 462–500 | `SmallEvenWitnesses.lean` | `evenA2` .. `evenB24`, `psd_even_half_2` .. `_24`, `psd_even_quarter_4` .. `_24` |
| Sec. 4, Remarks 1–3, lines 502–546 | `CompressionRemarks.lean`, `SmallEvenWitnesses.lean` | `psd_compress_three_of_sub_eq_intCast`, `psd_compress_six_evenA12_two_ne_sixteen`, `remark2_second_cond_without_sqfree_false`, `psd_compress_three_evenA18` |
| Sec. 5, Counts, Cosine PSD & `ℓ ≤ 26`, lines 550–604 | `SeedSequences.lean`, `SeedDecompression.lean`, `EvenRange.lean` | `paf_decompressedA_eq`, `psd_decompressedA_eq`, `ncard_quaternary_decompression_seedB`, `psd_decompressedB_odd_cos`, `exists_balanced_quaternaryLegendrePair_even_le_26`, `exists_isQuaternaryHadamard_even_le_54` |

## Formalization Notes

Four minor discrepancies in `main.tex` (`arXiv:2212.10953v1`, submitted
`2022-12-21`) were encountered and handled collegially with explicit Lean witnesses and repaired
proofs/statements; no main theorem is refuted or omitted:

1. **Omitted `(-1)^j` factor in the proof of Theorem 3.1, part 5 (`main.tex`, lines 324–325)**:
   In expanding `DFT(B, p) = ∑_{j=0}^{2p-1} (-1)^j b_j`, the intermediate step writes
   `DFT(B, p) = ∑_{j=0}^{p-1} (b_j - b_{j+p}) = b_0 - b_p + 2 ∑_{j=1}^{p-1} b_j`, omitting the
   alternating factor `(-1)^j` on each summand. On the paper's `p = 3` table sequence
   `Papers.arxiv_2212_10953.seedWitnessB3`, `Papers.arxiv_2212_10953.dftPos_seedWitnessB3_half_ne_sum_diff`
   shows `DFT(B, 3) = -3 - i` (`(-3)^2 + (-1)^2 = 10`, `Papers.arxiv_2212_10953.psd_seedWitnessB3_half`)
   whereas `∑_{j=0}^{2} (b_j - b_{j+3}) = 1 - i`. Theorem 3.1 part 5 itself holds
   (`Papers.arxiv_2212_10953.dftPos_decompressedB_half_eq_add_mul_I`) because `(-1)^j ≡ 1 (mod 2)`.
2. **Associate ideals in the proof of Theorem 4.1, part 2 (`main.tex`, lines 428–434)**:
   The proof infers `DFT(B, ℓ/4) ≡ 1 + i (mod 2)` from congruences modulo `1 + i` and `1 - i`
   on the grounds that `1 + i` and `1 - i` are primes in `ℤ[i]`. Since `1 + i = i(1 - i)` are
   associates generating the same ideal `(1 + i) = (1 - i)`, both congruences hold at `z = 0`
   without `2 ∣ (z - (1 + i))` (`Papers.arxiv_2212_10953.gaussianInt_mod_oneAddI_and_oneSubI_not_dvd_two`).
   Theorem 4.1 part 2 itself remains true and is proved directly from `(b_1^{(4)} + b_3^{(4)}).re +
   (b_1^{(4)} + b_3^{(4)}).im ≡ 0 (mod 2)` (`Papers.arxiv_2212_10953.psd_compress_four_eq_natCast`).
3. **Incorrect `PSD(A_6, 2)` value for `ℓ = 12` in Section 4, Remark 1 (`main.tex`, line 521)**:
   The text states `PSD(A_6, 1) = PSD(A_6, 2) = 16` for the `ℓ = 12` sequence `A` from line 467
   (`A_6 = [2, 0, 0, -2, 0, 0]`), whereas `A_3 = [0, 0, 0]` gives `DFT(A_6, 2) = 0` and
   `PSD(A_6, 2) = 0 ≠ 16`. `Papers.arxiv_2212_10953.psd_compress_six_evenA12_two_ne_sixteen`
   disproves the `PSD(A_6, 2) = 16` claim, while `Papers.arxiv_2212_10953.psd_compress_six_evenA12_one`
   (`= 16`) and `Papers.arxiv_2212_10953.psd_compress_six_evenA12_two` (`= 0`) record the exact
   evaluations.
4. **Omitted `"the square-free part of"` qualifier in Section 4, Remark 2 (`main.tex`, line 532)**:
   The text states that if `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)`, then `PSD(A_6, 1)` is not
   divisible by a prime `p ≡ 3 (mod 4)`, omitting `"the square-free part of"` (and implicitly
   nonzero `PSD(A_6, 1)` for `Rat.squarefreePart`). On the paper's own `ℓ = 24` sequence
   (`evenA24`), `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` holds, yet `PSD(A_6, 1) = 0` is divisible
   by `3 ≡ 3 (mod 4)` while `¬ 3 ∣ Nat.sqfreeCore 0`
   (`Papers.arxiv_2212_10953.remark2_second_cond_without_sqfree_false`,
   `Papers.arxiv_2212_10953.evenA24_psd_compress_six_zero_div_three`). The repaired statement
   `Papers.arxiv_2212_10953.psd_compress_six_of_sum_eq` proves that `PSD(A_6, 1)` is a sum of
   two squares whose square-free core `Nat.sqfreeCore` has no prime factor `q ≡ 3 (mod 4)`.
5. **Standing domain hypotheses**:
   Sequence lengths `ℓ` carry `[NeZero ℓ]` (matching `[a_0, ..., a_{ℓ-1}]` with `ℓ ≥ 1`), and
   Hadamard order-divisibility theorems (`isQuaternaryHadamard_even_card`,
   `IsBinaryHadamard.card_eq_two_or_four_dvd`, `IsBinaryHadamard.four_dvd_card`) include their
   standard nontriviality bounds (`1 < n` and `2 < n`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2212_10953/Defs.lean` | 822 |
| `Papers/arxiv_2212_10953/FourierBalance.lean` | 626 |
| `Papers/arxiv_2212_10953/ListChecker.lean` | 523 |
| `Papers/arxiv_2212_10953/Hadamard.lean` | 939 |
| `Papers/arxiv_2212_10953/SeedSequences.lean` | 728 |
| `Papers/arxiv_2212_10953/SeedDecompression.lean` | 854 |
| `Papers/arxiv_2212_10953/CompressionCriteria.lean` | 775 |
| `Papers/arxiv_2212_10953/CompressionRemarks.lean` | 781 |
| `Papers/arxiv_2212_10953/SeedWitnesses.lean` | 992 |
| `Papers/arxiv_2212_10953/SmallEvenWitnesses.lean` | 1,236 |
| `Papers/arxiv_2212_10953/EvenRange.lean` | 208 |
| `Papers/arxiv_2212_10953.lean` | 118 |
| **Total (`Papers/arxiv_2212_10953*`)** | **8,602** |
