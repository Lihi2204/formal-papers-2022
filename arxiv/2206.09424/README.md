# Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption Algorithms (`arXiv:2206.09424`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical definitions, cryptographic evaluation criteria, algorithmic
constructions, and concrete `16 × 16` substitution boxes of Khan et al., *Construction and
Optimization of TRNG Based Substitution Boxes for Block Encryption Algorithms* (`arXiv:2206.09424`,
*Computers, Materials & Continua*, vol. 73, no. 2, pp. 2679–2696, 2022) in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical experiments in the paper — NASA LDAR lightning-strike statistical tests (Appendix A),
systematic literature review publication counts (Table 2), and empirical color-image encryption
benchmarks (Table 5) — are experimental data rather than mathematical claims and are outside
formal proof scope, while the underlying mathematical metrics (NPCR and UACI, including their
ideal uniform expectations) and all four concrete published S-box tables (Tables 1a, 1b, 1c, and
Appendix B) are formally verified inside the Lean 4 kernel.

## Source & Attribution

- **Title**: *Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption Algorithms*
- **Author(s)**: Muhammad Fahad Khan, Khalid Saleem, Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif Gondal
- **Copyright**: Copyright © 2022 Muhammad Fahad Khan, Khalid Saleem, Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif Gondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09424 (`arXiv:2206.09424v1`); DOI: https://doi.org/10.32604/cmc.2022.027655
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure and Main Results

All declarations live in `namespace Papers.arxiv_2206_09424` and are re-exported from
`Papers/arxiv_2206_09424.lean`.

| Module | Paper Section(s) | Key Definitions & Proved Theorems |
| :--- | :--- | :--- |
| `Defs.lean` | §1, §4.2 Eq. (4) | `SBox`, `BijectiveSBox`, `sboxOfByteFun`, `coordFunc`, `componentFunc`, `maskSupportEquiv`, `unitVec` |
| `Nonlinearity.lean` | §4.1 Eq. (1) | `walshTransform_eq_two_pow_mul_fourierCoeff`, `walshTransform_parseval`, `nonlinearity_le_hammingDist_affine`, `exists_affineBool_hammingDist_eq_nonlinearity`, `nonlinearity_le_coveringRadius`, `componentFunc_balanced_of_bijective`, `nonlinearity_le_118_of_balanced`, `nonlinearity_affine_invariant` |
| `Avalanche.lean` | §§4.2–4.3 Eqs. (3)–(6) | `sacEntry_eq_influence`, `sacEntry_eq_sum_fourierCoeff_sq`, `sacOffset_eq_zero_iff`, `abs_half_sub_sacMean_le_sacOffset`, `abs_boolCorr_le_one`, `boolCorr_self_eq_one_of_nonconst`, `bicPair_self_eq_one_of_nonconst`, `bicSacMean` |
| `Cryptanalysis.lean` | §§4.4–4.5 Eqs. (7)–(8) | `lpEntry_eq_abs_walshTransform`, `linearApproxProb_eq_of_bijective`, `linearApproxProb_ge_of_bijective`, `hasLinearRelation_bias_le_linearApproxProb`, `sum_dpEntry_eq_one`, `even_dpCount`, `two_le_diffUniformity`, `maxDiffProb_ge_two_div_pow` |
| `Algorithms.lean` | §§3.1–3.3, §4.6, App. C | `vonNeumannExtractor_unbiased`, `vonNeumannExtractor_expectedFlips`, `two_mul_length_vonNeumannExtractStream_le`, `sboxGridSide_sq_le`, `walkDirection_range_iff`, `paperMutationStep_mem_of_even`, `exists_paperMutationStep_collision`, `repairSboxBijective_bijective`, `reverseSboxGrid_left_inv`, `reverseSboxGrid_right_inv`, `reverseSboxGrid_involutive`, `rgbSpn16Encrypt_bijective`, `ideal_uniform_npcr`, `ideal_uniform_uaci` |
| `BitTree.lean` | §§4.1, 4.4 (evaluators) | Verified strict-butterfly `BitTree.fwht` (`get_fwht`, `walshAllLe`, `walshAnyEq`), `xorShiftAux`, `bijective_of_invNatTree` |
| `PackedEval.lean` | §§4.2–4.5 (evaluators) | GMP base-256 packed DP (`halfSumPow256Xor`, `dpRowHalfLe`, `dpCount_le_of_dpRowHalfLe`, `dpCount_eq_two_mul_halfDigit`), `64`-bit packed SAC word (`halfSumSacWord`, `sacCount_eq_two_mul_halfSacDigit`), Hamming-weight BIC-SAC (`halfSumBicWeight`, `sum_bicSacCount_eq_two_mul_halfSumBicWeight`), GMP base-1024 packed FWHT (`fwhtPack`, `walshPackLe`, `maxAbsWalshNat_le_of_walshPackLe`) |
| `Tables.lean` | Tables 1a–1c, App. B, §4.6 | Bijectivity of `sbox1`, `sbox2`, `sbox3`, `sboxAppendixB`; `onePointCrossoverLeft_sbox1_sbox2_not_bijective`; exact coordinate/mean nonlinearities (`421/4`, `209/2`, `433/4`, `209/2`); `sbox3_sacMean` (`1027/2048`), `sbox3_sacOffset` (`59/2048`), `sbox3_bicSacMean` (`7159/14336`), `sbox3_rgbSpn16_bijective` |
| `LinearTable.lean` | §4.4 (Table 1c) | Exhaustive `255`-component FWHT verification of `sbox3_maxComponentAbsWalshNat` (`72`), `sbox3_minNonlinearity` (`92`), `sbox3_linearApproxProb` (`9/64 = 0.140625`) |
| `DiffTableSbox1.lean` | §4.5, Table 4 (Table 1a) | Exhaustive `255`-row DDT verification of `sbox1_diffUniformity` (`10`), `sbox1_maxDiffProb` (`5/128 = 0.0390625`) |
| `DiffTableSbox3.lean` | §4.5 (Table 1c) | Exhaustive `255`-row DDT verification of `sbox3_diffUniformity` (`12`), `sbox3_maxDiffProb` (`3/64 = 0.046875`) |

## Upstream Library Reuse (`Cslib`, `CslibFrontier`, `Mathlib`)

- `Cslib.BitString`, `Cslib.BooleanFunction` (`Cslib.Foundations.Data.BitString`) and `Cslib.Crypto.Byte`, `Cslib.Crypto.bitsToFixedBytesBE` (`CslibFrontier.Crypto.Primitives.ByteString`) for S-box domains and byte parsing.
- `Cslib.BitString.equivFin`, `Cslib.BitString.flipOn`, `Cslib.BitString.dotProduct_eq_parityOn` (`CslibFrontier.Foundations.Data.BitString.*`) for bit-vector arithmetic and masks.
- `Cslib.BitString.fourierCoeff`, `Cslib.BitString.sum_fourierCoeff_sq_signVal`, `Cslib.BitString.fourierCoeff_signVal` (`CslibFrontier.Foundations.BooleanAnalysis.Fourier`) for Parseval's identity and the Walsh–Hamming distance equivalence.
- `Cslib.BitString.influence`, `Cslib.BitString.influence_signVal`, `Cslib.BitString.influence_eq_sum_fourierCoeff_sq` (`CslibFrontier.Foundations.BooleanAnalysis.Influence`) for the exact SAC dependence-matrix identification.
- `Cslib.Crypto.LinearCryptanalysis.HasLinearRelation` (`CslibFrontier.Crypto.Protocols.Cipher.LinearCryptanalysis`) for bounding linear cryptanalysis bias by `linearApproxProb`.
- `Cslib.Crypto.SPN.{SPNState, spnRoundEquiv, spnRoundsEquiv, spnSubstituteEquiv, spnBitPermuteEquiv}` (`CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks`) for the 16-round RGB SPN image cipher.
- `Cslib.Probability.DDGTree.{vonNeumann, vonNeumann_generatesWith_coin, expectedFlipsWith_coin_vonNeumann}` (`CslibFrontier.Probability.DDGTree.Biased`) for unbiasedness and expected flip cost of the Von Neumann extractor.

## Formalization Notes

1. **Section 3.3 mutation fallback (`paper.md:187`, `arXiv:2206.09424`)**: In the combined
   crossover–mutation step restoring bijectivity, the paper states that if flipping each of the 8
   bits from right to left fails to produce a unique byte, one simply adds `1` to the original
   element. In `Papers.arxiv_2206_09424.paperMutationStep_mem_of_even` (with concrete non-vacuous
   witness `Papers.arxiv_2206_09424.exists_paperMutationStep_collision` on a 9-element set leaving
   247 unused bytes), we prove that for every even byte `v`, adding `1` coincides with flipping
   bit `0` (`v + 1 = v ⊕ 1`), which was already checked and rejected, so a single `+ 1` fallback
   cannot restore uniqueness in general. Iterated `+ 1 (mod 256)` linear probing
   (`Papers.arxiv_2206_09424.iteratedProbeRepair`) resolves this sharply and unconditionally
   guarantees a bijective `8`-bit S-box (`Papers.arxiv_2206_09424.repairSboxBijective_bijective`).

2. **Section 4.1 Walsh spectrum notation and nonlinearity summary (`paper.md:75, 208, 214, 217`,
   `arXiv:2206.09424`)**: The printed Walsh sum (`paper.md:214`) writes the summation index as `φ`
   instead of `x`, and the dot-product display (`paper.md:217`) interchanges `⊕` and `+`; we
   formalize the standard Walsh–Hadamard transform using the `𝔽₂ⁿ` inner product
   `x · φ = ⊕_i (x_i ∧ φ_i)` and prove Eq. (1) equals the exact minimum Hamming distance to affine
   Boolean functions (`Papers.arxiv_2206_09424.nonlinearity_le_hammingDist_affine`,
   `Papers.arxiv_2206_09424.exists_affineBool_hammingDist_eq_nonlinearity`). The S-box
   nonlinearity values `105`, `104`, and `108` reported for Tables 1a, 1b, and 1c correspond to
   the truncated mean of the `8` coordinate nonlinearities — formally verified as exact rationals
   `421/4 = 105.25` (`Papers.arxiv_2206_09424.sbox1_meanNonlinearity`), `209/2 = 104.5`
   (`Papers.arxiv_2206_09424.sbox2_meanNonlinearity`), and `433/4 = 108.25`
   (`Papers.arxiv_2206_09424.sbox3_meanNonlinearity`) — whereas the cryptographic minimum across
   all `255` nonzero linear component functions of Optimized Sbox-3 is `92`
   (`Papers.arxiv_2206_09424.sbox3_minNonlinearity`), which yields its exact linear approximation
   probability `9/64 = 0.140625` via `Papers.arxiv_2206_09424.linearApproxProb_eq_of_bijective`.

3. **Section 4.2 SAC mean vs. Eq. (3) offset (`paper.md:237, 240`, `arXiv:2206.09424`)**: Eq. (3)
   defines the mean absolute offset `S(g) = (1/n²) ∑ |1/2 - Q_{r,w}(g)|`, while the text
   (`paper.md:237`) reports `0.501465`, which is the mean of the dependence-matrix entries
   `Q_{r,w}(g)`. Both exact rational values are verified for Optimized Sbox-3:
   `Papers.arxiv_2206_09424.sbox3_sacMean` (`1027/2048 = 0.50146484375`, agreeing with `0.501465`
   to `< 10⁻⁶`) and `Papers.arxiv_2206_09424.sbox3_sacOffset` (`59/2048 = 0.02880859375`).

4. **Section 4.3 BIC indices and distinct-bit restriction (`paper.md:255, 262, 266`,
   `arXiv:2206.09424`)**: Eq. (5) prints `corr(b_j^{e_i}, b_j^{e_i'})` for `corr(b_j^{e_i}, b_k^{e_i})`,
   and Eq. (6) takes the maximum over `1 ≤ j, k ≤ n` without excluding `j = k`. As proved in
   `Papers.arxiv_2206_09424.boolCorr_self_eq_one_of_nonconst` and
   `Papers.arxiv_2206_09424.bicPair_self_eq_one_of_nonconst`, allowing `j = k` forces the
   maximum to equal `1` whenever any avalanche variable is non-constant; `bicScore` therefore
   restricts to distinct output bits `j ≠ k`. The reported average BIC-SAC score (`0.49937`) is
   verified as the exact rational `7159/14336 ≈ 0.4993722`
   (`Papers.arxiv_2206_09424.sbox3_bicSacMean`, within `3 × 10⁻⁶` of `0.49937`).

5. **Pseudocode loop bounds (`paper.md:57, 500–501`, `arXiv:2206.09424`)**: The pseudocode loops
   `0 ... (|RandomBits| div 8)` in `SboxConstruction` and `0 ... 16` in Appendix C `ReverseSbox`
   are formalized with their intended half-open upper bounds (`0 ≤ i < ⌊|RandomBits|/8⌋` and
   `Fin 16`).
