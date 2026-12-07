# Lean 4 Formalization of `arXiv:2208.07825`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the two-phase adaptive image encryption scheme, fuzzy
control logic, decryption correctness, algebraic XOR-chaining dynamics, and security evaluation
metrics of Mahdi Shariatzadeh, Mohammad Javad Rostami, and Mahdi Eftekhari, *"An Adaptive Image
Encryption Scheme Guided by Fuzzy Models"* (`arXiv:2208.07825`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2208_07825`.

## Source & Attribution

- **Title**: *An Adaptive Image Encryption Scheme Guided by Fuzzy Models*
- **Author(s)**: Mahdi Shariatzadeh, Mohammad Javad Rostami, Mahdi Eftekhari
- **Copyright**: Copyright © 2022 Mahdi Shariatzadeh, Mohammad Javad Rostami, Mahdi Eftekhari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07825 (`arXiv:2208.07825v1`); DOI: https://doi.org/10.22111/IJFS.2023.7876
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

All definitions, algorithmic stages, and theorems live inside `namespace Papers.arxiv_2208_07825`
and are re-exported by `Papers/arxiv_2208_07825.lean`. The formalization reuses canonical upstream
carriers from `Cslib`, `CslibFrontier`, and `Mathlib`:

- `Cslib.BitString`, `Cslib.BitString.card`, `Cslib.BitString.equivFin`,
  `Cslib.BitString.blocksEquiv`, `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits`,
  `Cslib.BitString.add_self`, `Cslib.BitString.add_cancel_right`
- `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure`
- `Cslib.Crypto.cbcEncryptBlocks`, `Cslib.Crypto.cbcDecryptBlocks`,
  `Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks`,
  `Cslib.Crypto.cbcEncryptBlocks_cbcDecryptBlocks`
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.entropy`,
  `Cslib.Probability.PMF.entropy_eq_sum`, `Cslib.Probability.PMF.entropy_nonneg`,
  `Cslib.Probability.PMF.entropy_pure`, `Cslib.Probability.PMF.entropy_uniform`,
  `Cslib.Probability.PMF.entropy_le_log_card`,
  `Cslib.Probability.PMF.entropy_map_of_injective`
- `Tuple.sort`, `Tuple.monotone_sort`, `hammingDist`, `hammingDist_comm`,
  `hammingDist_triangle`, `hammingDist_eq_zero`, `hammingDist_le_card_fintype`

### Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_07825/Defs.lean` | Pixel/block/image carriers (`Cslib.BitString`), block-reshaping equivalences, tent chaotic map (Eq. 1 & Eq. 3), SHA-512 key schedule (Eq. 2 & Eq. 4), 1029-bit decryption key bijection (`DecryptionKey ≃ BitString 1029`), Section 4.1 key-space bounds (Eq. 5), and SHA-512 `Ch`/`Ma` round primitives. |
| `Papers/arxiv_2208_07825/PhaseOne.lean` | Phase 1 Step 3 (tent-map XOR), Step 4 (`Tuple.sort`-based pixel shuffling), Step 5 (sequential single-point bitwise genetic crossover and reverse-order decryption), full Phase 1 round-trip invertibility, and `Cslib` `EncScheme` instantiation. |
| `Papers/arxiv_2208_07825/SecurityMetrics.lean` | Section 4.3 Shannon entropy via `Cslib.Probability.PMF.entropy` (Eq. 6, `0 ≤ H ≤ 8`, uniform attainment, shuffle/XOR invariance), Section 4.4 Pearson correlation (Eq. 7, Cauchy–Schwarz bound `\|r\| ≤ 1`, symmetry, affine invariance), and Section 4.5 differential metrics `NPCR` (via `hammingDist`, Eq. 8) and `UACI` (Eq. 9) with sharp bounds `NPCR / 255 ≤ UACI ≤ NPCR`. |
| `Papers/arxiv_2208_07825/PhaseTwo.lean` | Gaussian Mamdani fuzzy controllers (`FIS1`, `FIS2`) with centroid defuzzification proved to map into `[0, 1]`, chained-key AES-Chaos module and uniform-block anti-repetition, XOR-by-hash chaining via `Cslib.Crypto.cbcEncryptBlocks` with its `𝔽₂`-unipotent prefix-restoration theorem, and the main decryption correctness theorem `fullDecrypt_fullEncrypt`. |
| `Papers/arxiv_2208_07825/Witnesses.lean` | Unconditional concrete non-degenerate intended-domain witnesses (including a `16 × 16` uniform-histogram image attaining exact entropy `8`, full encryption/decryption round-trip, chained-key AES uniform-block separation, positive-variance correlation, sharp `NPCR`/`UACI` bounds, and 2-round XOR-chaining head restoration). |
| `Papers/arxiv_2208_07825.lean` | Umbrella re-export module for `Papers.arxiv_2208_07825`. |

## Source-to-Lean Correspondence

| Paper section / equation (`main.tex`) | Lean declarations (`Papers.arxiv_2208_07825.*`) |
| :--- | :--- |
| §3.1.1 Tent chaotic map, Eq. 1 (`main.tex:250-255, 417`) | `tentMap`, `tentOrbit`, `tentSeq`, `tentMap_mem_Icc`, `tentOrbit_mem_Icc`, `continuous_tentMap`, `tentMap_symm`, `tentMap_fixed_zero`, `tentMap_fixed_interior`, `abs_tentMap_sub_of_lt_half`, `abs_tentMap_sub_of_half_le` |
| §3.1.2 Pixel shuffling (`main.tex:291-297`) | `shufflePerm`, `monotone_tentSeq_comp_shufflePerm`, `pixelShuffle`, `pixelUnshuffle`, `pixelUnshuffle_pixelShuffle`, `pixelShuffle_pixelUnshuffle`, `pixelShuffleEquiv` |
| §3.1.3 Genetic crossover & reverse decryption (`main.tex:298-315`) | `singlePointCrossover`, `singlePointCrossover_involutive`, `crossoverStep`, `crossoverStep_involutive`, `geneticCrossover`, `geneticUncrossover`, `geneticUncrossover_geneticCrossover`, `geneticCrossover_geneticUncrossover` |
| §3.1.4 SHA-512 round primitives (`main.tex:325`) | `shaCh`, `shaMa`, `shaCh_apply_eq_cond`, `shaMa_apply_eq_true_iff`, `shaMa_comm_left`, `shaMa_comm_right` |
| §3.1.6 & §3.2 Mamdani `FIS1` & `FIS2` (`main.tex:367-385, 450-509`) | `GaussianMF`, `GaussianMF.eval_pos`, `GaussianMF.eval_le_one`, `OutputGrid`, `centroidDefuzz`, `centroidDefuzz_mem_Icc`, `FIS1Config`, `fis1Eval`, `fis1Eval_mem_Icc`, `FIS2Config`, `fis2Eval`, `fis2Eval_mem_Icc` |
| §3.2 Phase 1 Step 2 & Eq. 2, Eq. 4 (`main.tex:402-413, 512-515`) | `bi2de`, `keyToUnitReal`, `keyToUnitReal_mem_Ico`, `KeySchedule`, `deriveKeySchedule`, `deriveKeySchedule_x0_mem_Ico`, `deriveKeySchedule_x1_mem_Ico`, `deriveKeySchedule_x2_mem_Ico`, `deriveKeySchedule_xAes_mem_Ico`, `deriveKeySchedule_xAes_eq` |
| §3.2 Phase 1 Step 3, Eq. 3 (`main.tex:416-422`) | `tentByte`, `val_equivFin_tentByte`, `tentMask`, `xorWithMask`, `xorWithMask_involutive`, `xorWithMaskEquiv` |
| §3.2 Phase 1 complete (`main.tex:393-436`) | `Phase1Params`, `phase1Encrypt`, `phase1Decrypt`, `phase1Decrypt_phase1Encrypt`, `phase1Encrypt_phase1Decrypt`, `phase1EncScheme` |
| §3.2 Phase 2 AES-Chaos module (`main.tex:511-516`) | `aesChainEncrypt`, `aesChainDecrypt`, `aesChainDecrypt_aesChainEncrypt`, `aesChainEncrypt_breaks_uniform_blocks`, `aesChaosEncrypt`, `aesChaosDecrypt`, `aesChaosDecrypt_aesChaosEncrypt`, `aesChaosEncrypt_aesChaosDecrypt` |
| §3.2 Phase 2 XOR-by-hash module & 15-round cap (`main.tex:448, 518`) | `xorHashBlocksEncrypt`, `xorHashBlocksDecrypt`, `xorHashBlocksDecrypt_xorHashBlocksEncrypt`, `xorHashRound`, `xorHashInvRound`, `xorHashInvRound_iterate_xorHashRound_iterate`, `xorHashBlocksEncrypt_iterate_two_pow_prefix`, `xorHashBlocksEncrypt_two_head`, `xorHashBlocksEncrypt_sixteen_prefix` |
| §3.2–§3.3 Full adaptive scheme & 1029-bit decryption (`main.tex:386-526`) | `DecryptionKey`, `decryptionKeyEquiv`, `DecryptConfig`, `EncryptConfig`, `xorHashLoop`, `fullEncrypt`, `fullDecrypt`, `fullDecrypt_fullEncrypt`, `fullEncrypt_key_components` |
| §4.1 Key space, Eq. 5 (`main.tex:533-540`) | `card_decryptionKey`, `keySpace_precision_bounds` |
| §4.3 Information entropy, Eq. 6 (`main.tex:572-579`) | `pixelPMF`, `imageEntropy`, `imageEntropy_eq_paper_formula`, `imageEntropy_nonneg`, `imageEntropy_le_eight`, `imageEntropy_const`, `imageEntropy_eq_eight_of_uniform`, `imageEntropy_pixelShuffle`, `imageEntropy_xorWithMask_const` |
| §4.4 Correlation of adjacent pixels, Eq. 7 (`main.tex:707-720`) | `sampleMean`, `sampleVariance`, `sampleCovariance`, `pearsonCorr`, `sampleVariance_nonneg`, `sampleVariance_eq_zero_iff_const`, `sq_sampleCovariance_le_mul_sampleVariance`, `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `pearsonCorr_comm`, `pearsonCorr_add_const_left`, `pearsonCorr_const_mul_left` |
| §4.5 Differential attacks: NPCR & UACI, Eqs. 8–9 (`main.tex:784-807`) | `npcr`, `uaci`, `npcrGrid`, `uaciGrid`, `npcr_eq_sum`, `npcr_nonneg`, `npcr_le_one`, `npcr_comm`, `npcr_triangle`, `npcr_eq_zero_iff`, `uaci_nonneg`, `uaci_le_one`, `uaci_comm`, `uaci_triangle`, `uaci_eq_zero_iff`, `npcr_div_255_le_uaci`, `uaci_le_npcr`, `npcr_pixelShuffle`, `uaci_pixelShuffle`, `npcr_xorWithMask` |

## Formalization Notes

1. **Parameterized standard cryptographic primitives (`SHA-512`, `AES-128`)**: The paper invokes
   NIST FIPS 180-4 SHA-512 (`main.tex:317-336`) and NIST FIPS 197 AES-128 (`main.tex:338-366`) as
   black-box building blocks. Our formalization models SHA-512 as a function into `BitString 512`
   and AES-128 as a keyed permutation `Block128 → Equiv.Perm Block128` (matching `Cslib.Crypto.PRP`),
   while also formalizing the Boolean round primitives `Ch` and `Ma` from the Figure 2 caption
   (`main.tex:325`). As a minor typographic note, the Figure 2 caption (`main.tex:327`) prints the
   SHA-256 rotation counts `(2, 13, 22)` and `(6, 11, 25)` (with `E >>> 13` in place of `A >>> 13`)
   rather than the NIST FIPS 180-4 SHA-512 constants `(28, 34, 39)` and `(14, 18, 41)`; decryption
   correctness of the proposed image encryption scheme holds for every hash function into
   `BitString 512`.
2. **Unspecified numeric parameters and absent arXiv figure assets**: The staged arXiv TeX source
   (`main.tex`) references external figure images (`fig:fis1`, `fig:fis2`, `fig:tent`, etc.) that
   are not bundled alongside `main.tex`, and does not tabulate numeric Gaussian means/widths,
   checkpoints `T₁, T₂`, tent parameter `μ`, or the exact crossover cut-point extraction rule.
   Rather than fixing arbitrary undocumented numbers, the formalization parameterizes `FIS1Config`,
   `FIS2Config`, `Phase1Params`, and `EncryptConfig` over arbitrary valid Gaussian membership
   functions (`σ > 0`), nonempty output discretization grids in `[0, 1]`, and arbitrary thresholds,
   proving all range bounds and `fullDecrypt_fullEncrypt` universally while supplying concrete
   instantiations in `Witnesses.lean`.
3. **Quantization in Eq. 3 (`main.tex:420`)**: The real-to-byte map
   `t_i = mod(x_i × 10¹⁴, 256)` is formalized via `⌊x_i * 10¹⁴⌋₊ % 256` (`tentByte`), ensuring
   that every byte falls in `{0, …, 255}` (`BitString 8`).
4. **Algebraic periodicity of the XOR-by-hash loop (`main.tex:448, 518`)**: Recognizing that one
   round of the paper's XOR-by-hash module is identically `Cslib.Crypto.cbcEncryptBlocks id hash`,
   we prove in `xorHashBlocksEncrypt_iterate_two_pow_prefix` that `2^k` iterations restore the
   first `2^k - 1` 512-bit blocks identically to their inputs (in particular, 2 rounds restore
   block 0 in `xorHashBlocksEncrypt_two_head`, and 16 rounds restore the first 15 blocks in
   `xorHashBlocksEncrypt_sixteen_prefix`). This provides a rigorous `𝔽₂`-algebraic counterpart to
   the paper's empirical remark at `main.tex:448` that repeating XOR-by-hash beyond 15 times can
   degrade dynamic diversity.
5. **Key-space calculation in Section 4.1 (`main.tex:536-539`, Eq. 5)**: We verify both the exact
   1029-bit decryption-key cardinality `Fintype.card DecryptionKey = 2 ^ 1029` (`card_decryptionKey`)
   and the exact arithmetic inequality `2¹⁰⁷⁵ < 2¹⁰²⁹ · 10¹⁴ < 2¹⁰⁷⁶` (`keySpace_precision_bounds`).
   Note that because `(x₀, x₁, x₂, phase2Key, x_AES)` are deterministically derived from
   `SHA-512(primaryKey)` (`main.tex:402-413`), those real parameters do not add independent entropy
   beyond the 1029-bit key itself.
6. **Empirical benchmark tables**: Tables 2–5 and Figures 8–9 in Section 4 report empirical
   simulations on standard test images (Lena, Cameraman, Baboon, Plain, Ship, Peppers) whose pixel
   files are absent from the source; we formalize the exact mathematical definitions and general
   theoretical properties of all four evaluation metrics (Key Space, Shannon Entropy, Pearson
   Correlation, NPCR, and UACI).
