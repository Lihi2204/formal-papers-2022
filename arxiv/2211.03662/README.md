# A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder (`arXiv:2211.03662`)

Lean 4 formalization of the mathematical structures, chaotic-map equations, DNA coding rules, reduced-dimension symmetric encryption/decryption pipeline, information-theoretic entropy/secrecy properties, convolutional architecture counts, and keyspace bounds from `arXiv:2211.03662`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder*
- **Author(s)**: Fawad Ahmed, Muneeb Ur Rehman, Jawad Ahmad, Muhammad Shahbaz Khan, Wadii Boulila, Gautam Srivastava, Jerry Chun-Wei Lin, William J. Buchanan
- **Copyright**: Copyright © 2022 the author(s)
- **Source**: https://arxiv.org/abs/2211.03662 (`arXiv:2211.03662`); DOI: https://doi.org/10.1145/3570165
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source manuscript (`main.tex`, `arXiv:2211.03662`) is an applied cryptography and deep-learning paper containing zero formal theorem environments; its empirical sections evaluate a trained Keras/TensorFlow convolutional autoencoder on the Kodak dataset (Section 4.1, Tables 3–4) and a MATLAB R2020b image-encryption implementation via histograms, correlation scatter plots, and empirical metrics (Sections 4.2 and 5.1–5.2, Table 5). Those empirical experiments and visual plots lie outside deductive verification.

All well-posed mathematical definitions, equations, combinatorial classifications, algebraic invertibility properties, information-theoretic entropy and secrecy statements, architectural dimension/parameter counts, and keyspace inequalities appearing in the compiled manuscript are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2211_03662`.

## Modules and Main Results

| Module | Source Reference (`main.tex`) | Key Declarations (`Papers.arxiv_2211_03662.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2211_03662/DnaCoding.lean` | Section 3.2 (`L391-L411`, Table 1), Section 4.2 (`L730-L739`) | `DnaBase`, `DnaRule`, `IsComplementaryCoding`, `card_bijections_bitVec2_dnaBase`, `complementaryCoding_iff_exists_dnaRule`, `card_complementaryCodings`, `card_complementPreserving_perms`, `encodePixel_200_R2`, `decodePixel_TACA_R2`, `dnaXor`, `dnaPixelDiffuseEquiv`, `dnaPixelDiffuse_sameRule` |
| `Papers/arxiv_2211_03662/ChaoticMaps.lean` | Section 3.1 (`L291-L388`, Eqs. (1)–(5)), Section 4.2 (`L724, L732`) | `TdErcsParams`, `tdErcsStep`, `tdErcsOrbit`, `tdErcsStep_ellipse_invariant`, `tdErcsStep_on_ellipse`, `tdErcsStep_involutive`, `tdErcsReflectSlope_eq_tan`, `tdErcsOrbit_on_ellipse`, `IntertwiningParams`, `intertwiningStep`, `intertwiningStep_mem_Ico`, `realMod`, `chirikovPaperStep`, `chirikovStandardStep`, `chirikovStandardStep_leftInv`, `chirikovStandardStep_rightInv`, `NcaValidParams`, `ncaStep`, `ncaStep_pos` |
| `Papers/arxiv_2211_03662/EncryptionScheme.lean` | Section 4.2 (`L720-L740`), Section 5.2 (`L754`) | `GrayscaleImage`, `EncryptionKeyAux`, `EncryptionKey`, `encryptGrayscale`, `decryptGrayscale`, `decryptGrayscale_encryptGrayscale`, `encryptGrayscale_decryptGrayscale`, `permuteCols_permuteRows_comm`, `histCount_permuteRows`, `histCount_permuteCols`, `dnaLayer_sameRule_eq_xorImage`, `grayscaleEncScheme`, `grayscaleEncScheme_ciphertextDist_uniform`, `grayscaleEncScheme_perfectlySecret_of_uniform_mask1`, `grayscale_perfectlySecret_keySpace_ge`, `ideal_byte_entropy_eq_eight`, `byte_entropy_bounds`, `grayscale_ciphertext_entropy_eq` |
| `Papers/arxiv_2211_03662/AutoencoderAndMetrics.lean` | Section 4.1 (`L451-L482`, Table 2), Sections 4.1 & 5.2 (`L518, L760`), Section 5.3 (`L768-L787`, Table 6) | `Conv2DLayer`, `encoder_trainable_params`, `decoder_trainable_params`, `latent_vector_size`, `compression_ratio_six`, `latentReshapeEquiv`, `npcr_bounds`, `npcr_eq_zero_iff`, `uaci_bounds`, `uaci_eq_zero_iff`, `mse_eq_zero_iff`, `psnr_strictAnti_mse`, `proposed_keyspace_eq_ieee_pow`, `proposed_keyspace_gt_brute_force`, `proposed_keyspace_bit_bounds`, `proposed_keyspace_gt_table6` |
| `Papers/arxiv_2211_03662.lean` | Umbrella export | Re-exports all four modules above. |

### Upstream Library Reuse

- `Cslib.Crypto.Protocols.PerfectSecrecy.Basic`: `EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`.
- `Cslib.Probability.PMF`: `uniformOfFintype`, `uniformOfFintype_map_equiv`.
- `CslibFrontier.Probability.Entropy`: `Cslib.Probability.PMF.entropy`, `entropy_uniform`, `entropy_nonneg`, `entropy_le_log_card`.
- `Mathlib`: `Int.fract`, `BitVec`, `LawfulXor`, `Equiv.xor`, `Matrix`, `Real.sin`, `Real.tan`, `Real.sqrt`, `Real.logb`.

## Formalization Notes

The following observations record minor notation, boundary, and specification clarifications encountered while translating `main.tex` (`arXiv:2211.03662`):

1. **TD-ERCS reflection slope denominator and boundary endpoints (`main.tex:314, 326-329, 338`)**:
   - In the slope update equation (`main.tex:314`), the denominator is printed as `1 + 2 k_{n-1} k'_{n-m} - k (k'_{n-m})^2` with an unindexed symbol `k`. The geometric reflection identity for a line of slope `k = tan θ` reflecting across a tangent of slope `k' = tan φ` has coefficient `1`, namely `(2 k' - k + k k'²) / (1 + 2 k k' - k'²)`, which is proved in `Papers.arxiv_2211_03662.tdErcsReflectSlope_eq_tan` and used in `tdErcsReflectSlope`.
   - The parameter box (`main.tex:338`) lists `x₀ ∈ [-1, 1]`, while `y₀ = μ √(1 - x₀²)` and `k'₀ = -(x₀ / y₀) μ²` (`main.tex:326-329`). At the endpoints `x₀ = ±1`, `y₀ = 0` (`Papers.arxiv_2211_03662.tdErcsY0_eq_zero_at_boundary`), so the initial tangent slope requires `x₀ ∈ (-1, 1)` to avoid division by zero. The ellipse invariant `tdErcsOrbit_on_ellipse` nevertheless holds for all `x₀ ∈ [-1, 1]`.

2. **Intertwining map range `[0, 1)` and delimiter typo (`main.tex:351-356`)**:
   - Equation (2) (`main.tex:353`) omits one closing parenthesis in `Z_{n+1} = (λ × (X_{n+1} + Y_{n+1} + A_3) × sin(Z_n) mod(1)`, interpreted naturally as `Int.fract (λ * (X' + Y' + A₃) * sin Z)`.
   - Although `main.tex:356` writes `Xₙ, Yₙ, Zₙ ∈ (0, 1)` with `0 ≤ λ ≤ 3.999`, reduction modulo `1` (`Int.fract`) takes values in the half-open interval `[0, 1)` (`Papers.arxiv_2211_03662.intertwiningStep_mem_Ico`). Indeed, valid parameters with `λ = 0` and an interior seed `(1/2, 1/2, 1/2) ∈ (0, 1)³` yield `Z₁ = 0 ∉ (0, 1)` (`Papers.arxiv_2211_03662.intertwiningStep_zero_hit_witness`).

3. **Chirikov map second coordinate (`main.tex:360-364`)**:
   - Equations (3)–(4) print `A_{n+1} = (A_n + B_n) mod N` and `B_{n+1} = (A_n + η sin(2π A_n / N)) mod N` (with `A_n` rather than `B_n` in the second equation). Formalized literally as `chirikovPaperStep`, this map is `N`-periodic and maps into `[0, N)²`, but fails injectivity on `[0, N)²` for `η = 3 N / 4 > 0`, where `(0, 3 N / 4)` and `(3 N / 4, 0)` collide (`Papers.arxiv_2211_03662.chirikovPaperStep_not_injective_on_Ico`). By contrast, the classical area-preserving Chirikov standard map (`chirikovStandardStep`, using `B_n` and `A_{n+1}`) is proved bijective on `[0, N)²` for every `N > 0` and `η ∈ ℝ` (`chirikovStandardStep_leftInv`, `chirikovStandardStep_rightInv`).

4. **Uncompiled DNA XOR table and key-schedule parameterization (`main.tex:413-432, 716-741`)**:
   - In `main.tex:413-432`, Table 3 (`\label{tab:dna code3}`, DNA XOR) is enclosed in `\iffalse ... \fi` and therefore excluded from compilation. Our formalization defines `dnaXor (r : DnaRule)` canonically for any Table 1 rule `r` (matching the standard Klein four-group XOR table under `R1`, `dnaXor_R1_values`) and proves exact invertibility of Steps 8–12 for arbitrary combinations of encoding, mask-encoding, XOR, and decoding rules (`dnaPixelDiffuseEquiv`, `dnaUndiffusionLayer_diffusion`).
   - Because Steps 2–12 (`main.tex:718-739`) describe the SHA-256 key derivation, chaotic permutation construction, external S-boxes (`[qayyum2020chaos]`), and chaotic rule selection in prose without closed-form formulas, `EncryptionKey` parameterizes cleanly over the resulting permutations, byte masks, bijective 8-bit S-boxes, and DNA rule matrices, isolating the exact algebraic invertibility and information-theoretic secrecy properties of the pipeline.

5. **Convolutional autoencoder prose dimension typos (`main.tex:452, 481` vs. Table 2)**:
   - Table 2 (`main.tex:461-475`) specifies input dimensions `512 × 768 × 3`, `Conv2d_3` output `64 × 96 × 32`, latent vector `196,608 × 1`, and compressed grayscale output `384 × 512`, which satisfy `64 × 96 × 32 = 196,608 = 384 × 512` (`latent_vector_size`), an exact `6 : 1` compression ratio (`compression_ratio_six`), and exact trainable parameter counts `95,840` (encoder) and `29,475` (decoder) (`encoder_trainable_params`, `decoder_trainable_params`).
   - The surrounding prose writes `512 × 786 × 3` (`main.tex:452, 481`) and `64 × 92 × 32` (`main.tex:481`), neither of which matches `196,608` or the `6 : 1` ratio (`prose_dimension_discrepancies`); the formalization follows the consistent Table 2 dimensions.
