# A Novel Conservative Chaos Driven Dynamic DNA Coding for Image Encryption (`arXiv:2207.05475`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, cipher construction, invertibility/diffusion
properties, and quantitative security analysis metrics of Vinod Patidar and Gurpreet Kaur,
*"A novel conservative chaos driven dynamic DNA coding for image encryption"*
(`arXiv:2207.05475`, DOI: `10.3389/fams.2022.1100839`).

## Source & Attribution

- **Title**: *A novel conservative chaos driven dynamic DNA coding for image encryption*
- **Author(s)**: Vinod Patidar, Gurpreet Kaur
- **Copyright**: Copyright © 2022 Vinod Patidar, Gurpreet Kaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05475 (`arXiv:2207.05475v1`); DOI: https://doi.org/10.3389/fams.2022.1100839
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All deductive mathematical content in Sections 2 and 3 of `arXiv:2207.05475` is formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external megatheorems:

- **Section 2.1 (DNA coding and algebraic operations)**: exact combinatorial enumeration ($4! = 24$
  bijections, $8$ complementarity-preserving rules matching Table 2), transported basewise/wordwise
  abelian group operations (`dnaAdd`, `dnaSub`, `dnaWordAdd`, `dnaWordSub`), bijective 8-bit pixel
  coding (`encodePixel`, `decodePixel`), and full 16-entry verification of Tables 3 and 4 (Rule 4).
- **Section 2.2 (2D conservative chaotic standard map)**: lifted Chirikov standard map on
  $\mathbb{R}^2$ (global bijection, exact Fréchet derivative, $\det DT_K = 1$, symplecticity in
  $\mathrm{Sp}_2(\mathbb{R})$, preservation of 2D Lebesgue measure), canonical descent to the
  2-torus $\mathrm{AddCircle}(2\pi)^2$ (global bijection preserving product Haar measure), modular
  $[0, 2\pi)^2$ iteration matching torus dynamics, DOTP byte quantization without mod-256 wraparound,
  and 8-region equal-area phase-space partitioning. Because the image file for Figure 1 is absent
  from the staged Markdown source, the 8-region partition is formulated generally via
  `EqualAreaPartition` (each region having Lebesgue measure $\pi^2 / 2$) and instantiated with a
  concrete $4 \times 2$ rectangular grid partition (`gridPartition`).
- **Section 2.3 & Section 3.8 (Dynamic DNA image cipher and key space)**: secret key structure
  (`SecretKey`) with infinite real-parameter key space (`infinite_secretKey`), Part-I keystream
  generation (both literal and repaired Step 2), Part-II forward encryption (`encryptImage`) and
  backward decryption (`decryptImage`), exact round-trip bijectivity (`imageCipherEquiv`) and
  `Cslib.Crypto.Cipher.Correct` (`dnaImageCipher_correct`, `dnaImageCipherLiteral_correct`),
  universal first-pixel diffusion (`universal_first_pixel_diffusion`), and sharpness under two-pixel
  suffix-sum collisions (`two_pixel_sum_collision_first_pixel`).
- **Section 3.1–3.8 (Performance and security analysis metrics)**: histogram $\chi^2$, histogram
  variance (`HistVar`), literal and repaired Deviation from Ideality (`DI`), Maximum Deviation
  (`MD`), Irregular Deviation (`ID`), DNA Hamming distance (`HD`) and base ratio (`BR`), Fixed-Point
  Ratio (`FPR`), Pearson correlation (`pearsonCorr`), global and local Shannon information entropy
  (`globalEntropy`, `localEntropy`, including the block-partition concavity bound
  `localEntropy_le_globalEntropy`), perceptual metrics (`MAE`, `MSE`, `PSNR`, 2D DFT `SD` with
  Parseval bound `spectralDistortion_le_mul_sqrt_mse2D`, `SSIM`, `FSIM`), and sensitivity metrics
  (`NPCR`, `UACI`, `KS1`, `KS2`), together with exact flat-image benchmarks matching Tables 5 and 11.

Empirical experiments in the source — NIST test-suite statistical runs (Section 2.2, Figure 2),
visual plots (Figures 1, 3–5), and floating-point numerical tables on the external test images
Lena, Baboon, and Peppers (Tables 1 and 5–15) — are experimental evaluations outside deductive
proof and are not replicated as axioms.

## Modules

| Module | Source sections | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2207_05475.DNACoding` | Section 2.1, Tables 2–4 | `dnaRuleEquiv`, `card_bitPair_equiv_nucleotide`, `card_complementaryCoding`, `complementaryCodingEquiv`, `dnaAdd`, `dnaSub`, `rule4_dnaAdd_table`, `rule4_dnaSub_table`, `encodePixel`, `decodePixel` |
| `Papers.arxiv_2207_05475.StandardMap` | Section 2.2 | `standardMapLift`, `hasFDerivAt_standardMapLift`, `det_standardMapJacobian`, `standardMapJacobianSymp_mem_symplecticGroup`, `measurePreserving_standardMapLift`, `standardMapTorus`, `measurePreserving_standardMapTorus`, `standardMapMod`, `quantizeToByte_toNat_eq`, `EqualAreaPartition`, `gridPartition` |
| `Papers.arxiv_2207_05475.Cipher` | Section 2.3, Section 3.8 | `SecretKey`, `infinite_secretKey`, `keystreamFromKeyLiteral`, `keystreamFromKeyRepaired`, `literal_dotp1_xor_dotp2_eq_zero`, `repaired_dotp1_xor_dotp2_nontrivial`, `encryptImage`, `decryptImage`, `decryptImage_encryptImage`, `encryptImage_decryptImage`, `dnaImageCipher`, `dnaImageCipher_correct`, `universal_first_pixel_diffusion`, `two_pixel_sum_collision_first_pixel` |
| `Papers.arxiv_2207_05475.Metrics` | Sections 3.1–3.8 | `chiSquareHist_eq_mul_pmfChiSquare`, `chiSquareHist_eq_zero_iff`, `chiSquareHist_const`, `histVar_eq_scale_chiSquareHist`, `literalDI_eq_zero`, `repairedDI_eq_two_mul_dist`, `repairedDI_le_sqrt_chiSquare`, `dnaHammingDist_encodeImage_rule_independent`, `sum_baseRatio`, `fixedPointRatio_add_npcr`, `abs_pearsonCorr_le_one`, `globalEntropy_const`, `globalEntropy_uniform`, `globalEntropy_le_eight`, `localEntropy_le_globalEntropy`, `mae_sq_le_mse`, `spectralDistortion_le_mul_sqrt_mse2D`, `ssim_self`, `abs_ssim_le_one`, `fsim_self`, `fsim_bounds` |
| `Papers.arxiv_2207_05475.Witnesses` | Benchmarks & non-vacuity | `sampleSecretKey`, `witness_cipher_roundtrip_and_diffusion`, `witness_uniformImage256`, `witness_allBlack200_benchmarks`, `witness_local_lt_global_entropy` |
| `Papers.arxiv_2207_05475` | Umbrella export | Re-exports all five submodules above |

## Upstream Carriers Reused

- `PaperLib.InformationTheory.Coding.DNACode.Basic`: `InformationTheory.Coding.Nucleotide`,
  `Nucleotide.compl`, `InformationTheory.Coding.DNAWord`.
- `CslibFrontier.Crypto.Computational.Encryption.Cipher`: `Cslib.Crypto.Cipher`,
  `Cslib.Crypto.Cipher.Correct`.
- `Cslib.Probability.PMF` & `Cslib.Probability.StatisticalDistance`: `Cslib.Probability.PMF.uniformOfFintype`,
  `Cslib.Probability.PMF.instMetricSpace` (`dist`).
- `CslibFrontier.Probability.Entropy`: `Cslib.Probability.PMF.entropy`, `entropy_pure`,
  `entropy_uniform`, `entropy_le_log_card`, `sum_mul_entropy_le_entropy_bind`.
- `CslibFrontier.Probability.ChiSquare`: `Cslib.Probability.PMF.chiSquare`, `chiSquare_eq_sum`,
  `chiSquare_eq_zero_iff`, `dist_le_sqrt_chiSquare_div_two`.
- `CslibFrontier.Foundations.Analysis.Fourier.ZModProd`: `ZMod.dftProd`, `ZMod.dftProd_injective`,
  `ZMod.sum_norm_sq_dftProd`.
- `Mathlib.InformationTheory.Hamming`, `Mathlib.Analysis.Fourier.AddCircle`,
  `Mathlib.LinearAlgebra.SymplecticGroup`, `Mathlib.Data.BitVec`.

## Formalization Notes

1. **Step 2 `DOTP2` coordinate typo (`paper.md:162-163`, `arXiv:2207.05475`)**:
   Step 2 states in prose (`paper.md:159`) that both iterates $X$ and $Y$ are used to generate
   `DOTP1` and `DOTP2`, but the displayed equations (`paper.md:162-163`) both write $X_{N+k}$.
   Under the literal displayed equations (`keystreamFromKeyLiteral`),
   `Papers.arxiv_2207_05475.literal_dotp1_xor_dotp2_eq_zero` and
   `Papers.arxiv_2207_05475.computeDOTP_literal_eq_pidt_xor_cidt` prove that
   `DOTP1(k) ⊕ DOTP2(k) = 0` identically, causing the chaotic one-time mask to cancel out in
   Step 8. Replacing $X_{N+k}$ by $Y_{N+k}$ in `DOTP2(k)` (`keystreamFromKeyRepaired`) restores a
   non-trivial XOR mask, witnessed symbolically by
   `Papers.arxiv_2207_05475.repaired_dotp1_xor_dotp2_nontrivial`. Both versions satisfy exact
   round-trip invertibility (`dnaImageCipher_correct` and `dnaImageCipherLiteral_correct`).

2. **Section 3.1(ii) Deviation from Ideality (`paper.md:263`, `arXiv:2207.05475`)**:
   The printed formula $DI = \frac{1}{H \times W} \sum_{i=0}^{255} (f_i(C) - f_0)$ omits absolute
   values around $f_i(C) - f_0$. Because $\sum_{i=0}^{255} f_i(C) = H \times W = 256 f_0$,
   `Papers.arxiv_2207_05475.literalDI_eq_zero` proves that the printed expression equals `0`
   identically for every image (including maximally non-uniform flat images such as `AllBlack`).
   Restoring absolute values (`repairedDI`) matches twice the statistical distance to the uniform
   pixel distribution (`repairedDI_eq_two_mul_dist`), vanishes if and only if the histogram is
   uniform (`repairedDI_eq_zero_iff`), evaluates to `255 / 128` on flat images (`repairedDI_const`,
   `witness_allBlack200_benchmarks`), and satisfies $DI_{\mathrm{abs}}(I) \le \sqrt{\chi^2(I) / L}$
   (`repairedDI_le_sqrt_chiSquare`).

3. **Section 3.8 Key-space arithmetic (`paper.md:554-555`, `arXiv:2207.05475`)**:
   For the discrete precision-$10^{-14}$ count on $(0, 2\pi)^2$, the printed expression
   $(2\pi \times 10^{-14})^2$ carries a negative exponent and evaluates to strictly less than `1`
   (`Papers.arxiv_2207_05475.keySpace_initCond_printed_lt_one`), whereas the intended count
   $(2\pi \times 10^{14})^2$ exceeds $3.6 \times 10^{29}$ (`keySpace_initCond_intended_gt`).
   Similarly, the strict integer range $0 < N < 1000$ contains `999` values rather than `10^3`
   (`Papers.arxiv_2207_05475.card_valid_skip_count`). Over real parameters $K > 18$, the
   mathematical key space is infinite (`Papers.arxiv_2207_05475.infinite_secretKey`).

4. **Section 3.4 Flat-image correlation (`paper.md:366, 377, 379`, `arXiv:2207.05475`)**:
   For constant images (`AllBlack`, `AllWhite`), `Papers.arxiv_2207_05475.sampleVar_const` shows
   that the sample variance vanishes, so the denominator $\sqrt{\sigma_x^2 \sigma_y^2}$ in the
   Pearson correlation formula (`paper.md:366`) is zero; the positive values (`0.5774`) recorded
   in Table 10 for constant plain images rely on a numerical convention not reflected in the
   displayed formula.
