# Semi-Assisted Signal Authentication Based on Galileo ACAS (`arXiv:2204.14026v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, protocol invariants, signal-timing bounds, and statistical authentication results in *Semi-Assisted Signal Authentication Based on Galileo ACAS* (`arXiv:2204.14026v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Semi-Assisted Signal Authentication Based on Galileo ACAS*
- **Author(s)**: Ignacio Fernandez-Hernandez, Simon Cancela, Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J. Winkel, A. Dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas
- **Copyright**: Copyright © 2022 Ignacio Fernandez-Hernandez, Simon Cancela, Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J. Winkel, A. Dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14026 (`arXiv:2204.14026v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2204_14026` across five modules:

- **`Papers/arxiv_2204_14026/AES256.lean`** — Concrete FIPS-197 AES-256 (`Nk = 8`, `Nb = 4`, `Nr = 14`) implementation under standard Lean axioms (`aes256Bytes : FixedBytes 32 → Equiv.Perm (FixedBytes 16)`):
  - Formalizes $\mathrm{GF}(2^8)$ arithmetic (`xtimeBV`, `gfMul`, `gfInv`), verifies the FIPS-197 S-box and inverse S-box lookup tables both as an explicit bijection (`aesSboxBVPerm`) and against their algebraic $\mathrm{GF}(2^8)$ inverse + affine definitions (`aesSboxBV_eq_algebraic`, `aesInvSboxBV_eq_algebraic`), and proves invertibility of the round transformations (`subBytesPerm`, `shiftRowsPerm`, `mixColumnsPerm`, `addRoundKeyPerm`).
  - Verifies the official FIPS-197 Appendix C.3 AES-256 Known-Answer Test in both directions (`aes256Bytes_fips197_testVector`).

- **`Papers/arxiv_2204_14026/Crypto.lean`** — Cryptographic operations (Equations (1)–(7)), reusing `CslibFrontier`'s FIPS 180-4 SHA-256 (`Cslib.Crypto.SHA2.sha256`), concrete FIPS-197 AES-256 (`aes256 : FixedBytes 32 → Equiv.Perm (BitString 128)`), big-endian byte/bit strings and integer decoding (`Cslib.Crypto.FixedBytes`, `Cslib.BitString`, `fixedBytesToNatBE`), symmetric block-cipher modes (`Cslib.Crypto.ofbEncryptBlocks`, `Cslib.Crypto.cbcEncryptBlocks`, `Cslib.Crypto.cbcDecryptBlocks`, `Cslib.Crypto.ofbChain`), and finite-key PRP reductions:
  - **Eq. (1)**: SHA-256 RECS decryption key derivation `recsDecryptionKey` and Slow-RECS key indexing `slrecsDecryptionKey`.
  - **Eqs. (3)–(4)**: 128-bit GST plaintext padding `ivPlaintext` (`GST_{SF,j} | 0^{96}`, proved injective and a valid SHA-256 input) and truncated IV `acasIV` / `acasIVBits`, proved equal to the 128 MSBs (`BitString.fstBits`) of the 256-bit SHA-256 digest (`acasIVBits_eq_fstBits`).
  - **Eq. (2)**: Concrete AES-256 OFB-mode zero-plaintext ciphertext block stream `randomizationCiphertext`, proved equal to both the raw OFB keystream chain (`randomizationCiphertext_eq_ofbChain`) and zero-block CBC encryption (`randomizationCiphertext_eq_cbc_zero`).
  - **Eqs. (5)–(6)**: 48-byte-per-epoch byte allocation bijection `randAllocationEquiv`, 1-based block verification `randBlockIndex_eq5_matches`, modulo delay `randomDelayPeriods` / `randomDelayMs` / `randomDelaySeconds`, worked paper examples (`paper_example_randomDelay`), and the exact uniformity characterization `uniform_randomDelayPeriods_iff` (`(Δτ_MAX + 1) ∣ 256`, with exact fiber size `64` for `Δτ_MAX = 3` in `uniform_randomDelayPeriods_max3`).
  - **Eq. (7) & Security Analysis**: Concrete AES-256 CBC-mode RECS encryption/decryption `encryptRECS` / `decryptRECS` and end-to-end recovery `acasDecryptRECS_acasEncryptRECS`, one-time deterministic-IV semantic security and PRG bounds relative to `aes256` PRP advantage (`acas_cbc_cpa_advantage_le`, `acas_ofb_cpa_advantage_le`, `acas_randomizationCiphertext_prg_advantage_le`), together with exact advantage-1 (and `1 - 2⁻¹²⁸`) breaks when the deterministic IV or shared key `K'_{j+SLRECS}` is reused across messages or across OFB and CBC (`acas_deterministicIV_cbc_cpa_advantage_eq_one`, `acas_ofb_sameIV_reuse_advantage_eq`, `acas_sharedKey_ofb_cbc_distinguisher_eq_one`).

- **`Papers/arxiv_2204_14026/SignalModel.lean`** — E6C snapshot timing, E1–E6 biases, ionospheric dispersion, frequency offset, and Annex A algebraic residual cancellation (Equations (8)–(21) and Annex A):
  - **Eqs. (8)–(12)**: Per-satellite snapshots (`snapshotStart`, `snapshotEnd`) and all-satellite combined snapshots (`allSnapshotStart`, `allSnapshotEnd`), proving earliest/latest attainment, containment (`satSnapshot_subset_allSnapshot`), optimality (`allSnapshot_isLeast_cover`), and exact spread-broadening duration (`allSnapshot_duration`).
  - **Eqs. (13)–(14)**: Narrowed post-disclosure acquisition windows (`acqStart`, `acqEnd`), proving containment inside both per-satellite and all-satellite snapshots for every cryptographic delay from Equation (6) (`cryptoAcqWindow_subset_allSnapshot`).
  - **Eqs. (15)–(19)**: E1–E6 time bias `timeBiasE1E6`, E6 satellite clock offset `satClockOffsetE6`, corrected E1 pseudorange `pseudorangeE1Corrected`, and first-order ionospheric dispersion `ionoDelay`, `ionoDispersionFactor`, `ionoDiffDelay`, including rational bounds `0.517 < f₁² / f₆² - 1 < 0.518` (`ionoDispersionFactor_galileo_bounds`) and `(f₁² / f₆² - 1)² < f₁² / f₆² - 1` (`ionoDispersionFactor_galileo_sq_lt`).
  - **Eq. (20)**: Wavelength-to-frequency ratio identity (`freqOffsetE6_eq_wavelength_ratio`) together with counterexample and repair for the additive frequency offset expression in the prose immediately following Equation (20).
  - **Eq. (21) & Annex A**: Exact algebraic cancellation of geometric range, receiver clock bias, satellite clock offset, modeled ionospheric delay, and troposphere (`pseudorangeResidual_eq_annexA`).

- **`Papers/arxiv_2204_14026/Authentication.lean`** — Statistical authentication check, Gaussian error distribution, tail bounds, and counterexamples (Equations (22)–(25) and Annex A), built on Mathlib's `ProbabilityTheory.gaussianReal`, `HasGaussianLaw`, `iIndepFun`, and `variance`:
  - **Eqs. (22)–(23)**: Per-satellite authentication indicator `measAuthIndicator` and multi-satellite product `positionAuthProduct`, proving exact universal-check equivalence (`positionAuthProduct_eq_one_iff`) and threshold monotonicity (`positionAuthProduct_mono_threshold`).
  - **Eq. (25) & Annex A**: Exact variance of the 7-term pseudorange residual under pairwise-independent square-integrable components (`variance_residualRV_eq_repaired`) and exact zero-mean Gaussian law `N(0, σ_{auth,corr}²)` under mutually independent zero-mean Gaussian errors (`residualRV_hasLaw_gaussianReal`).
  - **Eq. (24) & Confidence Intervals**: Chebyshev bound (`prob_abs_ge_le_chebyshev`), Komatu two-sided Gaussian tail bound (`gaussianReal_abs_ge_le_komatu`), rigorous proofs of the paper's `95%` (`K = 2`, `gaussian_confidence_K2_gt_95pct`) and `99.7%` (`K = 3`, `gaussian_confidence_K3_gt_997pct`) confidence intervals, and multi-satellite false-rejection union bound (`prob_position_not_authenticated_le_sum`).

- **`Papers/arxiv_2204_14026/EndToEnd.lean`** — Unified protocol theorem `acas_end_to_end_pipeline` (coupling concrete FIPS-197 `aes256`, the decoded timestamp `gstSec := (fixedBytesToNatBE gst : ℝ)`, and full Annex A pseudorange subtraction `rawPseudorangeE6` vs. `estimatedPseudorangeE6` in `positionAuthProduct`) and unconditional non-degenerate joint witness `galileo_joint_nonvacuity_witness` on a concrete 4-satellite Galileo E1B/E6C constellation, concrete `aes256`, and a 7-factor strictly positive Gaussian error space (`sevenGaussianMeasure galileoWitnessErrorVars`).

## Formalization Notes

During formalization against `arXiv:2204.14026v3`, the following local algebraic, cryptographic, and statistical observations were identified, verified by compiling theorems under standard Lean axioms, and repaired or analyzed:

1. **Missing square on the ionospheric frequency factor in Equation (25) and Annex A** (`arXiv:2204.14026v3`):
   From Annex A, the ionospheric residual enters the signed pseudorange difference linearly as $\epsilon_{I,E1}\bigl(\frac{f_1^2}{f_6^2} - 1\bigr)$. Consequently, its contribution to the variance is $\sigma_{I,E1}^2\bigl(\frac{f_1^2}{f_6^2} - 1\bigr)^2$ rather than the unsquared $\sigma_{I,E1}^2\bigl(\frac{f_1^2}{f_6^2} - 1\bigr)$ printed in Equation (25) or $\sigma_{I,E1}^2\bigl\lvert\frac{f_a^2}{f_b^2} - 1\bigr\rvert$ suggested in Annex A. For Galileo E1/E6 ($f_1 = 1575.42\text{ MHz}$, $f_6 = 1278.75\text{ MHz}$), $\frac{f_1^2}{f_6^2} - 1 \in (0.517, 0.518)$, so the unsquared formula strictly overestimates the true ionospheric variance whenever $\sigma_{I,E1}^2 > 0$ (and yields a negative term when $f_a < f_b$).
   - Counterexamples: `Papers.arxiv_2204_14026.counterexample_eq25_variance_galileo` and `Papers.arxiv_2204_14026.eq25_negative_for_lower_freq`.
   - Sharp repairs: `Papers.arxiv_2204_14026.variance_residualRV_eq_repaired` and `Papers.arxiv_2204_14026.residualRV_hasLaw_gaussianReal`.

2. **Absolute value in the Gaussian distribution claim before Equation (25)** (`arXiv:2204.14026v3`):
   The prose immediately preceding Equation (25) states that $\lvert\tau_{j,E6}^k - \hat{\tau}_{j,E6}^k\rvert$ can be modeled as a zero-mean Gaussian $N(0, \sigma_{\mathrm{auth}}^2)$, whereas Annex A states this for the signed difference $\tau_{E6}^k - \hat{\tau}_{E6}^k$. Because $\lvert X\rvert \ge 0$ assigns zero probability to $(-\infty, 0)$, $\lvert\tau_{j,E6}^k - \hat{\tau}_{j,E6}^k\rvert$ cannot follow $N(0, v)$ for any $v > 0$ (nor $v = 0$ when $\sigma_{\mathrm{auth}}^2 > 0$).
   - Counterexamples: `Papers.arxiv_2204_14026.abs_not_hasLaw_gaussianReal_of_pos` and `Papers.arxiv_2204_14026.counterexample_line287_abs_not_gaussian`.
   - Sharp repair: `Papers.arxiv_2204_14026.residualRV_hasLaw_gaussianReal` (proved for the signed residual $\tau_{E6}^k - \hat{\tau}_{E6}^k$, from which the two-sided threshold probabilities on $\lvert\tau_{E6}^k - \hat{\tau}_{E6}^k\rvert$ follow in `gaussianReal_abs_ge_le_komatu`, `gaussian_confidence_K2_gt_95pct`, and `gaussian_confidence_K3_gt_997pct`).

3. **Sign of the additive E1–E6 frequency offset after Equation (20)** (`arXiv:2204.14026v3`):
   Writing $\widehat{\Delta f}_{j,E6}^k = \Delta f_{j,E1}^k + \Delta f_{E1,E6}^k$ together with Equation (20) ($\widehat{\Delta f}_{j,E6}^k = \Delta f_{j,E1}^k \frac{\lambda_1}{\lambda_6}$) requires $\Delta f_{E1,E6}^k = \Delta f_{j,E1}^k\bigl(\frac{\lambda_1}{\lambda_6} - 1\bigr)$ rather than $\Delta f_{E1}^k\bigl(1 - \frac{\lambda_1}{\lambda_6}\bigr)$ as printed in the prose immediately following Equation (20).
   - Counterexamples: `Papers.arxiv_2204_14026.freqOffset_line255_ne_eq20` and `Papers.arxiv_2204_14026.counterexample_line255_freqOffset_sign`.
   - Sharp repair: `Papers.arxiv_2204_14026.freqOffsetE6_eq_add_repaired`.

4. **Omitted satellite clock offset in Annex A's E1 expansion** (`arXiv:2204.14026v3`):
   The parenthesized E1 pseudorange term in Annex A omits $-\delta t_{\mathrm{sat},E1}^k$, which is present in Equation (17) and cancels against $-\delta t_{\mathrm{sat},E1}^k$ from $\tau_{E6}^k$ in Annex A to produce the final seven-term residual.
   - Counterexamples: `Papers.arxiv_2204_14026.annexA_line360_residual_diff` and `Papers.arxiv_2204_14026.counterexample_annexA_line360_missing_satClock`.
   - Sharp repair: `Papers.arxiv_2204_14026.pseudorangeResidual_eq_annexA`.

5. **Typographical ciphertext block index in Equation (5)** (`arXiv:2204.14026v3`):
   In the fourth row of Equation (5), the second ciphertext block is printed as $C_8 = [B_4^{17}, \dots, B_4^{32}]$ (repeating $C_8$ from the third row) instead of $C_{11}$. The uniform 3-blocks-per-epoch bijection `Papers.arxiv_2204_14026.randAllocationEquiv` maps this slot to $C_{11}$ (`Papers.arxiv_2204_14026.randBlockIndex_eq5_matches`).

6. **Deterministic IV and cross-mode key reuse in Equations (2)–(4) and (7)** (`arXiv:2204.14026v3`):
   ACAS derives the initialization vector deterministically from public subframe time via $\mathrm{IV} = \mathrm{trunc}(128, \mathrm{SHA256}(\mathrm{GST}_{SF,j} \mid 0^{96}))$ and uses the same key $K'_{j+\mathrm{SLRECS}}$ for both the public OFB randomization stream (Eq. (2)) and CBC RECS encryption (Eq. (7)). In isolation under a fresh uniform one-time key, both deterministic-IV modes achieve semantic/PRG security relative to concrete AES-256 PRP security (`acas_cbc_cpa_advantage_le`, `acas_ofb_cpa_advantage_le`, `acas_randomizationCiphertext_prg_advantage_le`). Conversely, reusing keys across encryptions under deterministic `acasIVBits` breaks multi-query CBC IND-CPA with advantage `1` (`acas_deterministicIV_cbc_cpa_advantage_eq_one`) and OFB keystream confidentiality with advantage `1 - 2⁻¹²⁸` (`acas_ofb_sameIV_reuse_advantage_eq`), while sharing `(K'_{j+SLRECS}, IV)` between the public OFB stream `C₁` and `RECS_{j,i}` breaks CBC indistinguishability of a zero vs. non-zero first ECS block with advantage `1` (`acas_sharedKey_ofb_cbc_distinguisher_eq_one`).
