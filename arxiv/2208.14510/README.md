# Reversible Data Hiding in Encrypted Domain with Public Key Embedding Mechanism (`arXiv:2208.14510`)

## Source & Attribution

- **Title**: *Reversible Data hiding in Encrypted Domain with Public Key Embedding Mechanism*
- **Author(s)**: Yan Ke, Minqing Zhang, Xinpeng Zhang, Yiliang Han, Jia Liu
- **Copyright**: Copyright © 2022 Yan Ke, Minqing Zhang, Xinpeng Zhang, Yiliang Han, Jia Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14510 (`arXiv:2208.14510`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the cryptographic schemes and theoretical correctness, security, and
entropy results of `arXiv:2208.14510` in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **LWE public-key encryption** ([LWE.lean](Papers/arxiv_2208_14510/LWE.lean)): prime- and general-modulus single-bit
  Regev-style LWE encryption (Section III.B.2.c, Definitions 1–4, Eqs. (13)–(23)), including the
  rounded Gaussian noise measure `χ = Ψ̄_{α q}`, algebraic decryption identity
  `λ = eᵀ a_r + m · ⌊q / 2⌋`, lossless decryption under `|eᵀ a_r| < ⌊q / 4⌋`, agreement with
  `Cslib.Crypto.LWE.decode` for `q = 2^w` (`w ≥ 2`), ciphertext independence under fresh
  randomness, and ciphertext uniformity under a uniform secret key over prime `q`.
- **DE-SBED & PVO** ([DifferenceExpansion.lean](Papers/arxiv_2208_14510/DifferenceExpansion.lean)): Tian's invertible
  Difference Expansion transform (Eqs. (1)–(7)), exact equivalence of 8-bit grayscale bounds
  Eqs. (8)–(9) with Eqs. (10)–(11), 8-bit MSB non-overflow guarantee, fidelity distortion bounds
  under Eq. (12), descending Pixel Value Ordering (PVO) existence, reversibility, and total
  difference bound, encrypted-domain bit-shift embedding, private-user and public-server recovery
  (`PSNR₂ = ∞`, `PSNR₃ = ∞`), 100% extraction accuracy in both cases, the `0.5` bpp maximum DE
  embedding rate, and the `O(n²)` vs. `O(n)` key-distribution comparison (Section I).
- **PKR-ER** ([PKRER.lean](Papers/arxiv_2208_14510/PKRER.lean)): quantization step `Q_step = ⌊q / 2^(N + 2)⌋`, sign factor
  `γ` (Eq. (24)), `N`-bit binary-decimal bijection (Eq. (25)), ciphertext recoding (Eq. (26)),
  direct lossless decryption `Dec_s(c') = m` (`PSNR₁ = ∞`, Eqs. (27), (29)–(30)), separable private
  extraction (Eq. (28) and an anchor-referenced exact extraction valid for all moduli
  `q ≥ 2^(N + 2)`), `N` bpb (`8N` bpp) embedding rate, minimum noise parameter
  `α_min = 2 √n / q`, and the Gaussian decryption-error Mills-ratio bound (repaired Eq. (31)) with
  monotonicity in `N` and `α`.
- **Security & Information Entropy** ([Security.lean](Papers/arxiv_2208_14510/Security.lean)): one-way attribute of the
  public embedding key (Eqs. (32)–(36)), independence of `γ` from plaintext `m` and secret key `s`,
  Bayesian posterior invariance (`Cslib.Probability.PMF.posteriorDist`), continuous Gaussian and
  discrete symmetric sign distributions, consistent security preserving uniform ciphertext
  distributions on `ZMod q`, ideal Galois-field entropy `H_ideal = log₂ q`
  (`Cslib.Probability.PMF.entropy_uniform`), and entropy non-decrease `H(c') ≥ H(c)` under
  independent ciphertext recoding.

Empirical MATLAB simulations, USC-SIPI image distortion tables, runtime measurements, and informal
asymptotic comparison tables (Tables IV–VIII and Figures 6–11) are experimental evaluations rather
than mathematical theorems and are outside the formalization scope.

## Main Results

All declarations live in `namespace Papers.arxiv_2208_14510` and are re-exported by
[Papers/arxiv_2208_14510.lean](Papers/arxiv_2208_14510/).

| Source Reference | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Section I, advantage (c) | `symmetric_key_count_vs_public` | Pairwise symmetric keys `n(n-1)/2` vs. `n` public key pairs |
| Section III.B.1, Eqs. (1)–(7) | `deEquiv`, `de_inv_left`, `de_inv_right`, `deEmbedPair_reversible` | Tian's DE bijection, embedding, LSB extraction, and recovery |
| Section III.B.2.b, Eqs. (8)–(12) | `de_range_iff_eq10`, `de_embed_range_iff_eq11`, `de_expandable_bits_bound`, `de_embed_distortion_bounds` | Grayscale overflow equivalence, 8-bit shift safety, and fidelity bounds |
| Section III.B.2.a | `exists_pvo_perm`, `pvo_restore`, `pvo_adjacent_diff_nonneg`, `pvo_sum_adjacent_diff_le_range` | Descending PVO permutation, reversibility, and adjacent-difference sum bound |
| Section III.B.2.c, Defs. 1–4, Eqs. (13)–(23) | `discreteGaussianZMod`, `isProbabilityMeasure_discreteGaussianZMod`, `lweQuantVar_lweEncrypt`, `lweDecrypt_lweEncrypt_eq`, `lweDecryptResidue_eq_cslib_decode` | LWE cryptosystem, algebraic decryption identity, and lossless decryption |
| Sections III.B.4–7, IV.A.1 | `desbed_direct_decrypt_eq_deEmbed`, `desbed_private_extract_correct`, `desbed_private_recover_correct`, `desbed_server_recover_correct`, `desbed_server_extract_correct`, `desbed_max_embedding_rate`, `desbed_nonvacuous` | DE-SBED encrypted-domain reversibility (`PSNR₂ = PSNR₃ = ∞`), 100% extraction, `≤ 0.5` bpp |
| Section IV.B.1 | `lweEncryptPMF_independent_pair`, `lwe_ciphertext_uniform_of_secret_uniform` | Independent ciphertexts under fresh `a_r`; uniform `c` under uniform secret `s` |
| Section III.C, Eqs. (24)–(28), Section IV.A.2, Eqs. (29)–(30) | `bitsToNat_lt`, `natToBits_bitsToNat`, `bitsToNat_natToBits`, `pkr_decrypt_embed_correct`, `pkr_extract_correct`, `pkr_extract_paper_correct_of_mod_le_one`, `pkr_separable_decryption_extraction`, `pkr_embedding_rate_bits`, `pkrAlphaMin`, `pkr_alpha_min_iff`, `pkr_paper_params_nonvacuous` | PKR-ER direct lossless decryption (`PSNR₁ = ∞`), separable extraction, and `N` bpb rate |
| Section IV.A.2.a, Eq. (31) | `erfc_mills_upper_bound`, `pkr_decryption_error_bound`, `pkr_decryption_error_bound_mono`, `pkr_eq31_counterexample` | Repaired Mills-ratio Gaussian tail bound, monotonicity in `(N, α)`, and counterexample |
| Section IV.B.2, Eqs. (32)–(36) | `pkrSign_eq_of_small_noise`, `pkrSign_indep_of_plaintext_and_secret`, `pkr_sign_posterior_eq_prior`, `pkr_sign_prob_gaussian_eq_half`, `pkr_sign_prob_discrete_symmetric` | PEK sign-factor independence from `(m, s)`, posterior invariance, and symmetry |
| Section IV.B.2 | `pkr_marked_ciphertext_uniform`, `pkr_lwe_marked_ciphertext_uniform`, `pkr_ideal_entropy_eq_log2`, `pkr_entropy_le_ideal`, `pkr_entropy_marked_ge`, `pkr_entropy_marked_uniform_eq` | Uniformity of marked ciphertexts, ideal entropy `log₂ q`, and `H(c') ≥ H(c)` |

## Formalization Notes

During formalization of `arXiv:2208.14510`, four statement-level subtleties and discrepancies were
identified and resolved with compiling witnesses under standard Lean axioms:

1. **PKR-ER extraction formula Eq. (28) when `q % 2^(N + 2) ≥ 2` (Sections III.C.6 & IV.A.2.b):**
   Eq. (28) writes branches 2–4 using `2^(N + 1)` and `2^(N + 2)` in place of `⌊q / 2⌋ / Q_step`
   and `q / Q_step`. When `q % 2^(N + 2) ≤ 1`—which holds for the paper's primary experimental
   moduli `q = 57601` (`n = 240`, `N ≤ 6`) and `q = 78401` (`n = 280`, `N ≤ 4`)—the literal formula
   `pkrExtractPaper` (with floor on branches 1 and 3) recovers `m_e` exactly for all
   `|eᵀ a_r| < Q_step` (`pkr_extract_paper_correct_of_mod_le_one`). When `q % 2^(N + 2) ≥ 2`—which
   occurs for the Table V prime `q = 144407` at `n = 380, N = 2` (`q % 16 = 7`)—the literal formula
   can return `-1` for `m_e = 0` even when `|eᵀ a_r| = 1 < 9025 = Q_step`
   (`pkr_extract_paper_counterexample_table5`). Referencing each quadrant's exact integer anchor
   (`0`, `⌊q / 2⌋`, `q`) in `pkrExtract` yields exact extraction for every `q ≥ 2^(N + 2)` and
   every `|eᵀ a_r| < Q_step` (`pkr_extract_correct`), while coinciding with Eq. (28) whenever
   `q % 2^(N + 2) ≤ 1`.
2. **Sufficiency vs. strict necessity in Eq. (30) (Section IV.A.2.a):**
   Section IV.A.2.a describes `|eᵀ a_r| < ⌊q / 2^(N + 2)⌋` as necessary and sufficient for lossless
   direct decryption. The bound is indeed sufficient uniformly over all `m ∈ {0, 1}` and
   `m_e ∈ {0, ..., 2^N - 1}` (`pkr_decrypt_embed_correct`). However, it is not strictly necessary:
   when `q % 2^(N + 2) ≥ 4` (for example prime `q = 23, N = 1`, `Q_step = 2`), noise
   `|eᵀ a_r| = 2 = Q_step` still decrypts losslessly for every `(m, m_e)`
   (`pkr_decrypt_eq30_not_necessary`).
3. **Exponent denominator in the Gaussian decryption-error bound Eq. (31) (Section IV.A.2.a):**
   For `X ~ N(0, (d / 2) α²)` (standard deviation `√(d / 2) · α`, as stated in Section IV.A.2.a) and
   threshold `t = q / 2^(N + 2)`, the standardized argument satisfies
   `t² / (2 σ²) = q² / (2^(2N + 4) d α²)`. Eq. (31) prints `2^N` in place of `2^(2N + 4)` in the
   exponent denominator, producing an overly small right-hand side that fails as an upper bound at
   `N = 1, d = 2, α = 1, q = 8` (`pkr_eq31_counterexample`). The repaired Mills-ratio bound
   `pkr_decryption_error_bound` establishes the sharp bound with `2^(2N + 4)` for all
   `q, d, α > 0` and `N : ℕ`, preserving the monotonicity conclusions in `N` and `α`
   (`pkr_decryption_error_bound_mono`).
4. **Sign factor symmetry Eq. (36) and intermediate noise range (Section IV.B.2):**
   - In the continuous zero-mean Gaussian model invoked in Section IV.B.2 for Eq. (36)
     (`X ~ N(0, v)` with `v > 0`), `P(X = 0) = 0`, so both unconditional and conditioned-on-`|X| < a`
     sign probabilities equal `1 / 2` (`pkr_sign_prob_gaussian_eq_half`).
   - On discrete `ZMod q`, Eq. (24) assigns `0` to `γ = +1`, so a symmetric discrete noise
     distribution `pE` supported on `(-⌊q / 4⌋, ⌊q / 4⌋)` satisfies
     `P(γ = +1) = (1 + P(E = 0)) / 2` and `P(γ = -1) = (1 - P(E = 0)) / 2`
     (`pkr_sign_prob_discrete_symmetric`), reaching exact `1 / 2` iff `P(E = 0) = 0`; an explicit
     uniform-on-`{-1, 0, 1}` witness on `ZMod 17` gives `2 / 3` vs. `1 / 3`
     (`pkr_sign_prob_discrete_atom_zero_counterexample`).
   - Section IV.B.2 temporarily writes the looser condition `eᵀ a_r ∈ [0, ⌊q / 4⌋) ∪ [⌊3q / 4⌋, q)`
     when deriving Eqs. (34)–(35). When `q ≡ 1 (mod 4)` (e.g. `q = 17`), `eᵀ a_r = ⌊3q / 4⌋ = 12`
     and `m = 1` shifts `λ` into `[0, ⌊q / 4⌋)` (`γ = +1`, `pkr_eq35_boundary_counterexample`).
     Under the actual PKR-ER condition `|eᵀ a_r| < Q_step` (`2^(N + 2) ≤ q`), this boundary never
     occurs and `γ` depends solely on the sign of `eᵀ a_r` (`pkrSign_eq_of_small_noise`,
     `pkrSign_indep_of_plaintext_and_secret`).
