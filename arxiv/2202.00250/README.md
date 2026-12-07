# Securing the Data in Cloud Using Algebra Homomorphic Encryption Scheme Based on Updated ElGamal (AHEE) (`arXiv:2202.00250`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Securing the data in cloud using Algebra Homomorphic Encryption scheme based on updated Elgamal(AHEE)*
- **Author(s)**: Fahina, Shwetha U, Poorna, Supriya, Rama Moorthy H, Dr. Vasudeva
- **Copyright**: Copyright © 2022 Fahina, Shwetha U, Poorna, Supriya, Rama Moorthy H, Dr. Vasudeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00250 (`arXiv:2202.00250v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization faithfully models the Algebra Homomorphic Encryption scheme based on updated ElGamal (AHEE) from Figure 2 (`paper.md:107-125`), the homomorphic scheme comparison from Table 1 (`paper.md:84-98`), and the client-server cloud storage transfer/retrieval protocol from Section 4 (`paper.md:129-155`) of `arXiv:2202.00250`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound algorithmic properties of the paper are proved in full:

- **Decryption correctness** of AHEE in `ZMod p` and on natural numbers `M < p` (Figure 2, Step 6, `paper.md:120`), including canonical `Cslib.Crypto.PKE.Correct` and `Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect 0` proofs.
- **Full algebraic (ring and multivariate polynomial) homomorphism** of the inner layer `E₁(M) = (M + r * p) mod N` modulo `p` (Figure 2, Step 5.1, `paper.md:116`).
- **Multiplicative homomorphism** (for independent randomness `k₁, k₂`) and **same-randomness additive / linear homomorphism** (when `k₁ = k₂`) of the outer layer `E_g` (Table 1 `paper.md:95`, Section 4 `paper.md:139`).
- **End-to-end round-trip correctness** of the Section 4 double-encryption cloud transfer and retrieval protocol composed with an arbitrary correct server PKE scheme (`paper.md:141-155`).
- **Table 1 comparison scheme recalls** for Paillier (additive), RSA (multiplicative), and ElGamal (multiplicative) directly referencing `CslibFrontier` (`paper.md:89-91`).
- **Exact structural bridges** showing that `E₁` collapses modulo `p` so `E_g` is identical to multiplicative ElGamal on `(ZMod p)ˣ` (`Cslib.Crypto.elGamalExplicitCoinPKEWith`) and, when restricted to a prime-order Schnorr subgroup (`Cslib.Crypto.schnorrGroups`), inherits DDH-based IND-CPA security (`Cslib.Crypto.PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA`).

At the same time, two key mathematical claims in `arXiv:2202.00250` do not hold for the specified AHEE construction under its standing hypotheses and are formally refuted under standard Lean axioms, paired with standing-hypothesis non-vacuity witnesses (`Papers.arxiv_2202_00250.exists_aheeKey`, `Papers.arxiv_2202_00250.sampleKey`, `Papers.arxiv_2202_00250.sampleKey_spec`). Purely prose/UI sections (Figures 1, 3, and 4–14 application screenshots and narrative background) carry no formal mathematical claims.

## Formalization Notes

### Disproved Source Claims

- **Claim 1 (Table 1, `paper.md:95`; Section 4, `paper.md:139`; `arXiv:2202.00250`) — General Mixed / Fresh-Randomness Additive Homomorphism of `E_g`**: Table 1 (`AHEE: Mixed-Homo ✓`) and Section 4 (*"The AHEE is the subset of the fully homomorphism"*) claim general mixed / fresh-randomness additive homomorphism for `E_g`, refuted by `Papers.arxiv_2202_00250.AHEEGroup.no_keyIndependent_additive_homomorphism` (for every odd prime `p > 2`, no key-independent binary ciphertext operation `addCt` can add fresh-randomness AHEE ciphertexts across all valid secret keys `x < p`), `Papers.arxiv_2202_00250.AHEEKey.additive_homomorphism_decides_ddh` (even a public-key-dependent valid ciphertext adder decides `Z = y ^ k` with zero error), `Papers.arxiv_2202_00250.AHEEKey.not_componentwiseAdd_homomorphic`, and `Papers.arxiv_2202_00250.AHEEKey.not_sameRandAdd_distinct_k`. Standing-hypothesis non-vacuity witness: `Papers.arxiv_2202_00250.sampleKey` (`Papers.arxiv_2202_00250.sampleKey_spec`) and `Papers.arxiv_2202_00250.exists_aheeKey`. Downstream results not formalized (depend on refuted Claim 1): None.
- **Claim 2 (Section 3, `paper.md:127`; Section 4, `paper.md:139`, `paper.md:141-155`; `arXiv:2202.00250`) — Plaintext-Attack Security of AHEE and Server-Side Confidentiality**: Section 3 and Section 4 claim plaintext-attack security for AHEE and server-side confidentiality in cloud storage, refuted by `Papers.arxiv_2202_00250.AHEEGroup.zeroPlaintext_indCpaAdvantage_eq_one` and `Papers.arxiv_2202_00250.AHEEGroup.zeroPlaintext_cpaAdvantage_eq_one` (for every prime `p`, every key sampler, and every coin sampler, testing `ct.2 ≠ 0` distinguishes `M = 0` from `M = 1` with exact IND-CPA advantage `1`), `Papers.arxiv_2202_00250.AHEEGroup.legendre_indCpaAdvantage_eq_one` and `Papers.arxiv_2202_00250.AHEEGroup.legendre_cpaAdvantage_eq_one` (for every odd prime `p > 2`, even on nonzero plaintexts `(ZMod p)ˣ`, the primitive root `g` leaks `M ^ (p / 2)` and gives exact IND-CPA advantage `1` separating `1` from `g`), `Papers.arxiv_2202_00250.AHEEKey.sameRand_plaintext_recovery` (reusing `k` recovers `M₂ = b₂ * b₁⁻¹ * M₁` from one known nonzero plaintext `M₁`), `Papers.arxiv_2202_00250.AHEEGroup.e1_knownPlaintext_recovers_p` and `Papers.arxiv_2202_00250.AHEEGroup.e1_knownPlaintext_recovers_q` (exposing `E₁(M; r)` for `M < p` and `0 < r < q` recovers `p = gcd(E₁(M; r) - M, N)` and `q = N / p`), and `Papers.arxiv_2202_00250.cloudStorage_serverView_leaks` (an honest-but-curious server peels off its outer layer and inherits both leaks). Standing-hypothesis non-vacuity witness: `Papers.arxiv_2202_00250.sampleGroup`, `Papers.arxiv_2202_00250.sampleKey`, `Papers.arxiv_2202_00250.sampleKey_spec`, and `Papers.arxiv_2202_00250.exists_aheeGroup`. Subgroup repair: `Papers.arxiv_2202_00250.schnorrAHEEEncryptEg_eq_elGamal` and `Papers.arxiv_2202_00250.schnorr_elGamal_idealINDCPA_of_ddh`. Downstream results not formalized (depend on refuted Claim 2): None.

### Structural & Scope Notes

- **Collapse of the inner `E₁` layer modulo `p` (`paper.md:116-117`)**: In Figure 2, Step 2 sets `N = p * q`, Step 5.1 computes `E₁(M) = (M + r * p) mod N`, and Step 5.2 computes `b = y ^ k * E₁(M) mod p`. Because `p ∣ N`, reducing `E₁(M)` modulo `p` cancels `r * p` identically (`AHEEGroup.projModP_encryptE1`, `AHEEGroup.encryptE1Nat_mod_p`), so `E_g(M)` is completely independent of both `r` and `q` (`AHEEKey.encryptEg_indep_r`, `AHEEKey.encryptEgNat_indep_q`).
- **Plaintext domain for exact natural-number recovery (`paper.md:120`)**: Step 6 computes `M = b * (a ^ x)⁻¹ (mod p)`, which always returns the canonical residue `M % p` (`AHEEKey.decryptDgNat_encryptEgNat_mod`). Exact recovery `D_g(E_g(M)) = M` in `ℕ` therefore requires `M < p` (`AHEEKey.decryptDgNat_encryptEgNat`), while `M = p` wraps to `0 ≠ p` (`AHEEKey.decryptDgNat_encryptEgNat_wraparound`). In `ZMod p`, decryption is exact unconditionally (`AHEEKey.decryptDg_encryptEg`).
- **Interpretation of "a root `g` of `GF(p)`" (`paper.md:111`)**: Figure 2 Step 3 selects a primitive root `g < p` of `GF(p)`, formalized canonically via `IsPrimitiveRoot (g : ZMod p) (p - 1)`. Existence of such a generator for every pair of primes `(p, q)` is proved in `exists_aheeGroup`.
- **Minor source typographical/terminological notes**:
  - At `paper.md:117`, `E₁(m)` uses lowercase `m` for the plaintext `M` introduced on `paper.md:116`.
  - At `paper.md:127`, the text attributes security to "the random number `k` in the `E₁()`", whereas `r` is the random integer in `E₁` (`paper.md:116`) and `k` is the random integer in `E_g` (`paper.md:117`, corrected in prose at `paper.md:139`).
  - At `paper.md:144` and `paper.md:154`, the ciphertext pair `(a, b)` produced by `E_g` is informally referred to as "2 keys ... `a` and `b`"; in the formalization (`cloudStoragePKE`) the client retains the AHEE secret key `x` and sends the encrypted ciphertext `(a, b)` to the server.
- **Homomorphism vs. security tradeoff (`paper.md:95, 139`)**: While `E₁` alone is fully polynomial-homomorphic (`projModP_mvEval_encryptE1`), composing it with `E_g` yields multiplicative homomorphism for independent `k₁, k₂` (`decryptDg_ciphertextMul_encryptEg`) and additive homomorphism only when `k₁ = k₂` (`decryptDg_sameRandAdd_encryptEg`). Reusing `k` breaks confidentiality under a single known nonzero plaintext (`sameRand_plaintext_recovery`), while fresh-randomness additive homomorphism is impossible for any key-independent operator on odd primes (`no_keyIndependent_additive_homomorphism`) and decides DDH even for public-key-dependent valid adders (`additive_homomorphism_decides_ddh`).

## Module Structure & Declaration Correspondence

| Source Reference (`paper.md`) | Lean Declaration (`Papers.arxiv_2202_00250.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Fig. 2, Steps 1–4 (`L109-112`) | `AHEEGroup`, `AHEEKey`, `exists_aheeGroup`, `exists_aheeKey`, `sampleKey` | `Defs.lean` | Faithful |
| Fig. 2, Step 5.1 (`L116`) | `AHEEGroup.encryptE1`, `AHEEGroup.encryptE1Nat`, `AHEEGroup.projModP` | `Defs.lean` | Faithful |
| Fig. 2, Step 5.2 (`L117`) | `AHEEKey.encryptEg`, `AHEEKey.encryptEgNat` | `Defs.lean` | Faithful |
| Fig. 2, Step 6 (`L120`) | `AHEEKey.decryptDg`, `AHEEKey.decryptDgNat`, `AHEEKey.decryptDgNat_eq_pow` | `Defs.lean` | Faithful |
| Fig. 2, Steps 5–6 (`L116-120`) | `AHEEKey.encryptEg_eq_elGamal`, `AHEEKey.encryptEg_indep_r`, `AHEEKey.encryptEgNat_indep_q` | `Correctness.lean` | Structural collapse |
| Fig. 2, Step 6 & §4 (`L120, 131`) | `AHEEKey.decryptDg_encryptEg`, `AHEEKey.decryptDgNat_encryptEgNat`, `AHEEGroup.explicitCoinPKE_correct`, `AHEEGroup.explicitCoinPKE_deltaCorrect_zero` | `Correctness.lean` | Faithful |
| §4 Transfer/Retrieval (`L141-155`) | `cloudStoragePKE`, `cloudStoragePKE_correct`, `cloudRetrieve_cloudTransfer` | `Correctness.lean` | Faithful |
| Updated ElGamal bridge (`L107-125`) | `AHEEKey.encryptEg_unit_eq_elGamalExplicitCoin`, `schnorrAHEEEncryptEg_eq_elGamal`, `schnorrAHEEDecrypt_encryptEg` | `Correctness.lean` | Faithful bridge |
| Fig. 2, Step 5.1 (`L116`) | `AHEEGroup.encryptE1_add`, `encryptE1_sub`, `encryptE1_mul`, `projModP_eval_encryptE1`, `projModP_mvEval_encryptE1` | `Homomorphism.lean` | Faithful |
| Table 1 & §4 (`L95, 139`) | `AHEEKey.decryptDg_ciphertextMul_encryptEg`, `AHEEKey.decryptDg_sameRandAdd_encryptEg`, `AHEEKey.decryptDg_ciphertextScalarMul_encryptEg` | `Homomorphism.lean` | Faithful (mul & same-`k` add) |
| Table 1 & §4 (`L95, 139`) | `AHEEGroup.no_keyIndependent_additive_homomorphism`, `AHEEKey.additive_homomorphism_decides_ddh`, `AHEEKey.not_componentwiseAdd_homomorphic`, `AHEEKey.not_sameRandAdd_distinct_k` | `Homomorphism.lean` | Refuted (fresh-`k` add/mixed) |
| Table 1, Rows 1–3 (`L89-91`) | `table1_paillier_additive_homomorphic`, `table1_rsa_multiplicative_homomorphic`, `table1_rsa_decrypt_mul`, `table1_elgamal_multiplicative_homomorphic` | `Homomorphism.lean` | Upstream recall |
| §3 & §4 Security (`L127, 139`) | `AHEEGroup.zeroPlaintext_indCpaAdvantage_eq_one`, `zeroPlaintext_cpaAdvantage_eq_one`, `legendre_indCpaAdvantage_eq_one`, `legendre_cpaAdvantage_eq_one`, `AHEEKey.sameRand_plaintext_recovery`, `AHEEGroup.e1_knownPlaintext_recovers_p` | `Security.lean` | Refuted |
| §4 Cloud Privacy (`L141-155`) | `cloudStorage_serverView_leaks` | `Security.lean` | Refuted (honest-but-curious server) |
| Subgroup repair | `schnorr_elGamal_idealINDCPA_of_ddh` | `Security.lean` | Positive repair (DDH) |

## Upstream Reuse

- **`Mathlib`**: `ZMod`, `ZMod.castHom`, `ZMod.unitOfCoprime`, `ZMod.euler_criterion`, `ZMod.pow_div_two_eq_neg_one_or_one`, `ZMod.pow_card_sub_one_eq_one`, `IsPrimitiveRoot`, `Polynomial.eval₂`, `MvPolynomial.eval₂`.
- **`Cslib` / `CslibFrontier`**:
  - `Cslib.Crypto.PKE`, `Cslib.Crypto.PKE.Correct`, `Cslib.Crypto.PKE.cpaExperiment` (`CslibFrontier.Crypto.Computational.Encryption.Scheme`)
  - `Cslib.Crypto.Protocols.ExplicitCoinPKE`, `ExplicitCoinPKE.DeltaCorrect`, `ExplicitCoinPKE.deltaCorrect_zero_of_perfect`, `ExplicitCoinPKE.indCpaAdvantage`, `ExplicitCoinPKE.cpaAdvantage` (`CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin`)
  - `Cslib.Crypto.elGamalExplicitCoinPKEWith`, `Cslib.Crypto.elGamalExplicitCoinPKEWith_correct` (`CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin`)
  - `Cslib.Crypto.SchnorrGroup.Desc`, `Cslib.Crypto.schnorrGroups` (`CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup`)
  - `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt`, `elGamalDecrypt`, `elGamalDecrypt_elGamalEncrypt`, `DDH.elGamalIdealINDCPA` (`CslibFrontier.Crypto.Computational.ElGamal`)
  - `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt_add` (`CslibFrontier.Crypto.Computational.ElGamal.Homomorphism`)
  - `Cslib.Crypto.Paillier.decrypt_addCiphertexts` (`CslibFrontier.Crypto.Computational.Paillier`)
  - `Cslib.Crypto.rsaEval`, `Cslib.Crypto.rsaInvert`, `Cslib.Crypto.RSADesc`, `Cslib.Crypto.rsaInvert_rsaEval` (`CslibFrontier.Crypto.Computational.RSATrapdoor`)
