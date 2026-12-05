# Formalization of *SoK: Privacy Preserving Machine Learning using Functional Encryption: Opportunities and Challenges*

## Source & Attribution

- **Title**: *SoK: Privacy Preserving Machine Learning using Functional Encryption: Opportunities and Challenges*
- **Author(s)**: Prajwal Panzade, Daniel Takabi
- **Copyright**: Copyright © 2022 Prajwal Panzade, Daniel Takabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05136 (`arXiv:2204.05136`); DOI: https://doi.org/10.1109/JIOT.2023.3338220
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalization Author(s)**: Google DeepMind
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)

## Overview

This package formalizes the cryptographic schemes, correctness proofs, and security claims in `main.tex` (`arXiv:2204.05136`) in Lean 4 (`v4.36.0`) using canonical cryptographic interfaces from `CslibFrontier` (`FE`, `PrimeOrderGroupFamily`, `DDH`, `PairingGroupFamily`, `Game`, `IsPPTOn`, `IsOraclePPTOn`) and `Mathlib`.

- **Section 2.1 (IPFE, `main.tex:327-355`)**: Formalized faithfully with algebraic correctness and `Cslib.Crypto.FE.Correct`.
- **Section 5.4, Theorem 1 (`main.tex:626`)**: Formalized faithfully — selective IND-IPFE-CPA security (`SelectiveINDIPFECPA`) proved from `PrimeOrderGroupFamily.DDH` via an explicit uniform strict PPT reduction (`ipfeToDDHDistinguisher`) and quantitative advantage bound (`advantage_sINDIPFEGame_le`).
- **Section 2.2 (QFE, `main.tex:374-439`)**: Formalized with vector pairing identity, pairwise exponent cancellation, bounded integer recovery, and `Cslib.Crypto.FE.Correct` using the intended subscript `b_j` from `main.tex:407, 415-425`, together with a concrete counterexample to the literal `b_i` subscript printed on `main.tex:402, 431` (see `## Formalization Notes`).
- **Section 5.4, Theorem 2 (`main.tex:627`)**: **Refuted unconditionally.** The QFE construction written in `main.tex:384-403` fails both selective and adaptive IND-QFE-CPA for every `PairingGroupFamily`, every setup distribution `setup`, every dimension `n ≥ 2`, every `B_x, B_f ≥ 1`, and arbitrary `B_y : ℕ`, regardless of whether MDDH holds (see `## Refuted Key Results`).

## Refuted Key Results

- **Theorem 2 (`main.tex:627`, `arXiv:2204.05136`)** — unconditionally refuted under standard Lean axioms by `Papers.arxiv_2204_05136.qfe_not_adaptive_ind_qfe_cpa` (and selectively by `Papers.arxiv_2204_05136.qfe_not_selective_ind_qfe_cpa`, with direct MDDH consequence `Papers.arxiv_2204_05136.theorem_2_implies_not_mddh`): the Section 2.2 QFE scheme (`main.tex:384-403`) fails adaptive and selective IND-QFE-CPA for every `PairingGroupFamily` `P`, every `setup : ℕ → PMF P.G₀.Desc`, every `n ≥ 2`, `B_x ≥ 1`, `B_f ≥ 1`, and arbitrary `B_y : ℕ`, via the explicit uniform strict PPT 2-query attack `Papers.arxiv_2204_05136.qfeKeyPairingAttack` (`Papers.arxiv_2204_05136.isPPT_qfeKeyPairingAttack`, `Papers.arxiv_2204_05136.one_fourth_le_advantage_keyPairingAttack`, advantage `∑' d, setup sec d * ((q(d) - 1) / q(d))² ≥ 1 / 4`), with joint standing-hypothesis non-vacuity witnessed on a prime-order `11` pairing group (`n = 2`, `B_x = B_y = B_f = 1`, exact advantage `100 / 121`) by `Papers.arxiv_2204_05136.concretePairingGroupFamily11_qfe_correct_and_broken`.
  - **Downstream results not formalized (depend on refuted Theorem 2)**: None (no downstream theorem in `main.tex` depends on Theorem 2).

## Module Map & Theorem Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Declarations (`Papers.arxiv_2204_05136.*`) | Status |
| :--- | :--- | :--- | :--- |
| Section 2.1 (`327–355`) | DDH-based IPFE scheme & correctness | `IPFE.lean`: `ipfeSetup`, `ipfeEncrypt`, `ipfeKeyDerivation`, `ipfeDecryptGroup`, `ipfeDecrypt`, `ipfeFE`, `ipfeFEOfFamily`, `ipfeDecryptGroup_eq`, `ipfeDecrypt_eq_some`, `ipfeFE_correct`, `ipfeFEOfFamily_correct`, `ipfeFE_correct_nonvacuous` | Verified |
| Section 2.2 (`376–378`) | Vector pairing identity | `QFE.lean`: `vecPair`, `vecPair_smul_generator` | Verified |
| Section 2.2 (`379–439`) | Bilinear QFE scheme, pairwise cancellation & correctness | `QFE.lean`: `QFEFunc`, `QFEMessage`, `qfeFunctionality`, `qfeA`, `qfeB`, `qfeDot_a_b`, `qfeEncryptDet`, `qfePairwise_eq`, `qfeDecryptGroup`, `qfeDecryptInt`, `qfeFE`, `qfeFEOfFamily`, `qfeDecryptGroup_eq`, `qfeDecryptInt_eq_some`, `qfeFE_correct`, `qfeFEOfFamily_correct`, `qfeDecryptLiteralTypo_counterexample`, `qfeFE_correct_nonvacuous` | Verified (subscript `b_j` repair; literal `b_i` refuted) |
| Section 5.4, Theorem 1 (`626`) | Selective IND-IPFE-CPA security from DDH | `IPFESecurity.lean`: `SelectiveIPFEAdversary`, `sINDIPFEGame`, `SelectiveINDIPFECPA`, `ipfeToDDHDistinguisher`, `isPPT_ipfeToDDHDistinguisher`, `advantage_sINDIPFEGame_le`, `theorem_1_ipfe_selective_ind_cpa`, `selectiveIPFE_nonvacuous` | Verified |
| Section 5.4, Theorem 2 (`627`) | Claimed adaptive IND-QFE-CPA security of Section 2.2 QFE from MDDH | `QFERefutation.lean`: `MDDH`, `BilinearMDDH`, `AdaptiveQFEAdversary`, `qfeAdaptiveGame`, `AdaptiveINDQFECPA`, `SelectiveINDQFECPA`, `qfeKeyPairingAttack`, `isPPT_qfeKeyPairingAttack`, `qfeSelectiveGame_keyPairingAttack_false`, `qfeSelectiveGame_keyPairingAttack_true_prob`, `one_fourth_le_advantage_keyPairingAttack`, `qfe_not_selective_ind_qfe_cpa`, `qfe_not_adaptive_ind_qfe_cpa`, `theorem_2_implies_not_mddh`, `concretePairingGroupFamily11_qfe_correct_and_broken` | Unconditionally refuted |

## Formalization Notes

1. **Section 2.2 `Decrypt` subscript (`main.tex:402, 431`, `arXiv:2204.05136`)**:
   In the decryption equation printed on `main.tex:402` and `main.tex:431`, the product is typeset as `∏_{i, j ∈ [n]} e(g₁^{a_i}, g₂^{b_i})^{f_{i,j}}` (repeating index `i` on `b_i`), whereas the pairwise derivation on `main.tex:407, 415–425` explicitly pairs `a_i` with `b_j` (`e(g₁^{a_i}, g₂^{b_j}) = g_T^{x_i y_j - γ s_i t_j}`). Under the literal printed index `b_i`, decryption does not recover `f(x, y)` whenever `f` has nonzero off-diagonal entries: `Papers.arxiv_2204_05136.qfeDecryptLiteralTypo_counterexample` exhibits a concrete counterexample over `ZMod 11` (`n = 2`, `B_x = B_y = B_f = 1`, `f(x, y) = x₀ y₁`, `x = (1, 0)`, `y = (0, 1)`) where the literal `b_i` formula outputs `0 • g_T` while `f(x, y) • g_T = 1 • g_T ≠ 0`. Using the intended index `b_j`, `Papers.arxiv_2204_05136.qfeDecryptGroup_eq` and `Papers.arxiv_2204_05136.qfeFE_correct` prove full decryption correctness whenever `2 * n² * B_f * B_x * B_y < q`.

2. **Section 5.4, Theorem 2 (`main.tex:627`, `arXiv:2204.05136`)**:
   The Section 2.2 QFE scheme (`main.tex:384-403`) issues functional secret keys `sk_f = (g₂^{f(s, t)}, f)` and encrypts `(x, y)` with `a_i = (W⁻¹)ᵀ (x_i, γ s_i)ᵀ` and `b_i = W (y_i, -t_i)ᵀ` for uniform `γ ∈ ℤ_q` and `W ∈ GL₂(ℤ_q)`. Theorem 2 (`main.tex:627`) states that this scheme is adaptively IND-QFE-CPA secure under MDDH (citing the adaptive construction of Baltico et al., CRYPTO 2017 / Ryffel et al., 2019, which actually requires an additional masking layer on the secret keys and ciphertexts that is absent from `main.tex:384-403`). As proved in `QFERefutation.lean` (`Papers.arxiv_2204_05136.qfe_not_adaptive_ind_qfe_cpa`, `Papers.arxiv_2204_05136.qfe_not_selective_ind_qfe_cpa`, `Papers.arxiv_2204_05136.theorem_2_implies_not_mddh`, and `Papers.arxiv_2204_05136.concretePairingGroupFamily11_qfe_correct_and_broken`), the literal Section 2.2 scheme is unconditionally broken even in the weaker selective IND-QFE-CPA model for every `PairingGroupFamily`, every `setup`, every `n ≥ 2`, `B_x ≥ 1`, `B_f ≥ 1`, and arbitrary `B_y : ℕ`:
   - Challenge plaintexts `m₀ = (0, 0)` and `m₁ = (e₀, 0)` both have `y = 0`, so the two bounded queries `f₁(x, y) = x₁ y₀` (`sk₁ = (s₁ t₀) • g₂`) and `f₂(x, y) = x₀ y₀` (`sk₂ = (s₀ t₀) • g₂`) satisfy `f₁(m₀) = 0 = f₁(m₁)` and `f₂(m₀) = 0 = f₂(m₁)`.
   - Writing `M = (W⁻¹)ᵀ`, pairing `A_{0,r}` with `sk₁` and `A_{1,r}` with `sk₂` cancels the `M_{r,1} γ s₀ s₁ t₀` mask identically for both `r ∈ {0, 1}`, leaving `e(A_{0,r}, sk₁) - e(A_{1,r}, sk₂) = (M_{r,0} (x₀ s₁ - x₁ s₀) t₀) • g_T`.
   - Since `W⁻¹ * W = I`, `(M_{0,0}, M_{1,0}) ≠ (0, 0)`, so the test `e(A_{0,0}, sk₁) ≠ e(A_{1,0}, sk₂) ∨ e(A_{0,1}, sk₁) ≠ e(A_{1,1}, sk₂)` outputs `false` with probability `1` under `m₀` and `true` with probability `(1 - 1 / q)² ≥ 1 / 4` under `m₁` (exact event `s₁ ≠ 0 ∧ t₀ ≠ 0`, independent of `γ` and `W`).
