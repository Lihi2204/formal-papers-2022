# Secure Secondary Utilization System of Genomic Data Using Quantum Secure Cloud (`arXiv:2211.16450`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical and cryptographic constructions and security claims in
*Secure secondary utilization system of genomic data using quantum secure cloud*
(`arXiv:2211.16450`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Secure secondary utilization system of genomic data using quantum secure cloud*
- **Author(s)**: Mikio Fujiwara, Hiroki Hashimoto, Kazuaki Doi, Mamiko Kujiraoka, Yoshimichi Tanizawa, Yusuke Ishida, Masahide Sasaki, Masao Nagasaki
- **Copyright**: Copyright © 2022 Mikio Fujiwara, Hiroki Hashimoto, Kazuaki Doi, Mamiko Kujiraoka, Yoshimichi Tanizawa, Yusuke Ishida, Masahide Sasaki, Masao Nagasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16450 (`arXiv:2211.16450v1`); DOI: https://doi.org/10.1038/s41598-022-22804-x
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2211.16450` presents an experimental distributed secure genomic data analysis system (DSGD)
built on the Tokyo QKD Network. This package formalizes all mathematical definitions,
cryptographic constructions, and security claims stated in the paper:

1. **$(2, 3)$ XOR-based threshold secret sharing** (`paper.md` lines 83–87): deterministic
   reconstruction from every pair of shares, randomness recovery, single-share uniformity,
   instantiation of both `Cslib.Crypto.Protocols.SecretSharing.Scheme` and
   `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` (over `AccessStructure.threshold`),
   perfect posterior privacy, zero mutual information for unauthorized coalitions, full entropy
   recovery for authorized coalitions, ideal share entropy ($2n$ bits per share), bitwise-XOR
   linearity, and failure of modular arithmetic additive homomorphism for $n \ge 2$.
2. **Vernam one-time pad and Wegman–Carter authentication** (`paper.md` lines 44, 71, 98, 119,
   131): 1:1 recalls of `Cslib.Crypto.Protocols.PerfectSecrecy.otp` / `otp_perfectlySecret` and
   `Cslib.Crypto.Protocols.CarterWegman.{oneTimeGame_le, oneTimeStrongGame_le, counterGame_le,
   counterStrongGame_le}`, plus direct composition with the hybrid QKD + PRG key derivation.
3. **Hybrid QKD + PRG OTP key generation and erasure** (`paper.md` lines 248–263, Fig. 5):
   unconditional uniformity of $K_4 = K_1 \oplus G(K_2)$ and joint uniformity of $(K_2, K_4)$ for
   any expansion map $G$, channel perfect secrecy and DRAM-seed compromise secrecy, exact
   (loss-0) concrete and asymptotic PRG reductions against SSD-probing attacks (both key
   indistinguishability and ciphertext indistinguishability), and sharpness results proving that
   when $|K_2| < |K_1|$ an SSD compromise breaks information-theoretic security (dropping
   conditional key entropy from $n_1$ bits to at most $n_2$ bits).
4. **DSGD throughput equations (1)–(5)** (`paper.md` lines 149–153, 246): positivity-guarded
   definitions of Equations (1)–(5) and the DRAGEN stage bottleneck inequalities relating Eq. (5)
   to Eq. (1).

Empirical hardware benchmarks on DRAGEN and TCP/UDP throughput measurements (Tables 2–3),
physical optical fiber testbed descriptions, and operational HSM checklists (Table 1) are
experimental/engineering content outside the scope of mathematical proof.

## Module Overview

- `Papers/arxiv_2211_16450.lean`: root re-export umbrella.
- `Papers/arxiv_2211_16450/XorSecretSharing.lean`: `(2, 3)` XOR-based threshold secret sharing
  scheme, `Scheme` and `AccessScheme` instances, Shannon entropy/mutual-information theorems,
  homomorphism analysis, and concatenated `BitVec (n + n)` equivalence.
- `Papers/arxiv_2211_16450/HybridKeyErasure.lean`: Vernam OTP recall, hybrid QKD + PRG key
  generation and erasure (`K₄ = K₁ ⊕ G K₂`), channel perfect secrecy, exact SSD-compromise PRG
  reductions, information-theoretic impossibility under SSD compromise for `n₂ < n₁`, and
  Wegman–Carter authentication.
- `Papers/arxiv_2211_16450/ThroughputAndWitnesses.lean`: throughput Equations (1)–(5), DRAGEN
  bottleneck bounds, and unconditional non-degenerate concrete witnesses.

## Source Correspondence

| Source location (`paper.md`) | Mathematical item | Lean declaration(s) (`Papers.arxiv_2211_16450.*`) |
| :--- | :--- | :--- |
| Lines 44, 71, 98, 119 | Vernam one-time pad & perfect secrecy | `vernamOtp`, `vernamOtp_ciphertextDist_eq_uniform`, `vernamOtp_perfectlySecret` |
| Lines 83–85 | `(2, 3)` XOR shares $A, B, C$ for $S = S_1 \cdot S_2$ | `ShareHolder`, `BlockPair`, `shareA`, `shareB`, `shareC`, `xorShare`, `splitHalf`, `xorSecretSharingBits` |
| Lines 83–85 | Pairwise & coalition reconstruction | `reconstructAB_correct`, `reconstructAC_correct`, `reconstructBC_correct`, `recoverRandomnessAB_correct`, `xorReconstruct_correct` |
| Lines 83–87 | Information-theoretic secrecy & ideal share rate | `xorShare_uniform`, `xorSecretSharing`, `xorSecretSharing_perfectlyPrivate`, `xorAccessScheme`, `xorAccessScheme_perfectlyPrivate`, `xorAccessScheme_statisticallyPrivate_zero`, `xorAccessScheme_mutualInfo_unauthorized_eq_zero`, `xorAccessScheme_conditionalEntropy_authorized_eq_zero`, `xorAccessScheme_mutualInfo_authorized_eq_entropy`, `xorShare_entropy_eq_two_mul_length` |
| Line 87 | Homomorphism contrast with arithmetic Shamir sharing | `xorShare_xor_homomorphic`, `xorReconstruct_xor_homomorphic`, `not_add_homomorphic` |
| Line 131 | Wegman–Carter authentication | `wegmanCarterSign`, `wegmanCarterVerify`, `wegmanCarter_oneTime_euf_le`, `wegmanCarter_oneTime_suf_le`, `wegmanCarter_counter_euf_le`, `wegmanCarter_counter_suf_le`, `wegmanCarter_hybridPad_oneTime_le` |
| Lines 149–153, 246 | Throughput Eqs. (1)–(5) & DRAGEN bottleneck | `throughputA`, `throughputB1`, `throughputB2`, `throughputB3`, `totalThroughput`, `totalThroughput_le_div_stage`, `totalThroughput_le_throughputA`, `totalThroughput_lt_throughputA`, `totalThroughput_eq_stage_mul_ratio` |
| Lines 252–262, Fig. 5 | Hybrid key $K_4 = K_1 \oplus G(K_2)$ & channel secrecy | `deriveOtpKey`, `dramSeedAndOtpKey_uniform`, `deriveOtpKey_uniform`, `deriveOtpKey_entropy_eq`, `hybridOtp`, `hybridOtp_ciphertextDist_eq_uniform`, `hybridOtp_perfectlySecret`, `hybridOtp_mutualInfo_eq_zero`, `hybridOtpWithDramSeed_perfectlySecret` |
| Lines 253, 262, Fig. 5 | Computational security against SSD theft | `ssdViewGenerator`, `ssdToPrgReduction`, `ssdViewGenerator_advantage_eq`, `ssdViewGenerator_secure`, `ssdCiphertext_indist_advantage_le`, `ssdCiphertext_indist_le_two_mul`, `ssdViewFamily_secure` |
| Lines 252–253 | Non-information-theoretic security under SSD theft ($n_2 < n_1$) | `ssdViewGenerator_isExpanding`, `ssdViewGenerator_not_secure_unbounded`, `ssdViewGenerator_rangeAdversary_advantage_ge`, `ssdResidualOtp_not_perfectlySecret`, `ssdView_conditionalEntropy_le` |

## Formalization Notes

- **Clarification on additive homomorphism (`paper.md` line 87, `arXiv:2211.16450`):**
  The source remarks that the `(2, 3)` XOR secret sharing scheme "does not have the additive
  homomorphic nature of shares like Shamir's scheme." Mathematically, the scheme is linearly
  homomorphic under bitwise XOR (`xorShare_xor_homomorphic`, `xorReconstruct_xor_homomorphic`,
  i.e., addition in $\mathbb{F}_2^{2n}$), whereas it is not additively homomorphic under
  modular integer addition modulo $2^n$ (`BitVec n` addition) for any block width $n \ge 2$
  (`not_add_homomorphic`), reflecting the paper's contrast with arithmetic Shamir secret sharing
  over prime fields.
- **Parametric modeling of AES key expansion (`paper.md` lines 252, 262, Fig. 5):**
  In Fig. 5, the DRAM seed $K_2$ is expanded to $K_3$ of length $|K_1|$ via AES-based key
  expansion. We formalize this expansion parametrically as an arbitrary deterministic generator
  `G : Cslib.Crypto.PRG.Generator (BitVec n₂) (BitVec n₁)`: channel perfect secrecy holds
  unconditionally for every `G` (`hybridOtp_perfectlySecret`), computational security against
  SSD-probing attacks reduces without advantage loss to PRG security of `G`
  (`ssdViewGenerator_advantage_eq`, `ssdViewGenerator_secure`, `ssdViewFamily_secure`), and the
  impossibility of information-theoretic security after SSD compromise holds for every `G`
  whenever `n₂ < n₁` (`ssdViewGenerator_not_secure_unbounded`,
  `ssdResidualOtp_not_perfectlySecret`, `ssdView_conditionalEntropy_le`).
