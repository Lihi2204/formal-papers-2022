# Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption (`arXiv:2203.10888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Asmita Samanta, Arpita Maitra, and Shion Samadder Chaudhury,
*"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"* (`arXiv:2203.10888v1`).

All definitions, schemes, theorems, worked examples, dynamic access-policy procedures, and
formalization-note counterexamples/repairs are formalized inside `namespace Papers.arxiv_2203_10888`
and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption*
- **Author(s)**: Asmita Samanta, Arpita Maitra, Shion Samadder Chaudhury
- **Copyright**: Copyright © 2022 Asmita Samanta, Arpita Maitra, Shion Samadder Chaudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10888v1 (`arXiv:2203.10888v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

The formalization reuses canonical carriers from `Mathlib`, `TauCeti`, `CslibFrontier`, and
`PaperLib`:

- `Cslib.Crypto.Protocols.SecretSharing.{AccessStructure, AccessScheme, linearAccessScheme, linearUniformAccessScheme, linearShare, linearReconstruct}` and `Cslib.Circuits.MonotoneSpanProgram` (`CslibFrontier`)
- `InformationTheory.{CSSCode, steaneCSSCode, steaneParityCheck, minDistance_steaneCSSCode}` (`PaperLib.InformationTheory.Coding.CSSCode`) and `TauCeti.LinearCode`
- `Cslib.Quantum.{ket, measure, measureProb, POVM, pureState, IsDensityMatrix, partialTraceLeft, partialTraceRight, traceDistance, traceDistance_kraus_le, helstrom_success_le, inner_eq_zero_or_eq_of_clone, not_exists_kraus_clone}` (`CslibFrontier`)
- `Cslib.Quantum.{grover, grover_success, card_sub_two_le, run, regProb, marked}` (`CslibFrontier`)
- `Cslib.Crypto.Protocols.Quantum.OneTimePad.{encrypt, decrypt, decrypt_encrypt, averageCiphertext_eq_averageCiphertext, averageCiphertextWith_eq}` (`CslibFrontier`)

### Modules

- [`Papers/arxiv_2203_10888.lean`](Papers/arxiv_2203_10888/) — Top-level umbrella re-exporting all six modules.
- [`Papers/arxiv_2203_10888/LSSS.lean`](Papers/arxiv_2203_10888/LSSS.lean) — Section 2.4–2.5 monotone access structures, explicit LSSS composition (`composeMSP`, `lsss_composition_theorem`), and the worked `((A ∧ B) ∨ (C ∧ D)) ∧ E` example (`exampleMSP`, `example_shares`, `example_reconstruct_ABE`, `exampleMSP_accepts_iff`).
- [`Papers/arxiv_2203_10888/CSSSecretSharing.lean`](Papers/arxiv_2203_10888/CSSSecretSharing.lean) — Section 3 & 4.2 binary CSS-code quantum secret sharing (`cssLogicalState`, `cssAccessStructure`, `cssReducedDensity`, `cssXorPOVM`), authorized `Z`-basis XOR recovery (`cssXorPOVM_measureDensity_eq_pure`), unauthorized reduced-density-matrix equality (`cssReducedDensity_eq_of_not_authorized`), exact POVM characterization (`css_authorized_iff_exists_exact_povm`), and the Steane `⟦7, 1, 3⟧` verification.
- [`Papers/arxiv_2203_10888/BB84Encoding.lean`](Papers/arxiv_2203_10888/BB84Encoding.lean) — Single- and multi-qubit BB84 encryption/decryption (`bb84EncodeBit`, `bb84BasisPOVM`, `bb84Encrypt`, `bb84DecryptPMF`), no-cloning of BB84 states (`bb84_not_clonable`), Breidbart-basis ciphertext analysis (`breidbartPOVM`, `traceDistance_bb84AvgCiphertext`, `breidbartPOVM_success_gt`, `no_exact_singleBit_recovery_without_basis`), and the sharp masked repair (`maskedBB84EncodeBit`, `traceDistance_maskedBB84AvgCiphertext`).
- [`Papers/arxiv_2203_10888/Schemes.lean`](Papers/arxiv_2203_10888/Schemes.lean) — Section 4 & 5.1 Semi-Quantum and Fully Quantum QCP-ABE schemes (`SemiQuantumQCPABE`, `FullyQuantumQCPABE`), Theorems 1 and 2, and concrete non-degenerate intended-domain witnesses (`semiQuantum_nonvacuity_witness`, `fullyQuantum_nonvacuity_witness`).
- [`Papers/arxiv_2203_10888/Security.lean`](Papers/arxiv_2203_10888/Security.lean) — Section 5.2 Theorem 3 (`ε`-security of the BB84 seed and stream-cipher basis string, plus ciphertext-IND counterexample and masked repair) and Theorem 4 (`m`-bit security against Grover search on `AES_{2m}` with both Grover upper and BBBV lower bounds).
- [`Papers/arxiv_2203_10888/Dynamic.lean`](Papers/arxiv_2203_10888/Dynamic.lean) — Section 2.6 & 6 dynamic access-structure QCP-ABE (Procedures 1–3, expandability, QOTP + no-cloning revocability/renewability, independence, and a concrete four-transition witness).

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2203_10888.*`) |
| :--- | :--- |
| §2.5 Theorem (LSSS composition, `main.tex:160-161`) | `lsss_composition_theorem`, `composeMSP_accessStructure`, `mspSize_composeMSP` |
| §2.5 Example (`((A ∧ B) ∨ (C ∧ D)) ∧ E`, `main.tex:163-272`) | `exampleMSP`, `example_shares`, `example_reconstruct_ABE`, `exampleMSP_accepts_iff` |
| §3 Steane 7-qubit CSS example (`main.tex:304-337`) | `paperSteaneG1_generatedBy_eq`, `steane_authorized_246`, `steane_authorized_superset_24657`, `steane_not_authorized_of_card_le_two`, `paperKet0_not_mem_rowSpan_G1`, `paperKet0Words_perm_and_xor` |
| §4.1–§4.2 QCP-ABE schemes (`main.tex:339-434`) | `SemiQuantumQCPABE`, `FullyQuantumQCPABE`, `semiQuantum_nonvacuity_witness`, `fullyQuantum_nonvacuity_witness` |
| §5.1 Theorem 1 (Correctness, `main.tex:439-456`) | `SemiQuantumQCPABE.theorem_1_semiQuantum_correct`, `FullyQuantumQCPABE.theorem_1_fullyQuantum_correct` |
| §5.1 Theorem 2 (Authorized iff decryption, `main.tex:458-471`) | `SemiQuantumQCPABE.theorem_2_semiQuantum_iff`, `SemiQuantumQCPABE.theorem_2_semiQuantum_unauthorized_view_indist`, `FullyQuantumQCPABE.theorem_2_fullyQuantum_iff`, `FullyQuantumQCPABE.theorem_2_fullyQuantum_unauthorized_indist`, `no_exact_singleBit_recovery_without_basis` |
| §5.2 Theorem 3 (`ε`-security, `main.tex:488-495`) | `theorem_3_guess_prob_preserved`, `theorem_3_composable_qkd_prg_security`, `theorem_3_hybrid_distinguishing_bound`, `theorem_3_ciphertext_ind_counterexample`, `theorem_3_masked_ciphertext_eps_secure` |
| §5.2 Theorem 4 (`m`-bit security, `main.tex:496-501`) | `theorem_4_grover_upper_bound`, `theorem_4_grover_lower_bound`, `theorem_4_m_bit_security` |
| §6 Procedures 1–3 & dynamic properties (`main.tex:502-580`) | `procedure1_sound`, `procedure1_attribute_addition_preserves_minimal`, `dynamic_expandable`, `dynamic_revocable_renewable`, `dynamic_independent`, `dynamic_policy_witness` |

## Formalization Notes

1. **Basis-only BB84 ciphertext encoding and message indistinguishability (`main.tex:355-360, 401-406, 488-495`, `arXiv:2203.10888v1`)**:
   In the proof of Theorem 3 (`main.tex:492-494`), the authors establish `ε`-security for the
   BB84-derived seed `B` and the expanded basis-choice stream `B'`. Under that notion (both
   classical guess-probability preservation and composable quantum-classical trace-distance
   contraction via Kraus post-processing), Theorem 3 holds and is proved in
   `Papers.arxiv_2203_10888.theorem_3_guess_prob_preserved`,
   `Papers.arxiv_2203_10888.theorem_3_composable_qkd_prg_security`, and
   `Papers.arxiv_2203_10888.theorem_3_hybrid_distinguishing_bound`.

   However, for the literal ciphertext-encoding rule specified in Section 4 (`main.tex:355-360`
   and `401-406`) — which maps `M_i = 0` to `|0⟩` or `|+⟩` and `M_i = 1` to `|1⟩` or `|-⟩` by
   randomizing only the basis without XOR-masking the plaintext bit — ciphertext message
   indistinguishability does not hold even when the basis bit `B'_i` is perfectly uniform and
   completely unknown (`ε = 0`). Specifically, the basis-averaged single-qubit states
   `ρ₀ = ½(|0⟩⟨0| + |+⟩⟨+|)` and `ρ₁ = ½(|1⟩⟨1| + |-⟩⟨-|)` satisfy `ρ₀ - ρ₁ = (1 / √2) H`, have
   exact trace distance `1 / √2` (`Papers.arxiv_2203_10888.traceDistance_bb84AvgCiphertext`),
   and are distinguished by the projective Breidbart-basis measurement
   `Papers.arxiv_2203_10888.breidbartPOVM` with success probability
   `(2 + √2) / 4 > 4 / 5` (`Papers.arxiv_2203_10888.theorem_3_ciphertext_ind_counterexample`),
   while Helstrom's bound still rules out probability-1 decryption without knowing the basis
   (`Papers.arxiv_2203_10888.no_exact_singleBit_recovery_without_basis`).

   As a sharp repair, XOR-masking each plaintext bit `M_i` with a stream pad bit `K_i` prior to
   BB84 basis encoding (`Papers.arxiv_2203_10888.maskedBB84EncodeBit`) yields identical maximally
   mixed average ciphertext states `½ I` for both `M_i = 0` and `M_i = 1`
   (`Papers.arxiv_2203_10888.traceDistance_maskedBB84AvgCiphertext`), giving full `ε`-ciphertext
   indistinguishability (`Papers.arxiv_2203_10888.theorem_3_masked_ciphertext_eps_secure`).

2. **Coordinate permutation in the Section 3 Steane 7-qubit ket expansion (`main.tex:306-331`, `arXiv:2203.10888v1`)**:
   The generator matrices `G` and `G₁` at `main.tex:306-320` generate the exact Steane `⟦7, 1, 3⟧`
   linear codes `steaneCSSCode.zCode` and `steaneCSSCode.xStabilizer`
   (`Papers.arxiv_2203_10888.paperSteaneG1_generatedBy_eq`). The explicit 8-ket expansion for
   `|0⟩_L` written immediately afterward at `main.tex:324-325` uses a coordinate-permuted ordering
   of the seven qubits: concretely, the second listed codeword `0101101` does not belong to
   `row(G₁)` (`Papers.arxiv_2203_10888.paperKet0_not_mem_rowSpan_G1`), and instead coincides with
   `row(G₁)` after applying the `Fin 7` permutation `Papers.arxiv_2203_10888.paperSteanePerm`.
   On both the `row(G₁)` Steane code and the explicit 8-ket states of `main.tex:324-331`,
   measuring qubits `{2, 4, 6}` (0-indexed `{1, 3, 5}`) in the `Z` basis and XORing the outcomes
   deterministically recovers the logical bit
   (`Papers.arxiv_2203_10888.steane_authorized_246`,
   `Papers.arxiv_2203_10888.paperKet0Words_perm_and_xor`).
