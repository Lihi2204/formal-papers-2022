# A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher (`arXiv:2208.14727v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pál Dömösi and Adama Diene, *A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher* (`arXiv:2208.14727v1`, DOI: `10.4204/EPTCS.367.6`). All definitions, all 11 numbered propositions, corollaries, and theorems (Propositions 1, 2, 4, 5, 6, 7, and 9; Corollary 3; Theorems 8, 10, and 11), the exact equivalence between the finite-automaton and quasigroup stream ciphers, the classical leader-based quasigroup cipher (Section 8), and the single-step ($m = 1$) specializations (Section 9) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher*
- **Author(s)**: Pál Dömösi, Adama Diene
- **Copyright**: Copyright © 2022 Pál Dömösi, Adama Diene (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14727v1 (`arXiv:2208.14727v1`); DOI: https://doi.org/10.4204/EPTCS.367.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Upstream Carriers

All declarations live in `namespace Papers.arxiv_2208_14727` and build directly on upstream `Cslib` and `Mathlib` carriers (`Cslib.FLTS`, `Cslib.FLTS.mtr`, and `Matrix`):

- `Papers/arxiv_2208_14727.lean`: root export module.
- `Papers/arxiv_2208_14727/Quasigroup.lean`: quasigroups `Quasigroup`, left/right cancellation, left and right inverse quasigroups (`leftInv`, `rightInv`), Latin squares (`IsLatinSquare`, `LatinSquare`, `quasigroupEquivLatinSquare`), and Propositions 6 and 7.
- `Papers/arxiv_2208_14727/KeyAutomaton.lean`: deterministic automata without outputs via `Cslib.FLTS`, state-trace words `automatonTrace`, transition tables `transitionTable`, key automata `KeyAutomaton`, inverse key automata `IsInverseKeyAutomaton` / `KeyAutomaton.inv`, the canonical correspondence `keyAutomatonEquivQuasigroup`, Propositions 1, 2, 4, 5, and 9, Corollary 3, Theorem 8, and a counterexample for the unswapped equation at `main.tex:239`.
- `Papers/arxiv_2208_14727/StreamCipher.lean`: finite-automaton and quasigroup stream ciphers (`automatonEncrypt`, `automatonDecrypt`, `quasigroupEncrypt`, `quasigroupDecrypt`, and seed-driven PRG variants), Theorems 10 and 11, exact equivalence of the two stream ciphers, the classical leader-based cipher (Section 8), single-step ($m = 1$) forms (Section 9), and a concrete non-commutative, non-associative witness on `ZMod 3`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2208_14727.*`) |
| :--- | :--- |
| Section 3 cancellation (`main.tex:100-103`) | `Quasigroup.mul_left_cancel`, `Quasigroup.mul_right_cancel` |
| Section 3 Footnote 1 (`main.tex:104-108`) | `Quasigroup.leftInv`, `Quasigroup.rightInv`, `Quasigroup.isLeftInverseOp_ldiv`, `Quasigroup.isRightInverseOp_rdiv` |
| Section 4 Latin square & bijection (`main.tex:111-117`) | `isKeyAutomaton_iff_isLatinSquare`, `quasigroupEquivLatinSquare`, `keyAutomatonEquivQuasigroup` |
| Proposition 1 (`main.tex:122-124`) | `prop1_existsUnique_inverseKeyAutomaton` |
| Proposition 2 (`main.tex:136-138`) | `prop2_isKeyAutomaton_of_isInverse` |
| Corollary 3 (`main.tex:159-161`) | `cor3_isInverseKeyAutomaton_symm`, `KeyAutomaton.inv_inv` |
| Proposition 4 (`main.tex:164-169`) | `prop4_trace_iff_inv_trace` |
| Proposition 5 (`main.tex:189-195`) | `prop5_lastLetter_trace_iff`, `mtr_eq_iff_inv_mtr` |
| Proposition 6 (`main.tex:204-208`) | `prop6_iterated_leftInverse_iff`, `prop6_iterated_leftInverse_reverse_iff` |
| Proposition 7 (`main.tex:232-237`) | `prop7_leftInverse_identities`, `Quasigroup.ldiv_mul_cancel`, `Quasigroup.mul_ldiv_cancel` |
| Theorem 8 (`main.tex:243-247`) | `thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv`, `thm8_leftInv_iff_isInverseKeyAutomaton`, `thm8_toKeyAutomaton_leftInv_eq_inv` |
| Proposition 9 (`main.tex:270-276`) | `prop9_lastLetter_trace_eq_foldLeft`, `prop9_lastLetter_trace_eq_iff_foldLeft_eq`, `mtr_eq_foldLeft` |
| Theorem 10 (`main.tex:327-336`) | `thm10_automatonEncrypt_eq_iff_decrypt`, `thm10_automatonDecrypt_encrypt`, `thm10_automatonEncrypt_decrypt`, `thm10_automatonEncrypt_bijective`, `thm10_automatonCipherPRG_iff` |
| Theorem 11 (`main.tex:392-399`) | `thm11_quasigroupEncrypt_eq_iff_decrypt`, `thm11_quasigroupDecrypt_encrypt`, `thm11_quasigroupEncrypt_decrypt`, `thm11_quasigroupEncrypt_bijective`, `thm11_quasigroupCipherPRG_iff` |
| Main cipher equivalence (Abstract, Sections 5–7) | `automatonEncrypt_eq_quasigroupEncrypt`, `automatonDecrypt_eq_quasigroupDecrypt`, `automatonEncryptPRG_eq_quasigroupEncryptPRG`, `automatonDecryptPRG_eq_quasigroupDecryptPRG` |
| Section 8 classical cipher (`main.tex:420-435`) | `classicalEncrypt`, `classicalDecrypt`, `classicalEncrypt_eq_iff_decrypt`, `classicalDecrypt_encrypt` |
| Section 9 $m = 1$ forms (`main.tex:453-460`) | `automatonEncrypt_oneStep_eq`, `automatonDecrypt_oneStep_eq`, `automatonEncryptOneStep_eq_iff_decrypt`, `quasigroupEncryptRightOneStep_eq_iff_decrypt` |
| Non-vacuity witness | `witness_noncommutative_nonassociative_cipher` |

## Formalization Notes

1. **Argument order in the key-automaton / quasigroup correspondence (`main.tex:239` vs. `main.tex:95, 116, 253, 280`, `arXiv:2208.14727v1`):**
   Throughout Section 3 (`main.tex:95`), Section 4 (`main.tex:116`), the proof of Theorem 8 (`main.tex:253-255`), and the proof of Proposition 9 (`main.tex:280`), the quasigroup $Q = (A, *)$ ordered to a key automaton ${\bf A} = (A, A, \delta)$ satisfies $a * b = \delta(b, a)$ (equivalently $\delta(a, b) = b * a$), matching the row-input / column-state transition table convention of Section 2 (`main.tex:77-80`). The sentence immediately preceding Theorem 8 (`main.tex:239`) instead prints $a * b = \delta(a, b)$ with the two arguments unswapped. As verified under standard Lean axioms by `Papers.arxiv_2208_14727.counterexample_unswapped_convention_thm8_and_prop9` on `ZMod 3` with $\delta(a, b) = a - b$, the unswapped formula breaks both Theorem 8 (yielding the right inverse rather than the left inverse quasigroup) and Proposition 9 (yielding $\delta(a, a_1) \ne a_1 * a$). The formalization accordingly follows the paper's standing convention $\delta(a, b) = b * a$ from `main.tex:95, 116, 253, 280`, under which Theorem 8, Proposition 9, and the cipher equivalence hold in full generality.
2. **Right-inverse symbol in the $m = 1$ conclusion remark (`main.tex:459-460`, `arXiv:2208.14727v1`):**
   In the Conclusion (`main.tex:459-460`), the single-step ($m = 1$) decryption formula $p_i = c_i \setminus k_i$ for $c_i = p_i * k_i$ reuses the symbol $\setminus$ while explicitly stating in prose that it denotes the right inverse quasigroup operation (denoted `/` in Section 3, `main.tex:105`). In `StreamCipher.lean`, `quasigroupDecryptRightOneStep` uses `Quasigroup.rightInv` (`rdiv`), matching the stated mathematical operation.
