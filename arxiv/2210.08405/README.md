# Non-Transferability in Communication Channels and Tarski's Truth Theorem (`arXiv:2210.08405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farhad Naderian, *"Non-Transferability in Communication Channels and
Tarski's Truth Theorem"* (`arXiv:2210.08405v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`'s first-order model theory
(`FirstOrder.Language`, `Set.Definable₁`, `Set.Definable₂`), primitive recursion
(`Nat.Primrec`), and Gödel's `Nat.beta` function.

## Source & Attribution

- **Title**: *Non-Transferability in Communication Channels and Tarski's Truth Theorem*
- **Author(s)**: Farhad Naderian
- **Copyright**: Copyright © 2022 Farhad Naderian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08405v1 (`arXiv:2210.08405v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2210_08405` and are re-exported by
`Papers/arxiv_2210_08405.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2210_08405/Defs.lean` | Unary-predicate propositions and self-delimiting binary data frames (`Definition 1`, `ON(112)` example), active communication channels and transferability (`Definitions 2–3`, Eq. 2.1), first-order arithmetic language `arithLanguage` (`{0, 1, +, ·}` on `ℕ`), and definable active channels (`Section 3`). |
| `Papers/arxiv_2210_08405/Arithmetic.lean` | Self-contained proof that every `Nat.Primrec` function is `∅`-definable in `(arithLanguage, ℕ)` via Gödel's `Nat.beta` / `Nat.unbeta`, injective Gödel numbering `godelNumber`, primitive recursive numeral substitution and diagonalization (`diagCode`), the Diagonal Lemma (`diagonal_lemma`), and Tarski's Truth Undefinability Theorem (`tarski_undefinability_arith`). |
| `Papers/arxiv_2210_08405/ChannelEquivalence.lean` | Parametric and arithmetic proofs of `Theorem 2` (`theorem_2_for_ts`, `theorem_2_general`, `theorem_2_arith`), non-vacuity witness in a truth-definable finite structure (`nonvacuity_theorem_2_truth_definable`), repaired `Theorem 1` for arithmetical active channels (`theorem_1_arith`) with an explicit Diagonal-Lemma communication-Liar witness (`theorem_1_arith_liar_witness`), joint non-vacuity (`nonvacuity_definableActiveChannel_arith`), and undefinability of `Tr` and `NT`. |
| `Papers/arxiv_2210_08405/ErrorSituation.lean` | Situation T-scheme (`situation_t_scheme`, Eq. 3.10), `Theorem 3` (active all-error situation, polarity-1 received `Err(0)`, exact transferability characterization, and arithmetic communication-Liar paradox), joint non-vacuity (`nonvacuity_theorem_3_error_situation`), and five compiling counterexamples documenting the clarified hypotheses below. |

## Source-to-Lean Correspondence

| Source item (`arXiv:2210.08405v1`) | Lean declaration(s) in `Papers.arxiv_2210_08405` |
| :--- | :--- |
| Section 1, Eq. (1.1), Definition 1, and `ON(112)` example | `UnaryProposition`, `UnaryProposition.holds`, `DataFrame`, `DataFrame.toBitString`, `DataFrame.ofBitString`, `DataFrame.ofBitString_toBitString`, `exampleON112`, `exampleON112_spec` |
| Section 1, Definition 2 | `ActiveChannel`, `SyntacticActiveChannel`, `DefinableActiveChannel` |
| Section 1, Definition 3, Eq. (2.1) | `ActiveChannel.Transferable`, `ActiveChannel.NonTransferable`, `ActiveChannel.AllTransferable`, `ActiveChannel.HasNonTransferable` |
| Section 2, Theorem 1 (Proofs A–B, Eqs. 2.2–2.6) | `theorem_1_arith`, `theorem_1_arith_liar_witness`, `nonvacuity_definableActiveChannel_arith`; see `## Formalization Notes` (`counterexample_theorem_1_unrestricted_unary`, `counterexample_proof_a_and_theorem_3_arith`, `counterexample_proof_b_diagonal`) |
| Introduction & Section 3, Tarski's Truth Undefinability Theorem | `TruthDefinable`, `TarskiUndefinability`, `diagonal_lemma`, `tarski_undefinability_arith` |
| Section 3, Theorem 2, Eqs. (3.1)–(3.9) | `theorem_2_part_a_for_ts`, `theorem_2_part_b_for_ts`, `theorem_2_for_ts`, `theorem_2_general`, `theorem_2_arith`, `theorem_2_arith_for_ts`, `nonvacuity_theorem_2_truth_definable`; see `## Formalization Notes` (`counterexample_theorem_1_and_2_unrestricted_arith`) |
| Section 3, Eq. (3.10) (Situation T-Scheme) | `SituationTrue`, `SituationReceivedTrue`, `situation_t_scheme` |
| Section 3, Theorem 3, Eq. (3.12) | `ErrorSituationAll`, `ErrorSituationExists`, `theorem_3_active_error_not_transferable`, `theorem_3_received_polarity_one_not_transferable`, `theorem_3_errAll_transferable_iff`, `theorem_3_communication_liar_arith`, `nonvacuity_theorem_3_error_situation`; see `## Formalization Notes` (`counterexample_proof_a_and_theorem_3_arith`, `counterexample_theorem_3_existential_error`) |

## Formalization Notes

Several statements in `arXiv:2210.08405v1` omit explicit definability or polarity hypotheses that
are used implicitly in Section 3's proofs. In each case, we formalize both a compiling
counterexample under standard Lean axioms showing why the omitted condition is necessary and the
corresponding sharp repaired theorem:

1. **Arithmetical definability of `TS` and `Decode` in Theorems 1 and 2 (Sections 1–3, Definitions 2–3, Theorems 1–2, Eqs. 3.1–3.9)**:
   - Under literal Definitions 1–3 (Section 1), if an active channel `C = (Encode, TS, Decode)`
     is an arbitrary triple of functions with injective `TS` (for example, syntactic frame encoding
     with `TS = id` and left-inverse syntactic decoding), then every proposition is transferable.
     This is witnessed on Section 1's unary-predicate bitstring frames by
     `counterexample_theorem_1_unrestricted_unary`, and on first-order arithmetic sentences
     `(arithLanguage, ℕ, godelNumber)` by `counterexample_theorem_1_and_2_unrestricted_arith`
     (which also shows that the equivalence with Tarski's theorem in Theorem 2 fails without a
     definability restriction on `TS` and `Decode`).
   - Section 3's proof of Theorem 2 (Eqs. 3.1–3.9) implicitly requires that
     propositions are encoded arithmetically and that `TS` and `Decode` are arithmetically
     definable so that `Decode(y) := T(TS⁻¹(y))` (Eq. 3.3) and `T(n) := Decode(TS(n))` (Eq. 3.7)
     yield first-order definable predicates. Under this exact hypothesis (`DefinableActiveChannel`),
     Theorem 2 holds parametrically for any first-order structure `(L, M)` (`theorem_2_for_ts`,
     `theorem_2_general`, non-vacuous in both truth regimes via
     `nonvacuity_theorem_2_truth_definable`), and Theorem 1 holds unconditionally for first-order
     arithmetic (`theorem_1_arith`, `theorem_1_arith_liar_witness`).

2. **Proof A (`NT(0)`) and Proof B (diagonalization on `NT` / `Tr`) of Theorem 1 (Section 2, Eqs. 2.2–2.6)**:
   - In Proof A (Section 2), the universal non-transferability assertion `NT(0)`
     (`∀ p, ¬ Transferable p`) is not unconditionally non-transferable: even for a concrete
     arithmetical active channel (`ts = id`, `decode n := (n = godelNumber ⊤)`), `⊤` is
     transferable, so `NT(0)` is false, and the sentence `⊥` expressing `NT(0)` decodes to false
     and is therefore transferable (`counterexample_proof_a_and_theorem_3_arith`).
   - In Proof B (Section 2, Eq. 2.6), two separate issues arise: first, in first-order arithmetic,
     the predicates `Tr` and `NT` of an arithmetical active channel are not arithmetically
     definable (`transferable_undefinable_arith`, `nonTransferable_undefinable_arith`); second,
     even in a predicate enumeration closed under `NT` and `Tr`, the diagonal equations (2.6)
     (`P_k(k) ↔ NT(F_{P_k(k)})` and `¬ P_{k'}(k') ↔ ¬ Tr(F_{¬ P_{k'}(k')})`) are consistent with
     every proposition being transferable when both `P_k(k)` and `¬ P_{k'}(k')` are false
     (`counterexample_proof_b_diagonal`). Replacing `NT` by `¬ Decode(TS(·))` in the Diagonal
     Lemma yields a genuine unconditionally non-transferable sentence (`theorem_1_arith_liar_witness`).

3. **Error situation `Err(0)` and existential error `S_e` in Theorem 3 (Section 3, Eq. 3.12)**:
   - Without assuming that the error situation obtains or that `Err(0)` is received with polarity
     `1`, `Err(0)` can be false and transferable even on an arithmetical active channel
     (`counterexample_proof_a_and_theorem_3_arith`). Likewise, the existential error condition
     `S_e` (`∃ p, ¬ Transferable p`, Eq. 3.12) can simultaneously hold and be faithfully
     transferred (`counterexample_theorem_3_existential_error`).
   - Formalizing the exact conditions used in Section 3's proof of Theorem 3, we prove
     that `Err(0)` is non-transferable whenever `ErrorSituationAll` holds
     (`theorem_3_active_error_not_transferable`) or whenever `Err(0)` is decoded with polarity `1`
     (`theorem_3_received_polarity_one_not_transferable`), give the exact equivalence
     `theorem_3_errAll_transferable_iff`, and establish the unconditional arithmetic
     communication-Liar counterpart (`theorem_3_communication_liar_arith`).
