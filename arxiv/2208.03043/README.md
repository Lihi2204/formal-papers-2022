# Property Directed Reachability for Generalized Petri Nets (`arXiv:2208.03043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Property Directed Reachability for Generalized Petri Nets*
- **Author(s)**: Nicolas Amat, Silvano Dal Zilio, Thomas Hujsa
- **Copyright**: Copyright © 2022 Nicolas Amat, Silvano Dal Zilio, Thomas Hujsa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03043 (`arXiv:2208.03043v1`); DOI: https://doi.org/10.1007/978-3-030-99524-9_28
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical theory of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property Directed Reachability for Generalized Petri Nets"* (`arXiv:2208.03043`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, identities, lemmas, algorithm soundness invariants, completeness results, concrete deterministic PDR termination proofs (both for finite transition systems and for monotonic feared predicates via Dickson's lemma and `PDRStep` trace realization), and the `Parity` incompleteness and saturation case study from Sections 2, 3, and 4.2 of `main.tex` are formalized in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2208_03043`, reusing `Cslib.LTS` (labelled transition systems, multistep transitions, reachability, and single-/multi-step invariants), `Mathlib.Order.WellQuasiOrder` (Dickson's lemma via `Pi.wellQuasiOrderedLE`), `Mathlib.Order.UpperLower.Basic` (`IsUpperSet`), and `Mathlib.ModelTheory.Arithmetic.Presburger.Definability` (`FirstOrder.Language.presburger`, `IsSemilinearSet`).

*Scope note:* Section 4's empirical tool benchmarks and runtime tables (`tab1`, `tab2`) are experimental evaluations rather than mathematical theorems, and the six external diagram files referenced in `main.tex` (`pics/parity.pdf`, `pics/pgcd.pdf`, `pics/crypto_miner.pdf`, `pics/process.pdf`, `pics/murphy.pdf`, `pics/cactus.png`) are absent from the staged arXiv source. For the `Parity` net, the transition structure is fully specified by the text (`main.tex:462-465`, `1019-1021`), enabling complete formalization of its reachability set, semilinearity, QF-LIA inexpressibility, incompleteness without saturation, and certificate $\mathbb{C}_1$.

## Module Structure & Main Results

| Module | Source reference (`main.tex`) | Key declarations (`Papers.arxiv_2208_03043.*`) |
| :--- | :--- | :--- |
| `PetriNet.lean` | §2 (`L337-458`), `(H1)`–`(H3)` (`eq:h0`, `eq:h1`, `eq:h2`) | `PetriNet`, `MarkedPetriNet`, `PetriNet.toLTS`, `PetriNet.hurdle`, `PetriNet.firesSeq_add` `(H1)`, `PetriNet.hurdle_append` `(H2)`, `PetriNet.firesSeq_iff_hurdle`, `PetriNet.hurdle_repeatSeq_succ` `(H3)`, `PetriNet.firesSeq_repeatSeq_succ_iff` |
| `LinearFormula.lean` | §2 (`L345-350`), §2.2 (`L485-548`), Eqs. (1)–(6) (`eq:enbl`, `eq:delta`), `L657-666` | `LinearExpr`, `QFLIAFormula`, `BoundedLIAFormula`, `LIAFormula`, `BoundedLIAFormula.eval_substFree`, `BoundedLIAFormula.definable_sem`, `BoundedLIAFormula.isSemilinearSet_sem`, `geqFormula`, `enblFormula`, `enblFormula_eq_geqFormula_hurdle`, `deltaFormula`, `eqFormula`, `fireFormula`, `transFormula` |
| `Generalization.lean` | §2.2 (`L550-667`), Lemma 1 (`lemma:certificate`), Lemma 2 (`lemma:g`), §3.2–3.4 (`L937-1013`) | `IsInvariant`, `IsInductive`, `isInductive_iff_unsat`, `deadTransition_iff_isInvariant`, `deadlockFree_iff_isInvariant`, `IsCertificateOfInvariance`, `certificate_of_invariance`, `IsMonotonic`, `IsPositiveLowerBound.isMonotonic`, `generalization_G1`, `generalization_G2`, `generalization_G3`, `isGeneralization_boundedSatGen` |
| `PDR.lean` | §3 (`L669-963`), `prove`, `strengthen`, `propagateClauses`, `generateClause`, `inductivelyGeneralize`, `pushGeneralization` | `OARS`, `CNFOARS`, `OARS.overApprox`, `OARS.certificate_of_eq_frames`, `CNFOARS.certificate_of_clauses_eq`, `OARS.initOARS`, `OARS.strengthenFrame`, `OARS.extendFrame`, `OARS.propagateClause`, `CNFOARS.propagateClause`, `PDRState`, `PDRStep`, `pdr_sound_proved`, `pdr_sound_refuted`, `exists_finite_basis_of_isUpperSet`, `backwardIter_stabilizes`, `coverability_qfLIA_certificate_iff`, `bounded_qfLIA_certificate_iff`, `finite_frame_chain_stabilizes` |
| `FinitePDR.lean` | §3.1–3.2 (`L757-920`, `L960-962`), finite transition systems & finite-domain nets | `FiniteTS`, `FiniteCNFOARS`, `FiniteCNFOARS.certificate_of_clauses_eq`, `FinitePDRConfig`, `finitePDRProve`, `finitePDRProve_sound_proved`, `finitePDRProve_sound_refuted`, `finitePDRProve_complete_iff`, `MarkedPetriNet.toFiniteTS`, `petriNet_finiteDomain_pdr_complete`, `finitePDR_joint_nonvacuity` |
| `CoverabilityOARS.lean` | §3.1–3.2 (`L723-854`, `L937-960`), Dickson well-foundedness & `PDRStep` simulation | `UpperRel`, `wellFounded_upperRel`, `TupleUpperRel`, `wellFounded_tupleUpperRel`, `coverFrameFormula`, `CoverCNFOARS`, `CoverCNFOARS.propagateClauses_clauses_eq_of_sem_eq`, `CoverRun` |
| `CoverabilityPDR.lean` | §3.1–3.2 (`L757-920`, `L956-960`), deterministic coverability PDR loop | `CoverPDRResult`, `coverabilityPDRProve`, `coverabilityPDRProve_sound_proved`, `coverabilityPDRProve_sound_refuted`, `coverabilityPDRProve_complete_iff`, `coverabilityPDR_unbounded_nonvacuity` |
| `Parity.lean` | §2.1 (`L461-472`), §3.4 (`L1014-1039`), §4.2 (`L1218-1236`) | `parityNet`, `parity_reachableSet_eq_odd`, `parity_reachableSet_isSemilinearSet`, `qfLIA_unit_eventually_constant`, `parity_reachableSet_not_qfLIA_definable`, `parity_no_qfLIA_certificate`, `parity_unsat_pdr_frame_not_inductive`, `parity_transitionGen_eq_two`, `parity_saturatedGen_eq_pos_even`, `parityCertC1`, `parity_certificate_C1`, `parity_pdr_saturated_run`, `multiPlace_joint_nonvacuity` |

## Formalization Notes

Three minor typographical discrepancies in `main.tex` (`arXiv:2208.03043`) were identified during formalization; in each case, the intended mathematical statement is formalized and proved in full alongside a compiling counterexample theorem demonstrating why the literal wording fails under all standing assumptions:

1. **Missing prime in Lemma 1 (`lemma:certificate`, `main.tex:583`, `arXiv:2208.03043`)**: Condition (ii) in the statement of Lemma 1 prints `R(\vec{p}) \land T(\vec{p}, \vec{p'}) \land \neg R(\vec{p\ })` `unsat` (omitting the prime on the second occurrence of `R`), whereas inductiveness is defined immediately above (`main.tex:567`) with primed `\neg R(\vec{p'})`. Literally unprimed, `R(\vec{p}) \land \neg R(\vec{p})` is identically unsatisfiable for every `R`.
   - Counterexample to the literal unprimed condition: `Papers.arxiv_2208_03043.certificate_of_invariance_unprimed_false`
   - Formalized intended statement (with `\neg R(\vec{p'})`): `Papers.arxiv_2208_03043.certificate_of_invariance`

2. **Target frame index in `propagateClauses` (`proc:propagate_clauses`, `main.tex:838`, `arXiv:2208.03043`)**: Line 3 of `propagateClauses` prints `\CL(F_{i+1}) \gets \CL(F_i) \cup \{cl\}` rather than `\CL(F_{i+1}) \gets \CL(F_{i+1}) \cup \{cl\}`. Overwriting `\CL(F_{i+1})` with `\CL(F_i)` copies non-consecutive clauses from frame `F_i` into `F_{i+1}`, which can break OARS consecution.
   - Counterexample to the literal overwrite update: `Papers.arxiv_2208_03043.propagateClauses_literal_overwrite_counterexample`
   - Formalized repaired clause propagation preserving all OARS invariants: `Papers.arxiv_2208_03043.CNFOARS.propagateClause` and `Papers.arxiv_2208_03043.OARS.propagateClause`

3. **`0`-vs-`1` indexing in Section 3.4 (`main.tex:1000`, `1003`, `arXiv:2208.03043`)**: Section 3.4 defines `G^k_\sigma` using `a(i) + k \cdot b(i)` and `s(\vec{p} + (k + 1) \cdot \Delta(\sigma))` (corresponding to firing `\sigma^{k+1}`), and then notes `(Notice that G^1_\sigma = G_\sigma.)` and sets `G^{\leqslant k}_\sigma = G^1_\sigma \vee \dots \vee G^k_\sigma`. With the `(k + 1)` exponent, `G^0_\sigma` (not `G^1_\sigma`) coincides with `G_\sigma`, and including `j = 0` is required so that the witness marking `m` itself satisfies `G^{\leqslant k}_\sigma`.
   - Counterexample showing `G^1_\sigma \not\equiv G_\sigma`: `Papers.arxiv_2208_03043.iterTransitionGenFormula_one_ne_transitionGen`
   - Formalized zero-based equivalence and bounded generalization (`\bigvee_{j=0}^k G^j_\sigma`): `Papers.arxiv_2208_03043.iterTransitionGenFormula_zero_iff` and `Papers.arxiv_2208_03043.isGeneralization_boundedSatGen`
