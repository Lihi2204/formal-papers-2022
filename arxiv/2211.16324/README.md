# QuBOBS: Interactive Objects and a Visual Representation to Explain Quantum Computing (`arXiv:2211.16324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical content of Sophie Laplante, Loris Perez,
Sylvie Tissot, and Lou Vettier, *QuBOBS, interactive objects and a visual representation to
explain quantum computing* (`arXiv:2211.16324`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *QuBOBS, interactive objects and a visual representation to explain quantum computing*
- **Author(s)**: Sophie Laplante, Loris Perez, Sylvie Tissot, Lou Vettier
- **Copyright**: Copyright © 2022 Sophie Laplante, Loris Perez, Sylvie Tissot, Lou Vettier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16324 (`arXiv:2211.16324v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint presents its mathematical claims in prose across Sections 2 and 3 (without
numbered theorem environments). Every mathematical definition, representation theorem,
impossibility claim, partial-measurement formula, gate-linearity characterization, failure
counterexample, and protocol analysis from Sections 2–3 is formalized in
`namespace Papers.arxiv_2211_16324` on top of canonical `Mathlib`, `Cslib`, and
`CslibFrontier` carriers (`EuclideanSpace ℂ`, `MeasureTheory.volume`, `PMF`,
`Cslib.Quantum.measure`, `Cslib.Quantum.postMeasure`, `Cslib.Quantum.Gate.hadamardMatrix`,
`Cslib.Quantum.Gate.cnotMatrix`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, and
`Cslib.Quantum.teleportation`). Purely descriptive outreach material (physical cardboard craft,
wave analogies, and classroom feedback in Sections 1 and 4) carries no formal mathematical
claims.

## Module Structure

- `Papers/arxiv_2211_16324.lean`: public re-export umbrella for `Papers.arxiv_2211_16324`.
- `Papers/arxiv_2211_16324/Defs.lean`: signed-area single- and two-qubit QuBOBS maps
  (`signedSq`, `signedSqrt`, `Qubob`, `TwoQubitQubob`), the Section 2.1 bijection and
  Born-rule correspondence, Section 2.3 interference/cancellation characterizations, and the
  Lebesgue-measured two-color circular disk model (`ColorDisk`, `syncOutcome`, `syncProb`).
- `Papers/arxiv_2211_16324/Entanglement.lean`: Section 2.2.1 two-qubit synchronized disk
  universality (`exists_two_colorDisks_of_twoQubit`), Section 2.5 angle reconstruction
  (`syncProb₂_angleDisks_eq_measure_stateOfAngle`), separable and perpendicular disk
  constructions, Section 2.2.2 partial-measurement renormalization
  (`twoQubit_partialMeasure_conditional`), and the `n ≥ 3` impossibility theorem
  (`card_pos_syncProb_le`, `not_exists_colorDisks_uniformSuperposition`).
- `Papers/arxiv_2211_16324/Gates.lean`: Section 2.4 four-slice single-qubit gate action
  (`applyGateQubob`, `decodeFourSlice_applyGateQubob`, `totalArea_applyGateQubob`),
  interference-free exactness for `X`, `Z`, and monomial gates, exact characterization of
  renormalized QuBOBS Hadamard (`normalizeQubob_hadamard_eq_iff`), the explicit
  `√(2/3)|0⟩ + √(1/3)|1⟩` failure counterexample (`hadamard_counterexample_sqrtTwoThirds`),
  and Section 2.5 CNOT commutation (`encodeTwoQubit_cnotOuter`, `encodeTwoQubit_cnotInner`).
- `Papers/arxiv_2211_16324/Protocols.lean`: Section 3.1 BB84 correctness, uniform mismatch
  randomness, QuBOBS agreement, and intercept-resend eavesdropper detection; Section 3.2.1
  classical biased-coin teleportation; Section 3.2.2 quantum teleportation (recalling
  `Cslib.Quantum.teleportation`) and interference-free 8-slice QuBOBS correspondence; and
  unconditional non-degenerate joint-hypothesis witnesses (`joint_nonvacuity_witness`).

## Source-to-Lean Correspondence

| Source section (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 Qubits bijection & Born probabilities (`main.tex:724-773`) | `decodeQubob_encodeQubob`, `encodeQubob_decodeQubob`, `measure_eq_abs_encodeQubob` |
| §2.2.1 Two-qubit synchronized disk universality (`main.tex:796-811`) | `syncProb₂_twoQubitDisks_eq_measure`, `exists_two_colorDisks_of_twoQubit` |
| §2.2.1 Separable states & Fig. 3/4 examples (`main.tex:820-839`) | `separable_twoQubitDisks`, `ketPlus_prod_perpendicular`, `fig_diagrams_entangled_example` |
| §2.2.1 Impossibility for `n ≥ 3` two-slice disks (`main.tex:841-842`) | `card_pos_syncProb_le`, `not_exists_colorDisks_of_many_pos`, `not_exists_colorDisks_uniformSuperposition` |
| §2.2.2 Partial measurements & Fig. 5 (`main.tex:847-876`) | `twoQubit_partialMeasure_conditional`, `fig_measure_partial_example` |
| §2.3 Phases, exact cancellation & Fig. 6 (`main.tex:878-900`) | `exact_destructive_cancellation`, `freshmans_dream_iff`, `signedSq_add_eq_add_iff`, `encodeQubob_ketMinus` |
| §2.4 4-slice gate action, `X`/`Z` exactness (`main.tex:926-975`) | `totalArea_applyGateQubob`, `decodeFourSlice_applyGateQubob`, `combineSlices_applyGateQubob_pauliX`, `combineSlices_applyGateQubob_pauliZ` |
| §2.4 Hadamard exact locus & Fig. 7–8 counterexample (`main.tex:936-1002`) | `hadamard_ketPlus_exact_cancellation`, `normalizeQubob_hadamard_eq_iff`, `hadamard_counterexample_sqrtTwoThirds` |
| §2.5 Angle reconstruction `(P,Q)θ(P',Q')` (`main.tex:1016-1025`) | `syncProb₂_angleDisks`, `syncProb₂_angleDisks_eq_measure_stateOfAngle` |
| §2.5 Two-qubit CNOT & Fig. 9 (`main.tex:1028-1047`) | `encodeTwoQubit_cnotOuter`, `encodeTwoQubit_cnotInner`, `fig_cnot_example` |
| §3.1 BB84 key exchange & eavesdropper detection (`main.tex:1050-1081`) | `bb84_same_basis`, `bb84_diff_basis`, `bb84_qubob_exact`, `bb84_interceptResend_wrongBasis`, `bb84_interceptResend_randomBasis_discrepancy` |
| §3.2.1 Classical biased-coin teleportation (`main.tex:1095-1145`) | `biasedCoin_message_uniform`, `biasedCoin_step3a_measure_zero`, `biasedCoin_step3b_measure_one`, `biasedCoin_teleportation_correct` |
| §3.2.2 Quantum teleportation & 8-slice QuBOBS (`main.tex:1147-1187`) | `quantum_teleportation`, `qubobTeleportResidual_eq_encode_condState`, `normalizeQubob_teleportResidual_eq_postMeasure`, `qubobTeleport_recovery`, `fig_teleportation_example` |
