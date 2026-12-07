# Sample Optimal Tomography of Quantum Markov Chains (`arXiv:2209.02240`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Li Gao and Nengkun Yu, *Sample optimal tomography of quantum Markov
chains* (`arXiv:2209.02240`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2209_02240` and are re-exported by
`Papers.arxiv_2209_02240` (`Papers/arxiv_2209_02240.lean`). The formalization covers all
definitions, preliminary quantum information lemmas (including self-contained proofs of the cited
HHJ, OW16, OW15/BOW17, and Petz recovery theorems), continuity theorems for tripartite,
multipartite, and general-channel Petz recovery maps (in fidelity, trace distance, Hilbert–Schmidt
norm, and Schatten $p$-norms), and the four main sample-complexity theorems: tripartite quantum
Markov chain tomography (Theorem 1 and Remark 4.1), certification (Theorem 2), testing
(Theorem 3), and multipartite tomography (Theorem 4 and Remark 4.2).

## Source & Attribution

- **Title**: *Sample optimal tomography of quantum Markov chains*
- **Author(s)**: Li Gao, Nengkun Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.02240 (`arXiv:2209.02240v1`); DOI: https://doi.org/10.1109/TIT.2025.3584694
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All declarations below reside in `namespace Papers.arxiv_2209_02240`.

| Paper item (`arXiv:2209.02240`, `main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Tripartite QMC & Petz recovery state (Eq. (1), L275, L541) | `IsQuantumMarkovChain`, `petzTripartiteState`, `petzRecoveryState`, `petzRecoveryStateLeft` | `Defs.lean` |
| Multipartite QMC (Eq. (3), L372–376, L1036–1040) | `IsMultipartiteQMC`, `multipartitePetzReconstruction`, `multipartitePetzStep` | `Defs.lean` |
| Quantum tomography, certification, and closeness protocols | `TomographyProtocol`, `CertificationProtocol`, `ClosenessProtocol` | `Defs.lean` |
| Theorem 1 (L339, L956–1030): Tripartite QMC tomography | `theorem_1_qmc_tomography_upper_infidelity_hhj`, `theorem_1_qmc_tomography_upper_trace_ow16`, `theorem_1_qmc_tomography_upper_infidelity`, `theorem_1_qmc_tomography_upper_trace`, `theorem_1_qmc_tomography_lower_infidelity`, `theorem_1_qmc_tomography_lower_trace` | `MainTomography.lean` |
| Theorem 2 (L351, L1131–1184): QMC certification | `theorem_2_qmc_certification_upper_infidelity`, `theorem_2_qmc_certification_upper_trace`, `theorem_2_qmc_certification_lower_infidelity`, `theorem_2_qmc_certification_lower_trace` | `MainCertification.lean` |
| Theorem 3 (L366, L1213–1246): QMC testing | `theorem_3_qmc_testing_upper_right`, `theorem_3_qmc_testing_upper_left`, `theorem_3_qmc_testing_upper_min` | `MainTesting.lean` |
| Theorem 4 (L378, L1043–1112): Multipartite QMC tomography | `theorem_4_multipartite_qmc_tomography` | `MainMultipartiteTomography.lean` |
| Lemma 2.1 (L452–460): Fidelity / trace distance inequalities | `lemma_2_1_a`, `lemma_2_1_b_repaired`, `lemma_2_1_b_literal_counterexample`, `lemma_2_1_c` | `Prelims.lean` |
| Lemma 2.2 (L464–485): HHJ tomography upper & lower bounds | `lemma_2_2_hhj_upper`, `lemma_2_2_hhj_upper_exp`, `lemma_2_2_hhj_lower_trace`, `lemma_2_2_hhj_lower_infidelity` | `KeylTomography.lean`, `TomographyLowerBounds.lean`, `TomographyLowerBoundsRank.lean` |
| Lemma 2.3 (L487–490): OW16 tomography upper bound | `lemma_2_3_ow16_upper` | `KeylOW16.lean` |
| Lemma 2.4 (L492–496): State certification & closeness | `lemma_2_4_certification_upper_infidelity`, `lemma_2_4_certification_upper_trace`, `lemma_2_4_certification_lower_maximallyMixed_trace`, `lemma_2_4_certification_lower_maximallyMixed_traceNorm`, `lemma_2_4_certification_lower_maximallyMixed_infidelity`, `lemma_2_4_closeness_upper`, `lemma_2_4_closeness_lower` | `StateCertification.lean`, `StateCertificationLower.lean`, `StateCloseness.lean` |
| Lemma 2.5 (L513–529): Petz equality condition | `lemma_2_5_petz_equality`, `lemma_2_5_infinite_counterexample` | `PetzEquality.lean` |
| Lemma 2.6 (L545–558): Tripartite Petz map is CPTP (on support) | `tripartitePetzChannel`, `tripartitePetzMap_eq_sum_kraus`, `sum_conjTranspose_tripartitePetzKraus`, `trace_tripartitePetzMap` | `Prelims.lean` |
| Lemma 3.1 (L565–617) & Remark 3.2 (L618–636) | `lemma_3_1_petz_factor_diff`, `remark_3_1_petz_factor_diff_symm`, `remark_3_1_petz_factor_diff_same_AB` | `PetzContinuity.lean` |
| Lemma 3.3 (L637–657): Fidelity / Hilbert–Schmidt square-root equivalence | `lemma_3_2_fidelity_sqrt_equiv` | `PetzContinuity.lean` |
| Lemma 3.4 (L658–687): Fidelity & trace distance from factor `ℓ₂` closeness | `lemma_3_3_fidelity_of_hs_close` | `PetzContinuity.lean` |
| Lemma 3.5 (L688–696): Powers–Størmer / Bhatia inequalities | `lemma_3_4_lower`, `lemma_3_4_upper`, `lemma_3_4_unnormalized_counterexample` | `PetzContinuity.lean` |
| Lemma 3.6 (L697–709): Schatten `4`-to-`2` norm inequality | `lemma_3_5_schatten_4to2` | `SchattenLp.lean` |
| Theorem 3.7 (L712–739) & Corollary 3.8 (L741–747) | `theorem_3_6_petz_fidelity`, `corollary_3_7_qmc_fidelity` | `PetzContinuity.lean` |
| Theorem 3.9 (L754–778) & Corollary 3.10 (L779–783) | `theorem_3_8_petz_distance`, `corollary_3_9_qmc_distance` | `PetzContinuity.lean` |
| Theorem 3.11 (L791–841): Continuity of general Petz recovery maps | `theorem_3_10_general_petz_continuity` | `GeneralPetzContinuity.lean` |
| Theorem 3.12 (L845–939) & Remark 3.13 (L940–949): Petz `ℓ₂` and Schatten `p`-norm continuity | `theorem_3_11_petz_l2`, `remark_3_11_petz_schatten_p`, `hilbertSchmidtNorm_le_sqrt_card_mul_partialTraceLeft` | `PetzContinuityLp.lean` |
| Remark 4.1 (L1031–1032): Robust QMC tomography | `remark_4_1_qmc_tomography_robust_infidelity`, `remark_4_1_qmc_tomography_robust_trace_petz` | `MainMultipartiteTomography.lean` |
| Remark 4.2 (L1114–1116): Non-uniform multipartite QMC tomography | `remark_4_2_multipartite_qmc_tomography_nonuniform` | `MainMultipartiteTomography.lean` |
| Corollary 6.1 (L1192–1209): Petz `ℓ₂` continuity with shared `AB` marginal | `corollary_6_1_petz_l2_same_AB`, `cor_6_1_missing_marginal_counterexample` | `PetzContinuity.lean` |
| Left/right Petz symmetry & non-vacuity witnesses | `isQuantumMarkovChain_eq_petzRecoveryStateLeft`, `theorem_3_left_right_petz_separation`, `qmc_nontrivial_witness`, `non_qmc_nontrivial_witness`, `multipartite_qmc_nontrivial_witness` | `QMCSymmetry.lean`, `QMCWitnesses.lean` |

## Formalization Notes

Six minor discrepancies or tacit hypotheses in `arXiv:2209.02240` (`main.tex`) were identified and resolved with explicit compiling witnesses under standard Lean axioms:

1. **Lemma 2.1(b) (`main.tex` L456, `arXiv:2209.02240`)**: The source prints the squared Fuchs–van de Graaf relation with the inequality reversed as `F²(ρ, σ) + ‖ρ - σ‖₁² / 4 ≥ 1`, whereas the true Fuchs–van de Graaf upper bound is `F²(ρ, σ) + ‖ρ - σ‖₁² / 4 ≤ 1` (equivalently `‖ρ - σ‖₁ / 2 ≤ √(1 - F²(ρ, σ))`). At `ρ = I₂ / 2` and `σ = |0⟩⟨0|`, `F²(ρ, σ) + ‖ρ - σ‖₁² / 4 = 1/2 + 1/4 = 3/4 < 1`, disproving the printed direction. We record this concrete qubit counterexample in `Papers.arxiv_2209_02240.lemma_2_1_b_literal_counterexample` and prove the repaired bound in `Papers.arxiv_2209_02240.lemma_2_1_b_repaired` (alongside `lemma_2_1_a` and `lemma_2_1_c`).
2. **Lemma 2.5 (`main.tex` L516, `arXiv:2209.02240`)**: The Petz recovery equality condition `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ)) ↔ ∃ Φ̂, Φ̂(Φ(ρ)) = ρ ∧ Φ̂(Φ(σ)) = σ` is stated without the finite-entropy support hypothesis `supp(ρ) ⊆ supp(σ)`. Without this hypothesis, both sides of `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ))` can equal `+∞` even when no recovery channel exists (for example, the 3-to-2 classical coarsening channel constructed in `Papers.arxiv_2209_02240.lemma_2_5_infinite_counterexample`, for which `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ)) = +∞` while no CPTP recovery channel `Φ̂` can invert `Φ` on both `ρ` and `σ`). The exact equivalence under `SupportLE ρ σ` is proved in `Papers.arxiv_2209_02240.lemma_2_5_petz_equality`.
3. **Lemma 3.5 (`main.tex` L690, `arXiv:2209.02240`)**: The upper Powers–Størmer/Bhatia inequality `‖ρ - σ‖₁ ≤ ‖√ρ - √σ‖₂ ‖√ρ + √σ‖₂ ≤ 2 ‖√ρ - √σ‖₂` is written for general positive semidefinite operators without a trace bound, whereas the factor `2` requires trace normalization (specifically, `tr(ρ), tr(σ) ≤ 1` suffices, as holds for density matrices with `tr(ρ) = tr(σ) = 1`; scaling `ρ, σ` by `c > 1` scales the left-hand side by `c` and the right-hand side by `√c`). We witness the failure for unnormalized PSD matrices in `Papers.arxiv_2209_02240.lemma_3_4_unnormalized_counterexample` and prove both `Papers.arxiv_2209_02240.lemma_3_4_lower` (for general PSD matrices) and `Papers.arxiv_2209_02240.lemma_3_4_upper` (for density matrices).
4. **Theorem 3.12 intermediate partial-trace inequality (`main.tex` L887, `arXiv:2209.02240`)**: The prose inside the proof writes `‖Tr_A X‖₂ ≤ d_A^{1/2} ‖X‖₂` (which holds in general by Cauchy–Schwarz), whereas the subsequent step applies the reversed direction `‖M_{AR}‖₂ ≤ d_A^{1/2} ‖Tr_A M_{AR}‖₂` for positive semidefinite `M_{AR}` (which holds because `‖M‖₂ ≤ ‖M‖₁` on each block and `M_{AR} ≥ 0`, and in fact `‖M_{AR}‖₂ ≤ ‖Tr_A M_{AR}‖₁ ≤ d_R^{1/2} ‖Tr_A M_{AR}‖₂` or `‖M_{AR}‖_p ≤ d_A^{1-1/p} ‖Tr_A M_{AR}‖_p`). We prove the exact Schatten `p`-norm and Hilbert–Schmidt partial-trace bounds needed by the proof in `Papers.arxiv_2209_02240.schattenNorm_le_card_rpow_mul_partialTraceLeft`, `Papers.arxiv_2209_02240.hilbertSchmidtNorm_le_sqrt_card_mul_partialTraceLeft`, `Papers.arxiv_2209_02240.theorem_3_11_petz_l2`, and `Papers.arxiv_2209_02240.remark_3_11_petz_schatten_p`.
5. **Corollary 6.1 (`main.tex` L1193 & L1200, `arXiv:2209.02240`)**: The statement omits the marginal consistency hypothesis `ρ_B = Tr_C(ρ_{BC})`, which is used immediately on line 1200 via data processing `F(ρ_B, σ_B) ≥ F(ρ_{BC}, σ_{BC})`. Without `ρ_B = Tr_C(ρ_{BC})`, the bound fails even when `ρ_{BC} = σ_{BC}` (`δ = 0`); we witness this in `Papers.arxiv_2209_02240.cor_6_1_missing_marginal_counterexample` and prove the corollary under `ρ_B = Tr_C(ρ_{BC})` in `Papers.arxiv_2209_02240.corollary_6_1_petz_l2_same_AB`.
6. **Theorem 3 left/right Petz symmetry (`main.tex` L1242–1245, `arXiv:2209.02240`)**: The closing lines of Section 6 obtain the `min{d_A d_B³ d_C³, d_A³ d_B³ d_C}` complexity by swapping systems `A` and `C` so that the algorithm tests distance to the left Petz recovery state `ρ_L = ρ_{AB}^{1/2} ρ_B^{-1/2} ρ_{BC} ρ_B^{-1/2} ρ_{AB}^{1/2}` instead of the right Petz recovery state `ρ_R = ρ_{BC}^{1/2} ρ_B^{-1/2} ρ_{AB} ρ_B^{-1/2} ρ_{BC}^{1/2}`. While `ρ = ρ_R ↔ ρ = ρ_L` on quantum Markov chains (`Papers.arxiv_2209_02240.isQuantumMarkovChain_eq_petzRecoveryStateLeft`), on non-Markov states `‖ρ - ρ_L‖₁` and `‖ρ - ρ_R‖₁` are not constant-factor equivalent: for every `0 < s ≤ 1/2`, `Papers.arxiv_2209_02240.theorem_3_left_right_petz_separation` constructs a pure tripartite state on `Fin 2 × Fin 2 × Fin 2` with `‖ρ - ρ_L‖₁ ≤ 2 s²` and `‖ρ - ρ_R‖₁ ≥ s / 16`. Accordingly, we formalize the right-Petz bound (`Papers.arxiv_2209_02240.theorem_3_qmc_testing_upper_right`), the swapped left-Petz bound (`Papers.arxiv_2209_02240.theorem_3_qmc_testing_upper_left`), and the combined `min` bound against states `ε`-far from both recovery states (`Papers.arxiv_2209_02240.theorem_3_qmc_testing_upper_min`).

## Module Structure

- **Core definitions and preliminaries**: `MatrixDefs.lean`, `Defs.lean`, `Prelims.lean`, `PetzEquality.lean`, `QMCSymmetry.lean`, `QMCWitnesses.lean`.
- **Petz continuity (Section 3 & Corollary 6.1)**: `PetzContinuity.lean`, `GeneralPetzContinuity.lean`, `SchattenLp.lean`, `PetzContinuityLp.lean`, `MultipartiteQMC.lean`.
- **Self-contained tomography, certification, and closeness primitives (Lemmas 2.2–2.4)**:
  - Schur–Weyl / Keyl / HHJ / OW16 upper bounds: `SchurWeylYoung.lean`, `SchurWeylKeyl.lean`, `KeylIBP.lean`, `KeylUnbiased.lean`, `KeylVariance.lean`, `KeylTomography.lean`, `KeylOW16.lean`.
  - HHJ lower bounds (Fano / Holevo / packing): `TomographyPacking.lean`, `TomographyLowerBounds.lean`, `TomographyRankPacking.lean`, `TomographyLowerBoundsRank.lean`, `BuresDicke.lean`.
  - BOW17 certification and closeness upper & lower bounds: `UStatChebyshev.lean`, `StateCloseness.lean`, `BuresChiSq.lean`, `StateCertification.lean`, `StateCertificationLower.lean`, `ProtocolLift.lean`.
- **Main theorems (Sections 4–6)**: `MainTomography.lean`, `MainMultipartiteTomography.lean`, `MainCertification.lean`, `MainTesting.lean`.
- **Umbrella export**: `Papers/arxiv_2209_02240.lean`.
