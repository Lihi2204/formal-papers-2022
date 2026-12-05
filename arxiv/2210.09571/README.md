# Tight Bounds for Symmetric $f$-Divergences and Binary Divergences (`arXiv:2210.09571v1`)

Lean 4 formalization of Tomohiro Nishiyama, *"On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary Divergences"* (`arXiv:2210.09571v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary Divergences*
- **Author(s)**: Tomohiro Nishiyama
- **Copyright**: Copyright © 2022 Tomohiro Nishiyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09571 (`arXiv:2210.09571v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

Every definition, lemma, theorem, remark, and application in `arXiv:2210.09571v1` (`f_Divergences_v1.tex`) is formalized unconditionally in `namespace Papers.arxiv_2210_09571` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Shared `PaperLib` Foundations**:
  - `PaperLib/InformationTheory/FDivergence/Perspective.lean`: perspective (recession-completed) Csiszár $f$-divergence `InformationTheory.perspectiveFDiv` on arbitrary measure pairs without assuming $\mu \ll \nu$, dominating-measure and subgradient invariance, dual swap invariance, and unconditional bridges to `klDiv`, `ehellingerSq`, and `jensenShannonDiv`.
  - `PaperLib/InformationTheory/FDivergence/TriangularDiscrimination.lean`: Vincze–Le Cam triangular discrimination `InformationTheory.triangularDisc`, symmetry, Lebesgue integral formulas, $[0, 1]$ bounds, zero rigidity ($\Delta(\mu, \nu) = 0 \iff \mu = \nu$), and the two-sided Le Cam inequalities $H^2(\mu, \nu) \le \Delta(\mu, \nu) \le 2 H^2(\mu, \nu)$.
- **Section 2 & Section 3 (`Defs`, `BinaryAnalysis`, `MainTheorems`)**:
  - Symmetric $f$-divergence `symmFDiv`, arbitrary logarithm base `b > 1` (`logBase`, `klDivBase`, `jensenShannonDivBase`), moment-constrained measure set `momentConstraintSet`, binary Bernoulli distributions `R_t, R_t†` (`binaryMeasureLeft`, `binaryMeasureRight`), binary $f$-divergence `binaryFDiv` / `binaryFDivReal`, and Lemma 3 distributions (`lemma3MeasureLeft`, `lemma3MeasureRight`).
  - Lemma 1 (`deriv_binaryFDivReal_pos`, `strictMonoOn_binaryFDivReal`, `concaveOn_sq_binaryFDivInv`), Remark 1 concavity of `G` (`concaveOn_binaryFDivInv`), Lemma 2 integral Sedrakyan inequality and equality condition (`sedrakyan_integral`, `sedrakyan_integral_eq_iff`), Lemma 3 (`lemma3Measure_mem_momentConstraintSet`, `symmFDiv_lemma3Measure`), Theorem 1 (`symmFDiv_ge_binaryFDiv_sqrt_triangularDisc`, `symmFDiv_binaryMeasure_sqrt_eq`, `sInf_symmFDiv_eq_binaryFDiv_sqrt`), Remark 1 total-variation bound (`symmFDiv_ge_binaryFDiv_tvDist`), and Theorem 2 (`symmFDiv_ge_binaryFDiv_momentParamS`, `sInf_symmFDiv_momentConstraintSet_ge`, `sInf_symmFDiv_momentConstraintSet_eq_of_eq_var`).
- **Section 4.1 (`TriangularInequalities`)**:
  - Sharp triangular-discrimination lower bound for squared Hellinger distance $H^2(P, Q) \ge 1 - \sqrt{1 - \Delta(P, Q)}$, comparison with Le Cam's bound $\frac{1}{2}\Delta(P, Q)$, and Bhattacharyya coefficient inequality $\Delta(P, Q) + Z(P, Q)^2 \le 1$.
  - Sharp triangular-discrimination lower bound for Jensen–Shannon divergence in arbitrary logarithm base $b > 1$ (`log_b 2 - H_b((1 - √Δ(P, Q)) / 2) ≤ JS_b(P, Q)`) and comparison with Topsøe's bound $\frac{\log_b e}{2}\Delta(P, Q)$.
  - Moment-constrained lower bound $\Delta(P, Q) \ge s^2$, Sedrakyan equality attainment by two-point measures, explicit Nishiyama (2020) two-point construction when $m_P \neq m_Q$, exact minimum when $m_P \neq m_Q$ or $\sigma_P = \sigma_Q$, and strict non-attainment witness when $m_P = m_Q$ and $\sigma_P^2 \neq \sigma_Q^2$.
- **Section 4.2 (`Thermodynamics`)**:
  - Continuous-time Markov jump process evolution via `Matrix.IsMarkovGenerator` and `NormedSpace.exp`, master equation (`hasDerivAt_ctmcStateProb`), total entropy production $\Sigma_\tau$, pseudo-entropy production $\Sigma_\tau^{\mathrm{ps}}$, dynamical activity $\mathcal{A}_\tau$, forward and time-reversed jump-time probability measures $P, P^\dagger$, divergence identities $\Sigma_\tau = \mathcal{A}_\tau D(P \Vert P^\dagger)$ and $\Sigma_\tau^{\mathrm{ps}} = 2 \mathcal{A}_\tau \Delta(P, P^\dagger)$, the unified thermodynamic-kinetic inequality (`unified_thermo_kinetic_ineq`, `ennreal_unified_thermo_kinetic_ineq`), and an explicit non-vacuous `Fin 2` witness (`exists_nonvacuous_thermo_kinetic_witness`).

---

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2210_09571.lean`](Papers/arxiv_2210_09571/) | Top-level umbrella re-exporting all five submodules |
| [`Defs.lean`](Papers/arxiv_2210_09571/Defs.lean) | `symmFDiv`, `logBase`, `klDivBase`, `jensenShannonDivBase`, `momentConstraintSet`, `binaryMeasureLeft`, `binaryMeasureRight`, `binaryFDiv`, `binaryFDivReal`, `momentParamS`, `momentParamR`, `lemma3MeasureLeft`, `lemma3MeasureRight` |
| [`BinaryAnalysis.lean`](Papers/arxiv_2210_09571/BinaryAnalysis.lean) | `binaryRatio`, `hasDerivAt_binaryFDivReal`, `deriv_binaryFDivReal_pos`, `strictMonoOn_binaryFDivReal`, `binaryFDiv_monoOn`, `binaryFDivInv`, `hasDerivAt_deriv_sq_binaryFDivInv`, `concaveOn_sq_binaryFDivInv`, `concaveOn_binaryFDivInv` |
| [`MainTheorems.lean`](Papers/arxiv_2210_09571/MainTheorems.lean) | Lemma 2 (`sedrakyan_integral`, `sedrakyan_integral_eq_iff`), Lemma 3 (`lemma3Measure_mem_momentConstraintSet`, `symmFDiv_lemma3Measure`), Theorem 1 (`symmFDiv_ge_binaryFDiv_sqrt_triangularDisc`, `sInf_symmFDiv_eq_binaryFDiv_sqrt`), Remark 1 (`symmFDiv_ge_binaryFDiv_tvDist`), Theorem 2 (`symmFDiv_ge_binaryFDiv_momentParamS`, `sInf_symmFDiv_momentConstraintSet_eq_of_eq_var`) |
| [`TriangularInequalities.lean`](Papers/arxiv_2210_09571/TriangularInequalities.lean) | Section 4.1 inequalities: Hellinger/Bhattacharyya (`ehellingerSq_ge_one_sub_sqrt_triangularDisc`, `triangularDisc_add_hellingerAffinity_sq_le_one`), base-`b` Jensen–Shannon (`jensenShannonDivBase_toReal_ge_sub_binaryEntropyBase`, `topsoe_bound_le_jensenShannonDivBase`), moment-constrained $\Delta$ (`triangularDisc_ge_momentParamS_sq`, `exists_twoPoint_triangularDisc_eq_momentParamS_sq`, `sInf_triangularDisc_momentConstraintSet_eq`, `not_exists_triangularDisc_eq_momentParamS_sq_of_eq_mean_ne_var`) |
| [`Thermodynamics.lean`](Papers/arxiv_2210_09571/Thermodynamics.lean) | Section 4.2 application: `ctmcStateProb`, `hasDerivAt_ctmcStateProb`, `totalEntropyProd`, `pseudoEntropyProd`, `dynamicalActivity`, `forwardJumpMeasure`, `reverseJumpMeasure`, `totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv`, `pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc`, `unified_thermo_kinetic_ineq`, `exists_nonvacuous_thermo_kinetic_witness` |

---

## Source-to-Lean Correspondence

| Source item (`arXiv:2210.09571v1`) | Lean declaration(s) (`namespace Papers.arxiv_2210_09571` unless noted) | Module |
| :--- | :--- | :--- |
| Section 2, Definition 1 ($f$-divergence, Eq. (1)) | `InformationTheory.perspectiveFDiv`, `InformationTheory.perspectiveFDiv_eq_lintegral_of_ac` | `Perspective.lean` |
| Section 2, Triangular discrimination (Eq. (2)) | `InformationTheory.triangularDisc`, `InformationTheory.triangularDisc_eq_lintegral` | `TriangularDiscrimination.lean` |
| Section 2, KL, Hellinger, Jensen–Shannon in base `b` (Eqs. (3)–(5)) | `InformationTheory.perspectiveFDiv_mul_log_eq_klDiv`, `perspectiveFDiv_half_sqrt_sub_one_sq_eq_ehellingerSq`, `perspectiveFDiv_jensenShannon_eq_jensenShannonDiv`, `logBase`, `klDivBase`, `jensenShannonDivBase` | `Perspective.lean`, `Defs.lean` |
| Section 2, Definition 2 (moment constraints, Eq. (6)) | `momentConstraintSet`, `mem_momentConstraintSet` | `Defs.lean` |
| Section 2, Definition 3 (binary $f$-divergence, Eq. (7)) | `binaryMeasureLeft`, `binaryMeasureRight`, `binaryFDiv`, `binaryFDivReal`, `binaryFDiv_eq_ofReal_binaryFDivReal` | `Defs.lean` |
| Section 3.1, Lemma 1 (proof Eqs. (14)–(19)) | `deriv_binaryFDivReal_pos`, `strictMonoOn_binaryFDivReal`, `binaryFDivInv`, `hasDerivAt_deriv_sq_binaryFDivInv`, `concaveOn_sq_binaryFDivInv` | `BinaryAnalysis.lean` |
| Section 3.1, Lemma 2 (Sedrakyan's inequality, Eq. (20)) | `sedrakyan_integral`, `sedrakyan_integral_eq_iff` | `MainTheorems.lean` |
| Section 3.1, Lemma 3 | `lemma3MeasureLeft`, `lemma3MeasureRight`, `lemma3Measure_mem_momentConstraintSet`, `symmFDiv_lemma3Measure` | `Defs.lean`, `MainTheorems.lean` |
| Section 3, Theorem 1 (Eq. (8); proof Eqs. (22)–(25)) | `symmFDiv_ge_binaryFDiv_sqrt_triangularDisc`, `symmFDiv_binaryMeasure_sqrt_eq`, `sInf_symmFDiv_eq_binaryFDiv_sqrt` | `MainTheorems.lean` |
| Section 3.1, Remark 1 | `concaveOn_binaryFDivInv`, `symmFDiv_ge_binaryFDiv_tvDist` | `BinaryAnalysis.lean`, `MainTheorems.lean` |
| Section 3, Theorem 2 (Eqs. (9)–(13); proof Eq. (26)) | `momentParamS_sq_le_triangularDisc`, `symmFDiv_ge_binaryFDiv_momentParamS`, `sInf_symmFDiv_momentConstraintSet_ge`, `sInf_symmFDiv_momentConstraintSet_eq_of_eq_var` | `MainTheorems.lean` |
| Section 4.1, Squared Hellinger & Bhattacharyya (Eqs. (27)–(28)) | `ehellingerSq_ge_one_sub_sqrt_triangularDisc`, `div_one_add_sqrt_one_sub_eq`, `half_triangularDisc_le_ehellingerSq`, `triangularDisc_add_hellingerAffinity_sq_le_one` | `TriangularInequalities.lean` |
| Section 4.1, Jensen–Shannon (Eq. (29)) | `jsGenBase`, `binaryEntropyBase`, `jensenShannonDivBase_ge_binaryFDiv_sqrt_triangularDisc`, `jensenShannonDivBase_toReal_ge_sub_binaryEntropyBase`, `topsoe_bound_le_jensenShannonDivBase` | `TriangularInequalities.lean` |
| Section 4.1, Moment-constrained $\Delta$ (Eqs. (30)–(34)) | `triangularDisc_ge_momentParamS_sq`, `triangularDisc_twoPoint_eq_momentParamS_sq`, `exists_twoPoint_triangularDisc_eq_momentParamS_sq`, `sInf_triangularDisc_momentConstraintSet_eq`, `not_exists_triangularDisc_eq_momentParamS_sq_of_eq_mean_ne_var` | `TriangularInequalities.lean` |
| Section 4.2, Master equation & thermodynamic-kinetic inequality (Eqs. (35)–(44)) | `ctmcStateProb`, `hasDerivAt_ctmcStateProb`, `totalEntropyProd`, `pseudoEntropyProd`, `dynamicalActivity`, `forwardJumpMeasure`, `reverseJumpMeasure`, `totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv`, `pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc`, `unified_thermo_kinetic_ineq`, `ennreal_unified_thermo_kinetic_ineq`, `exists_nonvacuous_thermo_kinetic_witness` | `Thermodynamics.lean` |
