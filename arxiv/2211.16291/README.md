# Formalization of `arXiv:2211.16291v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds* (`arXiv:2211.16291v1`), placed strictly inside `namespace Papers.arxiv_2211_16291`.

## Source & Attribution

- **Title**: *On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds*
- **Author(s)**: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na Li
- **Copyright**: Copyright © 2022 Zhaolin Ren, Yang Zheng, Maryam Fazel, Na Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16291 (`arXiv:2211.16291v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 32 modules under `Papers/arxiv-2211.16291/` compile with zero `sorry`s under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), and all declarations live inside `namespace Papers.arxiv_2211_16291`.

- **Theoretical coverage (Sections 2–6 and Appendices A–C)**: Every definition, proposition, lemma, algorithm, theorem, and corollary in Sections 2–6 and Appendices A–C is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix`, `RatFunc ℝ`, `RatFunc ℂ`, `Matrix.IsHurwitzStable`, `Matrix.IsControllable`, `Matrix.IsObservable`, `Matrix.infiniteControllabilityGramian`, `MultiWienerSpace`, `linearItoSDE`, `TauCeti.Contour.windingNumber`, `Matrix.jordanNormalMatrix`).
- **Repaired statements and compiling counterexamples**: Three mathematical statements in `arXiv:2211.16291v1` — Section 5.1 Corollary 2, Section 5.2 Theorem 3 (together with Appendix C.3), and Section 6 Lemma 6 (the second lemma in Section 6) — require sign, nonvanishing, regularity, or factor corrections; all are formalized in sharpened/repaired form alongside compiling minimal counterexamples to the unamended statements (see [Formalization Notes](#formalization-notes)).
- **Deterministic numerical examples vs. empirical plots (Section 7 & Appendix D)**:
  - The deterministic examples in Section 7.1 (`G₁, K₁` balanced vs. modal truncation, Table 1), the parametric scaling perturbation `Δ_ε` (`example71_scaling_family`), Appendix D's unstable mode `K_≥` (`example71_appendixD_unstable_mode`), and Section 7.2 (`G₂, K₂, K_{r,2}` unstable modal truncation) are formalized with exact integer-certified Lyapunov, minimality, transfer, and winding certificates (`Examples71.lean`, `Examples72.lean`).
  - The Monte Carlo comparisons across randomly generated systems in Figure 1 (five random 4th-order controllers) and Appendix D Figure 2 (30 random 3rd-order controllers) do not tabulate the random system matrices in `arxiv.tex` and are out of scope.
  - On the specific matrices printed in Section 7: (a) the illustrative 3×3 state matrix `AK_printed` printed at `arxiv.tex:1425` has second principal minor sum `-529/200 < 0` and is therefore not Hurwitz stable (`example71_printed_scaling_matrix_not_hurwitz`); (b) on the 4-decimal printed matrices `(G₁, K₁)` of Section 7.1, exact Lyapunov certification (`example71_minimality_and_stability`) yields `lqgCost G₁ K₁ ≈ 8.05545 ∈ (8.05, 8.06)` (Table 1 prints `8.0552`); and (c) on the 2-decimal printed matrices `(G₂, K₂, K_{r,2})` of Section 7.2, exact Lyapunov certification (`example72_exact_costs_and_errata`) yields `lqgCost G₂ K₂ ∈ (314, 316)` (`≈ 315.38`) and `lqgCost G₂ K_{r,2} ∈ (56, 57)` (`≈ 56.81`), preserving `lqgCost G₂ K_{r,2} < lqgCost G₂ K₂` (the text at `arxiv.tex:1551` prints `343.2` and `58.2`).

## Source-to-Module Map

| Source Location | Topic & Main Declarations | Lean Module |
|---|---|---|
| §1.3 Notation | `transferMatrix`, `evalTransfer`, `IsProper`, `IsStrictlyProper`, `MemRHInf`, `MemRLInf`, `MemRH2`, `MemRL2` | [`TransferAlgebra.lean`](Papers/arxiv_2211_16291/TransferAlgebra.lean) |
| §1.3 & App. B | `matrixOpNorm`, `lInfNorm`, `l2Norm`, `hInfNorm`, `h2Norm`, unit inversion of `1 - F` | [`TransferNorms.lean`](Papers/arxiv_2211_16291/TransferNorms.lean) |
| §1.3 Frequency Analysis | `limitAtInf`, `continuous_evalTransfer_imagAxis`, `integrable_matrixFrobNormSq_evalTransfer_of_memRL2`, `hInfNorm_eq_iSup_rhp` | [`TransferAnalysis.lean`](Papers/arxiv_2211_16291/TransferAnalysis.lean) |
| App. B (Lemmas 7–9 / eqs.) | Mixed `H`/`L` triangle & product inequalities, `smallGain_memRHInf_and_inv_norm_le` | [`MixedNormsAndSmallGain.lean`](Papers/arxiv_2211_16291/MixedNormsAndSmallGain.lean) |
| §2.1–2.2 (eqs. (4)–(6), Lemma 1) | `closedLoopA`, `IsInternallyStabilizing`, `closedLoopTransfer`, `lemma_stability_frequency`, `closedLoop_transfer_identities` | [`FeedbackStability.lean`](Papers/arxiv_2211_16291/FeedbackStability.lean) |
| §2.2 Assump. 2 (eq. (5)) | `closedLoopWhiteNoiseSDE`, `closedLoopWhiteNoiseSDE_isSolution`, `tendsto_timeAverage_lqgCost_eq_trace_gramian` | [`StochasticLQGCost.lean`](Papers/arxiv_2211_16291/StochasticLQGCost.lean) |
| §2.2 & App. C.1 (Lemma 2) | `h2Norm_transferMatrix_sq_eq_trace_gramian`, `lqgCost`, `lemma_LQG_cost`, `lemma_LQG_cost_canonical` | [`LQGPerformance.lean`](Papers/arxiv_2211_16291/LQGPerformance.lean) |
| §3 & App. C.2 | Stabilizability/detectability from internal stabilization; imaginary-axis pole regularity | [`ClosedLoopDetectability.lean`](Papers/arxiv_2211_16291/ClosedLoopDetectability.lean) |
| §3.1 & App. C.2 | `rhpRootCount`, `cayleyPoly`, `cayleyMatrix`, `cayleyPoly_windingNumber_eq_rhpRootCount`, `windingNumber_det_one_sub_cayleyMatrix_eq_zero` | [`NyquistCayleyStability.lean`](Papers/arxiv_2211_16291/NyquistCayleyStability.lean) |
| §3.1–3.2 (Lemma 3, Thms. 1–2) | `lemma_K_perturbed_still_stable_conditions_old`, `closedLoop_perturbed_identities`, `theorem_truncated_K_still_stable_conditions`, `lqgPerturbLinearTerm`, `lqgPerturbQuadTerm`, `theorem_stable_K_truncation_result` | [`RobustStabilityAndCost.lean`](Papers/arxiv_2211_16291/RobustStabilityAndCost.lean) |
| §4.1 & App. A | `transferMatrix_conj_eq`, `isHurwitzStable_conj_iff`, `infiniteControllabilityGramian_conj` | [`SimilarityInvariance.lean`](Papers/arxiv_2211_16291/SimilarityInvariance.lean) |
| App. A (Prop. 1) & §4.1 | `prop_balanced_realization`, `isHurwitzStable_blocks_of_balanced` (Pernebo–Silverman) | [`BalancedRealization.lean`](Papers/arxiv_2211_16291/BalancedRealization.lean) |
| §4.1 Single-Block Reduction | `isUnit_smul_one_sub_of_hurwitz`, `balanced_single_block_hInfNorm_le`, `transferMatrix_reindex_eq` | [`BalancedBlockReduction.lean`](Papers/arxiv_2211_16291/BalancedBlockReduction.lean) |
| §4.1 (Lemma 4, Enns–Glover) | `balanced_truncation_hInfNorm_le`, `lemma_truncated_distinct_evals_assumption` | [`BalancedErrorBound.lean`](Papers/arxiv_2211_16291/BalancedErrorBound.lean) |
| §4–5 Block Realizations | `transferMatrix_fromBlocks_diag`, block-diagonal minimality and stabilizability/detectability | [`BlockDiagRealization.lean`](Papers/arxiv_2211_16291/BlockDiagRealization.lean) |
| §4.2 (eqs. (7)–(8)) | `controller_stable_unstable_separation` (real stable/unstable invariant subspace split) | [`RealSpectralSeparation.lean`](Papers/arxiv_2211_16291/RealSpectralSeparation.lean) |
| §4.1–4.2 (Algs. 1–2, Cor. 1) | `algorithm_balanced_truncation`, `algorithm_balanced_truncation_stable_unstable`, `corollary_balanced_truncation_LQG_bound_of_mul_lt_one`, `corollary_balanced_truncation_LQG_bound` | [`BalancedTruncation.lean`](Papers/arxiv_2211_16291/BalancedTruncation.lean) |
| §5 Complex Transfers | `complexTransferMatrix`, `ratFuncRealToComplexMat`, `complexHInfNorm` | [`ComplexTransferAlgebra.lean`](Papers/arxiv_2211_16291/ComplexTransferAlgebra.lean) |
| §5.1 (Alg. 3, Repaired Cor. 2) | `modal_jordan_decomposition`, `modalModeImportance`, `algorithm_modal_truncation`, `corollary_modal_truncation_stable_unstable_of_mul_lt_one`, `corollary_modal_truncation_stable_unstable` | [`ModalTruncation.lean`](Papers/arxiv_2211_16291/ModalTruncation.lean) |
| §5.2 SISO Poles & Divergence | `not_isStrictlyProper_inv_one_sub`, `not_integrable_matrixFrobNormSq_evalTransfer_Y`, `jordan_eigenvalues_injective_of_isObservable`, `siso_modal_closedLoop_products_memRHInf` | [`SISOModalPoles.lean`](Papers/arxiv_2211_16291/SISOModalPoles.lean) |
| §5.2 Closed-RHP Obstruction | `minimal_siso_jordan_block_has_pole`, `not_memRHInf_inv_one_add_of_truncated_nonneg_pole` | [`UnstableSISOPoles.lean`](Papers/arxiv_2211_16291/UnstableSISOPoles.lean) |
| §5.2 Repaired Terms & Winding | `lqgModalS1`, `lqgModalS2`, `nyquist_winding_diff_eq_rhpRootCount_diff`, `theorem_modal_truncation_SISO_stable_of_winding` | [`UnstableSISOWinding.lean`](Papers/arxiv_2211_16291/UnstableSISOWinding.lean) |
| §5.2 & App. C.3 (Repaired Thm. 3) | `theorem_modal_truncation_SISO_lqg_bound`, `theorem_modal_truncation_SISO_of_memRHInf`, `theorem_modal_truncation_SISO`, `theorem_modal_truncation_SISO_of_real_modal_split` | [`UnstableSISOModalTruncation.lean`](Papers/arxiv_2211_16291/UnstableSISOModalTruncation.lean) |
| §6 (Lemmas 5–6, Rouché) | `lemma_simple_pole_bezout_residue`, `theorem_rouche_disc`, `lemma_near_pole_zero_cancellation`, Erratum 3 counterexample | [`NearPoleZeroCancellation.lean`](Papers/arxiv_2211_16291/NearPoleZeroCancellation.lean) |
| §7 Algebraic Certificates | `posDef_of_strictDiagDom`, `isHurwitzStable_of_rat_lyapunov`, `windingNumber_eq_zero_of_pos_re` | [`StabilityCertificates.lean`](Papers/arxiv_2211_16291/StabilityCertificates.lean) |
| §7 `ℤ`-Checkers | Computable `ℤ` matrix/Lyapunov/Cauchy-index checkers (`decide`) & lifted Hurwitz theorems | [`IntegerCheckers.lean`](Papers/arxiv_2211_16291/IntegerCheckers.lean) |
| §7 Transfer & `L_∞`/`H_∞` Certs | `isControllable_of_int_det1/2/3`, `isObservable_of_int_det1/2/3`, `lInfNorm_siso_le_of_intPoly` | [`TransferCertificates.lean`](Papers/arxiv_2211_16291/TransferCertificates.lean) |
| §7 Closed-Loop & 1st-Order | `closedLoop_blocks_matScaled`, `lqgCost_eq_sum_traces_of_int_lyapunov`, `firstOrder_hInfNorm_eq`, `firstOrder_h2Norm_sq_eq` | [`ClosedLoopCertificates.lean`](Papers/arxiv_2211_16291/ClosedLoopCertificates.lean) |
| §7.1 & App. D | `example71_minimality_and_stability`, `example71_balanced_truncation`, `example71_modal_truncation`, `example71_scaling_family`, `example71_printed_scaling_matrix_not_hurwitz`, `example71_appendixD_unstable_mode` | [`Examples71.lean`](Papers/arxiv_2211_16291/Examples71.lean) |
| §7.2 | `example72_minimality_and_modal_ranking`, `example72_repaired_theorem3_winding`, `example72_exact_costs_and_errata` | [`Examples72.lean`](Papers/arxiv_2211_16291/Examples72.lean) |
| Errata 1 & 2a | `corollary_modal_truncation_erratum1_counterexample`, `theorem_modal_truncation_SISO_erratum2a_counterexample` | [`ErrataCounterexamples1.lean`](Papers/arxiv_2211_16291/ErrataCounterexamples1.lean) |
| Errata 2b & 2c | `theorem_modal_truncation_SISO_erratum2b_counterexample`, `theorem_modal_truncation_SISO_erratum2c_counterexample` | [`ErrataCounterexamples2.lean`](Papers/arxiv_2211_16291/ErrataCounterexamples2.lean) |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_16291'
lake exe axioms --module 'Papers.arxiv_2211_16291'
```

## Formalization Notes

This note documents mathematical discrepancies observed while formalizing Zhaolin Ren, Yang Zheng, Maryam Fazel, and Na Li, *On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds* (`arXiv:2211.16291v1`, `arxiv.tex`). Each entry below cites the compiled source lines in `arXiv:2211.16291v1`, gives a compiling Lean counterexample on minimal internally stabilizing systems, and points to the repaired statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Erratum 1: Missing Factor `2` in `S₁` of Corollary 2

- **Source location**: Section 5.1, Corollary 2 (`corollary:modal_truncation_stable_unstable`), `arxiv.tex` line 1017 (`arXiv:2211.16291v1`).
- **Discrepancy**: The definition of `S₁` at `arxiv.tex:1015–1018` writes
  ```latex
  S_1 := 2 \norm{\Delta}_{\mathcal{H}_\infty} \norm{X}_{\mathcal{H}_2} \norm{XK}_{\mathcal{H}_2}
       + \norm{\Delta}_{\mathcal{H}_2} (\norm{KY}_{\mathcal{H}_2}\norm{Y}_{\mathcal{H}_\infty}
         + \norm{KX}_{\mathcal{H}_2}\norm{X}_{\mathcal{H}_\infty})(1 + \norm{KX}_{\mathcal{H}_\infty}),
  ```
  omitting the factor `2` in front of `‖Δ‖_{H₂}` (present in Theorem 2 at `arxiv.tex:546` and Corollary 1 at `arxiv.tex:899`, which arise from expanding `(a + b)² = a² + 2ab + b²` on the `K_r (I - G K_r)⁻¹` and `K_r (I - G K_r)⁻¹ G` blocks).
- **Counterexample**: [`corollary_modal_truncation_erratum1_counterexample`](Papers/arxiv_2211_16291/ErrataCounterexamples1.lean) constructs the minimal SISO system `G = (1/100)/(s + 1)`, `K = 2/(s + 1) - 1/(s + 2)`, and `K_r = 2/(s + 1)`, proving that `K` and `K_r` are minimal and internally stabilize `G`, Algorithm 3 strictly selects `-1/(s + 2)` (`1/2 < 2`), and `‖Δ‖_{H_∞} ‖X‖_{H_∞} < 1`, while the printed right-hand side evaluates strictly below `lqgCost G K_r = 3960499 / 1960000`.
- **Repaired theorem**: [`corollary_modal_truncation_stable_unstable`](Papers/arxiv_2211_16291/ModalTruncation.lean) restores the factor `2` in front of `‖Δ‖_{H₂}` in `S₁` and proves the resulting stability and LQG bound.

---

### Erratum 2: Unstable SISO Modal Truncation (Theorem 3 & Appendix C.3)

### Erratum 2a: Sign Mismatch in `(1 - X Δ)⁻¹` vs. `(1 + X Δ)⁻¹`

- **Source location**: Section 5.2, Theorem 3 (`theorem:modal_truncation_SISO`), `arxiv.tex` lines 1041, 1047, 1054, and Appendix C.3 line 2172 (`arXiv:2211.16291v1`).
- **Discrepancy**: Line 1041 defines `Δ := K - K_r` (so `K_r = K - Δ`), opposite in sign to `Δ := K_r - K` in Theorem 1 (`arxiv.tex:397`) and Theorem 2 (`arxiv.tex:523`). Substituting `K_r = K - Δ` into `1 - G K_r = (1 - G K)(1 + X Δ)` gives `(1 + X Δ)⁻¹`, whereas `arxiv.tex:1047` and `1054` write `(1 - X Δ)⁻¹` (and `arxiv.tex:2172` writes `K_r = K + Δ` in the proof).
- **Counterexample**: [`theorem_modal_truncation_SISO_erratum2a_counterexample`](Papers/arxiv_2211_16291/ErrataCounterexamples1.lean) constructs the minimal SISO system `G = -2/(s + 4)`, `K = 6/(s - 2) - 1/(s + 1/5)`, and `K_r = -1/(s + 1/5)`, proving that `K` internally stabilizes `G`, `Δ = 6/(s - 2)` has no pole at `0`, Algorithm 3 strictly selects the unstable mode `6/(s - 2)` (`3 < 5`), and `(1 - X Δ)⁻¹ ∈ RH_∞` holds, yet `(1 + X Δ)⁻¹ ∉ RH_∞` and `K_r` does not internally stabilize `G`.

### Erratum 2b: Omitted Purely Imaginary Poles `jω` (`ω ≠ 0`)

- **Source location**: Section 5.2, Theorem 3 (`theorem:modal_truncation_SISO`), `arxiv.tex` lines 1041, 1047, 1054, 1074 (`arXiv:2211.16291v1`).
- **Discrepancy**: Line 1041 only excludes an unstable mode at `s = 0` ("Suppose `Δ` has no unstable mode at 0"), and the proof at line 1074 reduces to a single Jordan block with real `λ_k > 0`. When `Δ` contains a complex-conjugate pair of purely imaginary poles `±jω₀` (`ω₀ ≠ 0`), `Δ` has no mode at `0`, yet `ω ↦ σ_max(Δ(jω))` is unbounded (`Δ ∉ RL_∞`, `Δ ∉ RL₂`) so the perturbation norms in `S₁`, `S₂` are undefined/infinite.
- **Counterexample**: [`theorem_modal_truncation_SISO_erratum2b_counterexample`](Papers/arxiv_2211_16291/ErrataCounterexamples2.lean) constructs the minimal SISO system `G = 1/(s + 2)`, `K_r = -1/(s + 1)`, and `Δ = (-1/2)s / (s² + 1)`, proving that `K = K_r + Δ` is minimal and internally stabilizes `G`, Algorithm 3 prefers truncating the imaginary modes `±i` (`1/4 < 1`), `Δ` has no mode at `0`, and `(1 - X Δ)⁻¹ ∈ RH_∞`, yet `¬ HasNoImagPole Δ`, `¬ MemRLInf Δ`, `¬ MemRL2 Δ`, `ω ↦ matrixOpNorm (evalTransfer Δ (I * ω))` is unbounded on `ℝ`, and `(1 + X Δ)⁻¹ ∉ RL_∞`.

### Erratum 2c: Divergent `‖Y‖_{H₂}` and `‖K Y‖_{H₂}` in `S₁`

- **Source location**: Section 5.2, Theorem 3 (`theorem:modal_truncation_SISO`), `arxiv.tex` lines 1062–1064, and Appendix C.3 lines 2203, 2215 (`arXiv:2211.16291v1`).
- **Discrepancy**:
  1. *(i)* Lines 1064 and 2215 include the factor `‖Y‖_{H₂}` (`Y := (I - G K)⁻¹`) inside `S₁`. For any strictly proper plant `G` and controller `K` (`arxiv.tex` eqs. (1) and (3)), `Y(s) = (I - G(s) K(s))⁻¹ → I ≠ 0` as `|s| → ∞`, so `Y` is never strictly proper (`Y ∉ RH₂`) and `ω ↦ ‖Y(jω)‖_F²` is never integrable on `ℝ` (`‖Y‖_{H₂}` diverges). In the derivation of `‖K_r (I - G K_r)⁻¹ G‖_{H₂}`, the leading term is `‖K X‖_{H₂}` (`K X ∈ RH₂`), not `‖K Y‖_{H₂}`, and multiplying the residual factor `(I + Δ X)⁻¹ Δ X` yields `2 ‖K X‖_{H₂} ‖Δ‖_{L_∞} ‖X‖_{H₂} (1 + ‖K X‖_{H_∞})` without `‖Y‖_{H₂}`.
  2. *(ii)* Appendix C.3 line 2203 prints `‖K (I - G K)⁻¹‖_{H₂}` (`‖K Y‖_{H₂}`) instead of `‖K (I - G K)⁻¹ G‖_{H₂}` (`‖K X‖_{H₂}`) as the leading term on the right-hand side of the bound for `‖K_r (I - G K_r)⁻¹ G‖_{H₂}`.
- **Counterexamples**: [`not_isStrictlyProper_inv_one_sub`](Papers/arxiv_2211_16291/SISOModalPoles.lean) and [`not_integrable_matrixFrobNormSq_evalTransfer_Y`](Papers/arxiv_2211_16291/SISOModalPoles.lean) prove unconditionally that `Y ∉ RH₂` and `¬ Integrable (fun ω ↦ matrixFrobNormSq (evalTransfer Y (I * ω)))` for all strictly proper `(G, K)`. [`theorem_modal_truncation_SISO_erratum2c_counterexample`](Papers/arxiv_2211_16291/ErrataCounterexamples2.lean) gives the minimal stabilizing system `G = 20/(s + 1)`, `K = -1/(s + 10) - (1/20)/(s + 20)`, `K_r = -1/(s + 10)` satisfying all hypotheses (including `(1 ± X Δ)⁻¹ ∈ RH_∞`), where `Y ∉ RH₂` and the printed inequality at `arxiv.tex:2203` is strictly violated under both signs `(1 - X Δ)⁻¹` and `(1 + X Δ)⁻¹`.

### Erratum 2d: Closed-RHP Mode Truncation Precludes `(1 + X Δ)⁻¹ ∈ RH_∞`

- **Source location**: Section 5.2, Theorem 3 (`theorem:modal_truncation_SISO`), `arxiv.tex` line 1047 (`arXiv:2211.16291v1`).
- **Discrepancy**: Even after repairing the sign mismatch `(1 - X Δ)⁻¹ ↦ (1 + X Δ)⁻¹` (Erratum 2a), the condition `(1 + X Δ)⁻¹ ∈ RH_∞` cannot hold whenever any truncated Jordan mode `μ_{i₀}` of a minimal SISO stabilizing controller `K` lies in the closed right half-plane `Re(μ_{i₀}) ≥ 0`, because `(1 + X Δ)⁻¹` necessarily retains a pole at `μ_{i₀}`.
- **Proof & Instances**: [`not_memRHInf_inv_one_add_of_truncated_nonneg_pole`](Papers/arxiv_2211_16291/UnstableSISOPoles.lean) proves `(1 + X Δ)⁻¹ ∉ RH_∞` in full generality whenever `K` is minimal, internally stabilizes `G`, and drops a Jordan block with `0 ≤ (μ i₀).re`. Concrete instantiations appear in [`theorem_modal_truncation_SISO_erratum2a_counterexample`](Papers/arxiv_2211_16291/ErrataCounterexamples1.lean) and [`example72_exact_costs_and_errata`](Papers/arxiv_2211_16291/Examples72.lean) (for Section 7.2's own unstable truncation example).
- **Repaired theorems (for Errata 2a–2d)**: [`lqgModalS1`](Papers/arxiv_2211_16291/UnstableSISOWinding.lean) and [`lqgModalS2`](Papers/arxiv_2211_16291/UnstableSISOWinding.lean) correct `S₁` and `S₂`; [`theorem_modal_truncation_SISO_lqg_bound`](Papers/arxiv_2211_16291/UnstableSISOModalTruncation.lean) proves the repaired LQG bound for stabilizing `(K, K_r)` with `HasNoImagPole (K - K_r)`; [`theorem_modal_truncation_SISO`](Papers/arxiv_2211_16291/UnstableSISOModalTruncation.lean) and [`theorem_modal_truncation_SISO_of_real_modal_split`](Papers/arxiv_2211_16291/UnstableSISOModalTruncation.lean) establish internal stability and the repaired LQG bound for unstable-mode truncation from `MemRLInf (1 + X Δ)⁻¹`, `HasNoImagPole K_r`, `HasNoImagPole (K - K_r)`, and the Nyquist winding condition `W(1 + X Δ) = n_p(K) - n_p(K_r)` (as instantiated on Section 7.2 in [`example72_repaired_theorem3_winding`](Papers/arxiv_2211_16291/Examples72.lean)).

---

### Erratum 3: Omitted Nonvanishing Hypothesis `u ≠ 0` in Section 6 Lemma 6

- **Source location**: Section 6, second lemma (compiled Lemma 6, no `\label` in `.tex`), `arxiv.tex` lines 1291–1311 (`arXiv:2211.16291v1`).
- **Discrepancy**: In the partial-fraction decomposition `G(s) = ∑_{j=1}^{n_p} α_j / (s - p)^j + u(s) / d(s)` of a minimal SISO transfer function at a pole `p` of order `n_p ≥ 1`, `u = 0` is not excluded (and lines 1296 and 1309 print the infimum index as `p' ≠ p : (s - p)^j u(s) = 0`, which vanishes identically at `s = p` unless replaced by `u(p') = 0`). When `u = 0` (so `G` has no poles other than `p`), `u` vanishes at every `p' ≠ p`, the infimal distance `inf_{p' ≠ p, u(p') = 0} |p - p'|` is `0`, and `G` admits no near pole–zero factorization.
- **Counterexample**: [`lemma_near_pole_zero_cancellation_erratum_u_zero`](Papers/arxiv_2211_16291/NearPoleZeroCancellation.lean) (`p = 0, u = 0, d = 1, n_p = 1, α = 1`, i.e., the minimal strictly proper transfer function `G(s) = 1 / s`) constructs a compiling witness on `RatFunc ℂ`.
- **Repaired theorem**: [`lemma_near_pole_zero_cancellation`](Papers/arxiv_2211_16291/NearPoleZeroCancellation.lean) adds `u ≠ 0` and `0 < ε < ‖p - p'‖` for all `p' ≠ p` with `u(p') = 0` (making the pole-order condition `α_{n_p} ≠ 0` explicit), and proves the exact `n_p`-zero near pole–zero factorization with `n` coprime to both `X - C p` and `d`.
