# Strong Convergence of Forward–Reflected–Backward Splitting Methods (`arXiv:2208.06871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of
`arXiv:2208.06871v1`, covering the real Hilbert-space preliminaries, all six forward–reflected–backward
(FRB) splitting algorithms and their Remark 3.7 / Remark 4.4 / Remark 5.6 variants, their iterate
boundedness and strong convergence proofs, and the variational and infinite-dimensional operator
models for $\ell_1$-regularized image restoration, optimal control in $L^2([0, 2]; \mathbb{R})$, and
monotone inclusions in $\ell^2(\mathbb{R})$.

## Source & Attribution

- **Title**: *Strong Convergence of Forward–Reflected–Backward Splitting Methods for Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control*
- **Author(s)**: Chinedu Izuchukwu, Simeon Reich, Yekini Shehu, Adeolu Taiwo
- **Copyright**: Copyright © 2023 Chinedu Izuchukwu, Simeon Reich, Yekini Shehu, Adeolu Taiwo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06871 (`arXiv:2208.06871v1`); DOI: https://doi.org/10.1007/s10915-023-02132-6; *Journal of Scientific Computing* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical Mathematical Carriers**:
  - Arbitrary real Hilbert spaces `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`, together with weak-topology sequential compactness on `TauCeti.toWeakSpace ℝ H`.
  - Monotone and variational operators `MonotoneOperator.IsMaximalMonotone`, `IsMonotoneOperator`, `IsCocoercive`, `IsStronglyMonotoneOperator`, `MonotoneOperator.resolvent`, `MonotoneOperator.opAdd`, `MonotoneOperator.ofFun`, `MonotoneOperator.zeroSet`, `Metric.nearestPointProj`, `TauCeti.subdifferential`, and `VariationalAnalysis.convexNormalCone`.
  - Concrete function and sequence spaces `EuclideanSpace ℝ (Fin d)`, $L^2([0, 2]; \mathbb{R})$ (`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2))`), and $\ell^2(\mathbb{N}; \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`).
- **Empirical Plots & Tables**: The numerical timing tables and empirical error plots in Section 6 (`IRST.tex` Figures 1–6 and Tables 1–4) are computational benchmarks; all underlying mathematical optimization problems, state/costate operators, closed-form solutions, parameter schedules, stopping criteria, and infinite-dimensional strong-convergence guarantees in Section 6 are formalized.

## Module & Theorem Map

All paper declarations live inside `namespace Papers.arxiv_2208_06871` across the concrete modules under `Papers/arxiv_2208_06871/`:

| Source section & results (`IRST.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Sec. 2 Lemmas 2.2 & 2.4 | `PaperLib/Optimization/FirstOrder/SubsequenceRecurrence.lean` | `Optimization.saejung_yotkaew_tendsto_zero`, `Optimization.saejung_yotkaew_tendsto_zero_of_eventually`, `Optimization.mainge_isBounded_range`, `Optimization.mainge_isBounded_range_of_eventually` |
| Sec. 2 Lemmas 2.1 & 2.3, Sec. 3 Eq. (3.2), Remark 3.3, Sec. 5 target | `Papers/arxiv_2208_06871/AdaptiveStep.lean` | `two_mul_inner_eq_norm_sq_sub_and_add`, `norm_smul_add_one_sub_smul_sq`, `isMaximalMonotone_opAdd_ofFun`, `viscosityFixedPoint`, `viscosityFixedPoint_spec`, `adaptiveFRBStepUpdate`, `exists_tendsto_adaptiveFRBStep`, `tendsto_div_adaptiveFRBStep_one`, `frb_one_step_norm_sq_le`, `eventually_two_mul_inner_succ_le`, `eventually_two_mul_inner_viscosityFixedPoint_succ_le` |
| Sec. 3 Assumption 3.1, Alg. 3.2, Lemma 3.4, Thm. 3.5, stopping criterion | `Papers/arxiv_2208_06871/AnchoredAdaptive.lean` | `anchoredFRBState`, `anchoredFRBSeq`, `anchoredFRBStep`, `isBounded_range_anchoredFRBSeq`, `tendsto_anchoredFRBSeq`, `tendsto_anchoredFRBSeq_of_mem_Ioo`, `half_norm_sub_resolvent_forward_sq_eq_zero_iff` |
| Sec. 3 Alg. 3.6 & Remark 3.7 | `Papers/arxiv_2208_06871/ConstantStep.lean` | `constStepAnchoredFRBState`, `constStepAnchoredFRBSeq`, `isBounded_range_constStepAnchoredFRBSeq`, `tendsto_constStepAnchoredFRBSeq`, `constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero`, `constStepAnchoredFRBSeq_not_tendsto_without_sigma_div` |
| Sec. 4 Alg. 4.1, Lemma 4.2, Thm. 4.3, Remark 4.4, Alg. 4.5, Thm. 4.6 | `Papers/arxiv_2208_06871/InertialLyapunov.lean`, `Papers/arxiv_2208_06871/InertialAnchored.lean` | `inertialAnchoredFRBSeq`, `varInertialAnchoredFRBSeq`, `inertialAnchoredFRBSeq_eq_varInertial`, `varInertialLyapunov`, `eventually_varInertial_dissipation`, `isBounded_range_varInertialAnchoredFRBSeq`, `tendsto_varInertialAnchoredFRBSeq`, `isBounded_range_inertialAnchoredFRBSeq`, `tendsto_inertialAnchoredFRBSeq` |
| Sec. 5 Alg. 5.1, Lemma 5.2, Thm. 5.3, Alg. 5.4, Thm. 5.5, Remark 5.6 | `Papers/arxiv_2208_06871/ViscosityLyapunov.lean`, `Papers/arxiv_2208_06871/ViscositySplitting.lean` | `viscosityFRBSeq`, `inertialViscosityFRBSeq`, `varInertialViscosityFRBSeq`, `viscosityLyapunov`, `eventually_viscosity_dissipation`, `isBounded_range_viscosityFRBSeq`, `tendsto_viscosityFRBSeq`, `isBounded_range_inertialViscosityFRBSeq`, `tendsto_inertialViscosityFRBSeq`, `tendsto_varInertialViscosityFRBSeq` |
| Sec. 6.1 Image Restoration & Sec. 6.3 Convex Minimization | `Papers/arxiv_2208_06871/ImageRestorationExamples.lean` | `EuclideanSpace.l1Norm`, `EuclideanSpace.softThreshold`, `resolvent_subdifferential_smul_l1Norm`, `imageRestorationObj`, `imageRestorationGrad`, `hasGradientAt_imageRestorationDataFidelity`, `mem_zeroSet_imageRestoration_iff_isMinOn`, `nonempty_zeroSet_imageRestoration`, `academicMinSmooth`, `academicMinObj`, `hasGradientAt_academicMinSmooth`, `mem_zeroSet_academicMin_iff_isMinOn`, `academicMinSol`, `zeroSet_academicMin`, `academicMinObj_lt_of_ne` |
| Sec. 6.2 Optimal Control & Sec. 6.4 $\ell^2(\mathbb{R})$ | `Papers/arxiv_2208_06871/ControlAndL2Examples.lean` | `OCPControlSpace`, `ocpAdmissibleSet`, `ocpStateW2`, `ocpStateW1`, `hasDerivAt_ocpStateW1`, `ocpStateW1End_eq_integral`, `ocpCostateV1`, `ocpCostateV2`, `ocpGradOp`, `hasGradientAt_ocpObjective`, `ocpOptimalControl`, `ocpOptimalControl_mem_zeroSet`, `zeroSet_ocp_eq_singleton`, `RealSeqL2`, `not_finiteDimensional_realSeqL2`, `ex64OpS`, `ex64OpT`, `not_isStronglyMonotoneOperator_ex64OpT`, `zeroSet_ex64`, `l2SkewRot`, `not_isCocoercive_l2SkewRot`, `l2ConstraintSet`, `ex64_parameter_schedule_valid` |
| Sec. 5 Remark 5.7 & Sec. 6 End-to-End Strong Convergence | `Papers/arxiv_2208_06871/Applications.lean` | `tendsto_anchoredFRBSeq_imageRestoration`, `tendsto_inertialViscosityFRBSeq_imageRestoration`, `tendsto_anchoredFRBSeq_ocp`, `tendsto_constStepAnchoredFRBSeq_ocp`, `tendsto_inertialAnchoredFRBSeq_ocp`, `tendsto_inertialViscosityFRBSeq_ocp`, `tendsto_anchoredFRBSeq_academicMin`, `tendsto_anchoredFRBSeq_ex64`, `tendsto_inertialAnchoredFRBSeq_ex64`, `tendsto_inertialViscosityFRBSeq_ex64`, `tendsto_all_frb_l2ConstraintSet_l2SkewRot` |

## Formalization Notes

Source: Chinedu Izuchukwu, Simeon Reich, Yekini Shehu, and Adeolu Taiwo,
*Strong Convergence of Forward–Reflected–Backward Splitting Methods for Solving Monotone
Inclusions with Applications to Image Restoration and Optimal Control*, `arXiv:2208.06871v1`
(`IRST.tex`).

### 1. Implicit Anchoring Hypotheses in Remark 3.7 (`IRST.tex`, lines 393–405)

- **Source location**: Section 3, Algorithm 3.6 (lines 393–399) and Remark 3.7 (lines 403–405) of
  `arXiv:2208.06871v1`.
- **Statement in source**: Algorithm 3.6 assumes only $\bar{\delta} \in (0, \frac{1}{2L})$ and
  $\sigma_n \in (0, 1)$, and Remark 3.7 states concisely:
  > *"Using arguments similar to those in Lemma 3.4 and Theorem 3.5, we can establish that the
  > sequence $\{w_n\}$ generated by Algorithm 3.6 converges strongly to
  > $P_{(S+T)^{-1}(0)}\hat{v}$."*
  Unlike Lemma 3.4 (line 227) and Theorem 3.5 (line 306), the text of Remark 3.7 leaves the
  standard Halpern anchoring conditions $\lim_{n \to \infty} \sigma_n = 0$ and
  $\sum_{n=1}^\infty \sigma_n = \infty$ implicit in its reference to those proofs.
- **Formalization & sharpness verification** (`Papers/arxiv_2208_06871/ConstantStep.lean`):
  - **Repaired statements**: `Papers.arxiv_2208_06871.isBounded_range_constStepAnchoredFRBSeq`
    establishes boundedness of $\{w_n\}$ under Assumption 3.1,
    $\bar{\delta} \in (0, \frac{1}{2L})$, $\sigma_n \in (0, 1)$, and $\lim_{n \to \infty} \sigma_n = 0$;
    `Papers.arxiv_2208_06871.tendsto_constStepAnchoredFRBSeq` establishes strong convergence to
    $P_{\mathrm{zer}(S+T)}(\hat{v})$ under the additional divergence condition
    $\sum_{n=1}^\infty \sigma_n = \infty$.
  - **Sharpness counterexamples under standing assumptions**: Both omitted anchoring conditions are
    necessary on real Hilbert spaces satisfying Assumption 3.1 and all parameter bounds of
    Algorithm 3.6:
    1. `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero`: on the
       real Hilbert space $\mathbb{R}$ with $S(x) = \{0\}$, $T = \mathrm{id}$ ($L = 1$),
       $\bar{\delta} = 1/4 \in (0, \frac{1}{2L})$, $\sigma_n = 1/2 \in (0, 1)$
       ($\sum_{n=1}^\infty \sigma_n = \infty$), $\hat{v} = 1$, and $w_0 = w_1 = 0$, Assumption 3.1
       holds with $\mathrm{zer}(S + T) = \{0\}$, yet $w_{m+2} \ge 1/2$ for all $m \in \mathbb{N}$
       and $\{w_n\}$ does not converge to $P_{\mathrm{zer}(S+T)}(\hat{v}) = 0$.
    2. `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_not_tendsto_without_sigma_div`: on
       $\mathbb{R}$ with $S(x) = \{0\}$, $T = 0$ ($L = 1$), $\bar{\delta} = 1/4 \in (0, \frac{1}{2L})$,
       $\sigma_n = 2^{-(n+1)} \in (0, 1)$ ($\lim_{n \to \infty} \sigma_n = 0$), $\hat{v} = 1$, and
       $w_0 = w_1 = 0$, Assumption 3.1 holds with $P_{\mathrm{zer}(S+T)}(\hat{v}) = 1$, yet
       $w_{m+1} \le 1/2$ for all $m \in \mathbb{N}$ and $\{w_n\}$ does not converge to $1$.
