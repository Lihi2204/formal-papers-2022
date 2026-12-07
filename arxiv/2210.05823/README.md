# Lean 4 Formalization: *On Interpolation by Functions in $\ell^p_A$* (`arXiv:2210.05823v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Interpolation by Functions in $\ell^p_A$*
- **Author(s)**: Raymond Cheng, Christopher Felder
- **Copyright**: Copyright © 2022 Raymond Cheng, Christopher Felder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05823 (`arXiv:2210.05823v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Verification Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2210_05823`.
- **Canonical carriers**: Uses `Mathlib` `lp`, `PiLp`, `StrongDual`, `Measure`, `Complex`, `ball (0 : ℂ) 1`; `TauCeti` `pseudoHyperbolicExpr`, uniform convexity / double-dual reflexivity, and Riesz--Thorin interpolation; and `PaperLib` `NormedSpace.IsBirkhoffOrthogonal`, `HInftyBanachAlg`, `Complex.IsUniformlySeparatedSeq`, `Complex.stolzRegion`, `Complex.IsDiskCarlesonWith`, and `Complex.lintegral_sq_le_carleson_h2`.
- **Formalization notes & repairs**: Every compiled section of `Cheng_Felder_Interpolation.tex` is formalized. Four statements that fail as printed under all standing hypotheses (Theorem 3.14, Theorem 5.1, Lemma 5.3, Proposition 7.11) are both explicitly disproved by constructive counterexamples and proved in their sharp repaired forms; see [Formalization Notes](#formalization-notes).
- **Minor benign source typos handled during formalization**:
  - Section 2 (Theorem 2.8, Eq. (2.10), line 293): printed `x` in place of `f` (`exists_upper_pythagorean`).
  - Section 3 (Proposition 3.15, line 577): formalizes `isPreZeroSet_of_isUniversalInterpSeq` without the unused `z_k ≠ 0` assumption (strictly stronger).
  - Section 4 (line 765): printed $\|\Lambda_{z_j}\|_q$ in the denominator inside $\sum_{k \ne j} \gamma_k^{(j)} \Lambda_{z_k} / \|\Lambda_{z_k}\|_q$ (`tendsto_dualExtremalCoeff_of_forall_infDist_pos`).
  - Section 6 (lines 1141 and proof of Proposition 6.2, lines 1218--1229): printed `z - z_2` for `z_1 - z_2` and sign/exponent slips in the triangle calculation; `isAsymmetricQuasimetricOn_pseudoHyperbolicP` proves the quasimetric inequality directly via two-sided comparability with `TauCeti.pseudoHyperbolicExpr`.
  - Section 7 (Eq. (7.6), lines 1450--1456): historical summary of Carleson's $H^p$ theorem contrasting $H^p$ with $\ell^p_A$ (with the $H^2$ Carleson embedding supplied via `PaperLib.Analysis.CoronaCauchyBeltrami.DiskCarleson` in Proposition 7.13).

---

## Module Map & Paper-to-Lean Correspondence

| Paper Section / Result | `Cheng_Felder_Interpolation.tex` | Lean Module | Key Declarations in `Papers.arxiv_2210_05823` |
| --- | --- | --- | --- |
| Core space $\ell^p_A$, $\alpha^{\langle s \rangle}$, kernels, `(LB)`, `(UB)`, Riesz, $\mathscr{M}_p$, $\rho_p$, Carleson windows | Secs. 2, 3, 6, 7 | `Defs.lean` | `signedPow`, `LpAnalytic`, `LpAnalytic.coeffEquiv`, `LpAnalytic.shiftPow`, `LpAnalytic.pairing`, `LpAnalytic.evalKernel`, `LpAnalytic.IsPInner`, `LpAnalytic.IsLowerKernelBounded`, `LpAnalytic.IsUpperKernelBounded`, `LpAnalytic.IsRieszSequence`, `LpAnalytic.IsUniversalInterpSeq`, `LpAnalytic.IsPreZeroSet`, `LpAnalytic.IsMultiplier`, `LpAnalytic.IsWeaklySeparatedByMultipliers`, `pseudoHyperbolicP`, `IsAsymmetricQuasimetricOn`, `carlesonWindow`, `IsDiskCarlesonMeasure` |
| Sec. 1 Carleson $H^\infty$ interpolation (Thm. 1.1); Sec. 2 convexity, reflexivity, $\ell^1_A$ multipliers, duality $(\ell^p_A)^* \simeq \ell^q_A$, `dualSignedPow` | Sec. 1 (L132--144), Sec. 2 (L165--220) | `AnalyticLp.lean` | `carleson_hInfty_interpolation_iff`, `carleson_isBoundedHolomorphicOn_interpolation_iff`, `signedPow_mul`, `signedPow_signedPow`, `LpAnalytic.uniformConvexSpace`, `LpAnalytic.strictConvexSpace`, `LpAnalytic.surjective_inclusionInDoubleDual`, `LpAnalytic.l1Mul`, `LpAnalytic.dualEquiv`, `LpAnalytic.evalKernel_apply`, `LpAnalytic.norm_evalKernel`, `LpAnalytic.dualSignedPow` |
| Sec. 2 Birkhoff--James orthogonality (Thm. 2.2), uniqueness of norming functionals, $p$-inner characterization; Sec. 4 Lemma 4.5 | Sec. 2 (L222--275), Sec. 4 (L617--647) | `BirkhoffJames.lean` | `birkhoffTerm`, `LpAnalytic.isBirkhoffOrthogonal_iff_tsum_eq_zero`, `LpAnalytic.isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero`, `LpAnalytic.normingDual`, `LpAnalytic.eq_normingDual_of_norm_le_one_of_pairing_eq_norm`, `LpAnalytic.isPInner_iff_forall_pairing_shiftPow_eq_zero`, `LpAnalytic.isPInner_monomial`, `LpAnalytic.tendsto_normingDual_of_tendsto_unit` |
| Sec. 2 Cheng--Ross $r$-Pythagorean inequalities (Thm. 2.8) & nearest-point projections | Sec. 2 (L181, 258--298) | `Pythagorean.lean` | `LpAnalytic.exists_lower_pythagorean`, `LpAnalytic.exists_upper_pythagorean`, `LpAnalytic.pythagorean_two_eq`, `LpAnalytic.existsUnique_norm_eq_sInf_of_isClosed_convex`, `LpAnalytic.existsUnique_metricProjection_submodule` |
| Sec. 3 finite interpolants (Eq. (3.1)), Lem. 3.2, Props. 3.3–3.4, Cor. 3.6, repaired Thm. 3.14, Prop. 3.15 | Sec. 3 (L327--460, 537--584) | `Boundedness.lean` | `LpAnalytic.finiteInterpolant`, `LpAnalytic.annihilator_vanishingSubspace_eq_span_evalKernel`, `LpAnalytic.exists_norm_le_one_finiteInterp_iff`, `LpAnalytic.exists_apply_eq_iff_exists_tendsto_finiteInterpDualSup`, `LpAnalytic.isUniversalInterpSeq_of_isLowerKernelBounded`, `LpAnalytic.isUniversalInterpSeq_iff_isLowerKernelBounded`, `LpAnalytic.isUpperKernelBounded_iff_forall_memℓp`, `LpAnalytic.isRieszSequence_iff_isUniversalInterpSeq_and_memℓp`, `LpAnalytic.isPreZeroSet_of_isUniversalInterpSeq` |
| Sec. 3 counterexample to printed Thm. 3.14 (`(LB) ⇏ (UB)` for $q > 2$) | Sec. 3 (L537--570) | `BoundednessCounterexample.lean` | `LpAnalytic.exists_isLowerKernelBounded_not_isUpperKernelBounded_of_two_lt` |
| Sec. 3 dyadic band counting, uniform separation, truncated Blaschke peaked test system | Sec. 3 (L505--523) | `PeakedBlaschke.lean` | `HasDyadicBandBound`, `sum_rpow_div_le_of_dyadicBandBound`, `sum_div_rpow_le_of_dyadicBandBound`, `one_sub_rpow_bounds`, `prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound`, `exists_peaked_system` |
| Sec. 3 Schur synthesis & Neumann inversion for perturbed system $I + E$ | Sec. 3 (L505--523) | `SchurNeumann.lean` | `isUniversalInterpSeq_of_dyadicBandBound_and_sep` |
| Sec. 3 Vinogradov's Theorems 3.12 and 3.13 + dyadic radial witness | Sec. 3 (L507--523) | `Vinogradov.lean` | `vinogradov_stolz_universalInterp_iff`, `summable_and_tsum_tail_le_iff_sum_range_le`, `vinogradov_monotone_sum_range_universalInterp`, `vinogradov_monotone_tail_universalInterp`, `dyadicRadialSeq`, `isUniversalInterpSeq_dyadicRadial` |
| Sec. 4 canonical finite/infinite extremal interpolants & dual projections $g_{j, N} \to g_j$ | Sec. 4 (L597--689) | `DualExtremals.lean` | `LpAnalytic.normEvalKernel`, `LpAnalytic.finiteExtremalInterp`, `LpAnalytic.HasExtremalInterp`, `LpAnalytic.extremalInterp`, `LpAnalytic.finiteDualExtremal`, `LpAnalytic.dualExtremal`, `LpAnalytic.tendsto_finiteDualExtremal_atTop` |
| Sec. 4 Eqs. (4.7)–(4.8), Thm. 4.6, Cor. 4.9, Props. 4.10–4.11 | Sec. 4 (L654--767) | `Continuity.lean` | `LpAnalytic.normingDual_finiteExtremalInterp`, `LpAnalytic.normingDual_extremalInterp`, `LpAnalytic.hasExtremalInterp_iff_bddAbove_norm_finiteExtremalInterp`, `LpAnalytic.hasExtremalInterp_iff_dualExtremal_ne_zero`, `LpAnalytic.tendsto_finiteExtremalInterp_of_hasExtremalInterp`, `LpAnalytic.forall_hasExtremalInterp_iff_forall_infDist_pos`, `LpAnalytic.uniform_infDist_pos_of_isLowerKernelBounded`, `LpAnalytic.tendsto_dualExtremalCoeff_of_forall_infDist_pos` |
| Sec. 5A matrices $\Phi, \Psi$, $I = \Phi\Psi$, repaired Thm. 5.1, $p = 2$ operator $\Phi^T$, counterexample to `(i) ⇒ (ii)` | Sec. 5 (L781--836) | `MatrixAnalysis.lean` | `LpAnalytic.phiMatrixEntry`, `LpAnalytic.psiMatrixEntry`, `LpAnalytic.tsum_phiMatrixEntry_mul_psiMatrixEntry`, `LpAnalytic.RepresentsPsiOp`, `LpAnalytic.psiTransposeCLM`, `LpAnalytic.psiTransposeQuotientCLM`, `LpAnalytic.matrixAnalysis_tfae`, `LpAnalytic.tendsto_sum_quotient_extremalInterp`, `LpAnalytic.exists_phiTransposeCLM_of_p_eq_two`, `LpAnalytic.exists_universalInterp_and_infDist_pos_not_representsPsiOp_of_lt_two` |
| Sec. 5B finite matrix $\Psi$ (Eq. (5.2)), repaired Lem. 5.3, Thm. 5.4, Cor. 5.6, Rem. 5.9 | Sec. 5 (L847--982) | `NonlinearGramian.lean` | `LpAnalytic.finPsiOp`, `LpAnalytic.finPsiTranspose`, `LpAnalytic.exists_extremalPair_finPsiOp`, `LpAnalytic.finPsiOp_div_opNorm_eq_dualSignedPow`, `LpAnalytic.finPsiTranspose_div_opNorm_eq_finSignedPow`, `LpAnalytic.nonlinearGramianA`, `LpAnalytic.nonlinearGramianB`, `LpAnalytic.nonlinearGramianA_eq_self`, `LpAnalytic.nonlinearGramianB_eq_self`, `LpAnalytic.finPsiAdjoint`, `LpAnalytic.nonlinearGramianA_two_eq_gramian` |
| Sec. 5B Lem. 5.3 counterexamples, Thm. 5.10 fixed-point converses, Prop. 5.11 | Sec. 5 (L857--865, 987--1080) | `TruncationNorms.lean` | `LpAnalytic.exists_not_mem_ball_pairing_eq_opNorm_finPsiOp`, `LpAnalytic.exists_finPsiTranspose_qNorm_ne_opNorm`, `LpAnalytic.extremal_of_fixedPointA`, `LpAnalytic.extremal_of_fixedPointB`, `LpAnalytic.kernelSynthOp`, `LpAnalytic.tendsto_norm_finPsiOp_of_isUpperKernelBounded`, `LpAnalytic.tendsto_norm_finPsiOp_atTop_of_not_isUpperKernelBounded` |
| Sec. 6 $\mathscr{M}_p$, Prop. 6.2, Lemmas 6.4–6.5, $p$-disk factor, Thm. 6.6 weak separation | Sec. 6 (L1098--1362) | `WeakSeparation.lean` | `LpAnalytic.multiplierCLM`, `LpAnalytic.ofL1`, `LpAnalytic.norm_apply_le_multiplierNorm`, `isAsymmetricQuasimetricOn_pseudoHyperbolicP`, `LpAnalytic.norm_apply_le_mul_norm_of_apply_zero`, `LpAnalytic.pseudoHyperbolicP_map_le_of_multiplierNorm_le_one`, `LpAnalytic.pDiskFactor`, `LpAnalytic.isPInner_ofL1_pDiskFactor`, `LpAnalytic.isWeaklySeparatedByMultipliers_iff_pos_iInf`, `LpAnalytic.isWeaklySeparatedByMultipliers_one_sub_two_pow_inv` |
| Sec. 7 Thm. 7.1, Cor. 7.7, Prop. 7.8 level-set bounds | Sec. 7 (L1374--1533) | `CarlesonDuality.lean` | `LpAnalytic.exists_tsum_le_iff_isUpperKernelBounded`, `LpAnalytic.IsUpperKernelBounded.summable_one_sub_norm_rpow`, `LpAnalytic.mobiusSelfMap`, `LpAnalytic.norm_mobiusSelfMap_rpow`, `mobius_levelSet_measure_le`, `evalKernel_levelSet_measure_le`, `exists_levelSet_bounds_of_lintegral_le`, `exists_levelSet_bounds_of_integral_le` |
| Sec. 7 repaired Prop. 7.11 ($2 \le p < \infty$) & counterexample ($1 < p < 2$) | Sec. 7 (L1540--1623) | `CarlesonNecessity.lean` | `isDiskCarlesonMeasure_of_lintegral_le_of_two_le`, `isDiskCarlesonMeasure_of_integral_le_of_two_le`, `exists_not_isDiskCarlesonMeasure_of_lt_two` |
| Sec. 7 Prop. 7.13 ($1 < p \le 2$ embedding) & Prop. 7.14 ($2 < p < \infty$ counterexample) | Sec. 7 (L1629--1703) | `CarlesonMeasures.lean` | `IsDiskCarlesonMeasure.exists_lintegral_norm_rpow_le`, `IsDiskCarlesonMeasure.exists_integrableOn_and_integral_norm_rpow_le`, `exists_isDiskCarlesonMeasure_lintegral_eq_top_of_two_lt`, `exists_isDiskCarlesonMeasure_not_exists_bound_of_two_lt` |

## Formalization Notes

Source file: `Cheng_Felder_Interpolation.tex` (`arXiv:2210.05823v1`, Raymond Cheng and Christopher Felder).

All four source claims below are false as stated in `arXiv:2210.05823v1` under all standing assumptions. Each has an explicit counterexample and a sharp repaired theorem formalized in `Papers.arxiv_2210_05823` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 3.14 (`Cheng_Felder_Interpolation.tex:537-570`)

- **Published statement**: Let $1 < p < \infty$ and $1/p + 1/q = 1$. A sequence $Z = \{z_0, z_1, \dots\}$ of distinct points in $\mathbb{D}$ is a universal interpolation sequence for $\ell^p_A$ if and only if $\{\Lambda_{z_k} / \|\Lambda_{z_k}\|_q\}_{k=0}^\infty$ is a Riesz system in $\ell^q_A$.
- **Discrepancy**: The forward implication fails for every $1 < p < 2$ ($q > 2$). While universal interpolation for $\ell^p_A$ is equivalent to the lower kernel bound `(LB)` (`isUniversalInterpSeq_iff_isLowerKernelBounded`), a Riesz system requires both `(LB)` and the upper kernel bound `(UB)` (`isRieszSequence_iff`). In the proof (`Cheng_Felder_Interpolation.tex:543-555`), the weighted evaluation operator $Tf = (f(z_k) / \|\Lambda_{z_k}\|_q)_{k=0}^\infty$ need not map $\ell^p_A$ into $\ell^p$ unless `(UB)` holds (`isUpperKernelBounded_iff_forall_memℓp`).
- **Formal counterexample**:
  `Papers.arxiv_2210_05823.LpAnalytic.exists_isLowerKernelBounded_not_isUpperKernelBounded_of_two_lt` in `Papers/arxiv_2210_05823/BoundednessCounterexample.lean` constructs, for every $q > 2$ (equivalently $1 < p < 2$), an injective shell-packet sequence $z : \mathbb{N} \to B(0, 1)$ satisfying `(LB)` (and hence universal interpolation for $\ell^p_A$) while failing `(UB)` and failing to form a Riesz system in $\ell^q_A$.
- **Sharp repair**:
  - `Papers.arxiv_2210_05823.LpAnalytic.isUniversalInterpSeq_iff_isLowerKernelBounded` (`Boundedness.lean`): $Z$ is a universal interpolation sequence for $\ell^p_A$ iff `(LB)` holds in $\ell^q_A$.
  - `Papers.arxiv_2210_05823.LpAnalytic.isRieszSequence_iff_isUniversalInterpSeq_and_memℓp` (`Boundedness.lean`): $\{\hat\Lambda_{z_k}\}$ is a Riesz system in $\ell^q_A$ iff $Z$ is a universal interpolation sequence for $\ell^p_A$ **and** $(f(z_k)(1 - |z_k|^q)^{1/q})_k \in \ell^p$ for every $f \in \ell^p_A$.

---

### 2. Theorem 5.1 (`Cheng_Felder_Interpolation.tex:811-828`)

- **Published statement**: Under $1 < p < \infty$, $1/p + 1/q = 1$, distinctness of $Z \subset \mathbb{D}$, and minimality $\mathrm{dist}(\Lambda_{z_j}/\|\Lambda_{z_j}\|_q, \mathrm{span}\{\Lambda_{z_k}\}_{k \ne j}) > 0$ for all $j$, the theorem asserts equivalence of:
  - `(i)` $Z$ is a universal interpolating sequence;
  - `(ii)` $\Psi$ represents a bounded operator $\ell^q \to \ell^q$ that is bounded below;
  - `(iii)` $\Phi$ represents a bounded invertible operator from $\ell^q$ onto $\ell^q / \ker \Psi^T$.
- **Discrepancy**:
  1. `(i) ⇒ (ii)` fails for every $1 < p < 2$ ($q > 2$) for the same reason as Theorem 3.14: `(i)` characterizes `(LB)`, whereas $\Psi : \ell^q \to \ell^q$ is bounded iff `(UB)` holds (`exists_representsPsiOp_iff_isUpperKernelBounded`) and bounded plus bounded below iff `(LB) ∧ (UB)` holds (`exists_representsPsiOp_boundedBelow_iff_isRieszSequence`).
  2. In `(iii)` (`Cheng_Felder_Interpolation.tex:820`), the target quotient and domain are misstated as $\ell^q \to \ell^q / \ker \Psi^T$ with operator $\Phi$, whereas $\Psi^T$ acts on $\ell^p_A \to \ell^p$ (`psiTransposeCLM`) and the inverse isomorphism $\Phi^T = (\Psi^T)^{-1}$ maps $\ell^p \simeq \ell^p_A / \ker \Psi^T$.
- **Formal counterexample**:
  `Papers.arxiv_2210_05823.LpAnalytic.exists_universalInterp_and_infDist_pos_not_representsPsiOp_of_lt_two` in `Papers/arxiv_2210_05823/MatrixAnalysis.lean` constructs, for every $1 < p < 2$, an injective sequence $z : \mathbb{N} \to B(0, 1)$ satisfying both the standing minimality hypothesis and `(i)` (`IsUniversalInterpSeq p q z`), yet for which $\Psi$ does not represent any bounded operator $\ell^q \to \ell^q$.
- **Sharp repair**:
  - `Papers.arxiv_2210_05823.LpAnalytic.matrixAnalysis_tfae` (`MatrixAnalysis.lean`): proves equivalence between `(i')` universal interpolation together with $\Psi^T(\ell^p_A) \subseteq \ell^p$, `(ii)` $\Psi$ representing a bounded operator $\ell^q \to \ell^q$ that is bounded below, and `(iii')` $\Psi^T(\ell^p_A) \subseteq \ell^p$ with bounded linear inverse $Q : \ell^p \simeq \ell^p_A / \ker \Psi^T$ sending $e_j \mapsto [f_j]$.
  - `Papers.arxiv_2210_05823.LpAnalytic.tendsto_sum_quotient_extremalInterp` and `Papers.arxiv_2210_05823.LpAnalytic.exists_phiTransposeCLM_of_p_eq_two` (`MatrixAnalysis.lean`): establish the norm-convergent quotient interpolation series $\sum_j W_j [f_j] \to Q W$ for all $1 < p < \infty$ and the unquotiented Hilbert-space operator $\Phi^T : \ell^2 \to \ell^2_A$ for $p = 2$.

---

### 3. Lemma 5.3 (`Cheng_Felder_Interpolation.tex:857-865`)

- **Published statement**: For distinct points $z_0, \dots, z_n \in \mathbb{D}$, there exist unit vectors $\tilde{a} \in \ell^q(\{0, \dots, n\})$ and $\tilde{b} \in \ell^q_A$ such that $\|\Psi \tilde{a}\|_q = \|\Psi\|$, $\|\Psi^T \tilde{b}\|_q = \|\Psi\|$, and $\langle \tilde{b}, \Psi \tilde{a} \rangle = \|\Psi\|$.
- **Discrepancy**: Both occurrences of $q$ on $\tilde{b}$ and $\Psi^T \tilde{b}$ fail when $p \ne 2$:
  1. Duality pairing $\langle \tilde{b}, \Psi \tilde{a} \rangle$ with $\Psi \tilde{a} \in \ell^q_A$ requires $\tilde{b} \in \ell^p_A$ rather than $\ell^q_A$. For every $2 < p < \infty$ ($1 < q < 2$), at $n = 0, z_0 = 1/2$, we have $\|\Psi\| = 1$, whereas every unit $a \in \ell^q(\mathrm{Fin}\,1)$ and unit $b \in \ell^q_A$ satisfy $|\langle b, \Psi a \rangle| < \|\Psi\|$ and $\|\Psi^T b\|_q < \|\Psi\|$.
  2. Even with $\tilde{b} \in \ell^p_A$, $\Psi^T \tilde{b}$ satisfies $\|\Psi^T \tilde{b}\|_p = \|\Psi\|$ rather than $\|\Psi^T \tilde{b}\|_q = \|\Psi\|$. For every $1 < p < \infty$ with $p \ne 2$, at $n = 1, z_0 = 0, z_1 = 1/2$, **every** unit extremal pair $(\tilde{a}, \tilde{b}) \in \ell^q(\mathrm{Fin}\,2) \times \ell^p_A$ satisfies $\|\Psi^T \tilde{b}\|_q \ne \|\Psi\|$.
- **Formal counterexamples**:
  - `Papers.arxiv_2210_05823.LpAnalytic.exists_not_mem_ball_pairing_eq_opNorm_finPsiOp` (`TruncationNorms.lean`)
  - `Papers.arxiv_2210_05823.LpAnalytic.exists_finPsiTranspose_qNorm_ne_opNorm` (`TruncationNorms.lean`)
- **Sharp repair**:
  `Papers.arxiv_2210_05823.LpAnalytic.exists_extremalPair_finPsiOp` (`NonlinearGramian.lean`), establishing the existence of unit vectors $\tilde{a} \in \ell^q(\{0, \dots, n\})$ and $\tilde{b} \in \ell^p_A$ with $\|\Psi \tilde{a}\|_q = \|\Psi\|$, $\|\Psi^T \tilde{b}\|_p = \|\Psi\|$, and $\langle \tilde{b}, \Psi \tilde{a} \rangle = \|\Psi\|$.

---

### 4. Proposition 7.11 (`Cheng_Felder_Interpolation.tex:1540-1623`)

- **Published statement**: Let $1 < p < \infty$. If a measure $\mu$ on $\mathbb{D}$ satisfies $\int_{\mathbb{D}} |f(z)|^p \, d\mu \le C \|f\|_p^p$ for all $f \in \ell^p_A$, then $\mu$ is a Carleson measure.
- **Discrepancy**: The claim fails for every $1 < p < 2$. In the $1 < p < 2$ branch of the proof (`Cheng_Felder_Interpolation.tex:1540-1560`), taking $c = 1 - h$ and $a = h^{1/p} c \to 0$ as $h \to 0^+$ makes $|1 - a^2|^p / (1 - |a|^p) \to 1$ in line 1557 rather than $O(h)$, so the level-set estimate of Proposition 7.8 does not give $\mu(S_\delta) \le 2 C_1 h$. On the other hand, the evaluation-kernel proof for $2 \le p < \infty$ (`Cheng_Felder_Interpolation.tex:1577-1615`) is valid.
- **Formal counterexample**:
  `Papers.arxiv_2210_05823.exists_not_isDiskCarlesonMeasure_of_lt_two` in `Papers/arxiv_2210_05823/CarlesonNecessity.lean` proves, for every $1 < p < 2$, that the finite Borel measure $\mu = \sum_{n=1}^\infty 2^{-(p/2)n} \delta_{1 - 2^{-n}}$ supported on $B(0, 1)$ satisfies $\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le C \|f\|_p^p$ for all $f \in \ell^p_A$, yet fails to be a Carleson measure on $B(0, 1)$.
- **Sharp repair**:
  `Papers.arxiv_2210_05823.isDiskCarlesonMeasure_of_lintegral_le_of_two_le` and `Papers.arxiv_2210_05823.isDiskCarlesonMeasure_of_integral_le_of_two_le` (`CarlesonNecessity.lean`), proving Carleson necessity across the sharp range $2 \le p < \infty$.
