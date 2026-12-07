# On the eternal non-Markovianity of non-unital quantum channels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shrikant Utagi, Subhashish Banerjee, and R. Srikanth, *On the eternal non-Markovianity of non-unital quantum channels* (`arXiv:2203.10625v2`, published in *International Journal of Quantum Information*, DOI: `10.1142/S0219749923500399`), written in English directly from the English preprint `arXiv_version.tex`.

## Formalization Notes

The notes below record mathematical, typographical, and convention discrepancies identified in `arXiv_version.tex` (`arXiv:2203.10625v2`) during Lean 4 formalization, together with the verified standard-Lean-axioms counterexamples and adjusted formulations inside `namespace Papers.arxiv_2203_10625`.

### 1. Pauli ENM Kraus Operators and Decay Parameter (`Sec. I`)

- **Source location**: `arXiv_version.tex:178-191`.
- **Printed statement**: Line 184 prints the first Kraus operator as $E_1 = \sqrt{2k}\,\sigma_I$, line 182 writes $\gamma_3(t) = -\frac{c}{2}\tanh t$ (omitting $c$ in the argument of $\tanh$), and line 189 defines $k \equiv \frac{1}{4}(1 - e^{-ct})$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2203_10625.enmPauliLiteralRates_master_counterexample` proves that for every $c > 0$ with $c \ne 1$ and every $t > 0$, the literal printed rates `enmPauliLiteralRates c t` ($\gamma_1 = \gamma_2 = c/2$, $\gamma_3(t) = -\frac{c}{2}\tanh t$) fail the master equation of `enmPauliChannel c` on $\sigma_X$.
  - `Papers.arxiv_2203_10625.enmPauliLiteralKraus_not_tracePreserving` proves that at $t = 0$ ($k = 0$), the literal Kraus tuple (`enmPauliLiteralKraus`) collapses to zero and is not trace-preserving.
  - `Papers.arxiv_2203_10625.enmPauliLiteralParam_master_counterexample` proves that even after replacing $\sqrt{2k}$ by $\sqrt{1 - 2k}$, substituting $k(t) = \frac{1}{4}(1 - e^{-ct})$ into the Kraus map fails the master equation with `enmPauliRates c t` ($\gamma_1 = \gamma_2 = c/2$, $\gamma_3(t) = -\frac{c}{2}\tanh(ct)$) on $\sigma_Z$ for every $c > 0$ and $t > 0$.
- **Formalization**: Setting $E_1 = \sqrt{1 - 2k}\,I_2$ (`enmPauliKraus`), $k(t) = \frac{1}{4}(1 - e^{-2ct})$, and $\gamma_3(t) = -\frac{c}{2}\tanh(ct)$ (`enmPauliRates`) yields a unital CPTP family (`isQuantumChannel_enmPauliChannel`) solving  (`hasDerivAt_enmPauliChannel`) and exhibiting eternal CP-indivisibility (`isEternallyCPIndivisible_enmPauliChannel`).

### 2. Qudit GAD Action Formula and Full $d = 3$ CP-Indivisibility (`Sec. II.A`)

- **Source location**: `arXiv_version.tex:239-268`.
- **Printed statement**: Line 254 writes $\mathcal{E}(\rho_S)[t] = \lambda(t)\mathfrak{F} + \{(1-\lambda(t))\mathfrak{F} + \sqrt{1-\lambda(t)}\mathfrak{G}\}$ and line 259 concludes $\|\mathcal{E}(\rho_S)[t] - \mathfrak{F}\| = \sqrt{1-\lambda(t)}\|\mathfrak{G}\|$. Furthermore,  (L240) asserts impossibility of eternal CP-indivisibility in the non-unital part for any finite dimension $d$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2203_10625.quditGAD_printed_eq_Egad_counterexample` proves on `Fin 2` (with $p = (1/3, 2/3)$, $\lambda = 1/2$, $\rho = |0\rangle\langle 0|$) that both  and  fail when $\rho_{ii} \ne p_i$, because the diagonal deviation $(1 - \lambda)(\rho_{\mathrm{diag}} - \mathfrak{F})$ was dropped (and for $d \ge 3$, off-diagonal entries decay by $(p_i + p_j)\sqrt{1-\lambda} + (1 - p_i - p_j)(1-\lambda)$ rather than $\sqrt{1-\lambda}$, as shown in `quditGADChannel_apply_entries`).
  - `Papers.arxiv_2203_10625.quditGAD_fin3_cpIndivisible_every_interval` (via `quditGAD_fin3_not_cp_intermediate_of_exp_gt`) proves that for $d = 3$, $p = (2/5, 2/5, 1/5)$, and $\lambda(t) = 1 - e^{-2t}$, the full qudit GAD channel is CP-indivisible on every non-degenerate subinterval $[a, b] \subseteq [0, \infty)$ even though $\lambda(t)$ is strictly increasing and $\lambda(0) = 0$.
- **Formalization**:
  - On $d = 2$, when $\rho_{ii} = p_i$, both  and  hold exact (`quditGADChannel_sub_fixedPoint_traceNorm_eq_sqrt`).
  - In all finite dimensions, initial trace-norm contractivity ( and the refutation of ) holds unconditionally (`quditGADChannel_initial_traceNorm_deriv_nonpos`, `quditGADChannel_sub_fixedPoint_initial_deriv_nonpos`).
  - Splitting off the non-unital diagonal population channel `quditGADDiagChannel` (which shares the exact action on $I_d$ and shift $\tau$ with $\mathcal{E}_G$, `quditGADDiagChannel_one_and_blochShiftVector`) establishes  rigorously for the non-unital part in every finite dimension (`not_isEternallyCPIndivisible_quditGADDiagChannel`).

### 3. Qubit GAD Population Parameter Convention (`Sec. II.B`)

- **Source location**: `arXiv_version.tex:273-288,382-386`.
- **Printed statement**: Equation  (L273–288) places $\sqrt{1 - p}$ on $E_1, E_2$ (damping $|1\rangle \to |0\rangle$) and $\sqrt{p}$ on $E_3, E_4$ (excitation $|0\rangle \to |1\rangle$), while  (L382–385) writes $\gamma_1 = \lambda\dot{p} + \frac{\dot{\lambda}p}{1-\lambda}$ on the $\sigma_-$ dissipator and $\gamma_2 = \lambda\dot{q} + \frac{\dot{\lambda}q}{1-\lambda}$ on the $\sigma_+$ dissipator ($q = 1 - p$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2203_10625.qubitGAD_literal_p_convention_swap` proves at $p = 1$, $\lambda(t) = 1 - e^{-t}$, $t = 1$ that `qubitGADChannel p (lam t)` does not obey the GKLS master equation with literal `(qubitGADRate1, qubitGADRate2)`.
- **Formalization**: `hasDerivAt_qubitGADChannel` establishes the exact GKLS master equation with `(qubitGADRate1, qubitGADRate2)` under $p \mapsto 1 - p$, and `hasDerivAt_qubitGADChannel_swap` establishes it for `qubitGADChannel (p s) (lam s)` with $\gamma_1 \leftrightarrow \gamma_2$ swapped. All Section II.B theorems (`lemma_one_damping_deriv_nonneg`, `not_eternally_traceDistance_increasing_qubitGAD`, `not_isEternallyCPIndivisible_qubitGADChannel`, `exists_qubitGADRates_nonneg_on_Ioo`) are proved in full generality.

### 4. QENMGAD P-Divisibility Claim and Minor Sign Formatting (`Sec. III`)

- **Source location**: `arXiv_version.tex:430,434` (plus GKLS sign typo at `arXiv_version.tex:147`).
- **Printed statement**: Line 430 states that the QENMGAD channel is P-divisible in the sense that its intermediate map $F(t, s)$ is positive at all times, so neither trace distance nor entropic criteria detect non-Markovianity.
- **Lean 4 counterexample and formalization**: While equal-weight trace distance $\|\mathcal{E}(t)(\rho_1 - \rho_2)\|_1$ is indeed non-increasing for all $0 \le t_1 \le t_2$ (`traceNorm_qenmChannel_sub_le`), the unique linear intermediate map $\Phi(t, s)$ fails positivity for every $t^\ast < s < t$ whenever $0 < \nu < m$ and $n \ge 1$ (`not_exists_isPositiveMap_qenmChannel_of_gt_threshold`, `not_isPDivisible_qenmChannel`). In particular, for the benchmark $(m, n, \nu) = (3, 2, 1)$ at $s = \log 2 > t^\ast$ and $t = \log 4$, `not_isPDivisible_qenmChannel_benchmark` proves that any intermediate map $\Phi$ satisfies $\Phi(|1\rangle\langle 1|)_{00} = -5/512 < 0$.
- **Formalization**: Both the equal-weight trace-distance monotonicity (`traceNorm_qenmChannel_sub_le`) and the intermediate-map P/CP-indivisibility (`not_isPDivisible_qenmChannel`, `not_isCPDivisible_qenmChannel`), as well as the purely non-unital non-Markovianity witness (`isPurelyNonUnitalNonMarkovian_qenmChannel`), are proved explicitly. Note also that line 434 writes $-\frac{m}{\nu - m} = \frac{m}{m - \nu}$ (`qenmHCLAMeasure_pos`) and line 147 prints a minus sign before the GKLS dissipative sum whereas lines 179 and 376 use the positive sign.

### 5. Section IV Kossakowski Matrix, Phase-Covariant Rates, and Ququart Kraus Operators (`Sec. IV`)

- **Source location**: `arXiv_version.tex:458-465,467-471,495-528`.
- **Printed statements and disproofs**:
  1. **Kossakowski matrix (`arXiv_version.tex:458-465`)**: Line 459–463 prints diagonal entries $1 + \gamma/2$ (`printedKossakowskiMatrix`) and line 465 lists eigenvalues $1 + \gamma, 1, -\tanh t$. Expanding $\sigma_\mp = \frac{1}{2}(\sigma_X \pm i\sigma_Y)$ yields diagonal entries $1 + \gamma/4$ (`repairedKossakowskiMatrix`). `Papers.arxiv_2203_10625.pauliPlusADGenerator_ne_printedKossakowski` proves `printedKossakowskiMatrix` does not generate `pauliPlusADGenerator` for $\gamma \ne 0$, and `printedKossakowskiMatrix_one_add_not_mem_eigenvalues` proves $1 + \gamma$ is not an eigenvalue of `printedKossakowskiMatrix` for $t \ge 0, \gamma > 0$ (its eigenvalues are $1 + 3\gamma/4, 1 + \gamma/4, -\tanh t$ by `eigenvalues_printedKossakowskiMatrix`), whereas `repairedKossakowskiMatrix` generates `pauliPlusADGenerator` (`pauliPlusADGenerator_eq_repairedKossakowski`) with eigenvalues $1 + \gamma/2, 1, -\tanh t$ (`eigenvalues_repairedKossakowskiMatrix`).
  2. **Phase-covariant generator (`arXiv_version.tex:467-471`)**: Line 467 writes $e^{i\mathcal{E}\sigma_z}$ instead of $e^{i\theta\sigma_z}$, and lines 470–471 use equal excitation and relaxation rates $\gamma(t)$ on $\sigma_+$ and $\sigma_-$. `Papers.arxiv_2203_10625.isUnitalGenerator_phaseCovariantGenerator_equal_rates` proves that equal rates yield a unital generator; genuine non-unitality requires $\gamma_+(t) \ne \gamma_-(t)$ (`not_isUnitalGenerator_phaseCovariantGenerator`), realized by the explicit CPTP non-unital ENM channel `nonUnitalPhaseCovENMChannel` (`isQuantumChannel_nonUnitalPhaseCovENMChannel`, `not_isUnitalMap_nonUnitalPhaseCovENMChannel`, `hasDerivAt_nonUnitalPhaseCovENMChannel`, `nonUnitalPhaseCovENMChannel_not_cpDivisible_subinterval`, `not_isPurelyNonUnitalNonMarkovian_nonUnitalPhaseCovENMChannel`).
  3. **Ququart Kraus operators (`arXiv_version.tex:495-528`)**: Lines 497–528 define $M_1 = \sqrt{2k}\,I_4$, $M_2, M_3$ with $I_2$ on the lower $2 \times 2$ block, and $N_1, N_2$ with $I_2$ on the upper $2 \times 2$ block. `Papers.arxiv_2203_10625.literalQuquartKraus_not_tracePreserving` proves that $\{M_j N_l\}$ violates trace preservation for every $c, t \ge 0$ and $\lambda$ (evaluating to trace $2k + 2$ on $|2\rangle\langle 2|$). Repairing via orthogonal block Kraus operators (`ququartDirectSumKraus`, `ququartDirectSumChannel`) produces a valid CPTP direct-sum channel (`isQuantumChannel_ququartDirectSumChannel`) satisfying  (`hasDerivAt_ququartDirectSumChannel`) that is non-unital for $\lambda > 0$ (`not_isUnitalMap_ququartDirectSumChannel`) and eternally CP-indivisible for $c > 0$ (`isEternallyCPIndivisible_ququartDirectSumChannel`).

## Source & Attribution

- **Title**: *On the eternal non-Markovianity of non-unital quantum channels*
- **Author(s)**: Shrikant Utagi, Subhashish Banerjee, R. Srikanth
- **Copyright**: Copyright © 2022 Shrikant Utagi, Subhashish Banerjee, R. Srikanth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10625 (`arXiv:2203.10625v2`); DOI: https://doi.org/10.1142/S0219749923500399; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, lemma, theorem, example, and proof from Sections I–IV of `arXiv:2203.10625v2` is formalized inside `namespace Papers.arxiv_2203_10625` and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conjecture axioms.
- Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are reused directly (`Matrix.IsQuantumChannel`, `Matrix.IsCPTP`, `Matrix.gklsGenerator`, `Matrix.IsQDSGenerator`, `Matrix.IsDensityMatrix`, `Matrix.traceNorm`, `Matrix.IsHermitian.maxEigenvalue`, `TauCeti.pauli`, and `TauCeti.pauliCoord`).
- Both figures in the preprint (`QENMGAD_rates2.pdf` plotting $\gamma_1, \gamma_2$ at $m=3, n=2, \nu=1$ and `QENMGAD_hcla.pdf` plotting $\xi_{\mathrm{HCLA}}(m)$) are numerical illustrations; their exact analytical properties (sign trichotomy, positivity, threshold limit $t^\ast \to 0$, and improper integral evaluation) are formalized in `QuasiEternal.lean`.
- Source typographical slips, parameter convention swaps, and scope discrepancies found during formalization are proved as explicit counterexamples under standard Lean axioms alongside adjusted formulations in `## Formalization Notes`.
- Section IV–V conclude with an open informal conjecture (that a genuinely non-unital channel lacking any unital component cannot be eternally non-Markovian in arbitrary finite dimensions); this conjecture is not assumed by any formalized theorem.

## Module Structure

Root exporter: [`Papers/arxiv_2203_10625.lean`](Papers/arxiv_2203_10625/).

| Module | Source section | Key formalized content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2203_10625/Defs.lean) | Sec. I | `IsUnitalMap`, `IsUnitalGenerator`, `choiBipartiteMatrix`, `isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef`, `IsCPDivisible`, `IsPDivisible`, `IsEternallyCPIndivisible`, `traceNorm_apply_le_of_isPositiveMap`, `traceNorm_sub_nonincreasing`, `traceNorm_idTensorMap_sub_nonincreasing`, `OrthonormalHermitianBasis`, `channelBlockMatrix`, `blochCoord_apply_eq_affine`, `blochComposition_eq`, `IsPurelyNonUnitalNonMarkovian`. |
| [`PauliENM.lean`](Papers/arxiv_2203_10625/PauliENM.lean) | Sec. I | `pauliBasis`, `qubitGellMannBasis`, `qubitBlochVector`, `qubitBlochMatrix`, `qubitBlochShift`, `pauliMasterGenerator`, `enmPauliRates`, `enmPauliLiteralRates`, `enmPauliChannel`, `hasDerivAt_enmPauliChannel`, `isEternallyCPIndivisible_enmPauliChannel`, plus // formalization notes counterexamples. |
| [`QuditGAD.lean`](Papers/arxiv_2203_10625/QuditGAD.lean) | Sec. II.A | `quditADKraus`, `quditADChannel`, `quditGADChannel`, `quditGADFixedPoint`, `quditGADChannel_fixedPoint_iff`, `quditGAD_printed_eq_Egad_counterexample`, `quditGAD_fin3_cpIndivisible_every_interval`, `quditGADChannel_initial_traceNorm_deriv_nonpos`, `quditGADChannel_sub_fixedPoint_initial_deriv_nonpos`, `quditGADDiagChannel`, `not_isEternallyCPIndivisible_quditGADDiagChannel`. |
| [`QubitGAD.lean`](Papers/arxiv_2203_10625/QubitGAD.lean) | Sec. II.B | `qubitGADKraus`, `qubitGADChannel`, `lemma_one_damping_deriv_nonneg`, `qubitBlochMatrix_qubitGADChannel`, `qubitBlochShift_qubitGADChannel`, `qubitGADDampingMatrix`, `maxEigenvalue_symm_qubitGADDampingMatrix`, `not_eternally_traceDistance_increasing_qubitGAD`, `qubitGADGenerator`, `qubitGADRate1`, `qubitGADRate2`, `hasDerivAt_qubitGADChannel`, `isCPDivisible_qubitGADChannel_const`, `not_isEternallyCPIndivisible_qubitGADChannel`, `exists_qubitGADRates_nonneg_on_Ioo`, and `qubitGAD_literal_p_convention_swap`. |
| [`QuasiEternal.lean`](Papers/arxiv_2203_10625/QuasiEternal.lean) | Sec. III | `qenmProb`, `qenmLambda`, `qenmChannel`, `qenmRate1`, `qenmRate2`, `hasDerivAt_qenmChannel`, `qenmThreshold`, `qenmThreshold_pos`, `tendsto_qenmThreshold_zero`, `qenmRate1_sign_trichotomy`, `qenmRate2_pos`, `traceNorm_qenmChannel_sub_le`, `not_isPDivisible_qenmChannel_benchmark`, `not_isPDivisible_qenmChannel`, `not_isCPDivisible_qenmChannel`, `isPurelyNonUnitalNonMarkovian_qenmChannel`, `qenmHCLAMeasure`, `integral_Ioi_neg_qenmRate1_eq_qenmHCLAMeasure`. |
| [`GeneralNonUnital.lean`](Papers/arxiv_2203_10625/GeneralNonUnital.lean) | Sec. IV | `pauliPlusADGenerator`, `pauliKossakowskiGenerator`, `repairedKossakowskiMatrix`, `eigenvalues_repairedKossakowskiMatrix`, `pauliPlusADGenerator_ne_printedKossakowski`, `IsPhaseCovariant`, `phaseCovariantGenerator`, `nonUnitalPhaseCovENMChannel`, `not_isCPDivisible_nonUnitalPhaseCovENMChannel`, `not_isPurelyNonUnitalNonMarkovian_nonUnitalPhaseCovENMChannel`, `ququartDirectSumGenerator`, `ququartDirectSumChannel`, `hasDerivAt_ququartDirectSumChannel`, `isEternallyCPIndivisible_ququartDirectSumChannel`, and `literalQuquartKraus_not_tracePreserving`. |
