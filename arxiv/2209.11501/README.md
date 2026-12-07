# Outage Performance Analysis of HARQ-Aided Multi-RIS Systems (`arXiv:2209.11501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper:

- **Title**: *Outage Performance Analysis of HARQ-Aided Multi-RIS Systems*
- **Authors**: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma
- **Source**: `arXiv:2209.11501v1` (submitted 2022-09-23, `https://arxiv.org/abs/2209.11501`)

---

## Formalization Notes

The notes below record mathematical discrepancies and minor typographical notes identified during
the Lean 4 formalization of:

- **Title**: *Outage Performance Analysis of HARQ-Aided Multi-RIS Systems*
- **Authors**: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma
- **Version**: `arXiv:2209.11501v1` (submitted 2022-09-23, `https://arxiv.org/abs/2209.11501`)

All three quantitative formula discrepancies below are repairable typographic/scaling discrepancies:
for each one, `Papers/arxiv_2209_11501/Errata.lean` proves formal counterexamples on the
printed formula under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
the downstream formalization proves the sharp amended identities and every dependent theorem.

---

### 1. Section III-B, Theorem 2 and Eq. (12) — Missing SNR Rescaling in $F_G(x)$

#### Source Location

- **Compiled TeX**: `HARQ_RIS.tex`, Section III-B (*OP for HARQ-CC*),
  lines 249–255, Theorem 2 and Eq. (12), in `arXiv:2209.11501v1`.

#### Printed Statement and Discrepancy

Line 249 defines the SNR-scaled total channel gain $G \triangleq \sum_{l=1}^L \rho |h_l|^2$,
whereas Eq. (12) in Theorem 2 (line 253) prints

$$F_G(x) = e^{-\xi} \sum_{i=0}^{\infty} \frac{\xi^i}{i!}
  \frac{\gamma\left(L + i, \frac{x}{\Psi_{gNLoS}}\right)}{\Gamma(L + i)},$$

which is the CDF of the *unscaled* sum $\sum_{l=1}^L |h_l|^2$ (`totalGainCDF`), omitting the factor
$1 / \rho$ inside the incomplete-gamma argument $x / (\rho \Psi_{gNLoS})$. Indeed, in Eq. (13)
(line 263), the paper immediately evaluates this formula at $\psi = (2^R - 1)/\rho$ rather
than $2^R - 1$.

#### Amended Statement and Formal Counterexamples

- **Exact SNR-rescaled law (`Papers/arxiv_2209_11501/OutageAnalysis.lean`)**:
  `MultiRISNetwork.measureReal_sum_norm_sq_le` / `measureReal_sum_norm_sq_lt` prove
  $\Pr(\sum_{l=1}^L |h_l|^2 \le x) = F_G(x)$, while
  `MultiRISNetwork.measureReal_sum_mul_norm_sq_le` / `measureReal_sum_mul_norm_sq_lt` prove the
  exact rescaled law $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y / \rho)$ for $\rho > 0$.
- **Disproofs (`Papers/arxiv_2209_11501/Errata.lean`)**:
  - `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_lt_totalGainCDF` ($\rho > 1$, $y > 0$, $L \ge 1$)
    and `MultiRISNetwork.totalGainCDF_lt_measureReal_sum_mul_norm_sq_le` ($0 < \rho < 1$).
  - `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_ne_totalGainCDF`,
    `MultiRISNetwork.measureReal_sum_mul_norm_sq_lt_ne_totalGainCDF`, and the exact iff
    `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_eq_totalGainCDF_iff` ($\iff \rho = 1$).
  - `sec5Benchmark_sum_mul_norm_sq_le_lt_totalGainCDF` and concrete Section V counterexample
    `sec5Benchmark_sum_mul_norm_sq_le_ne_totalGainCDF` ($L = 4$, $\rho = 10$, $y = 1$).

---

### 2. Section IV-A, Eq. (14) — Multi-Index Series Expansion for $P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$

#### Source Location

- **Compiled TeX**: `HARQ_RIS.tex`, Section IV-A
  (*Asymptotic Analysis*), lines 291–295, Eq. (14), in `arXiv:2209.11501v1`.

#### Printed Statement and Discrepancy

Expanding $[F_{|h_l|^2}(\psi)]^L$ from Eq. (8) in Theorem 1 (line 168) and
Eq. (11) (line 190), Eq. (14) prints

$$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} = \sum_{i_1,\cdots,i_L=0}^{\infty}
  e^{-L \frac{\Psi_{gLoS}(\boldsymbol{\theta})}{\Psi_{gNLoS}}}
  \prod_{l=1}^{L}
    \frac{\left(\frac{\Psi_{gLoS}^2(\boldsymbol{\theta})}{\Psi_{gNLoS}}\right)^{i_l}}{i_l}
    \frac{\gamma\left(1 + i_l, \frac{\psi}{\Psi_{gNLoS}}\right)}{\Gamma(1 + i_l)},$$

printing $i_l$ instead of $i_l!$ in the denominator and $\Psi_{gLoS}^2(\boldsymbol{\theta})$
instead of $\Psi_{gLoS}(\boldsymbol{\theta})$ in the numerator. Even with $i_l!$ restored,
$\Psi_{gLoS}^2(\boldsymbol{\theta})$ disagrees with `outageProbTypeI` whenever
$\Psi_{gLoS}(\boldsymbol{\theta}) \notin \{0, 1\}$, $L \ge 1$, $R > 0$, $\rho > 0$. Because the
leading term $i_1 = \dots = i_L = 0$ evaluates both powers to $1$, Eq. (15) and
all downstream asymptotic/optimization results are unaffected.

#### Amended Statement and Formal Counterexamples

- **Amended identity (`Papers/arxiv_2209_11501/Asymptotics.lean`)**:
  `MultiRISNetwork.outageProbTypeI_eq_tsum_prod` proves the exact multi-index expansion with
  unsquared $\Psi_{gLoS}(\boldsymbol{\theta})$ and factorial $i_l!$.
- **Disproofs (`Papers/arxiv_2209_11501/Errata.lean`)**:
  - `MultiRISNetwork.printedSquaredLoSCDF_lt_channelGainCDF` ($0 < \Psi_{gLoS} < 1$) and
    `MultiRISNetwork.channelGainCDF_lt_printedSquaredLoSCDF` ($\Psi_{gLoS} > 1$).
  - `MultiRISNetwork.printedTypeIDioWithFactorial_ne_outageProbTypeI` and
    `MultiRISNetwork.printedTypeIDioWithFactorial_eq_outageProbTypeI_iff` ($\iff \Psi_{gLoS} = 0
    \lor \Psi_{gLoS} = 1$).
  - `one_lt_psiGLoS_sec5Benchmark`,
    `sec5Benchmark_outageProbTypeI_lt_printedTypeIDioWithFactorial`, and
    `sec5Benchmark_printedTypeIDioWithFactorial_ne_outageProbTypeI` ($L = 4$, $R = 4$, $\rho = 1$).
  - Explicit 1-RIS witnesses `errataWitnessNetwork` ($\Psi_{gLoS} = 2 > 1$) and
    `errataSubunitLoSNetwork` ($\Psi_{gLoS} = 1/2 \in (0, 1)$).

---

### 3. Section IV-B1, Eq. (18) — Exponent Typo $\Psi_{gNLoS}^{-l}$ vs. $\Psi_{gNLoS}^{-L}$

#### Source Location

- **Compiled TeX**: `HARQ_RIS.tex`, Section IV-B1
  (*Impact of Phase Shift*), line 315, Eq. (18), in `arXiv:2209.11501v1`.

#### Printed Statement and Discrepancy

Line 315 prints

$$\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{Type\text{-}I}}
  = \mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{CC}}
  = e^{-L \frac{\Psi_{gLoS}(\boldsymbol{\theta})}{\Psi_{gNLoS}}} \Psi_{gNLoS}^{-l},$$

using the lowercase round index $l$ in place of the total round count $L$ appearing in
Eq. (15) (line 298) and Eq. (16) (line 304).

#### Amended Statement and Formal Counterexamples

- **Amended factorization (`Papers/arxiv_2209_11501/Asymptotics.lean`)**:
  `MultiRISNetwork.phaseShiftImpactFactor` uses exponent $-L$, and
  `MultiRISNetwork.asympOutageTypeI_eq_factorization` / `asympOutageCC_eq_factorization` verify
  the exact canonical factorization in Eq. (17).
- **Disproofs (`Papers/arxiv_2209_11501/Errata.lean`)**:
  - `MultiRISNetwork.printedPhaseShiftImpactFactor`,
    `MultiRISNetwork.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor`, and
    `MultiRISNetwork.printedPhaseShiftImpactFactor_eq_iff` ($\iff \Psi_{gNLoS} = 1 \lor l = L$).
  - `MultiRISNetwork.printedAsympOutageTypeI_ne_asympOutageTypeI` and
    `MultiRISNetwork.printedAsympOutageCC_ne_asympOutageCC`.
  - `sec5Benchmark_psiGNLoS_lt_one` ($\Psi_{gNLoS} < 1$) and
    `sec5Benchmark_printedPhaseShiftImpactFactor_ne` ($L = 4$, $l \ne 4$).

---

### 4. Joint Standing-Hypothesis Non-Vacuity

`Papers.arxiv_2209_11501.errata_standing_hypotheses_nonvacuous` proves on `sec5BenchmarkNetwork`
with `sec5BenchmarkPhaseShift`, $L = 4$, $R = 4$, $\rho = 10$, $y = 1$, $l = 1$ (on the canonical
fading probability space `sec5BenchmarkNetwork.multiRoundFadingMeasure 4`) that all standing
hypotheses hold jointly alongside all three disproofs simultaneously.

---

### 5. Minor Source Typographical Notes

- **Line 122**: Text reads `"where \alpha_k^{(s,r)} and \bar{h}_{k,n}^{(s,r)}..."`, referring to
  the symbol $\beta_k^{(s,r)}$ used in Eq. (1) (line 120).
- **Line 137 (Eq. (4))**: Inner summation prints upper limit $N$ rather
  than $N_k$ (matching line 114, line 118, and Eq. (9) at line 174).
- **Line 387**: Cross-reference reads `"Section VI-B"` for the diversity order analysis in Section
  IV-B3 (lines 340–345).
- **Appendix A, lines 439 & 446**: Prose on line 439 writes $h_l \sim \mathcal{CN}(\Psi_{gLoS}(\boldsymbol{\theta}),
  \Psi_{gNLoS})$ (complex mean conflated with squared LoS power), $\sum_{l=1}^L h_l^2$ (missing
  modulus $|\cdot|$), and $G / (\Psi_{gNLoS}/2)$ without removing the factor $\rho$ from $G$ (as in
  Note 1 above), and Eq. (24) (line 446) prints differential $dz$ instead of $dx$ for
  the integration variable $x$. Note also that line 291 mentions `"By using (12)"` where the
  compiled Type-I HARQ outage probability equation is Eq. (11).

## Source & Attribution

- **Title**: *Outage Performance Analysis of HARQ-Aided Multi-RIS Systems*
- **Author(s)**: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma
- **Copyright**: Copyright © 2022 Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang,
  and Shaodan Ma (retained under `CC BY 4.0`).
- **Source**: `https://arxiv.org/abs/2209.11501` (`arXiv:2209.11501v1`); arXiv `cs.IT` (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (`https://creativecommons.org/licenses/by/4.0/`, legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Disclaimer of Warranties**: Provided "as-is" and "as-available", without warranties or
  representations of any kind (Section 5 of `CC BY 4.0`; see
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2209_11501.lean`,
  `Papers/arxiv_2209_11501/*.lean`, and the reusable incomplete-gamma library module
  `PaperLib/Analysis/SpecialFunctions/IncompleteGammaSeries.lean`) and companion documentation
  (`Papers/arxiv_2209_11501/README.md`) constitute an
  AI-generated mathematical formalization adapted from the `arXiv:2209.11501v1` preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

---

## Mathematical Scope

Every compiled definition, proposition, theorem, equation, and proof across Sections I–VI and
Appendix A of `HARQ_RIS.tex` (`arXiv:2209.11501v1`) is formalized
in `namespace Papers.arxiv_2209_11501` using canonical carriers from `Mathlib`, `TauCeti`, and
`PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
external axiomatic pillars or open-conjecture assumptions:

1. **System and Channel Model (Section II)**:
   - Multi-RIS wireless network carrier `Papers.arxiv_2209_11501.MultiRISNetwork` with `K`
     reconfigurable intelligent surfaces, `N k` reflecting elements on the `k`-th RIS, positive
     distance-dependent path losses $\beta^{(s,d)}, \beta_k^{(s,r)}, \beta_k^{(r,d)} > 0$, Rician
     factors $\kappa^{(s,d)}, \kappa_k^{(r,d)} \ge 0$, unit-modulus deterministic Line-of-Sight
     (LoS) components $|\bar{h}^{s,d}| = |\bar{h}_{k,n}^{(s,r)}| = |\bar{h}_{k,n}^{(r,d)}| = 1$,
     phase shifts $\theta_{k,n} \in [0, 2\pi]$ (`PhaseShift`, `FeasiblePhaseShift`), and reflection
     amplitudes $\alpha_{k,n} \in (0, 1]$ (`AmplitudeCoeff`, `FeasibleAmplitude`, `unitAmplitude`)
     corresponding to Eqs. (1)–(3).
   - Equivalent single-round composite channel $h_l$ (`equivChannel`, `equivChannelWithAmp`),
     destination received signal $y_l = \sqrt{P} h_l x_l + z$ (`receivedSignal`,
     `receivedSignalWithAmp`, Eq. (4)), algebraic LoS/NLoS
     decomposition (`losMean`, `nlosComponent`, `equivChannel_eq_losMean_add_nlosComponent`), and
     channel power parameters $\Psi_{gLoS}(\boldsymbol{\theta})$ (`psiGLoS`, Eq. (9))
     and $\Psi_{gNLoS}$ (`psiGNLoS`, Eq. (10)).
   - Average SNR $\rho = P / \sigma^2$ (`avgSNR`), outage threshold $\psi = (2^R - 1)/\rho$
     (`outageThreshold`), Type-I HARQ accumulated mutual information (`mutualInfoTypeI`, Eq. (5)),
     and HARQ with chase combining (HARQ-CC) accumulated mutual information
     (`mutualInfoCC`, Eq. (6)).

2. **First-Principles Gaussian Channel Law and Exact Outage Analysis (Section III & Appendix A)**:
   - Measure-theoretic derivation (`hasEquivChannelLaw_equivChannel`,
     `iIndepFun_equivChannel_of_fading`) from independent standard complex Gaussian NLoS fading
     variables (`ProbabilityTheory.stdComplexGaussianMeasure`) on canonical single-round
     (`roundFadingMeasure`) and $L$-round (`multiRoundFadingMeasure`, `canonicalMultiRoundChannel`)
     product probability spaces, via 2D real multivariate Gaussian addition
     (`ProbabilityTheory.iIndepFun.hasLaw_sum_multivariateGaussian_zero`), to
     `TauCeti.Probability.noncentralChiSquaredMeasure`.
   - **Theorem 1 and Type-I HARQ Outage Probability** (Theorem 1, Eq. (8), and Eqs. (7) and (11)):
     exact single-round gain CDF (`channelGainCDF`,
     `HasEquivChannelLaw.measureReal_norm_sq_le`, `HasEquivChannelLaw.measureReal_norm_sq_lt`) and
     Type-I outage law (`outageProbTypeI`, `measureReal_mutualInfoTypeI_lt`,
     `measureReal_canonicalMultiRoundChannel_mutualInfoTypeI_lt`).
   - **Appendix A and Theorem 2 / HARQ-CC Outage Probability** (Appendix A, Eqs. (23)–(24),
     Theorem 2, Eq. (12), and Eq. (13)): series PDF via `Complex.hypergeometric0F1`
     (`normalizedTotalGainPDF`, `hasPDF_sum_norm_sq_div_psiGNLoS`,
     `normalizedTotalGainPDF_eq_hypergeometric0F1`), term-by-term
     Pochhammer integration via dominated convergence (`normalizedTotalGainCDF_eq_intervalIntegral_pdf`,
     `intervalIntegral_pochhammer_eq_tsum`, `normalizedTotalGainCDF_eq_tsum`), change of variables
     (`totalGainCDF_eq_normalizedTotalGainCDF`), exact unscaled and SNR-rescaled CDF laws
     (`measureReal_sum_norm_sq_le`, `measureReal_sum_mul_norm_sq_le`), and HARQ-CC outage law
     (`outageProbCC`, `measureReal_mutualInfoCC_lt`,
     `measureReal_canonicalMultiRoundChannel_mutualInfoCC_lt`).
   - Strict superiority of HARQ-CC over Type-I HARQ for $L \ge 2$ (`outageProbCC_le_outageProbTypeI`,
     `outageProbCC_lt_outageProbTypeI_of_two_le`) and strict SNR antitonicity
     (`strictAntiOn_outageProbTypeI_snr`, `strictAntiOn_outageProbCC_snr`).

3. **Asymptotic Diversity/Coding-Gain Analysis and Phase Optimization (Section IV)**:
   - Reusable lower incomplete gamma alternating power series (`Real.hasSum_lowerIncompleteGamma`,
     Gradshteyn–Ryzhik 8.351.1) and two-sided remainder bounds in
     `PaperLib/Analysis/SpecialFunctions/IncompleteGammaSeries.lean`.
   - Repaired multi-index product series expansion (`outageProbTypeI_eq_tsum_prod`,
     Eq. (14)), high-SNR asymptotic outage formulas (`asympOutageTypeI`,
     `asympOutageCC`, Eqs. (15)–(16)) with sharp
     $\mathcal{O}(\rho^{-(L+1)})$, $o(\rho^{-L})$, $\mathcal{O}(\rho^{-L})$, and exact ratio-limit
     theorems (`tendsto_outageProbTypeI_div_asympOutageTypeI`,
     `tendsto_outageProbCC_div_asympOutageCC`).
   - Asymptotic factorization (`asympOutageTypeI_eq_factorization`,
     `asympOutageCC_eq_factorization`, Eq. (17)), phase-shift impact factor
     (`phaseShiftImpactFactor`, Eq. (18)), modulation and coding gains
     (`codingGainTypeI`, `codingGainCC`, `codingGainTypeI_lt_codingGainCC`, Eqs. (20)–(21)),
     and log-log diversity order $d = L$ (Eq. (22),
     `tendsto_neg_log_outageProbTypeI_div_log`, `tendsto_neg_log_outageProbCC_div_log`).
   - Strict and non-strict antitonicity in $\Psi_{gLoS}(\boldsymbol{\theta})$ via noncentral
     chi-squared convolution (`outageProbCC_lt_of_psiGLoS_lt`, `outageProbTypeI_lt_of_psiGLoS_lt`,
     `asympOutageCC_lt_of_psiGLoS_lt`, `asympOutageTypeI_lt_of_psiGLoS_lt`), closed-form solution of
     Problem $\mathcal{P}$ (`maxPsiGLoS`, `optimalPhaseShift`, `feasiblePhaseShift_optimalPhaseShift`,
     `psiGLoS_optimalPhaseShift`, `isGreatest_psiGLoS`, `isLeast_outageProbCC`,
     `isLeast_outageProbTypeI`, Eq. (19)), converse alignment necessity
     (`losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS`), and shift invariance at
     $\kappa^{(s,d)} = 0$ (`psiGLoS_shift_invariant_of_kappaSD_zero`).

4. **Section V Numerical Benchmark, Empirical Plot Scope, and Formalization Notes**:
   - Concrete benchmark system `sec5BenchmarkNetwork`, `sec5BenchmarkPhaseShift`
     ($\boldsymbol{\theta}_k = (0, \pi/6, \pi/4, \pi/3)$), and `sec5BenchmarkFixedPhaseShift`
     ($\theta_{k,n} = \pi/3$), proving strict optimality (`sec5Benchmark_optimal_beats_benchmark`,
     `sec5Benchmark_optimal_beats_fixed`) and joint strict chain non-vacuity
     (`sec5Benchmark_strict_outage_chain`).
   - Monte-Carlo empirical simulations, numerical series-truncation choice ($i = 50$ at $10^{-3}$
     accuracy, lines 380–383), and plot curve inspections in Section V (Figs. 2–5, lines 367–401)
     are empirical/numerical validation notes in the preprint rather than deductive theorems.
   - All three quantitative discrepancies in the printed formulas (Eq. (12), Eq. (14), and Eq. (18))
     are both disproved on the printed statements and cleanly repaired with all downstream results
     verified; see `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section / Results | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A/B (Eqs. (1)–(6)) & Section III series definitions (Eqs. (8)–(13)) | `Papers/arxiv_2209_11501/Defs.lean` | `MultiRISNetwork`, `PhaseShift`, `FeasiblePhaseShift`, `AmplitudeCoeff`, `FeasibleAmplitude`, `unitAmplitude`, `channelSR`, `channelSD`, `channelRD`, `equivChannel`, `receivedSignal`, `losMean`, `nlosComponent`, `psiGLoS`, `psiGNLoS`, `avgSNR`, `outageThreshold`, `mutualInfoTypeI`, `mutualInfoCC`, `channelGainCDF`, `outageProbTypeI`, `totalGainCDF`, `outageProbCC`, `distPathLoss` |
| Section II decompositions, Section III CDF bridges, Section V benchmark | `Papers/arxiv_2209_11501/SystemModel.lean` | `equivChannel_eq_losMean_add_nlosComponent`, `psiGLoS_eq`, `psiGNLoS_pos`, `psiGNLoS_mono_N`, `mutualInfoTypeI_lt_iff`, `mutualInfoCC_lt_iff`, `mutualInfoTypeI_le_mutualInfoCC`, `totalGainCDF_eq_cdf_noncentralChiSquaredMeasure`, `channelGainCDF_eq_cdf_noncentralChiSquaredMeasure`, `strictMonoOn_channelGainCDF`, `strictMonoOn_totalGainCDF`, `sec5BenchmarkNetwork`, `sec5BenchmarkPhaseShift` |
| Section II–III Rician channel law & product probability spaces | `Papers/arxiv_2209_11501/GaussianChannel.lean` | `stdComplexGaussianMeasure_map_unit_mul`, `map_toLp_re_im_stdComplexGaussianMeasure`, `iIndepFun_block_comp`, `HasEquivChannelLaw`, `hasEquivChannelLaw_equivChannel_of_fading`, `hasLaw_sum_norm_sq_div_psiGNLoS`, `roundFadingMeasure`, `multiRoundFadingMeasure`, `canonicalMultiRoundChannel` |
| Section III & Appendix A (Theorem 1, Eq. (8), Eq. (11), Theorem 2, Eq. (12), Eq. (13), Appendix A Eqs. (23)–(24)) | `Papers/arxiv_2209_11501/OutageAnalysis.lean` | `HasEquivChannelLaw.measureReal_norm_sq_le`, `measureReal_mutualInfoTypeI_lt`, `normalizedTotalGainPDF`, `normalizedTotalGainPDF_eq_hypergeometric0F1`, `normalizedTotalGainCDF_eq_intervalIntegral_pdf`, `intervalIntegral_pochhammer_eq_tsum`, `totalGainCDF_eq_normalizedTotalGainCDF`, `measureReal_sum_norm_sq_le`, `measureReal_sum_mul_norm_sq_le`, `measureReal_mutualInfoCC_lt`, `outageProbCC_lt_outageProbTypeI_of_two_le`, `strictAntiOn_outageProbTypeI_snr`, `strictAntiOn_outageProbCC_snr` |
| Incomplete gamma alternating series (Gradshteyn–Ryzhik 8.351.1) | `PaperLib/Analysis/SpecialFunctions/IncompleteGammaSeries.lean` | `Real.hasSum_lowerIncompleteGamma`, `Real.regularizedGamma_le_rpow_div_Gamma_add_one`, `Real.rpow_div_Gamma_add_one_sub_regularizedGamma_le` |
| Section IV-A & IV-B2/3 (Eqs. (14)–(18) & Eqs. (20)–(22)) | `Papers/arxiv_2209_11501/Asymptotics.lean` | `outageProbTypeI_eq_tsum_prod`, `asympOutageTypeI`, `asympOutageCC`, `asympOutageTypeI_sub_isBigO_add_one`, `asympOutageCC_sub_isBigO_add_one`, `tendsto_outageProbTypeI_div_asympOutageTypeI`, `tendsto_outageProbCC_div_asympOutageCC`, `phaseShiftImpactFactor`, `codingGainTypeI`, `codingGainCC`, `codingGainTypeI_lt_codingGainCC`, `diversityOrderTypeI`, `diversityOrderCC`, `asympOutageTypeI_eq_factorization`, `asympOutageCC_eq_factorization`, `tendsto_neg_log_outageProbTypeI_div_log`, `tendsto_neg_log_outageProbCC_div_log` |
| Section IV-B1 phase optimization (Eq. (19)), Section V Fig. 5, Section VI | `Papers/arxiv_2209_11501/PhaseOptimization.lean` | `totalGainCDF_lt_of_psiGLoS_lt`, `outageProbCC_lt_of_psiGLoS_lt`, `outageProbTypeI_lt_of_psiGLoS_lt`, `maxPsiGLoS`, `optimalPhaseShift`, `feasiblePhaseShift_optimalPhaseShift`, `psiGLoS_optimalPhaseShift`, `isGreatest_psiGLoS`, `isLeast_outageProbCC`, `isLeast_outageProbTypeI`, `losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS`, `psiGLoS_shift_invariant_of_kappaSD_zero`, `complexLoSAlignmentNetwork`, `sec5BenchmarkFixedPhaseShift`, `sec5Benchmark_strict_outage_chain`, `sec5Benchmark_optimal_beats_benchmark`, `sec5Benchmark_optimal_beats_fixed` |
| Quantitative formalization notes counterexamples & non-vacuity | `Papers/arxiv_2209_11501/Errata.lean` | `measureReal_sum_mul_norm_sq_le_ne_totalGainCDF`, `printedSquaredLoSCDF`, `printedTypeIDioWithFactorial`, `printedTypeIDioWithFactorial_ne_outageProbTypeI`, `printedPhaseShiftImpactFactor`, `printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor`, `sec5Benchmark_sum_mul_norm_sq_le_ne_totalGainCDF`, `sec5Benchmark_printedTypeIDioWithFactorial_ne_outageProbTypeI`, `sec5Benchmark_printedPhaseShiftImpactFactor_ne`, `errataWitnessNetwork`, `errataSubunitLoSNetwork`, `errata_standing_hypotheses_nonvacuous` |
| Top-level paper entry point | `Papers/arxiv_2209_11501.lean` | Re-exports `Defs`, `SystemModel`, `GaussianChannel`, `OutageAnalysis`, `Asymptotics`, `PhaseOptimization`, and `Errata` |
