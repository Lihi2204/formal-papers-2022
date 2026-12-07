# Finite-Blocklength RIS-Aided Transmit Beamforming (`arXiv:2207.11444v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four typographical discrepancies in the compiled source `TVT_final_21_07_22.tex` (`arXiv:2207.11444v1`) encountered during formalization. Each item below is verified with an explicit compiling counterexample on a genuine `RisSystem` instance in [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean).

1. **Squared transpose-conjugate channel expression (`TVT_final_21_07_22.tex:469`)**:
   - **Printed formula**: The lower bound on $\alpha_{b,k}^{(\kappa)}(\mathbf{w}) / \beta_{b,k}^{(\kappa)}(\mathbf{w})$ writes $\Re\{(\mathbf{w}_j^{(\kappa)})^H [(\mathcal{H}_k^{(\kappa)})^H]^2 \mathbf{w}_j\}$ in the numerator. Since $\mathcal{H}_k^{(\kappa)} \in \mathbb{C}^{1 \times M}$, $(\mathcal{H}_k^{(\kappa)})^H \in \mathbb{C}^{M \times 1}$ cannot be squared as a matrix, and replacing $\overline{\mathcal{H}_k(m)} \mathcal{H}_k(m')$ with $\overline{\mathcal{H}_k(m)}\,\overline{\mathcal{H}_k(m')}$ makes the quadratic form complex/indefinite rather than non-negative.
   - **Formalization**: The mathematically valid factor matching equation `(17)` and the subsequent linear coefficient $\mathbf{b}_{k,j}^{(\kappa)}$ at line 481 is $(\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)}$ (giving $\Re\{\langle (\mathcal{H}_k^{(\kappa)})^H \mathcal{H}_k^{(\kappa)} \mathbf{w}_j^{(\kappa)}, \mathbf{w}_j \rangle\}$).
   - **Formalized disproof**: `erratum_469_Hconj_sq_counterexample` in [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean).

2. **Missing dispersion scaling factor $a$ in $a_{k,2}^{(\kappa)}$ and $\tilde{a}_{k,2}^{(\kappa)}$ (`TVT_final_21_07_22.tex:479, 561`)**:
   - **Printed formula**: In the definitions of $a_{k,2}^{(\kappa)}$ (equation `(18)`, line 479) and $\tilde{a}_{k,2}^{(\kappa)}$ (equation `(27)`, line 561), the second additive term reads
     $$\sigma \frac{\alpha}{\beta \sqrt{\upsilon}} \left(\frac{-2}{\alpha} + \frac{1}{\beta}\right)$$
     omitting the dispersion factor $a$ multiplying the entire inequality $a \sqrt{\upsilon} \le \cdots$.
   - **Formalization**: Multiply the $\sigma$ term by $a$ (`bfCoeffA2` in [Beamforming.lean](Papers/arxiv_2207_11444/Beamforming.lean) and `risCoeffA2` in [PhaseShift.lean](Papers/arxiv_2207_11444/PhaseShift.lean)), restoring exact equality at $(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)})$ and global validity for all $a \ge 0$ (without factor $a$, tightness at $(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)})$ fails whenever $a \ne 1$, and the upper bound $a\sqrt{\upsilon} \le \text{RHS}$ is violated whenever $0 < a < 1$ and $\alpha/\beta < 1/2$).
   - **Formalized disproof**: `erratum_479_561_missing_a_counterexample` in [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean).

3. **Stray outer $\sum_{j=1}^K$ in quadratic term of `(27)` (`TVT_final_21_07_22.tex:558`)**:
   - **Printed formula**: Equation `(27)` (line 558) prints
     $$\tilde{c}_{k,2}^{(\kappa)} \sum_{j=1}^K (e^{\jmath \boldsymbol{\theta}})^H \Psi_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}}$$
     even though $\Psi_{p,k}^{(\kappa)}$ already sums over $j = 1, \dots, K$ (equation `(26)`, lines 550–552). Keeping the outer $\sum_{j=1}^K$ scales the quadratic term by $K$, breaking tightness at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$ whenever $K \ge 2$ and $a > 0$, and contradicts line 572 where $\tilde{c}_k^{(\kappa)} = \tilde{c}_{k,1}^{(\kappa)} + \tilde{c}_{k,2}^{(\kappa)}$ multiplies a single $(e^{\jmath \boldsymbol{\theta}})^H \Psi_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}}$.
   - **Formalization**: Omit the outer $\sum_{j=1}^K$ in `(27)` (using user-indexed `risPsiSingle sys wko k` directly, matching line 572 and `a_mul_sqrt_dispersion_le_risQuadUpper` in [PhaseShift.lean](Papers/arxiv_2207_11444/PhaseShift.lean)).
   - **Formalized disproof**: `erratum_558_stray_sum_counterexample` in [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean).

4. **Sign discrepancy on $(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ in $\hat{f}_p^{(\kappa)}$ (`TVT_final_21_07_22.tex:591`)**:
   - **Printed formula**: Equation `(30)` (line 591) defines $\hat{f}_p^{(\kappa)}(\boldsymbol{\theta})$ with trailing constant terms
     $$-(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}^{(\kappa)}} - 2 \lambda_{\max}(\hat{\Psi}_p^{(\kappa)}) N.$$
     Expanding $\lambda_{\max}(\hat{\Psi}_p^{(\kappa)}) \|e^{\jmath \boldsymbol{\theta}} - e^{\jmath \boldsymbol{\theta}^{(\kappa)}}\|^2 \ge (e^{\jmath \boldsymbol{\theta}} - e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} (e^{\jmath \boldsymbol{\theta}} - e^{\jmath \boldsymbol{\theta}^{(\kappa)}})$ actually rearranges to
     $$-(e^{\jmath \boldsymbol{\theta}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}} \ge -2 \Re\bigl((e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}}\bigr) + (e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}^{(\kappa)}} - 2\lambda_{\max}(\hat{\Psi}_p^{(\kappa)}) N + 2\lambda_{\max}(\hat{\Psi}_p^{(\kappa)}) \Re\bigl((e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H e^{\jmath \boldsymbol{\theta}}\bigr).$$
     With the minus sign printed at line 591, $\hat{f}_p^{(\kappa)}(\boldsymbol{\theta}^{(\kappa)})$ differs from the RHS of `(29)` by $-2 (e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}^{(\kappa)}} < 0$, contradicting $\hat{f}_p^{(\kappa)}(\boldsymbol{\theta}^{(\kappa)}) = \hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa)})$ claimed at line 604.
   - **Formalization**: Change the sign before $(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)} e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ from `-` to `+` (`risLinearSurrogate` in [PhaseShift.lean](Papers/arxiv_2207_11444/PhaseShift.lean), verified by `risQuad_ge_risLinear` and `risQuad_eq_risLinear_self`).
   - **Formalized disproof**: `erratum_591_sign_counterexample` in [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean).

## Source & Attribution

- **Title**: *Finite-Blocklength RIS-Aided Transmit Beamforming*
- **Author(s)**: M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, L. Hanzo
- **Copyright**: Copyright © 2022 M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, L. Hanzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11444 (`arXiv:2207.11444v1`); IEEE Transactions on Vehicular Technology, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the mathematical model, minorization inequalities, closed-form updates, and ascent derivations in Section II** of `TVT_final_21_07_22.tex` (up to `\end{document}` at line 739), proved completely with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section III contains Monte Carlo simulation setup and numerical figures (`AMoverM.eps`, `PGSminmaxoverM.eps`, `VarianceoverM.eps`, `GMoverM.eps`, `GMPowerPGS.eps`, `GMPGStime.eps`, `MinMaxtime.eps`) rather than formal mathematical propositions.

All declarations live in `namespace Papers.arxiv_2207_11444` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℂ (Fin _)`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.IsHermitian`, `IsHermitian.maxEigenvalue`, `Real.log`, `Real.sqrt`, `Real.geom_mean_le_arith_mean`).

Note on Algorithm 1 and GM-rate ascent: Section II-A and II-B rigorously prove alternating strict ascent for the adaptive weighted-sum surrogate $\hat{f}^{(\kappa)}(\mathbf{w}, \boldsymbol{\theta}) = \sum_{k=1}^K \gamma_k^{(\kappa)} \hat{r}_k(\mathbf{w}, \boldsymbol{\theta})$ (equations `(11)` and `(23)`). Section II-C cites [Yuetal21twc] to treat each weighted-sum ascent step as generating an improved feasible point for the geometric-mean objective $\hat{f}(\mathbf{w}, \boldsymbol{\theta}) = (\prod_{k=1}^K \hat{r}_k)^{1/K}$ (`(7a)`). We formalize both the unconditional alternating weighted-sum ascent (`algStep_weightedSum_nondecreasing`, `algStep_weightedSum_strict_ascent`) and exact sufficient conditions for GM-rate ascent (`gmRate_ge_of_harmSum_le`, `gmRate_lt_of_harmSum_lt`, `gmRate_lt_of_forall_le_exists_lt`, via the harmonic-ratio weighted AM-GM bound).

## Module Map

- [Papers/arxiv_2207_11444.lean](Papers/arxiv_2207_11444/) — root export module.
- [Defs.lean](Papers/arxiv_2207_11444/Defs.lean) — Section II (`(1)`–`(10)`): unit-modulus RIS vector `phaseVec`, cascaded channel decomposition `cascadedChannel_eq_sum`, interference/total-power denominators `interferenceNoise` and `totalPowerNoise`, effective SINR `sinr`, LBL rate `lblRate`, channel dispersion `dispersion` (`dispersion_eq_two_mul_one_sub_div`), FBL rate `fblRate`, GM-rate objectives `gmRate` and `lblGmRate`, transmit power feasibility `IsBeamformerFeasible` / `IsFeasiblePoint`, adaptive weights `iterWeight`, and weighted-sum objective `weightedSumFblRate`.
- [Beamforming.lean](Papers/arxiv_2207_11444/Beamforming.lean) — Section II-A (`(11)`–`(22)`): elementary square-root (`sqrt_le_half_sqrt_mul_one_add_div`), concave logarithmic (`log_one_add_normSq_div_ge`), and fractional quadratic (`normSq_div_add_ge`) minorizations; beamforming surrogate `bfSurrogateObj`, global lower-bound and tightness (`(19)`–`(21)`) (`weightedSumFblRate_ge_bfSurrogate`, `weightedSumFblRate_eq_bfSurrogate_self`); PSD/PD properties `bfMatrixPsi_posSemidef` and `bfMatrixPsi_add_smul_one_posDef`; KKT closed-form ridge solution `bfUpdate` / `bfSurrogate_le_bfRidgeVec`; continuity and intermediate-value existence of the bisection multiplier `exists_bisection_multiplier`; and monotonicity/strict ascent `beamforming_step_nondecreasing` / `beamforming_step_strict_ascent`.
- [PhaseShift.lean](Papers/arxiv_2207_11444/PhaseShift.lean) — Sections II-B and II-C (`(23)`–`(32)`, Algorithm 1): per-user RIS Gram matrix `risPsiSingle`, quadratic trigonometric surrogate `risQuadObj` (`weightedSumFblRate_ge_risQuad`, `weightedSumFblRate_eq_risQuad_self`), spectral majorization `(30)` using `IsHermitian.maxEigenvalue` (`risQuad_ge_risLinear`, `risQuad_eq_risLinear_self`), closed-form angle update `phaseUpdate` (`risLinear_le_phaseUpdate`, `risLinear_lt_phaseUpdate_of_ne`), phase-step monotonicity/strict ascent (`phase_step_nondecreasing`, `phase_step_strict_ascent`), Algorithm 1 step `algStep` and stopping condition `algStopCondition`, combined weighted-sum ascent (`algStep_weightedSum_nondecreasing`, `algStep_weightedSum_strict_ascent`), and harmonic-ratio GM-rate ascent (`gmRate_ge_of_harmSum_le`, `gmRate_lt_of_harmSum_lt`, `gmRate_lt_of_forall_le_exists_lt`).
- [ErrataVerification.lean](Papers/arxiv_2207_11444/ErrataVerification.lean) — explicit `RisSystem` counterexamples for the four source discrepancies documented in `## Formalization Notes` and a concrete `K = 2, M = 2, N = 2` joint non-vacuity theorem (`nonvacuity_system_witness`).
- `## Formalization Notes` — source formula discrepancies in `arXiv:2207.11444v1` and exact repairs.
