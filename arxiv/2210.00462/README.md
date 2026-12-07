# Improved Stein Variational Gradient Descent with Importance Weights (`arXiv:2210.00462v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lukang Sun and Peter Richtárik, *Improved Stein Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v3`).

## Source & Attribution

- **Title**: *Improved Stein Variational Gradient Descent with Importance Weights*
- **Author(s)**: Lukang Sun, Peter Richtárik
- **Copyright**: Copyright © 2022 Lukang Sun, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00462 (`arXiv:2210.00462v3`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are packaged strictly inside `namespace Papers.arxiv_2210_00462` across the 16 modules in `Papers/arxiv_2210_00462/` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Shared mathematical carriers**: Densities on $\mathbb{R}^d$ are represented on `EuclideanSpace ℝ (Fin d)` via Lebesgue-density measures `densityMeasure p`, bridged directly to `InformationTheory.klDiv`, `InformationTheory.renyiDiv`, `RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ`, `RadialBasis.gaussianKernel` / `Matrix.PosSemidef.rkhs`, `TauCeti.IsContinuityEquation`, `TauCeti.HasFiniteMoment`, and `Convexity.StdSimplex`.
- **Continuous-time dynamics** (`ContinuityPDE.lean`, `AppendixCalculus.lean`, `ContinuousFlow.lean`, `SteinInequalities.lean`): Formalizes the continuity-equation PDE bridge (Eq. (12)), Appendix A Wasserstein derivatives and Jensen nonnegativity, Theorem 1 (including Footnote 1 and the $\beta = -1/2$ rate $4/T$), Remark 1 ($\beta < -1$, $\beta = -1$, and $\lim_{\beta \to -1^-}$), Lemma 1, Theorem 2, Corollary 1, and an explicit non-equilibrium 1D Gaussian $1$-SVGD flow witness (`oneSVGD_noneq_witness`) for smooth positive densities under explicit integrability and dominated-differentiation hypotheses.
- **Discrete-time algorithm and population-limit analysis** (`MatrixLogDet.lean`, `RKHSBounds.lean`, `PopulationCalculus.lean`, `TruncatedSteinIBP.lean`, `DescentLemma.lean`, `AsymptoticBetaPos.lean`, `GaussianWitnesses.lean`, `GaussianRBF1D.lean`, `DiscreteWitnesses.lean`, `DiscreteErrata.lean`, `TermThreeErratum.lean`): Formalizes simplex invariance, positivity preservation, and the $\beta = 0$ SVGD reduction of Algorithm 1 and entropic mirror descent (Eq. (21)), together with the population-limit convergence analysis under Assumptions 1–5 (Proposition 1, Corollary 2, and repaired Lemma 2, Proposition 2, and Corollary 3), supported by joint 1D Gaussian RBF non-vacuity witnesses (`betaSVGDPop_neg_witness`, `betaSVGDPop_pos_witness`) and compiling counterexamples for every source discrepancy documented in [Formalization Notes](#formalization-notes).
- **Non-theorem source content**: The empirical experiments in Section 3.1 (Figure 1) and Appendix D (Figures 2–6), together with the informal motivation remark citing Liu & Lee (2017, Theorem 3.2) for $N \to \infty$ convergence of Stein importance weights, are outside the formalized theorems.

## Module Map

- `Papers/arxiv_2210_00462/Defs.lean`: Core differential/matrix operators, `densityMeasure`, `IsSmoothProbDensity`, Rényi/KL divergence bridges, `productRKHS`, `rkhsKernel`, `steinFisherInfo`, `betaSVGDFlow`, `SteinLogSobolev`, `SteinPoincare`, Stein kernel/matrix, mirror descent, Algorithm 1, population-limit map, and Assumptions 1–5.
- `Papers/arxiv_2210_00462/MatrixLogDet.lean`: $\|B\|_{op} \le \|B\|_F$, spatial IBP for Eq. (7), mirror-descent simplex invariance, Lemma 2 positive definiteness and lower/repaired upper log-determinant bounds, and Lemma 2 upper-bound counterexamples.
- `Papers/arxiv_2210_00462/ContinuityPDE.lean`: $C^1$ spatial IBP and bidirectional equivalence between `TauCeti.IsContinuityEquation` and the continuity PDE.
- `Papers/arxiv_2210_00462/RKHSBounds.lean`: Hilbert-norm identity $\sum_i \|s_i\|_{\mathcal{H}_0}^2 = I_{\mathrm{Stein}}(\rho \mid \pi)$ and global Lipschitz / Jacobian Frobenius bounds for $s$ and $g_n$.
- `Papers/arxiv_2210_00462/GaussianWitnesses.lean`: 1D Gaussian densities, Assumption 2 verification for `RadialBasis.gaussianKernel`, and 1D `SteinPoincare` / `SteinLogSobolev` witnesses via `steinPoincareKernel1D`.
- `Papers/arxiv_2210_00462/AppendixCalculus.lean`: Appendix A Wasserstein time-derivative formulas and Jensen nonnegativity for Rényi and KL divergences.
- `Papers/arxiv_2210_00462/PopulationCalculus.lean`: Rademacher Jacobian Frobenius bound on $g_n$, contraction homeomorphism $\phi_n = \mathrm{id} - \gamma g_n$, pushforward density, and Rényi change-of-variables identity.
- `Papers/arxiv_2210_00462/TruncatedSteinIBP.lean`: Locally Lipschitz spatial IBP, sign-repaired truncated Stein IBP (Eq. (40)), and dominated-convergence attainability of Assumption 4.
- `Papers/arxiv_2210_00462/ContinuousFlow.lean`: Theorem 1 (+ Footnote 1), $\beta = -1/2$ rate $4/T$, and Remark 1 ($\beta < -1$, $\beta = -1$, and $\beta \to -1^-$ limit).
- `Papers/arxiv_2210_00462/SteinInequalities.lean`: Lemma 1, Theorem 2, Corollary 1, and the explicit non-equilibrium 1D Gaussian $1$-SVGD continuity-equation witness.
- `Papers/arxiv_2210_00462/DescentLemma.lean`: Algorithm 1 simplex invariance and $\beta = 0$ SVGD reduction, truncation-cap identity and counterexample, $L$-smooth Taylor remainder bounds, Proposition 1, and Corollary 2.
- `Papers/arxiv_2210_00462/AsymptoticBetaPos.lean`: Elementary exponential remainder bound (`exp_sub_one_le_add_sq`), repaired Proposition 2, and repaired Corollary 3.
- `Papers/arxiv_2210_00462/GaussianRBF1D.lean`: Closed-form 1D Gaussian RBF identities, Assumption 5 and global $C_3$ estimates, and truncation-gap witness lemmas.
- `Papers/arxiv_2210_00462/DiscreteWitnesses.lean`: Joint non-vacuity witnesses `betaSVGDPop_neg_witness` (Proposition 1) and `betaSVGDPop_pos_witness` (repaired Proposition 2).
- `Papers/arxiv_2210_00462/DiscreteErrata.lean`: Compiling counterexamples `errata_descentlemma_beta_pos` (Eq. (25) for $\beta > 0$) and `errata_asymptotic_eq_and_missing_delta` (Eq. (53) equality and missing $-\delta$).
- `Papers/arxiv_2210_00462/TermThreeErratum.lean`: Compiling counterexample `errata_termthreemore_plus_gradV` for the reversed-sign integrand in Eq. (40).

## Formalized Results Summary

| Paper Item | Source Location | Main Lean Declaration(s) |
| :--- | :--- | :--- |
| Rényi & KL divergences (Definition 1) | `iclr2023_conference.tex:150-159` | `exp_mul_renyiDiv_densityMeasure`, `renyiDiv_densityMeasure_eq`, `klDiv_densityMeasure_eq`, `tendsto_renyiDiv_densityMeasure_nhds_one` |
| SVGD IBP & Stein Fisher info (Definition 2) | `iclr2023_conference.tex:176-202` | `kernelizedWassersteinGrad_eq_neg_integral`, `steinFisherInfo`, `norm_sq_bochner_sum_eq_steinFisherInfo` |
| Stein LSI (Definition 3 / Eq. (11)) & Stein Poincaré (Definition 5 / Eq. (16)) | `iclr2023_conference.tex:210-215, 284-290` | `SteinLogSobolev`, `SteinPoincare`, `steinLogSobolev_stdGaussian1D`, `steinPoincare_stdGaussian1D` |
| Continuity PDE (Eq. (12)) & $\beta$-SVGD flow (Definition 4 / Eq. (13)) | `iclr2023_conference.tex:222-234` | `isContinuityEquation_implies_pde`, `isContinuityEquation_of_pde`, `betaSVGDFlow`, `betaSVGDFlow_zero` |
| Theorem 1 (Eq. (14)), Footnote 1, $\beta = -1/2$ | `iclr2023_conference.tex:238-260, 529-560` | `hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow`, `betaSVGDFlow_steinFisher_rate`, `betaSVGDFlow_neg_half_rate` |
| Remark 1 ($\beta \le -1$) | `iclr2023_conference.tex:267-273, 561-579` | `betaSVGDFlow_subcrit_rate`, `betaSVGDFlow_neg_one_rate`, `tendsto_subcrit_rate_neg_one` |
| Lemma 1 | `iclr2023_conference.tex:292-294, 581-609` | `steinLogSobolev_imp_steinPoincare`, `steinPoincare_stdGaussian1D_half_of_logSobolev` |
| Theorem 2 (Eq. (17)) & Corollary 1 (Eq. (18)) | `iclr2023_conference.tex:298-314, 610-659` | `oneSVGD_renyiTwo_exp_decay`, `oneSVGD_renyiAlpha_exp_decay`, `oneSVGD_noneq_witness` |
| Mirror descent (Eq. (21)) & Algorithm 1 | `iclr2023_conference.tex:319-378` | `mirrorDescentStep_mem_stdSimplex`, `betaSVGDStates_mem_stdSimplex`, `betaSVGDAlgorithm_beta_zero`, `rpow_max_eq_min_rpow` |
| Assumptions 1–5 | `iclr2023_conference.tex:382-419` | `IsPotentialLSmooth`, `IsKernelBoundedDeriv`, `isKernelBoundedDeriv_gaussianKernel`, `HasUniformSteinFisherBound`, `HasTruncationApprox`, `exists_hasTruncationApprox_of_integrable`, `HasTruncatedWeightGradBound` |
| Proposition 1 (Eq. (25)) & Corollary 2 | `iclr2023_conference.tex:424-452, 660-837` | `betaSVGDPop_descent_lemma`, `betaSVGDPop_iter_complexity`, `betaSVGDPop_neg_witness` |
| Appendix A calculus & Jensen nonnegativity | `iclr2023_conference.tex:468-526` | `hasDerivAt_renyiDiv_continuityEq`, `hasDerivAt_klDiv_continuityEq`, `hasDerivAt_revKlDiv_continuityEq`, `renyiDiv_densityMeasure_nonneg_by_jensen`, `klDiv_densityMeasure_nonneg_by_jensen` |
| Repaired Proposition 2 (Eq. (53)) & Corollary 3 | `iclr2023_conference.tex:855-974` | `betaSVGDPop_asymptotic_beta_pos_repaired`, `betaSVGDPop_iter_complexity_beta_pos`, `betaSVGDPop_pos_witness` |
| Lemma 2 (lower & repaired upper bounds) | `iclr2023_conference.tex:976-1061` | `posDef_one_add_symmetric_part`, `log_abs_det_one_add_smul_ge`, `log_abs_det_one_add_smul_ge_of_le`, `log_abs_det_one_add_smul_le_repaired`, `log_abs_det_one_add_smul_le_of_le_five` |

## Formalization Notes

This section records the compiled mathematical statement discrepancies and analytic regularity clarifications identified while formalizing Lukang Sun and Peter Richtárik, *Improved Stein Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v3`, `iclr2023_conference.tex`), together with compiling Lean 4 counterexamples and repaired statements proved under standard Lean axioms.

### 1. Truncation Cap Formula for $\beta < 0$ (`iclr2023_conference.tex:377`)

- **Source text**: Line 377 writes
  $$\left(\frac{\pi}{\rho_n}\right)^{\beta}(x_n) \wedge M = \lim_{N \to \infty}\left(\max\left(N\omega_i, \tau\right)\right)^\beta \quad \text{and } M := \frac{1}{\tau^\beta}.$$
- **Discrepancy**: For $\beta < 0$ (the descent-lemma regime $\beta \in (-1, 0)$), $u \mapsto u^\beta$ is strictly decreasing on $(0, \infty)$, so $(\max(u, \tau))^\beta = \min(u^\beta, \tau^\beta)$. The truncation cap in the limit formula is therefore $M := \tau^\beta$, whereas $1/\tau^\beta = \tau^{-\beta}$ differs whenever $\tau \ne 1$ and $\beta \ne 0$.
- **Compiling counterexample**: `errata_truncation_cap_counterexample` in `DescentLemma.lean` evaluates $\tau = 1/4$, $u = 1/16$, $\beta = -1/2$, where $\tau^\beta = 2$, $(\max(u, \tau))^\beta = 2$, $1/\tau^\beta = 1/2$, and $\min(u^\beta, 1/\tau^\beta) = 1/2 \ne 2$.
- **Repaired statement**: `rpow_max_eq_min_rpow` in `DescentLemma.lean` establishes $(\max(u, \tau))^\beta = \min(u^\beta, \tau^\beta)$ for all $u > 0$, $\tau > 0$, and $\beta < 0$.

### 2. Claim that Eq. (25) Holds for $\beta > 0$ (`iclr2023_conference.tex:442`)

- **Source text**: Immediately after Proposition 1, line 442 states: *"When $\beta > 0$, we also have Eq. (25), however due to the sign change of $-\beta$, Eq. (25) can not guarantee $\mathrm{D}_{\beta+1}(\rho_{n+1}\mid\pi) < \mathrm{D}_{\beta+1}(\rho_n\mid\pi)$ anymore (for an asymptotic analysis, please refer to Appendix C)."*
- **Discrepancy**: Under $\beta > 0$ and small step size $\gamma > 0$, $e^{\beta D_{\beta+1}(\rho_n \mid \pi)}$ actually *decreases* at leading rate $-\beta(\beta+1)\gamma (I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta) < -\beta(\beta+1)\gamma(\frac{1}{2} I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta)$, so the lower bound Eq. (25) ($\ge -\beta(\beta+1)\gamma(\frac{1}{2} I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta)$) fails in general under the assumptions and step-size bounds (428)–(430) of Proposition 1.
- **Compiling counterexample**: `errata_descentlemma_beta_pos` in `DiscreteErrata.lean` constructs explicit parameters on `EuclideanSpace ℝ (Fin 1)` with Gaussian RBF kernel (`t = 1/2, B = 1`), potential $V(x) = x_0^2 / 2$ ($L = 1$), target $\pi = \mathcal{N}(0, 1)$, initial density $\rho = \mathcal{N}(1, 1)$, $\beta = 1$, $\delta = I_{\mathrm{Stein}}(\rho \mid \pi)/4$, and $\gamma > 0$ satisfying every hypothesis and step-size constraint (428)–(430) of Proposition 1 while strictly violating Eq. (25).
- **Repaired statement**: `betaSVGDPop_asymptotic_beta_pos_repaired` and `betaSVGDPop_iter_complexity_beta_pos` in `AsymptoticBetaPos.lean` establish the corrected `≤` upper bound for $\beta > 0$.

### 3. Sign Reversal in Terms I and III (`iclr2023_conference.tex:686-688, 739-750, 857, 878-888, 908-931`)

- **Source text**: In the proofs of Proposition 1 and Proposition 2, Term I is written as
  $$I = \log(\pi)(x) - \log(\pi)(\phi_n(x)) = V(x) - V(x - \gamma g_n(x)),$$
  producing $+\gamma \langle \nabla V(x), g_n(x)\rangle$ in lines 688–690, 722, 879–887, 908–920, and consequently
  $$III := \int \left(\frac{\rho_n}{\pi}\right)^\beta(x) \Bigl(\langle \nabla V(x), g_n(x)\rangle + \mathrm{div}(g_n(x))\Bigr)\, d\rho_n(x)$$
  in Eq. (40) (lines 739–750, 857, 930).
- **Discrepancy**: Because $\pi(x) = c e^{-V(x)}$, $\log \pi(x) - \log \pi(\phi_n(x)) = V(x - \gamma g_n(x)) - V(x)$, whose first-order Taylor term is $-\gamma \langle \nabla V(x), g_n(x)\rangle$. Likewise, spatial integration by parts on $\mathrm{div}(\rho_n (\rho_n/\pi)^\beta g_n)$ cancels $-\langle \nabla V(x), g_n(x)\rangle$, giving
  $$\int \left(\frac{\rho_n}{\pi}\right)^\beta(x) \Bigl(-\langle \nabla V(x), g_n(x)\rangle + \mathrm{div}(g_n(x))\Bigr)\, d\rho_n(x) = -(\beta+1) I_M \le -(\beta+1)(I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta).$$
  With the printed $+\langle \nabla V(x), g_n(x)\rangle$, the potential-gradient terms reinforce rather than cancel, violating the bound in Eq. (40).
- **Compiling counterexample**: `errata_termthreemore_plus_gradV` in `TermThreeErratum.lean` takes $\beta = -1/2$, $\rho = \mathcal{N}(10, 1)$, $\pi = \mathcal{N}(0, 1)$, $V(x) = x_0^2 / 2$, Gaussian RBF kernel (`t = 1/2`), $M = e^{25}$, $C_5 = 5 e^{25}$, and $\delta = I_{\mathrm{Stein}}(\rho \mid \pi) - I_M > 0$ satisfying all hypotheses of Proposition 1 (`0 < δ`, `2 * δ ≤ I_S`, `-(β + 1) * (I_S - δ) ≤ 0`, `-(β + 1) * I_M ≤ 0`), yet the printed wrong-sign integral exceeds `20`.
- **Repaired statements**: `potential_sub_taylor_le_of_lSmooth` and `le_potential_sub_taylor_of_lSmooth` (`DescentLemma.lean`), `truncated_stein_ibp` and `truncated_stein_ibp_le` (`TruncatedSteinIBP.lean`), and the $C_3$ condition in `betaSVGDPop_asymptotic_beta_pos_repaired` (`AsymptoticBetaPos.lean`) use the corrected sign $-\langle \nabla V(x), g_n(x)\rangle$.

### 4. Equality and Omitted Truncation Error $-\delta$ in Proposition 2 (Eq. (53), `iclr2023_conference.tex:864`)

- **Source text**: Proposition 2 (Eq. (53), `iclr2023_conference.tex:864`) prints an equality without the Assumption 4 truncation error $-\delta$:
  $$e^{\beta D_{\beta+1}(\rho_{n+1}\mid\pi)} - e^{\beta D_{\beta+1}(\rho_n\mid\pi)} = -\beta(\beta+1)\gamma \left(I_{\mathrm{Stein}}(\rho_n\mid\pi) - \mathcal{O}(\gamma) e^{\beta D_{\beta+1}(\rho_n\mid\pi)}\right),$$
  whereas the proof in lines 931 and 938 derives only `≤` and explicitly retains $-\delta$.
- **Discrepancy**: Even as an upper bound `≤`, the equality / zero-$\delta$ form in Eq. (53) fails whenever truncation introduces a positive gap $I_{\mathrm{Stein}}(\rho_n \mid \pi) - I_M > 0$ (which happens generically on finite $M$, including smooth 1D Gaussians).
- **Compiling counterexample**: `errata_asymptotic_eq_and_missing_delta` in `DiscreteErrata.lean` takes $\beta = 1$, $\rho = \mathcal{N}(1, 1)$, $\pi = \mathcal{N}(0, 1)$, Gaussian RBF kernel (`t = 1/2, B = 1`), $M = 1$, $C_5 = 1$, and $\delta = I_{\mathrm{Stein}}(\rho \mid \pi) - I_M \in (0, I_{\mathrm{Stein}})$, proving that for every proposed $\mathcal{O}(\gamma)$ constant $C_{\mathcal{O}} \in \mathbb{R}$ and all sufficiently small $\gamma > 0$, all assumptions of Proposition 2 hold while
  $$-\beta(\beta+1)\gamma\left(I_{\mathrm{Stein}}(\rho\mid\pi) - C_{\mathcal{O}}\gamma e^{\beta D_{\beta+1}(\rho\mid\pi)}\right) < e^{\beta D_{\beta+1}(\rho_{n+1}\mid\pi)} - e^{\beta D_{\beta+1}(\rho_n\mid\pi)},$$
  refuting Eq. (53) under both `=` and `≤`.
- **Repaired statements**: `betaSVGDPop_asymptotic_beta_pos_repaired` and `betaSVGDPop_iter_complexity_beta_pos` in `AsymptoticBetaPos.lean` prove the corrected `≤` inequality retaining $-\delta$ with explicit quadratic constant $K_0 = (K_2 + \beta(C_3 + 1)^2)/(\beta + 1)$.
- **Minor cross-reference and indexing notes**:
  - Corollary 3 (`iclr2023_conference.tex:943`) cites Proposition 1 in its statement before invoking Proposition 2 in its proof (`line 952`).
  - Both Corollary 2 (`lines 449, 825-835`) and Corollary 3 (`lines 946, 958-973`) sum $N+1$ iterations $i = 0, \dots, N$ while dividing by $N$ rather than $N+1$ in the telescoping bound; `betaSVGDPop_iter_complexity` and `betaSVGDPop_iter_complexity_beta_pos` formalize the sharp $(N : \mathbb{R}) + 1$ threshold (which also holds whenever $N \ge \dots$).

### 5. Reversed Sign of $+\frac{\epsilon^2}{2}\|B\|_F^2$ in Upper Bounds of Lemma 2 (`iclr2023_conference.tex:976-989`)

- **Source text**: Lemma 2 (`iclr2023_conference.tex:980-988`) states (also printing $\gamma$ for $\epsilon$ at line 977)
  $$\epsilon \mathrm{tr}(B) - \frac{\epsilon^2}{4}\left(\frac{9\|B\|_F^2}{1 - 3\epsilon\|B\|_F} + 2\|B\|_F^2\right) \le \log|\det(I + \epsilon B)| \le \epsilon \mathrm{tr}(B) - \frac{\epsilon^2}{4}\left(\frac{9\|B\|_F^2}{1 + 3\epsilon\|B\|_F} + 2\|B\|_F^2\right),$$
  and for $0 \le \epsilon \le \frac{1}{6\|B\|_F}$ concludes
  $$\epsilon \mathrm{tr}(B) - 5\epsilon^2 \|B\|_F^2 \le \log|\det(I + \epsilon B)| \le \epsilon \mathrm{tr}(B) - 2\epsilon^2 \|B\|_F^2.$$
- **Discrepancy**: With $A := B + B^\top + \epsilon B B^\top$, line 1031 uses $\frac{1}{2} \epsilon \mathrm{tr}(A) = \epsilon \mathrm{tr}(B) + \frac{\epsilon^2}{2} \|B\|_F^2$. In the lower bound this extra $+\frac{\epsilon^2}{2}\|B\|_F^2$ is nonnegative and can be dropped (or subtracted cleanly), whereas in the upper bound its sign is $+$, not $-$, and the Frobenius norm upper bound $\|A\|_F \le 3\|B\|_F$ cannot reverse a lower bound on $\|A\|_F^2$ inside $-\frac{\epsilon^2}{4}\frac{\|A\|_F^2}{1 + \epsilon \varrho(A)}$. Consequently both printed upper bounds fail on diagonal and skew-symmetric matrices. Using $\log(1 + \epsilon \mu_i) \le \epsilon \mu_i$ on $I + \epsilon A$ directly yields the sharp upper bound $\epsilon\mathrm{tr}(B) + \frac{\epsilon^2}{2}\|B\|_F^2$. (Also, line 977 requires $0 \le \epsilon < 1/(3\|B\|_F)$, since $\epsilon < 0$ violates $I + \epsilon A \succ 0$ or the $\mathrm{tr}(B)$ sign.)
- **Compiling counterexamples**: `errata_lem2_upper_scalar_counterexample` ($B = (1) \in \mathbb{R}^{1 \times 1}$, $\epsilon = 1/6$) and `errata_lem2_upper_skew_counterexample` ($B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, $\epsilon = 1/10$) in `MatrixLogDet.lean` refute both printed upper bounds.
- **Repaired statements**: `log_abs_det_one_add_smul_le_repaired` ($\le \epsilon\,\mathrm{tr}(B) + \frac{\epsilon^2}{2}\|B\|_F^2$) and `log_abs_det_one_add_smul_le_of_le_five` ($\le \epsilon\,\mathrm{tr}(B) + 5\epsilon^2\|B\|_F^2$) in `MatrixLogDet.lean`, alongside the verified lower bounds `log_abs_det_one_add_smul_ge` and `log_abs_det_one_add_smul_ge_of_le`.

### 6. Analytic Regularity and Integration-by-Parts Hypotheses (`ContinuousFlow.lean`, `SteinInequalities.lean`)

- **Context**: In the continuous-time analysis (Theorem 1, Remark 1, Theorem 2, Corollary 1, and Appendix A), the source manuscript treats densities $\rho_t, \pi$ as smooth positive probability densities allowing differentiation under the integral sign and spatial integration by parts on $\mathbb{R}^d$, as well as finite Rényi/KL divergences where required ($\beta > 0$ or $\beta \le -1$).
- **Formalization**: `ContinuousFlow.lean` (`hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow`, `hasDerivAt_klDiv_betaSVGDFlow`, `betaSVGDFlow_steinFisher_rate`, `betaSVGDFlow_neg_half_rate`, `hasDerivAt_subcrit_betaSVGDFlow`, `betaSVGDFlow_subcrit_rate`, `betaSVGDFlow_neg_one_rate`) and `SteinInequalities.lean` (`oneSVGD_renyiTwo_exp_decay`, `oneSVGD_renyiAlpha_exp_decay`) make these standard hypotheses explicit (`IsSmoothProbDensity`, joint `ContDiffOn ℝ 1`, locally uniform integrable derivative domination, spatial divergence/vector-field integrability, and `L¹` / product-integrability of `logRatioGrad` and the Stein Fisher kernel). Note also that `betaSVGDFlow_steinFisher_rate` and `betaSVGDFlow_neg_half_rate` prove the Footnote 1, $\beta > 0$, $\beta = 0$, and $\beta \in (-1, 0)$ bounds without assuming nonnegativity of `steinFisherInfo k (ρ t) π` for general kernels $k$. All continuous-time regularity and continuity-equation hypotheses are jointly instantiated on a non-equilibrium 1D Gaussian $1$-SVGD flow by `oneSVGD_noneq_witness` (`SteinInequalities.lean`).
