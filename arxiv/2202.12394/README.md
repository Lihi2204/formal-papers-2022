# Evaluation of the Gauss Integral (`arXiv:2202.12394v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dmitri Martila and Stefan Groote**, *Evaluation of the Gauss integral*, `arXiv:2202.12394v2` (*Stats* 2022, 5(2), 538–545, DOI: `10.3390/stats5020032`).

## Source & Attribution

- **Title**: *Evaluation of the Gauss integral*
- **Author(s)**: Dmitri Martila, Stefan Groote
- **Copyright**: Copyright © 2022 Dmitri Martila, Stefan Groote (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12394 (`arXiv:2202.12394v2`); DOI: https://doi.org/10.3390/stats5020032; Stats 2022, 5(2), 538-545
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, geometric constructions, algebraic and analytic identities, inequalities, convergence theorems, and Taylor series representations in Sections 1–7 and Appendix A of `arXiv:2202.12394v2` (compiled `gauss.tex`, lines 1–516, including Figures 1(A), 1(B), and 2) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- Non-mathematical / empirical remarks in the paper—Section 1 processing-speed timings (`"34 times faster"`, `gauss.tex` lines 65–67), graphical curve-fitting narratives (`gauss.tex` lines 222, 313, 318), and individual rounded decimal table entries in Tables 1–2 at $t_0 = 1.0668$ (`gauss.tex` lines 396–421)—are not treated as exact mathematical theorems; the exact structural uniform $O(1/N)$ convergence rates governing Tables 1–2 (`tendsto_upperBoundaryDelta_binary_atTop`, `tendsto_upperBoundaryDelta_ternary_atTop`, `extremalUpper_sub_extremalLower_le_div_three_sqrt_three`) are proved unconditionally.
- The 2-exponential uniform residual bound (`gauss.tex` Eq. (12) / Section 4, `< 0.00024`) holds for $t \ge 0$ (`abs_gaussProb_sub_gaussApprox2_lt`), since $P(t)$ is odd ($P(-t) = -P(t)$) whereas the non-negative square-root approximant is even.

## Canonical Carriers

- `ProbabilityTheory.gaussianPDFReal 0 1` and `ProbabilityTheory.gaussianReal 0 1` (`Mathlib.Probability.Distributions.Gaussian.Real`)
- `ProbabilityTheory.gaussianQ` and `ProbabilityTheory.millsRatio` (`PaperLib.Probability.GaussianTail.MillsRatio`)
- `ProbabilityTheory.gaussianQ_lt_szarekWerner` (`PaperLib.Probability.GaussianTail.SzarekWerner`)
- `TauCeti.Real.erf` and `TauCeti.Real.erfc` (`TauCeti.Analysis.SpecialFunctions.Erf`)
- `Real.expNegTaylorPoly` (`PaperLib.Probability.GaussianTail.TaylorBounds`)
- `polarCoord` (`Mathlib.Analysis.SpecialFunctions.PolarCoord`)
- `ordinaryHypergeometric` (`₂F₁`, `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`)

## Module Map

| Module | Paper Section(s) | Main Results Formalized |
| :--- | :--- | :--- |
| `Papers/arxiv-2202.12394/Defs.lean` | Sections 2–6, Appendix A | Standard normal density $\rho(x)$, bounded Gauss integral $P(t)$ and bridges to `gaussianReal 0 1`, `gaussianQ`, and `TauCeti.Real.erf`, planar density $\rho_2$, squares, disks, $I(R)$, effective width $k(t)$, Pólya and Shenton bounds, $N$-exponential approximations, node residual $Q(t)$, planar rotations, inner/outer octagons and ternary 12-gons (with effective widths), uniform partition boundaries $k_n^{\min}(N)$ and $k_n^{\max}(N)$, extremal sums, secant moments $c_n$, series $S_N(t)$, and general $N$-square order-statistic regions/widths. |
| `Papers/arxiv-2202.12394/BasicConcepts.lean` | Section 2 | Fubini factorization $P^2(t) = \int_{[-t,t]^2}\rho_2$, polar disk integral $\int_{D(R)}\rho_2 = 1 - e^{-R^2/2}$ via `polarCoord`, disk-square inclusions (Fig. 1(A)), effective width bounds $1 < k(t) < \sqrt{4/\pi} < \sqrt{2}$, Pólya inequalities $P_m(t) < P(t) < P_M(t) < I(\sqrt{2}\,t)$, Shenton (1954) bounds (for $t > -1$ and $t \ge 0$), and Shenton vs. Pólya gap comparison. |
| `Papers/arxiv-2202.12394/LeadingOrderBounds.lean` | Sections 2 & 3 | Analytic Pólya gap bound $P_M(t) - P_m(t) < 0.06$, general $N$-exponential bracketing $P_m(t) \le P(k_1,\dots,k_N,t) \le I(\sqrt{2}\,t)$, parameter intervals for $N = 1, 2, 3$, and point counterexamples to the rounded Section 2–3 thresholds `< 0.006`, `< 0.0033`, and `< 0.00003`. |
| `Papers/arxiv-2202.12394/PolyaOptimum.lean` | Section 2 | Calculus analysis of the Pólya gap $G(t) = P_M(t) - P_m(t)$: exact derivatives, strict unimodality on $[0, \infty)$, unique global maximizer $t^* \in (1.0667, 1.0669)$ with $t_0 = 1.0668 < t^*$, certified enclosures $0.059210 < G(t_0) < 0.059211$ and $0.05921 < G(t^*) < 0.05922$, sharp bound $G(t) < 0.05922$, and refutation of the 4-decimal threshold `0.0592`. |
| `Papers/arxiv-2202.12394/ApproximationsGrid.lean` | Sections 3 & 4 | Verified fixed-point natural-number Taylor evaluator (`eq14ExpNegBounds`, `eq14ProbBounds`, soundness) and certified 171-interval partition cover (`eq14CheckWit`, `exists_eq14Wit_mem_Icc`) over $[2\cdot 10^{-4}, 4]$. |
| `Papers/arxiv-2202.12394/Approximations.lean` | Sections 3–5 & Appendix A | Uniform bound $|P(t) - P(1.01, 1.23345, t)| < 0.00024$ for all $t \ge 0$ (`abs_gaussProb_sub_gaussApprox2_lt`), together with point counterexamples to the rounded half-step (`0.000015`), $N = 4$ (`0.00001`), and small-$N$ $|\Delta_N(2, 1)| < 0.045$ bounds. |
| `Papers/arxiv-2202.12394/OctagonProcedure.lean` | Section 4 | Rotational invariance $\int_{R_\theta([-t,t]^2)}\rho_2 = P^2(t)$, octagon inclusion-exclusion $\Omega(t) = 2P^2(t) - \omega(t)$, exact $\cos^2(\pi/8) = (2+\sqrt{2})/4$, disk-octagon inclusions (Fig. 1(B)), strict integral inequalities, and unconditional canonical octagon widths $P(t) = P(k_1(t), k_2(t), t)$ with $1 < k_1(t) < 1/\cos(\pi/8) < k_2(t) < \sqrt{2}$. |
| `Papers/arxiv-2202.12394/IterativeConstructionBase.lean` | Section 5 | Half-step 3-parameter averaging and $N = 4$ degeneration, uniform partition monotonicity and $N = 2, 4$ angle identities, exact elimination of the node system $Q(1) = Q(\sqrt{2}) = Q(2) = 0$ with spurious $\tilde{k}_3 < 1$ branch rejection and IVT root existence, and shared polar helpers. |
| `Papers/arxiv-2202.12394/TernaryProcedure.lean` | Section 6 | Ternary 12-gon construction ($N = 3^p$, Fig. 2), exact $k_2^{\max}(3) = 2/\sqrt{3}$, rotation recurrence $\alpha_p = \pi/(2 \cdot 3^p)$, inclusion-exclusion $A_3 + A_2 + A_1 = 3P^2(t)$, disk inclusions, strict integral inequalities, and unconditional canonical ternary widths $k_1(t), k_2(t), k_3(t)$. |
| `Papers/arxiv-2202.12394/IteratedSquares.lean` | Sections 5 & 6 | Unconditional general $N$-square ($N \ge 1$) order-statistic regions `iteratedSquareRegion N n t`, disk inclusions $D(t \cdot k_n^{\min}(N)) \subseteq R_{N,n}(t) \subseteq D(t \cdot k_n^{\max}(N))$, sum identity $\sum_{n=1}^N \mathbb{P}(R_{N,n}(t)) = N P^2(t)$, and unconditional widths $k_{N,n}(t) \in (k_n^{\min}(N), k_n^{\max}(N))$ specialized to $N = 2^p, 3^p$. |
| `Papers/arxiv-2202.12394/HalfStepGeometry.lean` | Section 5 | Geometric half-step 16-gons `halfStepInner16Gon` and `halfStepOuter16Gon`, exact `iteratedSquareRegion` correspondences for $N = 2, 3, 4$, $\pi/8$ rotational invariance and half-step width bounds (`halfStepGeometricWidths_bounds`), and literal $\pi/16$ disk-inclusion counterexamples. |
| `Papers/arxiv-2202.12394/Convergence.lean` | Appendix A | Continuum polar representation $P^2(t) = 1 - \frac{4}{\pi}\int_0^{\pi/4} e^{-t^2/(2\cos^2\phi)}\,d\phi$, backstep pairwise degeneration, Riemann-sum extremal bracketing, telescoping $P_M^2 - P_m^2 = H(t)/N$, Appendix A inequality counterexamples + sharp uniform $O(1/N)$ bound $P_M(N,t) - P_m(N,t) \le \frac{1}{3\sqrt{3}\,N}$, and $N \to \infty$ convergence. |
| `Papers/arxiv-2202.12394/ContinuumSeries.lean` | Appendix A | Secant moments $c_n = \sum_{k=0}^{n-1}\frac{1}{2k+1}\binom{n-1}{k} = {}_2F_1(1/2, 1-n; 3/2; -1)$, integral formula for $S_N(t)$, strict Taylor truncation bound $|P^2(t) - S_N(t)| < t^{2N}/(N!N)$ ($N \ge 1, t \ne 0$), and convergence $S_N(t) \to P^2(t)$. |
| `Papers/arxiv-2202.12394.lean` | Umbrella | Re-exports all 13 modules of `Papers.arxiv_2202_12394`. |

## Formalization Notes

During formalization of `arXiv:2202.12394v2` (`gauss.tex`), several minor typographical slips and rounded numerical thresholds in the source text were found not to hold literally; each is proved false in Lean 4 under standard axioms alongside the sharp or corrected result:

1. **Appendix A denominator inversion & `< 0.09 / N` bound (`gauss.tex:441–444`, compiled Eq. (33))**:
   - The source text applies $P(t) > P_{\min}(t) = \sqrt{1 - e^{-t^2/2}}$ to $P_M(t) - P_m(t) \approx H(t)/(2P(t)N)$ and writes $P_M(t) - P_m(t) < \frac{1}{2N}H(t)\sqrt{1 - e^{-t^2/2}} < \frac{0.09}{N}$ (with $\sqrt{1 - e^{-t^2/2}}$ in the numerator rather than the denominator).
   - Because $0 < \sqrt{1 - e^{-t^2/2}} < 1$ and $P_m(N, t) + P_M(N, t) < 2$, the literal first inequality reverses for every $N \ge 1$ and $t \ne 0$ (`Papers.arxiv_2202_12394.div_two_mul_extremalDiffH_lt_extremalUpper_sub_extremalLower`, `Papers.arxiv_2202_12394.not_extremalUpper_sub_extremalLower_lt_mul_lowerBoundPm`). Moreover, the `< 0.09/N` bound fails at $t = 1$ for every $N \ge 1$ (`Papers.arxiv_2202_12394.not_extremalUpper_sub_extremalLower_lt_pointZeroNine_div`), and the middle expression itself exceeds $0.09/N$ at $e^{-t^2/2} = 2/5$ (`Papers.arxiv_2202_12394.not_mul_lowerBoundPm_lt_pointZeroNine_div`).
   - **Sharp repair (`Convergence.lean`)**: Placing $\sqrt{1 - e^{-t^2/2}}$ in the denominator yields `Papers.arxiv_2202_12394.extremalUpper_sub_extremalLower_le_div_lowerBoundPm` ($P_M(N, t) - P_m(N, t) \le \frac{H(t)}{2N\sqrt{1-e^{-t^2/2}}} = \frac{e^{-t^2/2}\sqrt{1-e^{-t^2/2}}}{2N}$), `Papers.arxiv_2202_12394.extremalDiffH_mul_lowerBoundPm_le` verifies the auxiliary bound at line 444, and `Papers.arxiv_2202_12394.extremalUpper_sub_extremalLower_le_div_three_sqrt_three` establishes the sharp uniform bound $P_M(N, t) - P_m(N, t) \le \frac{1}{3\sqrt{3}\,N}$ (attained at $e^{-t^2/2} = 2/3$, `Papers.arxiv_2202_12394.exists_extremalDiffH_div_lowerBoundPm_eq_sharp`).

2. **Pólya gap 4-decimal rounding `0.0592` (`gauss.tex:130, 142`)**:
   - The source gives `0.0592` as the maximum of $G(t) = P_M(t) - P_m(t)$ at $t_0 = 1.0668$ and writes $P_M(t) - P_m(t) < 0.0592$.
   - In fact $G(t_0) \in (0.059210, 0.059211)$ and the unique global maximizer $t^*$ lies in $(1.0667, 1.0669)$ with $t_0 < t^*$ (`Papers.arxiv_2202_12394.not_polyaGap_le_pointZeroFiveNineTwo`, `Papers.arxiv_2202_12394.not_forall_upperBoundPM_sub_lowerBoundPm_lt_pointZeroFiveNineTwo`).
   - **Sharp repair (`PolyaOptimum.lean`)**: `Papers.arxiv_2202_12394.existsUnique_polyaGap_maximizer`, `Papers.arxiv_2202_12394.polyaGap_benchmarkT0_bounds`, and `Papers.arxiv_2202_12394.upperBoundPM_sub_lowerBoundPm_lt_pointZeroFiveNineTwoTwo` ($G(t) < 0.05922$ for all $t$).

3. **Half-step octagon rotation angle `π/16` vs. `π/8` (`gauss.tex:234`)**:
   - `gauss.tex` line 234 describes rotating the octagon by $\pi/16$ (the half-angle entering $\cos(3\pi/16)$) rather than $\pi/8$ (the angle between consecutive $N=4$ squares at $0, \pi/8, \pi/4, 3\pi/8$).
   - Pointwise disk inclusions fail literally under rotation by $\pi/16$ (`Papers.arxiv_2202_12394.not_outerOctagon_inter_rotPiDiv16_subset_disk`, `Papers.arxiv_2202_12394.not_disk_subset_outerOctagon_union_rotPiDiv16`), whereas rotating `outerOctagon t` by $\pi/8$ yields the exact `iteratedSquareRegion 4 3 t` and `iteratedSquareRegion 4 4 t` inclusions, probability identity, and half-step width bounds (`Papers.arxiv_2202_12394.halfStepGeometric_prob_identity`, `Papers.arxiv_2202_12394.gaussProb_eq_gaussApproxHalfStep_geometric`, `Papers.arxiv_2202_12394.halfStepGeometricWidths_bounds`).

4. **Node-equation branch inequality typo (`gauss.tex:316`)**:
   - Line 316 states that the spurious branch $k_3 = \tilde{k}_3(k_4)$ satisfies "$k_4 < 1$ only"; the intended condition is $\tilde{k}_3(k_4) < 1$, proved for $k_4 \in [1.310, 1.315]$ in `Papers.arxiv_2202_12394.nodeEquation_branches_and_spurious_rejection` (`IterativeConstructionBase.lean`).

5. **Small-$N$ boundary discrepancy $|\Delta_p(N, 1)| < 0.09/N$ (`gauss.tex:423–424`)**:
   - At $N = 2$ and $t = 1$, $\Delta_2(2, 1) \approx 0.0506 > 0.045 = 0.09/2$ (`Papers.arxiv_2202_12394.not_abs_upperBoundaryDelta_two_one_lt` in `Approximations.lean`), even though the large-$N$ asymptotic limit $H(1)/(4P(1)) \approx 0.0874 < 0.09$. Repaired uniformly by `Papers.arxiv_2202_12394.upperBoundaryDelta_le_div_three_sqrt_three` ($0 \le \Delta_N(N, t) \le \frac{1}{3\sqrt{3}\,N}$).

6. **Rounded numerical residual thresholds in Sections 2–5**:
   - Five rounded numerical error claims slightly underestimate peak pointwise residuals and are disproved explicitly at witness points:
     - `gauss.tex:143–144` (`|P(t) - P_M(t)| < 0.006`): disproved at $t = 1.65$ (`Papers.arxiv_2202_12394.not_abs_gaussProb_sub_upperBoundPM_lt_pointZeroZeroSix`, actual $\approx 0.00629$).
     - `gauss.tex:144, 156` (Eq. (11), `< 0.0033` for $k_1 = 1.116$): disproved at $t = 0.6$ (`Papers.arxiv_2202_12394.not_abs_gaussProb_sub_gaussApprox1_lt_pointZeroZeroThreeThree`, actual $\approx 0.00335$).
     - `gauss.tex:166–168` (Eq. (13), `< 0.00003` for $k_1 = 1.02335, k_2 = 1.05674, k_3 = 1.28633$): disproved at $t = 0.42$ (`Papers.arxiv_2202_12394.not_abs_gaussProb_sub_gaussApprox3_lt_pointZeroZeroZeroThree`, actual $\approx 0.0000315$).
     - `gauss.tex:275–276` (half-step residual $\le 0.000015$ for $k_2 = 1.025187, k_3 = 1.1249, k_4 = 1.31336$): disproved at $t = 0.5325$ (`Papers.arxiv_2202_12394.not_abs_gaussProb_sub_gaussApproxHalfStep_le`, actual $\approx 0.00001586$).
     - `gauss.tex:320–321` ($N = 4$ residual $\le 0.00001$ for $k_1 = 1.00725, k_2 = 1.04665, k_3 = 1.12192, k_4 = 1.3129$): disproved at $t = 0.4010$ (`Papers.arxiv_2202_12394.not_abs_gaussProb_sub_gaussApprox4_le`, actual $\approx 0.00001034$).
