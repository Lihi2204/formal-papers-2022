# Splitting Receiver with Joint Envelope and Coherent Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanyan Wang, Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint
Envelope and Coherent Detection"* (`arXiv:2203.00909v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Splitting Receiver with Joint Envelope and Coherent Detection*
- **Author(s)**: Yanyan Wang, Wanchun Liu, Xiangyun Zhou
- **Copyright**: Copyright © 2022 Yanyan Wang, Wanchun Liu, Xiangyun Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00909 (`arXiv:2203.00909v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers the baseband signal model, canonical measure-theoretic probability space
and mutual information, exact equivalence with the differential-entropy integral representation,
exact high-SNR asymptotic tightness and optimality of the power splitting ratio (Proposition 1 and
Appendix A), exact asymptotic mutual information performance gain and relative performance gain
(Proposition 2 and Appendix B), Remark 1, and the analytical $P \to \infty$ parameter regimes of
Table I in `arXiv:2203.00909v1` under standard Lean axioms:

1. **Baseband Signal Model, Canonical Probability Space, and Exact Mutual Information (Section II &
   Section III, Equations (1)–(6))**:
   - The digitized coherent detection (CD) stream
     $\tilde{Y}'_1 = \sqrt{\rho}(\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}') + \tilde{Z}'$
     (`rawCDSignal`, Equation (1)) and envelope detection (ED) stream
     $Y_2 = \sqrt{1 - \rho}\|\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}'\| + N$ (`rawEDSignal`,
     Equation (2)), together with their phase-derotated equivalent forms `equivCDSignal`
     (Equation (3)) and `equivEDSignal` (Equation (4)) under $\tilde{h} = \|\tilde{h}\|e^{j\phi}$,
     are formalized and proved equivalent both algebraically
     (`phaseDerotate_rawCDSignal_eq_equivCDSignal`, `rawEDSignal_eq_equivEDSignal`) and at the
     level of canonical measure-theoretic mutual information
     (`rawSplittingMutualInfoBits_eq_splittingMutualInfoBits` on `channelProbSpace` via
     `InformationTheory.mutualInfoRV`).
   - The circularly symmetric complex Gaussian measure `cnMeasure` and density `complexGaussianPDF`
     are linked via `cnMeasure_eq_withDensity` and factored into independent in-phase and quadrature
     `ProbabilityTheory.gaussianPDFReal` components (`complexGaussianPDF_eq_mul_gaussianPDFReal`).
     The conditional densities `condCDPDF`, `condEDPDF`, `condJointPDFGivenX`, marginal joint
     density `jointOutputPDF` (Equation (6)), and exact mutual information integral
     `exactSplittingMutualInfo` (Equation (5)) are proved to match the pushforward laws
     (`map_txInput_equivOutputRV_eq_withDensity`, `map_equivOutputRV_eq_withDensity`) and to agree
     identically with canonical mutual information
     (`splittingMutualInfoBits_eq_exactSplittingMutualInfo`), yielding the finite-SNR differential
     entropy decomposition `splittingMutualInfoBits_eq_entropy_decomposition`.
2. **Exact High-SNR Asymptotic Tightness, Cone-Normal Coordinates, and Optimal Splitting Ratio
   (Section III, Proposition 1, Equations (7)–(9), and Appendix A, Equations (A.1)–(A.7))**:
   - The cone-normal surface $c_M = k\sqrt{(1 - \rho)/\rho}\sqrt{c_I^2 + c_Q^2}$ (`coneMagnitude`,
     Equation (A.1)) with $k = \sigma_{\mathrm{cov}} / (\sqrt{2}\sigma_{\mathrm{rec}})$ and the
     repaired cone-normal mutual information expression `coneNormalMutualInfo` simplify identically
     to the closed-form high-SNR approximation `highSNRMutualInfo` (Equation (7)) in
     `coneNormalMutualInfo_eq_highSNRMutualInfo`.
   - Exact Proposition 1 asymptotic tightness (Section III, line 224) is proved directly from the
     exact canonical mutual information `splittingMutualInfoBits` via uniform high-SNR entropy
     convergence (`EnvelopeEntropy1D`, `EnvelopeEntropy3D`, `ConditionalEntropy3D`):
     `tendstoUniformlyOn_splittingMutualInfoBits_sub_highSNRMutualInfo` proves uniform convergence
     to $0$ over every compact interval $\rho \in [\delta, 1]$ ($0 < \delta \le 1$) as
     $P \to \infty$, and `tendsto_splittingMutualInfoBits_sub_highSNRMutualInfo_atTop` gives
     pointwise asymptotic tightness for all $\rho \in (0, 1]$.
   - The rational objective `highSNRRatioFactor`, its exact derivative `derivRHS`
     (`hasDerivAt_highSNRRatioFactor`, `deriv_highSNRRatioFactor`, Equations (A.3)–(A.4)), the
     dominant $O(P)$ numerator `highSNRNumerator` (Equation (A.5)), the roots `upsilonRoot`
     (Equation (9) / (A.6)) and `phiRoot` (Equation (A.7)) with discriminant `discriminantPsi`, and
     the optimal splitting ratio `optimalSplittingRatio` (Equation (8)) are formalized and proved to
     uniquely maximize `asymptoticObjective` over $\rho \in (0, 1]$
     (`asymptoticObjective_lt_optimalSplittingRatio`,
     `isMaxOn_asymptoticObjective_optimalSplittingRatio`), and to be asymptotically optimal for the
     exact mutual information over all $\rho \in (0, 1]$
     (`tendsto_sSup_splittingMutualInfoBits_sub_optimal_atTop`).
3. **Exact Asymptotic Mutual Information Performance Gain (Section III, Proposition 2, Equations
   (10)–(11), Table I, Remark 1, and Appendix B, Equations (B.1)–(B.6), compiled as (A.8)–(A.13))**:
   - Exact boundary reductions connect `splittingMutualInfoBits` to both traditional receivers:
     at $\rho = 1$, `splittingMutualInfoBits_one_eq_cdMutualInfo` proves exact equality with the CD
     benchmark `cdMutualInfo` (Equation (B.1), compiled as (A.8)); at $\rho = 0$,
     `splittingMutualInfoBits_zero_eq_edMutualInfoRV` reduces to the ED branch alone and
     `eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound` proves the asymptotic ED
     upper bound `edMutualInfoUpperBound` (Equation (B.2), compiled as (A.9)) via `RayleighNoisyEntropy`,
     yielding asymptotic strict dominance of CD over ED (`eventually_splittingMutualInfoBits_zero_lt_one`)
     and eventual reduction of `exactPerformanceGain` to Appendix B Equation (B.3) (compiled as (A.10))
     (`eventually_exactPerformanceGain_eq_sub_one`).
   - The noise-variance polynomials `gainParamK` and `gainParamM` (Equation (B.6), compiled as (A.13))
     and closed-form gain parameter $\beta = \log_2(\Upsilon) + \frac{1}{2}\log_2(K / M)$ (`gainBeta`,
     Equation (B.5), compiled as (A.12)) satisfy
     $\Upsilon^2 (K / M) = (\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2 f_\infty(\Upsilon)$
     (`upsilonRoot_sq_mul_gainParamK_div_gainParamM`) and $\beta > 0$ whenever
     $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$ (`gainBeta_pos`).
   - Proposition 2 is established directly for the exact splitting-receiver mutual information in
     `tendsto_exactPerformanceGain_atTop` and `tendsto_exactPerformanceGainAtOptimal_atTop`
     (Equation (10)) and `tendsto_exactRelativePerformanceGain_atTop` and
     `tendsto_exactRelativePerformanceGainAtOptimal_atTop` (Equation (11)), alongside the
     corresponding high-SNR-approximation limits (`tendsto_finiteSNRPerformanceGain_atTop`,
     `tendsto_relativePerformanceGain_atTop`), the threshold characterization
     `asymptoticMIGain_pos_iff`, and the analytical $P \to \infty$ regimes for all eight rows of
     Table I (`table1_analytical_regimes`).

## Formalization Notes

The following minor typographical and intermediate case-analysis discrepancies in the compiled TeX
source `bare_jrnl_-20220213.tex` (`arXiv:2203.00909v1`) were identified and resolved with formal
counterexamples and sharp repaired proofs inside `namespace Papers.arxiv_2203_00909`. None of these
intermediate items alters the main conclusions of Proposition 1 (Equations (7)–(9)) or Proposition 2
(Equations (10)–(11)), which hold as stated.

*Note on Appendix B equation numbering*: Appendix B in `bare_jrnl_-20220213.tex` does not reset
`\theequation` from `A.*`, so the conventional Appendix B labels (B.1)–(B.6) used throughout this
README correspond to compiled equation counters (A.8)–(A.13) in the TeX source.

1. **Missing $P|\tilde{h}|^2$ prefactor and quotient typo in Appendix A, Equation (A.2)**
   (`bare_jrnl_-20220213.tex:361–366`, `arXiv:2203.00909v1`):
   - In the printed Equation (A.2), the signal-power factor $P|\tilde{h}|^2$
     inside the first logarithm is omitted and the two noise terms in the second logarithm are
     written as a quotient rather than a product. As printed, Equation (A.2) stays bounded as
     $P \to \infty$ and does not simplify to Equation (7).
   - Counterexample: `Papers.arxiv_2203_00909.printedEqA2_ne_highSNRMutualInfo`
     (`HighSNRApprox.lean`) proves that at $P = |\tilde{h}|^2 = \sigma_{\mathrm{A}}^2 = \sigma_{\mathrm{cov}}^2 = \sigma_{\mathrm{rec}}^2 = \rho = 1$,
     `printedEqA2` evaluates to $1$ whereas Equation (7) (`highSNRMutualInfo`) evaluates to $0$.
   - Repair: `Papers.arxiv_2203_00909.coneNormalMutualInfo_eq_highSNRMutualInfo` restores the
     factor $P|\tilde{h}|^2$ and the product of the two noise denominators (`coneNormalMutualInfo`),
     which simplifies identically to Equation (7), and
     `Papers.arxiv_2203_00909.tendsto_splittingMutualInfoBits_sub_highSNRMutualInfo_atTop` proves
     asymptotic tightness directly from the exact channel mutual information.
2. **Degenerate subcase $\sigma_{\mathrm{cov}}^2 = 2\sigma_{\mathrm{rec}}^2$ in Appendix A**
   (`bare_jrnl_-20220213.tex:394–396`, `arXiv:2203.00909v1`):
   - The text treats $(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2) = 0$
     as yielding a linear equation with single root $\rho^* = 1$. That holds when
     $\sigma_{\mathrm{cov}}^2 = 4\sigma_{\mathrm{rec}}^2$, whereas when
     $\sigma_{\mathrm{cov}}^2 = 2\sigma_{\mathrm{rec}}^2$ the linear term also vanishes, leaving
     the strictly positive constant
     $f'_{\mathrm{num}}(\rho) = P\sigma_{\mathrm{cov}}^6(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2) > 0$
     with no real root (the objective is still strictly increasing on $(0, 1]$, so $\rho^* = 1$).
   - Counterexample: `Papers.arxiv_2203_00909.highSNRNumerator_ne_zero_of_eq_two_mul`
     (`OptimalSplittingRatio.lean`).
   - Repair: `Papers.arxiv_2203_00909.normalizedNumeratorQuad_eq_zero_iff_of_eq_four_mul` and
     `Papers.arxiv_2203_00909.normalizedNumeratorQuad_pos_of_le_four_mul`.
3. **Sign of discriminant $\Psi$ and root ordering for $\sigma_{\mathrm{cov}}^2 < 4\sigma_{\mathrm{rec}}^2$ in Appendix A**
   (`bare_jrnl_-20220213.tex:410–411`, `arXiv:2203.00909v1`):
   - When $\sigma_{\mathrm{cov}}^2 < 2\sigma_{\mathrm{rec}}^2$ and
     $\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2 > 2\sigma_{\mathrm{rec}}^2$, the
     discriminant $\Psi$ is strictly negative, so $f'_{\mathrm{num}}(\rho) = 0$ has no real roots
     rather than two negative real roots $\Upsilon < \Phi < 0$; when
     $2\sigma_{\mathrm{rec}}^2 < \sigma_{\mathrm{cov}}^2 < 4\sigma_{\mathrm{rec}}^2$, the
     positive root satisfies $\Upsilon > 1$ (outside $(0, 1]$). In both cases the objective remains
     strictly increasing on $[0, 1]$ with maximizer $\rho^* = 1$.
   - Counterexample: `Papers.arxiv_2203_00909.discriminantPsi_neg_example_lt_two_mul`
     (`OptimalSplittingRatio.lean`, where $\sigma_{\mathrm{A}}^2 = 2$,
     $\sigma_{\mathrm{cov}}^2 = \sigma_{\mathrm{rec}}^2 = 1$ gives $\Psi = -4 < 0$).
   - Repair: `Papers.arxiv_2203_00909.phiRoot_neg_and_one_lt_upsilonRoot_of_between`,
     `Papers.arxiv_2203_00909.normalizedNumeratorQuad_pos_of_le_four_mul`, and
     `Papers.arxiv_2203_00909.asymptoticObjective_lt_optimalSplittingRatio`.
4. **High-SNR regime of the ED upper bound in Appendix B, Equation (B.2) (compiled as (A.9))**
   (`bare_jrnl_-20220213.tex:419–424`, `arXiv:2203.00909v1`):
   - Equation (B.2) (compiled as (A.9)) writes
     $\mathcal{I}(\tilde{X}; Y_2) \le \frac{1}{2}\log_2(P|\tilde{h}|^2/\sigma_{\mathrm{A}}^2) + \frac{1}{2}\log_2(e/(2\pi))$
     without an explicit high-$P$ qualifier. At small $P$ the right-hand side is strictly negative
     whereas mutual information is nonnegative.
   - Counterexample: `Papers.arxiv_2203_00909.edMutualInfoUpperBound_lt_splittingMutualInfoBits_zero_small_power`
     (`ExactAsymptotics.lean`, at $P = |\tilde{h}|^2 = \sigma_{\mathrm{A}}^2 = \sigma_{\mathrm{cov}}^2 = \sigma_{\mathrm{rec}}^2 = 1$).
   - Repair: `Papers.arxiv_2203_00909.eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound`
     and `Papers.arxiv_2203_00909.eventually_splittingMutualInfoBits_zero_le_edMutualInfoUpperBound`
     prove that the bound holds strictly (and non-strictly) for all sufficiently large $P$, which
     suffices for CD dominance over ED (`eventually_splittingMutualInfoBits_zero_lt_one`) and all of
     Proposition 2.

## Module Layout

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2203_00909/SignalModel.lean` | Section II, Section III (Eqs. (1)–(6)) | Baseband CD/ED signals, phase de-rotation, complex/real Gaussian PDFs, exact mutual information integral |
| `Papers/arxiv_2203_00909/HighSNRApprox.lean` | Section III (Prop. 1, Eq. (7)), Appendix A (Eqs. (A.1)–(A.5)) | Cone-normal coordinates, high-SNR mutual information approximation, objective derivative $f'(\rho)$, dominant numerator $f'_{\mathrm{num}}(\rho)$ |
| `Papers/arxiv_2203_00909/OptimalSplittingRatio.lean` | Section III (Prop. 1, Eqs. (8)–(9)), Appendix A (Eqs. (A.6)–(A.7)) | Discriminant $\Psi$, roots $\Upsilon, \Phi$, optimal splitting ratio $\rho^*$, regime classification, global optimality on $(0, 1]$ |
| `Papers/arxiv_2203_00909/ReceiverBenchmarks.lean` | Appendix B (Eqs. (B.1)–(B.4), compiled as (A.8)–(A.11)) | CD and ED mutual information benchmarks, asymptotic tightness at $\rho = 1$, CD dominance over ED, finite-SNR gain expansion |
| `Papers/arxiv_2203_00909/PerformanceGain.lean` | Section III (Prop. 2, Eqs. (10)–(11), Table I, Remark 1), Appendix B (Eqs. (B.5)–(B.6), compiled as (A.12)–(A.13)) | Noise parameters $K, M$, closed-form gain $\beta > 0$, high-SNR approximation limits, Table I analytical regimes |
| `Papers/arxiv_2203_00909/ChannelLaw.lean` | Section II, Appendix B (Eqs. (B.1)–(B.2), compiled as (A.8)–(A.9)) | Canonical probability space `channelProbSpace`, `InformationTheory.mutualInfoRV`, phase-derotation invariance, exact $\rho = 1$ and $\rho = 0$ reductions |
| `Papers/arxiv_2203_00909/EnvelopeEntropy1D.lean` | Section III (Prop. 1), Appendix A | 1D conditional envelope density/entropy, Gaussian upper bound, uniform high-SNR entropy limit |
| `Papers/arxiv_2203_00909/EnvelopeEntropy3D.lean` | Section III (Prop. 1), Appendix A | 3D conditional joint density/entropy, bivariate limit law, uniform high-SNR entropy limit |
| `Papers/arxiv_2203_00909/ConditionalEntropy3D.lean` | Section III (Eqs. (5)–(6), Prop. 1) | Conditional joint PDF representation and reduction of $\mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X})$ to `jointCondEntropy3D` |
| `Papers/arxiv_2203_00909/EntropyDecomposition.lean` | Section III (Eqs. (5)–(6)) | Pushforward density identities, equivalence of `splittingMutualInfoBits` and `exactSplittingMutualInfo`, exact finite-SNR entropy decomposition |
| `Papers/arxiv_2203_00909/RayleighNoisyEntropy.lean` | Appendix B (Eq. (B.2), compiled as (A.9)) | Noisy Rayleigh envelope channel density/entropy at $\rho = 0$ and high-SNR entropy upper bound |
| `Papers/arxiv_2203_00909/ExactAsymptotics.lean` | Section III (Prop. 1, Eq. (7)), Appendix B (Eq. (B.2), compiled as (A.9)) | Exact asymptotic ED upper bound (with small-$P$ counterexample), CD dominance over ED, uniform and pointwise Proposition 1 tightness |
| `Papers/arxiv_2203_00909/ExactPerformanceGain.lean` | Section III (Prop. 1–2, Eqs. (10)–(11)), Appendix B (Eq. (B.3), compiled as (A.10)) | Small-$\rho$ bound, exact asymptotic optimality of $\rho^*$ over $(0, 1]$, eventual Eq. (B.3) reduction, exact Proposition 2 limits for $G_{\mathrm{MI}}$ and $G_{\mathrm{MI}}\%$ |
| `Papers/arxiv_2203_00909.lean` | All sections | Top-level umbrella module |
