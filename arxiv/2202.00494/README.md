# Optimal Decision Theory for Diagnostic Testing (`arXiv:2202.00494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the diagnostic classification and indeterminate-domain optimization theory from `arXiv:2202.00494v1` (compiled source: `antibody_holdout_4_01.tex`).

## Source & Attribution

- **Title**: *Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with Applications to Saliva-Based SARS-CoV-2 Antibody Assays*
- **Author(s)**: Paul N. Patrone, Prajakta Bedekar, Nora Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley
- **Copyright**: Copyright © 2022 Paul N. Patrone, Prajakta Bedekar, Nora Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00494 (`arXiv:2202.00494v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2202_00494` and are verified with zero `sorry`s.

- All mathematical definitions, claims, theorems, and proof arguments in Sections 1–6 and Appendices A–C of `antibody_holdout_4_01.tex` are formalized faithfully in full generality on canonical carriers (`MeasureTheory.Measure`, `MeasureTheory.IsAtomless`, `InformationTheory.IsProbDensity`, `Optimization.clampToInterval`, `ProbabilityTheory.gaussianPDFReal`, and `ProbabilityTheory.gammaPDFReal`). (In `lemma1_bathtub_optimal_of_nullSingleton`, `[StandardBorelSpace Ω]` is included as a standing Borel-space guard to deduce `IsAtomless` from `NullSingletonClass`, avoiding the cocountable-measure counterexample on general measurable spaces; in `jointCensoredPDF` and `SalivaApplication`, `α₄ ≠ 0` ensures uniform positivity of the sigmoidal Gamma shape parameter `k(x)`.)
- Empirical training/validation cohort measurements, fitted model plots, and empirical confidence-interval summaries (Table 1 and Figures 1–8 in `antibody_holdout_4_01.tex`) represent experimental data evaluations rather than mathematical theorems and are not reproduced as raw dataset tables; the parametric censored Gaussian-Gamma assay equations and Lemma 1 application are proved analytically, and `salivaModel_lemma1_nonvacuous` exhibits a concrete non-degenerate instantiation.
- Three statement discrepancies identified in Section 3 and Appendix A of `arXiv:2202.00494v1` are analyzed, witnessed with atomless counterexamples on `(ℝ, volume)` (with concrete prevalence `p = 1/2 ∈ (0, 1)`), and repaired in `Errata.lean` and [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2202_00494/Defs.lean) | Measures, classification domains, error/accuracy rates, `optBinaryPos`/`optBinaryNeg`, `localAccuracy`/`optLocalAccuracy`, `bathtubHoldout`/`Pos`/`Neg`, `thresholdNumerator`/`thresholdBalance` | Sec. 2–3, App. A |
| [`BinaryOptimality.lean`](Papers/arxiv_2202_00494/BinaryOptimality.lean) | Unconstrained binary optimality, tie-locus mass identity, tie-split invariance, `1/2` lower bound | Sec. 1, Sec. 3, App. A |
| [`BathtubOptimality.lean`](Papers/arxiv_2202_00494/BathtubOptimality.lean) | Monotonicity/limits/jump of `thresholdNumerator`, threshold existence via Sierpiński splitting, Lemma 1 optimality & strict suboptimality | Sec. 3, App. A (`Lemma 1`) |
| [`BisectionAndSwap.lean`](Papers/arxiv_2202_00494/BisectionAndSwap.lean) | Bisection iterates & error bounds, spectral-gap separation, point-swap/ball-swap limits, set-partial derivative bounds, class-swap identities | Sec. 3, Sec. 5, App. C |
| [`PrevalenceAnalysis.lean`](Papers/arxiv_2202_00494/PrevalenceAnalysis.lean) | Restricted sensitivity/specificity/prevalence identities, prevalence monotonicity, two-waterline trimming, `p → 0` and `p → 1` limits | Sec. 1, Sec. 6 (6.1–6.3) |
| [`CensoredSalivaModel.lean`](Papers/arxiv_2202_00494/CensoredSalivaModel.lean) | Log-bit transform, 1D censored Gaussian pushforward, 2D Gaussian-Gamma density on interior and boundary strata, atomlessness, truncation/renormalization | Sec. 4, App. B |
| [`SalivaApplication.lean`](Papers/arxiv_2202_00494/SalivaApplication.lean) | Lemma 1 instantiations for `jointCensoredPDF` and truncated renormalization, non-vacuity witness `salivaModel_lemma1_nonvacuous` | Sec. 4, App. A–B |
| [`Errata.lean`](Papers/arxiv_2202_00494/Errata.lean) | Concrete atomless counterexamples for threshold non-uniqueness, Eq. (478) union typo, and unnormalized bisection residual | Sec. 3, App. A; [Formalization Notes](#formalization-notes) |

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing `antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`). Each item below is verified by an explicit counterexample theorem on `(ℝ, volume)` satisfying all standing hypotheses of Lemma 1 (`InformationTheory.IsProbDensity`, Borel measurability, `NullSingletonClass`, `IsAtomless`, `avgAccuracy < X`, and positive measure on `{Z* > X}`) under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2202_00494/Errata.lean), together with the corresponding sharp repair used in the main formalization.

### 1. Non-uniqueness of $Z_0(X)$ on spectral gaps (Appendix A, line 476)

- **Source passage (`antibody_holdout_4_01.tex:476`)**: After defining the normalized balance functional $I(\zeta)$ (Eq. 474), Appendix A asserts that $I(\zeta)$ is monotone increasing and *"Thus, there exists a unique value of $Z_0(X)$ for which one of two situations holds: either (I) the function $I(\zeta)$ is continuous at $Z_0(X)$ and $I(Z_0(X)) = 0$... or (II) $I(\zeta)$ suffers a discontinuity..."*
- **Discrepancy**: $I(\zeta)$ is monotone nondecreasing rather than strictly increasing. Whenever the optimal local accuracy $Z^\star(\mathbf{r})$ omits an open spectral gap $(z_1, z_2)$ across which the balance numerator vanishes, $I(\zeta)$ is identically zero on $(z_1, z_2)$, so every $\zeta \in (z_1, z_2)$ satisfies Case (I).
- **Counterexample (`Papers.arxiv_2202_00494.erratum_nonunique_threshold`)**: Taking prevalence $p = 1/2$, target $X = 23/30$, and three-step densities on $[0, 1)$ with $Z^\star \in \{9/10, 7/10, 1/2\}$ on $[0, 1/4)$, $[1/4, 3/4)$, $[3/4, 1)$, all hypotheses of Lemma 1 hold, yet for every $\zeta \in (1/2, 7/10)$ both `ContinuousAt (thresholdBalance volume P N p X) ζ` and `thresholdBalance volume P N p X ζ = 0` hold.
- **Repair**: Existence of a valid threshold $(Z_0, \mathcal{C})$ is proved without uniqueness in [`exists_bathtubThreshold`](Papers/arxiv_2202_00494/BathtubOptimality.lean), and [`lemma1_bathtub_optimal`](Papers/arxiv_2202_00494/BathtubOptimality.lean) shows that any $(Z_0, \mathcal{C})$ satisfying the target-accuracy constraint yields minimal hold-out mass (and [`thresholdBalance_sign_of_threshold`](Papers/arxiv_2202_00494/BisectionAndSwap.lean) characterizes sign separation relative to any valid threshold).

### 2. Literal union $\cup C$ vs. set difference $\setminus C$ in Case (II) (Appendix A, Eq. 478)

- **Source passage (`antibody_holdout_4_01.tex:478`)**: In Case (II), where $I(Z_0) < 0 < I(Z_0 + \epsilon)$ and $\mathcal{S} = \{\mathbf{r} : Z^\star(\mathbf{r}) = Z_0(X)\}$ has positive measure, Appendix A writes
  $$\hat{I}(C) = \left[\int_{\mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0) \cup C} Q(\mathbf{r})\,d\mathbf{r}\right]^{-1} \left[\int_{\mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0) \cup C} [Z^\star(\mathbf{r}) - X] Q(\mathbf{r})\,d\mathbf{r}\right]$$
  and claims it is a continuous, monotone increasing function of the measure of $C \subset \mathcal{S}$ that passes through zero.
- **Discrepancy**: By Eqs. (467)–(469), $\mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0) = \{\mathbf{r} : Z^\star(\mathbf{r}) \ge Z_0\}$ already contains $\mathcal{S}$. Taking $\cup C$ therefore leaves the integration domain unchanged for every $C \subseteq \mathcal{S}$, fixing $\hat{I}_{\cup}(C) = I(Z_0) < 0$ identically.
- **Counterexample (`Papers.arxiv_2202_00494.erratum_appendixA_union_C`)**: On the same three-step density model with $p = 1/2$ and $X = 4/5$, all standing hypotheses of Lemma 1 hold in Case (II) with $Z_0 = 7/10$, $I(7/10) = -1/30 < 0$, $I(7/10 + \epsilon) = 1/10 > 0$ for $\epsilon \in (0, 1/5]$, and $\mu_Q(\mathcal{S}) = 1/2$, yet the literal $\cup C$ ratio of Eq. (478) equals $-1/30$ for every $C \subseteq \mathcal{S}$.
- **Repair**: The intended domain is $(\mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0)) \setminus C$ (moving $C \subseteq \mathcal{S}$ into $\mathcal{D}_h^\star$, matching Eqs. \eqref{eq:optindeterminate}–\eqref{eq:zdef}). In the same theorem, $C_0 = [1/4, 1/2) \subseteq \mathcal{S}$ achieves `MeetsAccuracyTarget`; in general, [`exists_bathtubThreshold`](Papers/arxiv_2202_00494/BathtubOptimality.lean) constructs $C \subseteq \mathcal{S}$ via Sierpiński's continuum-range theorem (`MeasureTheory.IsAtomless.exists_subset_measure_eq`).

### 3. Unnormalized vs. normalized bisection stopping residual and step bounds (Section 3, line 232)

- **Source passage (`antibody_holdout_4_01.tex:232`)**: Section 3 defines $\mathcal{I}_j$ as *"the left-hand side (LHS) of Eq. \eqref{eq:zdef}"*, i.e., the unnormalized integral $F(\zeta_j) = \int_{\{\mathbf{r} : Z^\star(\mathbf{r}) \ge \zeta_j\}} [Z^\star(\mathbf{r}) - X] Q(\mathbf{r})\,d\mathbf{r}$, and states: *"If $|I_j| \le \epsilon_X$ for some user-defined tolerance $\epsilon_X$ ... In the former case, the classified samples will have an average accuracy $\mathcal{L}$ in the range $X - \epsilon_X \le \mathcal{L} \le X + \epsilon_X$. In the latter case, $\zeta_j - \epsilon_Z \le Z_0(X) = \zeta_j + \epsilon_Z$, where $\epsilon_Z \le 2^{-M+3}$ is the error in the estimate of $Z_0(X)$."*
- **Discrepancy**: Because $|F(\zeta_j)| = \mu_Q(\{Z^\star \ge \zeta_j\}) |\mathcal{L} - X|$ can be strictly smaller than $|\mathcal{L} - X|$ when part of the population is held out, stopping when $|F(\zeta_j)| \le \epsilon_X$ does not imply $|\mathcal{L} - X| \le \epsilon_X$. Additionally, the line contains two minor notational slips: `$=` instead of `\le` in $\zeta_j - \epsilon_Z \le Z_0(X) \le \zeta_j + \epsilon_Z$, and `$2^{-M+3}$` in place of the sharp bound $2^{-(j+2)}$ (or intended parenthesized $2^{-(M+3)}$, since $2^{-20+3} = 2^{-17} \approx 7.6 \times 10^{-6}$ exceeds the stated $10^{-7}$ accuracy at $M = 20$).
- **Counterexample (`Papers.arxiv_2202_00494.erratum_bisection_unnormalized_residual`)**: Taking $p = 1/2$, $X = 4/5$, $\epsilon_X = 1/25$, and three-step densities on $[0, 1/16)$, $[1/16, 1/8)$, $[1/8, 1)$ with $Z^\star = 9/10$ on $[0, 1/8)$ and $Z^\star = 1/2$ on $[1/8, 1)$, all standing hypotheses of Lemma 1 hold and the initial bisection iterate $\zeta_0 = 3/4$ satisfies $|\text{thresholdNumerator}| = 1/80 \le 1/25 = \epsilon_X$, yet $|\mathcal{L}[\mathcal{D}_P(\zeta_0), \mathcal{D}_N(\zeta_0)] - X| = 1/10 > 1/25$.
- **Repair**: Measuring the stopping residual by the normalized balance functional `thresholdBalance` ($I(\zeta_j) = \mathcal{L}[\mathcal{D}_P(\zeta_j), \mathcal{D}_N(\zeta_j)] - X$) makes the stopping guarantee exact ([`thresholdBalance_eq_avgAccuracy_sub`](Papers/arxiv_2202_00494/BisectionAndSwap.lean) and [`avgAccuracy_sub_abs_le_of_thresholdBalance`](Papers/arxiv_2202_00494/BisectionAndSwap.lean)), and [`bisectIterate_bound_unique`](Papers/arxiv_2202_00494/BisectionAndSwap.lean) proves the sharp bound $|\zeta_j - Z_0| \le 2^{-(j+2)}$ alongside the conservative upper bound [`bisectIterate_bound_coarse`](Papers/arxiv_2202_00494/BisectionAndSwap.lean).
