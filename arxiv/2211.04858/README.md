# Formalization: *Multiple orthogonal polynomials associated with the exponential integral*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Scope notice:** All sound definitions, identities, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858v2`) are formalized under standard Lean axioms, whereas the unrepairable Section 3.4.2 asymptotic zero-distribution remark for $\tilde{B}_{\vec{n}}$ (`MOP_ExpInt_Rev.tex:756`, `arXiv:2211.04858v2`) is formally refuted in Lean (no downstream results in the paper depend on it); see `## Scope & Axiom Status` and `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Multiple orthogonal polynomials associated with the exponential integral*
- **Author(s)**: Walter Van Assche, Thomas Wolfs
- **Copyright**: Copyright © 2022 Walter Van Assche, Thomas Wolfs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04858 (`arXiv:2211.04858v2`, initial posting 2022-11-09; revised manuscript `MOP_ExpInt_Rev.tex`); DOI: https://doi.org/10.1111/sapm.12608; Stud. Appl. Math. 151 (2023), no. 2, 411-449
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source formalized**: `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858v2`, initial posting 2022-11-09; revised manuscript matching *Stud. Appl. Math.* **151** (2023), no. 2, 411–449, DOI `10.1111/sapm.12608`).
- **Mathematical scope**: All sound definitions, identities, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `MOP_ExpInt_Rev.tex` are formalized inside `namespace Papers.arxiv_2211_04858` and exported by [`Papers/arxiv-2211.04858.lean`](Papers/arxiv_2211_04858/) (with the unrepairable Section 3.4.2 asymptotic zero-distribution remark for $\tilde{B}_{\vec{n}}$ at `MOP_ExpInt_Rev.tex:756` formally refuted in Lean rather than proved), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Polynomial.IsTypeIMultipleOrthogonalOn`, `Polynomial.IsNormalTypeIOn`, `Polynomial.IsTypeIIMultipleOrthogonalOn`, `Polynomial.IsMonicTypeIIOn`, `Polynomial.genLaguerre`, `Hypergeometric.generalized`, `Complex.expIntegralTail`, `Real.upperIncompleteGamma`, `MeasureTheory.mellin`, `MeasureTheory.mellinMulConv`, `ProbabilityTheory.marchenkoPasturMeasure`, `TauCeti.MeasureTheory.resolventTransform`).
  - *Expository Section 5 and figures*: Figure 1 (`zerodensity.pdf`) plots numerical instances of $u(x; q_1, q_2)$ in Section 3.4.2, and Section 5 (*Related multiple orthogonal polynomials*, lines 1081–1115, with Figures 2–3 (`Other_weights.png`, Figure 2; `Underlying_Mellin_transforms.png`, Figure 3)) summarizes qualitative hypergeometric and Mellin-transform connections across multiple orthogonal polynomial families, limiting Ginibre/truncated-unitary regimes, and extensions to $r$ exponential-integral weights without numbered theorems.
  - *Statement discrepancies*: Eight verified statement discrepancies in `MOP_ExpInt_Rev.tex` (including the refuted Section 3.4.2 remark at `MOP_ExpInt_Rev.tex:756`, on which no downstream results depend) and the Section 2 superdiagonal `ν < -1` degree-drop boundary are documented below under `## Formalization Notes`, each with compiling standard-Lean-axioms counterexamples and (where repairable) proved repairs.

- **Refuted Section 3.4.2 asymptotic zero-distribution remark (`MOP_ExpInt_Rev.tex:756`, `arXiv:2211.04858v2`)**: Disproved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2211_04858.not_tendsto_rootsEmpiricalProbMeasure_typeIB_of_pos`, `Papers.arxiv_2211_04858.not_tendsto_complexRootsEmpiricalProbMeasure_typeIB_of_pos`, `Papers.arxiv_2211_04858.not_tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero`, `Papers.arxiv_2211_04858.typeIB_mean_zero_ne_azdMeasure_mean`, `Papers.arxiv_2211_04858.exists_counterexample_typeIB_not_tendsto_azdMeasure_one_zero`, `Papers.arxiv_2211_04858.exists_counterexample_typeIB_not_tendsto_azdMeasure_half`, and `Papers.arxiv_2211_04858.exists_counterexample_complex_typeIB_not_tendsto_azdMeasure_half` (see `## Formalization Notes` #7 for details).
  - Downstream results not formalized (depend on refuted Section 3.4.2 remark): None.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv-2211.04858.lean`](Papers/arxiv_2211_04858/) | Sections 1–4 | Umbrella export module |
| [`Weights.lean`](Papers/arxiv_2211_04858/Weights.lean) | Section 1, 2.1 | `expIntegral`, weights `w₁, w₂`, moments, Stieltjes ratios, shifted ratio repair (line 123), Pearson ODE, linear (in)dependence, `realMellin` API bridged to Mathlib `mellin` and `mellinMulConv` |
| [`Laguerre.lean`](Papers/arxiv_2211_04858/Laguerre.lean) | Sections 2.1, 3.2, 4.1 | `genLaguerre` Rodrigues/`₁F₁`/recurrence/Mellin, `multiLaguerreII` Rodrigues, Mellin (with line 868 repair), and canonical `MultipleOrthogonal` bridges |
| [`MultipleLaguerreI.lean`](Papers/arxiv_2211_04858/MultipleLaguerreI.lean) | Section 4.2.1 | Type I multiple Laguerre `L_{n,m}^{(I \| α, β)}`, orthogonality, uniqueness, connection, `₂F₂`, canonical `MultipleOrthogonal` bridges |
| [`HypergeometricSeries.lean`](Papers/arxiv_2211_04858/HypergeometricSeries.lean) | Sections 2.2, 3.2 | `hgSeries`, `hgSeriesC` (`abbrev Hypergeometric.generalized`), `hgPoly`, entire convergence, termwise derivatives, DLMF 16.3.2 |
| [`HypergeometricODE.lean`](Papers/arxiv_2211_04858/HypergeometricODE.lean) | Sections 2.2, 3.2, 4.1.2 | Euler operator `thetaOp`, `₂F₂` & `₃F₃` hypergeometric ODEs, fundamental branches, Frobenius-polynomial uniqueness |
| [`RecurrenceCoeffs.lean`](Papers/arxiv_2211_04858/RecurrenceCoeffs.lean) | Sections 2.3, 3.3 | Shared nearest-neighbor recurrence coefficients `a_{n,m}, b_{n,m}, c_{n,m}, d_{n,m}` |
| [`TypeI.lean`](Papers/arxiv_2211_04858/TypeI.lean) | Sections 2, 2.1 | `typeIFun`, `IsTypeIMOP`, `IsNormalizedTypeIMOP`, canonical `MultipleOrthogonal` bridges, Mellin transform, unique existence, degrees, `typeI_degree_drop_counterexample` |
| [`TypeIConvolution.lean`](Papers/arxiv_2211_04858/TypeIConvolution.lean) | Section 2.1 | Type I Mellin convolution `typeIConvFun` (`I_conv`) and Rodrigues formula (`I_Rodr`) |
| [`TypeIHypergeometric.lean`](Papers/arxiv_2211_04858/TypeIHypergeometric.lean) | Section 2.2 | Weight `₀F₀`/`₁F₁` expansions (line 292), Type I `₂F₂` formula (`I_2F2`), third-order ODE (`I_diff_eq`), `B_{n,m}` `₂F₂` formula (`IB_2F2`) |
| [`TypeIRecurrence.lean`](Papers/arxiv_2211_04858/TypeIRecurrence.lean) | Section 2.3 | Type I connection formula and nearest-neighbor recurrence relations (`NNRR_coeff`) |
| [`TypeII.lean`](Papers/arxiv_2211_04858/TypeII.lean) | Sections 3, 3.1 | `IsTypeIIMOP`, canonical `MultipleOrthogonal` bridges, reduction lemma (`II_red`), differentiation formula (`II_diff`), Rodrigues formula (line 506), uniqueness |
| [`TypeIIRecurrence.lean`](Papers/arxiv_2211_04858/TypeIIRecurrence.lean) | Sections 3.2, 3.3 | Type II `₂F₂` (`II_2F2`), third-order ODE (`II_diff_eq`), repaired connection (`NNRR_II_CF`, line 557), NNRRs (including `m = 0`) |
| [`TypeIIZeros.lean`](Papers/arxiv_2211_04858/TypeIIZeros.lean) | Section 3.4 | Simple positive zeros, Laguerre interlacing, `typeIIDiffOp` root localization, largest-zero bound `limsup x_{n, n⃗} / n ≤ 4`, `multiLaguerreIIZero` |
| [`MehlerHeineZeros.lean`](Papers/arxiv_2211_04858/MehlerHeineZeros.lean) | Section 3.4.1 | Laplace–Bessel identity for `₀F₂` and unboundedness of positive zeros |
| [`MehlerHeineLimits.lean`](Papers/arxiv_2211_04858/MehlerHeineLimits.lean) | Section 3.4.1 | Locally uniform Mehler–Heine convergence for `typeIIPoly` and Hurwitz zero localization |
| [`MehlerHeineZeroEnum.lean`](Papers/arxiv_2211_04858/MehlerHeineZeroEnum.lean) | Section 3.4.1 | Multiplicity-counted positive zero enumeration `posZeroWithMult₀F₂` and scaling law |
| [`MehlerHeineAsymptotics.lean`](Papers/arxiv_2211_04858/MehlerHeineAsymptotics.lean) | Section 3.4.1 | Smallest-zero convergence for `typeIIPoly` and `multiLaguerreII`, ratio limit `q₁` |
| [`EmpiricalZeroMeasure.lean`](Papers/arxiv_2211_04858/EmpiricalZeroMeasure.lean) | Section 3.4.2 | NNRR `IsBigO` bounds, tight scaled empirical zero measures, Stieltjes transform |
| [`AsymptoticZeroDistCube.lean`](Papers/arxiv_2211_04858/AsymptoticZeroDistCube.lean) | Section 3.4.2 | Cubic Stieltjes equation (`II_alg_eq`), Cardano density `azdDensity`, rationalized formula |
| [`AsymptoticZeroDist.lean`](Papers/arxiv_2211_04858/AsymptoticZeroDist.lean) | Section 3.4.2 | `azdMeasure`, Marchenko–Pastur bridge at `(1, 0)`, Stieltjes–Perron uniqueness, Theorem `II_AZD` |
| [`AsymptoticZeroDistEndpoint.lean`](Papers/arxiv_2211_04858/AsymptoticZeroDistEndpoint.lean) | Section 3.4.2 | Left/right endpoint asymptotics of `u(x; q₁, q₂)`, Vieta first moments of `P_{n₁, n₂}` and `azdMeasure` |
| [`TypeIBZeroAsymptotics.lean`](Papers/arxiv_2211_04858/TypeIBZeroAsymptotics.lean) | Section 3.4.2 | Scaled `B_{n₁, n₂}(-n x)` Vieta asymptotics, unconditional real splitting and `O(1)` root bounds (`-1 < ν`), unconditional real empirical-measure refutation of line 756 |
| [`TypeIBComplexZeroRefutation.lean`](Papers/arxiv_2211_04858/TypeIBComplexZeroRefutation.lean) | Section 3.4.2 | Complex-root bounds and unconditional complex empirical-measure refutation of line 756 on `ℂ` |
| [`RandomMatrixWeights.lean`](Papers/arxiv_2211_04858/RandomMatrixWeights.lean) | Section 3.5 | RMT convolution weights `rmtWeight`, exponential-integral sum repair (line 779), Mellin transform |
| [`RandomMatrixBiorthogonal.lean`](Papers/arxiv_2211_04858/RandomMatrixBiorthogonal.lean) | Section 3.5 | Biorthogonal `Q_l` and `P_k` characterization via type I and type II MOPs, canonical `MultipleOrthogonal` bridge |
| [`RandomMatrix.lean`](Papers/arxiv_2211_04858/RandomMatrix.lean) | Section 3.5 | Polynomial ensemble `rmtEnsembleDensity`, positive partition function (Andréief), Heine average charpoly |
| [`MixedTypeI.lean`](Papers/arxiv_2211_04858/MixedTypeI.lean) | Sections 4.1, 4.1.1 | First mixed type family: Mellin transform, uniqueness, convolution (line 886) & Rodrigues (line 905) repairs, canonical `MultipleOrthogonal` degenerate-regime bridges |
| [`MixedTypeIHypergeometric.lean`](Papers/arxiv_2211_04858/MixedTypeIHypergeometric.lean) | Section 4.1.2 | First mixed type `₃F₃` expansion, fourth-order ODE, remaining fundamental branches (with line 948 repair), `₃F₃` formula for `B_{n⃗, m⃗}` |
| [`MixedTypeII.lean`](Papers/arxiv_2211_04858/MixedTypeII.lean) | Sections 4.2, 4.2.2, 4.2.3 | Second mixed type family: reduction lemma, differentiation formula (`mixedII_form`), uniqueness, `₃F₃`, canonical `MultipleOrthogonal` degenerate-regime bridges |

## Formalization Notes

During formalization of `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858v2`; revised manuscript matching *Stud. Appl. Math.* **151** (2023), no. 2, 411–449), eight minor statement discrepancies and one parameter-boundary behavior were identified and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), each with a compiling counterexample satisfying all standing hypotheses of the paper:

1. **Section 1, shifted weight ratio (`MOP_ExpInt_Rev.tex:123`, `arXiv:2211.04858v2`)**:
   - *Source display*: For $\nu = -n + v \le -1$ ($n \in \mathbb{N}$, $-1 < v \le 0$), line 123 writes $\frac{w_2(x)}{w_1(x)} = \frac{(-v)_n}{x^n} e^x E_{v+1}(x) + \frac{1}{x^n} \sum_{j=0}^{n-1} \frac{x^j}{\Gamma(j - v + 1)}$.
   - *Clarification and repair*: Applying the exponential-integral recurrence $n$ times produces an extra factor $\Gamma(n - v)$ multiplying the finite rational sum: $\frac{w_2(x)}{w_1(x)} = \frac{(-v)_n}{x^n} e^x E_{v+1}(x) + \frac{\Gamma(n - v)}{x^n} \sum_{j=0}^{n-1} \frac{x^j}{\Gamma(j - v + 1)}$. (Even at $v = 0$, $\Gamma(n) = (n - 1)!$ still differs from $1$ whenever $n \ge 2$.)
   - *Lean declarations (`Weights.lean`)*: Counterexample `Papers.arxiv_2211_04858.expIntWeight_ratio_shift_literal_counterexample` ($\alpha = 2$, $n = 2$, $v = -1/2$, $x = 1$, where $\nu = -5/2 \notin \mathbb{Z}_{\le -1}$); repaired theorem `Papers.arxiv_2211_04858.expIntWeight_div_gammaWeight_shift`.

2. **Section 4.1.1, Lemma 4.2 (`MOP_ExpInt_Rev.tex:868`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 868 displays $\int_0^\infty L_{\vec{n}}^{(II\mid\alpha,\beta)}(x) e^{-x} x^s \, dx = (-1)^{|\vec{n}|} \Gamma(s) (\alpha + 1 - s)_{n_1} (\beta + 1 - s)_{n_2}$ for $s > 0$.
   - *Clarification and repair*: The Mellin-transform kernel in the proof (line 873) and application (line 890) is $x^{s-1}$ rather than $x^s$.
   - *Lean declarations (`Laguerre.lean`)*: Counterexample `Papers.arxiv_2211_04858.laguerreII_transf_literal_counterexample` ($\alpha = 0$, $\beta = 1/2$, $n_1 = n_2 = 1$, $s = 2$, where LHS $= 6 \neq 1/2 =$ RHS); repaired theorem `Papers.arxiv_2211_04858.mellin_multiLaguerreII_mul_exp_neg`.

3. **Section 3.3, Lemma 3.5 (`MOP_ExpInt_Rev.tex:557`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 557 displays $P_{n,m+1}^{(II)}(x) - P_{n+1,m}^{(II)}(x) = \frac{(n+m+\alpha+1)(n+m+\alpha+\nu+1)}{(n+2m+\alpha+\nu+1)(n+2m+\alpha+\nu+2)} P_{n,m}^{(II)}(x)$.
   - *Clarification and repair*: The numerator omits the factor $(n + m + 1)$ (matching $c_{n,m} - d_{n,m}$): $P_{n,m+1}^{(II)}(x) - P_{n+1,m}^{(II)}(x) = \frac{(n+m+1)(n+m+\alpha+1)(n+m+\alpha+\nu+1)}{(n+2m+\alpha+\nu+1)(n+2m+\alpha+\nu+2)} P_{n,m}^{(II)}(x)$.
   - *Lean declarations (`TypeIIRecurrence.lean`)*: Counterexample `Papers.arxiv_2211_04858.typeIIMonicPoly_connection_literal_counterexample` ($\alpha = \nu = 0$, $n = 1$, $m = 0$, $x = 0$, giving $-4/3 \neq -2/3$); repaired theorem `Papers.arxiv_2211_04858.typeIIMonicPoly_connection`.

4. **Section 4.1.1, Theorem 4.3 (`MOP_ExpInt_Rev.tex:886`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 886 multiplies the convolution integral by $(-1)^{|\vec{n}|}/(n_2 - 1)!$.
   - *Clarification and repair*: Applying Lemma 4.2 to $L_{\vec{m}}^{(II\mid\alpha,\beta)}$ introduces $(-1)^{|\vec{m}|}$ rather than $(-1)^{|\vec{n}|}$; since $|\vec{n}| = |\vec{m}| + 1$, the exact prefactor is $(-1)^{|\vec{m}|}/(n_2 - 1)!$.
   - *Lean declarations (`MixedTypeI.lean`)*: Counterexample `Papers.arxiv_2211_04858.mixedI_conv_literal_counterexample` ($\alpha = 0$, $\beta = 1/2$, $\nu = 0$, $\vec{n} = (0, 1)$, $\vec{m} = (0, 0)$, $A = 0$, $B = 1$, $x = 1$, where $F(1) = E_1(1) > 0$ while the literal RHS equals $-E_1(1) < 0$); repaired theorem `Papers.arxiv_2211_04858.mixedTypeIFun_eq_mixedIConvFun`.

5. **Section 4.1.1, Theorem 4.4 (Rodrigues formula for mixed type I functions, `MOP_ExpInt_Rev.tex:905`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 905 writes prefactor $(-1)^{|\vec{n}|} / (\nu + 1)_{n_2 - 1}$.
   - *Clarification and repair*: Combining the corrected prefactor $(-1)^{|\vec{m}|}/(n_2 - 1)!$ from item 4 with the $(-1)^{|\vec{m}|}$ in the Rodrigues formula for $L_{\vec{m}}^{(II\mid\alpha,\beta)}$ cancels the sign to $+1$ while retaining $(n_2 - 1)!$ in the denominator, yielding prefactor $1 / ((n_2 - 1)! (\nu + 1)_{n_2 - 1})$.
   - *Lean declarations (`MixedTypeI.lean`)*: Counterexamples `Papers.arxiv_2211_04858.mixedI_rodrigues_literal_counterexample` (sign mismatch at $\alpha = 0$, $\beta = 1/2$, $\nu = 0$, $\vec{n} = (0, 1)$, $\vec{m} = (0, 0)$, $x = 1$) and `Papers.arxiv_2211_04858.mixedI_rodrigues_missing_factorial_counterexample` (missing $(n_2 - 1)! = 2$ denominator even when $(-1)^{|\vec{n}|} = +1$, at $\vec{n} = (3, 3)$, $\vec{m} = (5, 0)$); repaired theorem `Papers.arxiv_2211_04858.mixedTypeIFun_rodrigues`.

6. **Section 3.5, exponential-integral expansion of random-matrix weights (`MOP_ExpInt_Rev.tex:779`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 779 displays $w_k(x) = x^{a+k} \sum_{j=0}^{n_2-1} (-1)^j \binom{n_2 - 1}{k} E_{b + j - k}(x)$.
   - *Clarification and repair*: Expanding $(1 - t)^{n_2 - 1}$ and substituting $u = 1/t$ yields binomial lower index $j$ and exponential-integral order $b + j + 1 - k$: $w_k(x) = x^{a+k} \sum_{j=0}^{n_2-1} (-1)^j \binom{n_2 - 1}{j} E_{b + j + 1 - k}(x)$.
   - *Lean declarations (`RandomMatrixWeights.lean`)*: Counterexample `Papers.arxiv_2211_04858.rmtWeight_literal_counterexample` ($a = 0$, $b = 1$, $n_1 = n_2 = k = 1$, $x = 1$, where $\binom{0}{1} = 0$ whereas $w_1(1) = E_1(1) > 0$); repaired theorem `Papers.arxiv_2211_04858.rmtWeight_eq_sum_expIntegral`.

7. **Section 3.4.2, asymptotic zero distribution remark for $\tilde{B}_{\vec{n}}(x) = B_{\vec{n}}(-nx)$ (`MOP_ExpInt_Rev.tex:756`, `arXiv:2211.04858v2`)**:
   - *Source remark*: Line 756 remarks that the asymptotic zero distribution $\nu$ of $\tilde{B}_{\vec{n}}(x) = B_{\vec{n}}(-nx)$ equals the asymptotic zero distribution $\mu$ of $\tilde{P}_{\vec{n}}(x)$ (and hence that $B_{\vec{n}}(nx)$ has asymptotic zero distribution equal to the reflection of $\mu$ over $0$).
   - *Clarification*: Because $\deg B_{n_1, n_2} = n_2 - 1$ (rather than $n = n_1 + n_2$), normalizing by $n_2 - 1$ while scaling the argument by $n$ yields a scaled Vieta mean zero converging to $q_2^2 / (1 + q_2)$, which strictly differs from the first moment $1 / (1 + q_2)$ of $\mu = \mathrm{azdMeasure}\ q_1\ q_2$ for all $0 \le q_2 \le 1/2$. In the Nikishin regime $\nu > -1$, $B_{n_1, n_2}(-n x)$ is a nonzero scalar multiple of the iterated differential operator `typeIIDiffOp (α + ν) (n₁ + n₂ - 1) (genLaguerre ℝ ν (n₂ - 1))` composed with $n X$, so all $n_2 - 1$ zeros are simple, real, positive, and uniformly bounded in $(0, 5]$ for large $n$. Consequently, neither the real nor the complex empirical probability measure of the zeros of $\tilde{B}_{\vec{n}}$ converges weakly to $\mu$ for any $0 \le q_2 \le 1/2$ (at $(q_1, q_2) = (1, 0)$ with $n_2 = 2$, it converges weakly to $\delta_0$ rather than Marchenko–Pastur $\mu_{1,0}$). No downstream results in the paper depend on this remark.
   - *Lean declarations (`TypeIBZeroAsymptotics.lean`, `TypeIBComplexZeroRefutation.lean`)*:
     - Unconditional $(1, 0)$ refutation and witness: `Papers.arxiv_2211_04858.tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero`, `Papers.arxiv_2211_04858.not_tendsto_rootsEmpiricalProbMeasure_typeIB_one_zero`, `Papers.arxiv_2211_04858.exists_counterexample_typeIB_not_tendsto_azdMeasure_one_zero`.
     - Unconditional $0 \le q_2 \le 1/2$ real and complex refutations and witnesses: `Papers.arxiv_2211_04858.splits_scaledTypeIBPoly`, `Papers.arxiv_2211_04858.le_of_mem_roots_scaledTypeIBPoly`, `Papers.arxiv_2211_04858.typeIB_mean_zero_ne_azdMeasure_mean`, `Papers.arxiv_2211_04858.not_tendsto_rootsEmpiricalProbMeasure_typeIB_of_pos`, `Papers.arxiv_2211_04858.exists_counterexample_typeIB_not_tendsto_azdMeasure_half`, `Papers.arxiv_2211_04858.not_tendsto_complexRootsEmpiricalProbMeasure_typeIB_of_pos`, `Papers.arxiv_2211_04858.exists_counterexample_complex_typeIB_not_tendsto_azdMeasure_half`.

8. **Section 4.1.2, fourth-order `${}_3F_3` ODE second additional solution (`MOP_ExpInt_Rev.tex:948`, `arXiv:2211.04858v2`)**:
   - *Source display*: Line 948 displays $x^{-\beta} \, {}_3F_3(-n_2 - \alpha - \nu + 1, m_1 + \alpha - \beta + 1, m_2 + 1; -\beta - \nu + 1, \alpha - \beta + 1, -\beta + 1; -x)$ as a fundamental solution of the fourth-order ODE for $F_{\vec{n},\vec{m}}$.
   - *Clarification and repair*: For the Frobenius branch $x^{1 - b_2} = x^{-\beta}$ with $b_2 = \beta + 1$ and $a_3 = -n_2 - \nu + 1$, the shifted upper parameter $a_3 - b_2 + 1$ equals $-n_2 - \beta - \nu + 1$ (not $-n_2 - \alpha - \nu + 1$).
   - *Lean declarations (`MixedTypeIHypergeometric.lean`)*: Counterexample `Papers.arxiv_2211_04858.mixedTypeI_diff_eq_branch2_literal_counterexample` ($\alpha = 1/2$, $\beta = 1/4$, $\nu = -1/2$, $\vec{n} = (1, 1)$, $\vec{m} = (1, 0)$, $x = 1$, where the literal ${}_3F_3$ terminates at $1$ and the ODE residual is $9/16 \neq 0$); repaired theorem `Papers.arxiv_2211_04858.mixedTypeI_diff_eq_branch2` (alongside the faithful first branch `Papers.arxiv_2211_04858.mixedTypeI_diff_eq_branch1` for line 947).

9. **Section 2, superdiagonal type I degree boundary when $\nu < -1$ (`MOP_ExpInt_Rev.tex:120, 140`, `arXiv:2211.04858v2`)**:
   - *Boundary behavior*: Section 1 (line 120) proves perfectness for $\nu > -1$, and Section 2 (line 140) states $\deg A_{n,m} = n - 1$ and $\deg B_{n,m} = m - 1$. When $\nu < -1$ ($\nu \notin \mathbb{Z}_{\le -1}$), unique existence (`Papers.arxiv_2211_04858.existsUnique_isNormalizedTypeIMOP`), $\deg B_{n,m} = m - 1$ (`m ≤ n + 1`), and $\deg A_{n,m} = n - 1$ (`m ≤ n`) remain valid, whereas on the superdiagonal $m = n + 1$ ($n \ge 2$) the degree of $A_{n,n+1}$ drops whenever $(\alpha + \nu + n + 1)_{2n} = n! (\nu + 1)_n$. Accordingly, `Papers.arxiv_2211_04858.natDegree_left_of_isNormalizedTypeIMOP` records the sharp disjunction `m ≤ n ∨ -1 < ν`, and `Papers.arxiv_2211_04858.typeI_degree_drop_counterexample` (`TypeI.lean`) constructs an explicit witness at $(n, m) = (2, 3)$, $\alpha = (3 + \sqrt{721})/2$, $\nu = -\alpha$.
