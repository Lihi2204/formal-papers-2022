# Formalization of `arXiv:2211.08334`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Sprung, *La matrice de logarithme en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)*, `arXiv:2211.08334` (submitted 2022-11-15).

## Formalization Notes

The notes below record two statement discrepancies in the compiled source of Florian Sprung, *La matrice de logarithme en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)*, `distributions.tex` (`arXiv:2211.08334`, submitted 2022-11-15), together with compiling counterexamples and repaired Lean 4 statements under standard Lean axioms, followed by minor typographical notes.

### 1. Missing sign factor $\varepsilon^{c(p)+n}$ in the explicit closed form for $R_n$ (`distributions.tex:85`)

- **Source statement (`distributions.tex:84-85`, Section 2)**: After setting $\varepsilon = \epsilon(p) = \pm 1$ (`distributions.tex:80`) and choosing Hecke roots $\alpha, \beta$ of $X^2 - a_p X + \varepsilon p = 0$, the root matrix $R_n$ is defined for $p \ge 3$ by
  $$R_n := \begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix}^{-2-n} \begin{pmatrix} -1 & -1 \\ \beta & \alpha \end{pmatrix}$$
  and written explicitly as
  $$\frac{1}{p^{2+n}} \begin{pmatrix} -\beta^{2+n} & -\alpha^{2+n} \\ \beta^{3+n} & \alpha^{3+n} \end{pmatrix},$$
  and analogously for $p = 2$ with shift $3 + n$ in place of $2 + n$.
- **Note**: Since $\alpha \beta = \varepsilon p$ with $\varepsilon^2 = 1$, the inverse eigenvalues are $\alpha^{-1} = (\varepsilon / p)\beta$ and $\beta^{-1} = (\varepsilon / p)\alpha$. Raising $\begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix}^{-1}$ to the power $c(p) + n$ (where $c(2) = 3$ and $c(p) = 2$ for odd $p$) introduces the factor $\varepsilon^{c(p)+n}$. Whenever $\varepsilon = -1$ and $c(p) + n$ is odd (for instance $p = 3$, $n = 1$), the printed explicit formula differs from the matrix-inverse definition by a sign $-1$ and fails the compatibility relation $\begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix} R_1 = R_0$ (which is valid for Section 1 only because Section 1 restricts to $\epsilon(p) = 1$ at `distributions.tex:53`).
- **Counterexample (`Papers/arxiv-2211.08334/Examples.lean`)**:
  - `printedRootMatrixOdd` defines the printed odd-$p$ explicit formula over $\mathbb{C}_p$.
  - `erratum_printedRootMatrixOdd_ne_rootMatrix` proves `printedRootMatrixOdd 3 α β 1 ≠ rootMatrix 0 (-1) α β 3 1` for every Hecke root pair $(\alpha, \beta)$ at $p = 3$, $a_3 = 0$, $\varepsilon = -1$.
  - `erratum_frobeniusStepMatrix_mul_printedRootMatrixOdd_ne` proves that `frobeniusStepMatrix 0 (-1) 3 * printedRootMatrixOdd 3 α β 1 ≠ printedRootMatrixOdd 3 α β 0`.
  - `exists_erratum_printedRootMatrixOdd` constructs an explicit inhabited witness $(\alpha, \beta) \in \mathbb{C}_3^2$ satisfying all standing hypotheses and both disproofs.
- **Amended formulation (`Papers/arxiv-2211.08334/Defs.lean`)**: `rootMatrix_eq_explicit` proves the corrected identity with prefactor $(\varepsilon / p)^{c(p)+n}$ under `hε : ε ^ 2 = 1`.

### 2. Convergence condition $|a_p| > 0$ vs. $v_p(a_p) > 0$ in Lemme 2.1 (`distributions.tex:91-94`, `134`)

- **Source statement (`distributions.tex:91-94`, Section 2; cf. `distributions.tex:134`, Section 4)**: Lemme 2.1 states that the entries of $\mathcal{Log}_{a_p}(1 + T)$ converge to power series in $\mathbb{Q}_p(\alpha)[[T]]$ *"si $|a_p| > 0$ (cas supersingulier) et on peut dire de même sur les termes dans la première colonne si $|a_p| = 0$"*; similarly, the main theorem statement at `distributions.tex:134` writes *"si $|a_p| > 0$, c.-à-d. dans le cas supersingulier"*.
- **Note**: In Section 1 (`distributions.tex:43`), the ordinary and supersingular cases are defined via the $p$-adic valuation $v_p(\lambda) = 0$ versus $v_p(\lambda) > 0$ (equivalently $v_p(a_p) = 0$ versus $v_p(a_p) > 0$, i.e., $|a_p|_p = 1$ versus $|a_p|_p < 1$). Writing $|a_p| > 0$ and $|a_p| = 0$ conflates the $p$-adic absolute value $|a_p|_p$ with the $p$-adic valuation $v_p(a_p)$: literally, $|a_p|_p = 0$ holds only when $a_p = 0$ (which is supersingular, not ordinary), while ordinary parameters such as $a_3 = 1$ satisfy $|a_3|_3 = 1 > 0$ yet only the first column of $\mathcal{Log}_{a_3}^{(n)}(1 + T)$ converges as $n \to \infty$ (the second column fails to converge).
- **Counterexample (`Papers/arxiv-2211.08334/Examples.lean`)**: At $p = 3$, $a_3 = 1$, $\varepsilon = 1$ over $\mathbb{C}_3$:
  - `erratum_evaluation_frobeniusStepMatrix_pow_norm` proves `‖((frobeniusStepMatrix 1 1 3) ^ n) 0 0‖ = 1` and `‖((frobeniusStepMatrix 1 1 3) ^ n) 0 1‖ = 1` for all $n \ge 1$.
  - `erratum_evaluation_coeff_one_diff_norm` proves that for any ordered Hecke root pair $(\alpha, \beta)$ with $\|\beta\| \le \|\alpha\|$, the linear $T$-coefficient of entry $(0, 1)$ of $\mathcal{Log}_1^{(n+1)}(1 + T) - \mathcal{Log}_1^{(n)}(1 + T)$ has constant norm $9$ for all $n \ge 1$.
  - `erratum_evaluation_not_cauchySeq` and `exists_erratum_evaluation_counterexample` witness `0 < ‖(1 : ℂ_[3])‖` alongside the divergence (`¬ CauchySeq`) of the linear $T$-coefficient of entry $(0, 1)$.
- **Amended formulation (`Papers/arxiv-2211.08334/Evaluation.lean`, `MainTheorem.lean`)**: All supersingular convergence, evaluation, and uniqueness theorems use `‖a_p‖ < 1` (equivalently $v_p(a_p) > 0$), and the ordinary first-column results use `‖a_p‖ = 1` (equivalently $v_p(a_p) = 0$) with `‖β‖ ≤ ‖α‖`.

### Minor Typographical Notes

- **`distributions.tex:67` (Section 1)**: In the odd-$p$ display of $R_n$, the bottom-left entry is printed $\beta^{n+\{3+n\}}$ instead of $\beta^{n+3}$ (as shown by `distributions.tex:85`, which prints $\beta^{3+n}$).
- **`distributions.tex:92-93` (Section 2)**: The display writes $\mathcal{Log}_{a_p}(T)$ evaluated at $T = \zeta_k - 1$ to obtain $\mathcal{Log}_{a_p}(\zeta_k) = \mathcal{Log}_{a_p}^{(k)}(\zeta_k)$; here the power series is $\mathcal{Log}_{a_p}(1 + T)$, evaluated at $T = \zeta_k - 1$ (which equals $1 + T = \zeta_k$, and holds for all $p^k$-th roots of unity $\zeta_k$, primitive or not).
- **`distributions.tex:173, 182, 188` (Section 5)**: In the proof of Proposition 4.1, after defining $\phi_i(x) := \begin{pmatrix} 1 & 0 \\ 0 & \Phi_{p^i}(x) \end{pmatrix}$ at `distributions.tex:172`, lines `173` and `180` write $\phi_0(x), \dots, \phi_{n-1}(x)$ instead of $\phi_1(x), \dots, \phi_n(x)$ from `distributions.tex:82`, line `182` writes $x^{-b_i} \phi_{i+1}$ instead of $x^{-b_i p^i} \phi_{i+1}(x)$ (with lower limit $\sum_{k=0}^{p-1}$), and line `188` writes $x^{-b_i p^i} \phi_i(x) Y$ instead of $x^{-b_i p^i} \phi_{i+1}(x) Y$. `LaurentConstants.lean` uses the exact shifted factors $\Phi_{p^{i+1}}(x)$ and $x^{-b_i p^i}$.

## Source & Attribution

- **Title**: *La matrice de logarithme en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)*
- **Author(s)**: Florian Sprung
- **Copyright**: Copyright © 2022 Florian Sprung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08334 (`arXiv:2211.08334v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Self-contained analytic proofs**: Both the $o(\log_p)$ growth estimate for $\mathcal{Log}_{a_p}(1 + T)$ and the $o(\log_p)$ uniqueness theorem on $p$-adic balls (cited in the paper from Sprung, *Algebra Number Theory* 11(4), 2017, Proposition 4.20) are proved directly in `Evaluation.lean`, `GrowthUniqueness.lean`, and `TwoVariableKronecker.lean`.
- **Generality**: All one-variable and two-variable results are established unconditionally over arbitrary complete ultrametric normed fields $K / \mathbb{Q}_p$ (constructing finite cyclotomic spectral-norm extensions locally inside the proofs when extracting $p^n$-th roots of unity), covering arbitrary $p$-adic primes including $p = 2$, $\varepsilon = \pm 1$, the supersingular case ($\|a_p\| < 1$), and the first column in the ordinary case ($\|a_p\| = 1$).
- **Statement notes**: Two statement discrepancies in `distributions.tex` (the missing sign factor $\varepsilon^{c(p)+n}$ in the explicit closed form for $R_n$, and the condition $|a_p| > 0$ vs. $v_p(a_p) > 0$ in Lemme 2.1) are documented with compiling counterexamples over $\mathbb{C}_3$ and amended formulations in `## Formalization Notes`. Section 1 motivational remarks mentioning modular forms, $p$-adic $L$-functions, and Wach modules are context outside the theorem statements proved in the paper.

## Module Map

- [`Papers/arxiv-2211.08334.lean`](Papers/arxiv_2211_08334/): root export module importing all 12 submodules.
- [`Defs.lean`](Papers/arxiv_2211_08334/Defs.lean): Hecke polynomial `heckePoly`, `IsHeckeRootPair`, Frobenius transition matrix `frobeniusStepMatrix`, root matrix $R_n$ (`rootMatrix`, compatibility `frobeniusStepMatrix_mul_rootMatrix_succ`, explicit closed form `rootMatrix_eq_explicit`), finite-stage logarithm matrices (`logMatrixApprox`, `logMatrixApproxOneAdd`), chromatic digit matrices (`chromaticMatrix`, `zeroDigitMatrix`, `nonzeroDigitMatrix`), and run-length factorization (`zeroRunLengths`, `runLengthMatrixProduct`).
- [`AmiceBounds.lean`](Papers/arxiv_2211_08334/AmiceBounds.lean): ultrametric root norm dichotomy (`norm_roots_of_supersingular`, `norm_roots_of_ordinary`), Amice radius bounds (`amiceRadiusIoo`, `amiceRadius_pow_prime_pow`), and Gauss-norm bounds for cyclotomic factors and prefix products (`norm_restrict_cyclotomic_comp_one_add_sub_p_le`, `norm_restrict_prefixProd_le_one`).
- [`Evaluation.lean`](Papers/arxiv_2211_08334/Evaluation.lean): Fréchet convergence on the open unit disc (`logMatrix`, `tendsto_logMatrixApproxOnOpenDisc_supersingular`, `tendsto_logMatrixApproxOnOpenDisc_ordinary_col0`), $o(p^h)$ Gauss-norm growth (`tendsto_gaussNorm_logMatrix_div_prime_pow_supersingular`, `tendsto_gaussNorm_logMatrix_div_prime_pow_ordinary_col0`), and evaluation at $p^k$-th roots of unity (`evalAt_logMatrix_of_pow_eq_one`, `evalAt_logMatrix_col0_of_pow_eq_one`).
- [`LaurentConstants.lean`](Papers/arxiv_2211_08334/LaurentConstants.lean): Laurent polynomial evaluation `evalLaurent`, root-of-unity constant-term lemma (`sum_evalLaurent_nthRootsFinset`, `sum_evalLaurent_nthRootsFinset_padicComplex`), base-$p$ digits (`padicDigit`, `padicDigitsList`), non-cancellation (`signedBaseP_eq_zero_of_sum_eq_zero`), and algebraic root-sum identity (`sum_rootsOfUnity_logMatrixApprox_padicInt`).
- [`ChromaticProducts.lean`](Papers/arxiv_2211_08334/ChromaticProducts.lean): chromatic matrix vanishing for consecutive nonzero digits (`prod_chromaticMatrix_eq_zero_of_consecutive_nonzero`), vanishing for even interior zero gaps at $a_p = 0$ (`prod_chromaticMatrix_eq_zero_of_ap_zero_of_even_gap`), signed rank-one form for odd runs (`prod_chromaticMatrix_of_ap_zero_of_odd_runs`), and parity non-vanishing characterization (`IsHeckeRootPair.prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff`).
- [`DistributionMatrix.lean`](Papers/arxiv_2211_08334/DistributionMatrix.lean): `DistributionMatrix`, `matrixAmiceTransform`, ball indicators (`ballStageIndicator`, `ballIndicator`), ball evaluations (`evalBall`, `matrixEvalBall`), character integral identity (`stage_addCharExpansion_eq_evalAt`), and finite Fourier inversion (`evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform`, `matrixEvalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform`).
- [`GrowthUniqueness.lean`](Papers/arxiv_2211_08334/GrowthUniqueness.lean): scalar extension (`extendDistribution`, `matrixExtendDistribution`), growth order `IsLittleOLogP`, and $o(\log_p)$ uniqueness (`eq_of_isLittleOLogP_of_forall_evalBall_eq`).
- [`MainTheorem.lean`](Papers/arxiv_2211_08334/MainTheorem.lean): ordinary first-column evaluation (`evalAt_logMatrix_col0_ordinary_of_pow_eq_one`), Proposition 4.1 (`sum_rootsOfUnity_logMatrix_eq`, `sum_rootsOfUnity_logMatrix_ordinary_col0_eq`), `logDistributionMatrix`, `logDistributionCol0`, the Main Theorem (`matrixEvalBall_logDistributionMatrix`, `matrixEvalBall_logDistributionMatrix_one`, `evalBall_logDistributionCol0_ordinary`, `eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq`, `eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq`), and Observations 1 and 2 (`matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero`, `evalBall_logDistributionCol0_ordinary_eq_zero_of_consecutive_nonzero`, `matrixEvalBall_logDistributionMatrix_of_ap_zero_eq_zero_of_even_gap`, `matrixEvalBall_logDistributionMatrix_of_ap_zero_of_odd_runs`, `matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff`).
- [`Examples.lean`](Papers/arxiv_2211_08334/Examples.lean): non-vacuous witnesses over $\mathbb{C}_3$, $\mathbb{C}_2$, and $\mathbb{Q}_3$ (`exists_heckeRootPair_padicComplex`, `exists_supersingular_witness_ap_zero`, `exists_supersingular_witness_prime_two`, `exists_ordinary_witness`, `exists_ordinary_padic_witness`) and compiling counterexamples for Formalization notes 1 and 2 (`exists_erratum_printedRootMatrixOdd`, `exists_erratum_evaluation_counterexample`).
- [`TwoVariableBidisc.lean`](Papers/arxiv_2211_08334/TwoVariableBidisc.lean): open-unit-bidisc convergence `OnOpenBidisc`, bivariate evaluation `twoVarEvalAt`, `twoVarLogMatrix`, root-of-unity evaluation `evalAt_twoVarLogMatrix_of_pow_eq_one`, and two-variable root-sum identity `sum_rootsOfUnity_twoVarLogMatrix_eq`.
- [`TwoVariableEval.lean`](Papers/arxiv_2211_08334/TwoVariableEval.lean): product Amice--Mahler transforms `twoVarProdAmice`, `twoVarLogDistributionMatrix`, bivariate ball evaluation `twoVarEvalBall` / `matrixTwoVarEvalBall`, two-variable Fourier inversion `twoVarEvalBall_eq_inv_pow_mul_sum`, and Kronecker ball formula `matrixTwoVarEvalBall_twoVarLogDistributionMatrix`.
- [`TwoVariableKronecker.lean`](Papers/arxiv_2211_08334/TwoVariableKronecker.lean): bivariate growth condition `IsTwoVarLittleOLogP`, verification `isTwoVarLittleOLogP_twoVarLogMatrix`, uniqueness and characterization (`eq_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq`, `eq_twoVarLogDistributionMatrix_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq`), two-variable Observations 1–2, and $\mathbb{C}_p$ witness `exists_twoVar_supersingular_witness_padicComplex`.

## Source Correspondence

| Source (`distributions.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, `Théorème` (L53–65) | `matrixEvalBall_logDistributionMatrix_one`, `eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq` |
| Section 1, Observation 1 (L71) | `matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero`, `evalBall_logDistributionCol0_ordinary_eq_zero_of_consecutive_nonzero` |
| Section 1, Observation 2 (L72) | `matrixEvalBall_logDistributionMatrix_of_ap_zero_eq_zero_of_even_gap`, `matrixEvalBall_logDistributionMatrix_of_ap_zero_of_odd_runs`, `matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff` |
| Section 2, Def. $\mathcal{Log}_{a_p}^{(n)}, R_n, \mathcal{Log}_{a_p}$ (L79–89) | `logMatrixApprox`, `rootMatrix`, `rootMatrix_eq_explicit`, `logMatrix` |
| Section 2, Lemme 2.1 (L91–97) | `tendsto_logMatrixApproxOnOpenDisc_supersingular`, `tendsto_logMatrixApproxOnOpenDisc_ordinary_col0`, `evalAt_logMatrix_of_pow_eq_one`, `evalAt_logMatrix_col0_ordinary_of_pow_eq_one` |
| Section 3, Defs. (L99–119) | `DistributionMatrix`, `matrixAmiceTransform`, `matrixEvalDistribution` |
| Section 4, `Théorème` (L123–141) | `logDistributionMatrix`, `logDistributionCol0`, `matrixEvalBall_logDistributionMatrix`, `evalBall_logDistributionCol0_ordinary`, `eq_logDistributionMatrix_of_isLittleOLogP_of_forall_evalBall_eq`, `eq_logDistributionCol0_of_isLittleOLogP_of_forall_evalBall_eq` |
| Section 4, Proposition 4.1 (L146–152) | `sum_rootsOfUnity_logMatrix_eq`, `sum_rootsOfUnity_logMatrix_ordinary_col0_eq` |
| Section 5, Lemme 5.1 (L156–164) | `sum_evalLaurent_nthRootsFinset`, `sum_evalLaurent_nthRootsFinset_padicComplex` |
| Section 5, Proof of Proposition (L166–197) | `signedBaseP_eq_zero_of_sum_eq_zero`, `coeff_zero_shifted_logMatrixApprox`, `sum_rootsOfUnity_logMatrixApprox_padicInt` |
| Section 5, `Remarque` (L199–201) | `twoVarLogMatrix`, `twoVarLogDistributionMatrix`, `matrixTwoVarEvalBall_twoVarLogDistributionMatrix`, `eq_twoVarLogDistributionMatrix_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq` |

## Verification

Run the scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_08334'
lake exe axioms --module 'Papers.arxiv_2211_08334'
```
