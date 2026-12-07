# Formalization of `arXiv:2207.00613v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six minor statement discrepancies observed in `Revision3-arXiv.tex` (`arXiv:2207.00613v2`, initial arXiv publication date `2022-07-01`) during the Lean 4 formalization, together with the amended formulations and counterexamples proved in `Papers.arxiv_2207_00613`.

---

### 1. Index range in the middle formula for $\rho_\infty$ (`Revision3-arXiv.tex:226`)

- **Compiled statement**: The middle equality in the definition of $\rho_\infty(w, v)$ (`Revision3-arXiv.tex:226`) writes
  $$\rho_\infty(w, v) = \frac{2}{n} \max_{1 \le j \le n} \lvert w_A[j] - v_A[j] \rvert,$$
  taking the maximum over $1 \le j \le n$ rather than $1 \le j \le 2n$.
- **Note**: The surrounding formulas at `Revision3-arXiv.tex:225, 227` (as well as the multi-matrix definition at `Revision3-arXiv.tex:580`) maximize over all $1 \le j \le 2n$. Taking $1 \le j \le n$ fails to detect differences in the second half of a word of length $2n$.
- **Counterexample (`WordsAndPaths.lean`)**: `erratum_defn_rhoInfty_half_range_counterexample` constructs `wordABBA` and `wordABAB` in `BalancedWord2 2` ($n = 2$), showing `wordABBA ≠ wordABAB` and `rhoInfty wordABBA wordABAB = 1`, while the truncated maximum over $1 \le j \le 2$ equals $0$.
- **Formalized statement**: `rhoInfty_eq_two_div_sup_abs_prefixCountA` and `rhoInfty_eq_div_sup_abs_prefixCountA_add_B` establish the exact identities over $1 \le j \le 2n$.

---

### 2. Sub-multiplicative norms with $\Vert I_d \Vert > 1$, including the Frobenius norm (`Revision3-arXiv.tex:337, 340–354`)

- **Compiled statement**: At the start of Section 3 (`Revision3-arXiv.tex:337`), $\Vert \cdot \Vert$ denotes an arbitrary sub-multiplicative matrix norm, explicitly mentioning both the operator norm and the Frobenius norm. Lemma `Lemma:Bounded` (`Revision3-arXiv.tex:340–347`) then states
  $$\Vert e^{w[1]/n} \cdots e^{w[2n]/n} \Vert \le e^{\Vert A \Vert + \Vert B \Vert},$$
  deducing $\Vert e^C \Vert \le \sum_{k=0}^\infty \frac{1}{k!} \Vert C \Vert^k = e^{\Vert C \Vert}$ at `Revision3-arXiv.tex:353`.
- **Note**: Sub-multiplicativity gives $\Vert C^k \Vert \le \Vert C \Vert^k$ for $k \ge 1$, but the $k = 0$ term requires $\Vert I_d \Vert \le 1$. Under the Frobenius norm on $M_d(\mathbb{C})$ with $d \ge 2$, $\Vert I_d \Vert_F = \sqrt{d} > 1$, so taking $A = B = 0$ yields $\Vert e^{0} \Vert_F = \sqrt{d} > 1 = e^{\Vert 0 \Vert_F + \Vert 0 \Vert_F}$.
- **Counterexample (`MatrixEstimates.lean`)**: `erratum_lemma_bounded_frobenius_counterexample` exhibits $A = B = 0 \in M_2(\mathbb{C})$ and $n = 1$ under `Matrix.Norms.Frobenius`, proving `‖wordExpProd 0 0 (stdWord2 1)‖ = √2 > Real.exp (‖0‖ + ‖0‖)`.
- **Formalized statement**: `norm_wordExpProd_le_of_norm_one_le` adds the hypothesis `‖(1 : 𝔸)‖ ≤ 1` (instantiated unconditionally for the operator norm in `matrix_operator_norm_wordExpProd_le`), and `norm_wordExpProd_le_max_one_norm_one_mul_exp` gives the sharp general bound `max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖)` valid for every sub-multiplicative norm. Moreover, all downstream estimates (`Lemma:Product-two`, `Prop:one-swap`, the Lie–Trotter bounds, `Thm:Continuity`, `Thm:Main`, and Section 5) are proved without `‖1‖ ≤ 1`—and hence hold unconditionally for the Frobenius norm and arbitrary continuous matrix seminorms—by bounding `‖exp C * X‖ ≤ exp ‖C‖ * ‖X‖` (`norm_exp_mul_le`, `norm_mul_exp_le`) termwise without applying sub-multiplicativity at $k = 0$ alone.

---

### 3. Large-deviation Stirling prefactor, truncation parity, and $0 < \varepsilon < 1$ (`Revision3-arXiv.tex:557, 563`)

- **Compiled statement**: In the Remark at the end of Section 4 (`Revision3-arXiv.tex:554–564`), the large-deviation ratio is written as
  $$\binom{2n}{n - [n\varepsilon]} \sim \sqrt{1 - \varepsilon^2}\, e^{-H(\varepsilon) n} \binom{2n}{n}$$
  (`Revision3-arXiv.tex:557`), where $H(\varepsilon) = (1 + \varepsilon) \ln(1 + \varepsilon) + (1 - \varepsilon) \ln(1 - \varepsilon)$, and convergence of $\sum_n e^{-H(\varepsilon) n}$ is deduced from $H(\varepsilon) \ge 0$ (`Revision3-arXiv.tex:563`).
- **Discrepancies**:
  1. Aside from the inverted prefactor $1 / \sqrt{1 - \varepsilon^2}$ versus $\sqrt{1 - \varepsilon^2}$ in the continuous-parameter Stirling approximation (dividing $\binom{2n}{n(1-\varepsilon)} \sim \frac{2^{2n} e^{-H(\varepsilon) n}}{\sqrt{\pi n (1 - \varepsilon^2)}}$ by $\binom{2n}{n} \sim \frac{2^{2n}}{\sqrt{\pi n}}$), integer-part rounding $[n\varepsilon]$ introduces a fractional-part factor $\left(\frac{1 + \varepsilon}{1 - \varepsilon}\right)^{n\varepsilon - \lfloor n\varepsilon \rfloor}$ that produces parity-dependent subsequential limits at rational $\varepsilon$. At $\varepsilon = 1/2$, the normalized ratio
     $$\frac{\binom{2n}{n - \lfloor n/2 \rfloor}}{\binom{2n}{n} e^{-H(1/2) n}}$$
     converges to $2 / \sqrt{3} = 1 / \sqrt{1 - (1/2)^2}$ along even indices $n = 2m$ and to $(2/\sqrt{3})\cdot\sqrt{3} = 2$ along odd indices $n = 2m + 1$, so no single constant prefactor $c \in \mathbb{R}$ gives $\binom{2n}{n - \lfloor n/2 \rfloor} \sim c\, e^{-H(1/2) n} \binom{2n}{n}$ over all $n \in \mathbb{N}$.
  2. At $\varepsilon = 0$, convexity gives $H(0) = 0$, for which $\sum_{n=0}^\infty e^{-H(0) n} = \sum_{n=0}^\infty 1$ diverges; strict positivity $H(\varepsilon) > 0$ (and geometric series convergence) holds for $0 < \varepsilon < 1$ via strict convexity of $x \mapsto x \ln x$.
- **Counterexamples & formalization (`MainResult.lean`)**: `erratum_remark_largeDev_stirling_counterexample` proves both subsequential limits $2 / \sqrt{3}$ (even $n$) and $2$ (odd $n$) at $\varepsilon = 1/2$ and shows that no constant $c : \mathbb{R}$ yields an asymptotic equivalence over all $n$. `not_summable_exp_neg_largeDevRate_zero` proves divergence of $\sum_n e^{-H(0) n}$, while `largeDevRate_pos`, `summable_exp_neg_largeDevRate_mul`, and `summable_choose_two_mul_sub_div_centralBinom_of_pos` establish $H(\varepsilon) > 0$, exponential series convergence, and Borel–Cantelli summability of the tail ratios for every $\varepsilon \in (0, 1)$.

---

### 4. Omitted divergence condition $p(n) \to \infty$ in Proposition 26(b) (`Revision3-arXiv.tex:650–652`)

- **Compiled statement**: Part (b) of the multi-matrix tail proposition (`Revision3-arXiv.tex:650–652`) states: *"Let $p(n) = o(n^{1/6})$. Then the proportion of words $w \in \mathcal{W}_n$ for which the $\rho_\infty$ distance to the standard word is at least $p(n) / \sqrt{n}$ goes to zero as $n \to \infty$."*
- **Note**: The proof at `Revision3-arXiv.tex:667` invokes Corollary 12 (`Cor:Stirling`, `Revision3-arXiv.tex:312`), which requires $p(n) \to \infty$ (and positivity) in addition to $p(n) = o(n^{1/6})$, and the target word set is $\mathcal{W}_n^{(N)}$ rather than $\mathcal{W}_n$. If $p(n) \to \infty$ is omitted, choosing $p(n) = 1 / \sqrt{n}$ satisfies $p(n) > 0$ and $p(n) = o(n^{1/6})$, but at $N = 2$ the threshold $p(n)/\sqrt{n} = 1/n$ is exceeded by every word other than $\overline{w}$ (since non-standard words differ from $\overline{w}$ by at least $2/n$ in $\rho_\infty$), so the proportion equals $1 - 1/\binom{2n}{n} \to 1 \ne 0$.
- **Counterexample (`SeveralMatrices.lean`)**: `erratum_prop_multi_tail_without_tendsto_atTop` verifies for `N = 2` and `p n = 1 / √n` ($n \ge 1$, `p 0 = 1`) that `∀ n, 0 < p n` and `p =o(n ^ (1 / 6))`, while the proportion tends to `1` and not `0`.
- **Formalized statement**: `tendsto_proportion_rhoInftyMulti_stdWord_ge_zero` includes `hp_pos` and `hp_top : Tendsto p atTop atTop` matching `Cor:Stirling`, and `tendsto_proportion_rhoInftyMulti_stdWord_ge_zero_of_tendsto` proves that `p n → ∞` alone suffices without `p =o(n^{1/6})`.

---

### 5. Step-function scaling in Appendix A (`Revision3-arXiv.tex:741`)

- **Compiled statement**: The remark at `Revision3-arXiv.tex:741` states that $L_w : [0, 1] \to [0, 1]$ takes the value $h_i(w)$ on $\left(\frac{i-1}{n}, \frac{i}{n}\right)$ rather than $h_i(w)/n$.
- **Note**: `Remark:Increasing` (`Revision3-arXiv.tex:477`), Figure 1, and Theorem `Revision3-arXiv.tex:751, 756, 793` use the normalized height $h_i(w)/n \in [0, 1]$, whereas unscaled $h_i(w)$ can exceed $1$ (`h_i(w) ∈ {0, ..., n}`).
- **Counterexample (`ProductSet.lean`)**: `erratum_remark_stepFun_value_counterexample` constructs `w : BalancedWord2 2` (`BBAA`) with `heightB w 0 = 2 ∉ [0, 1]`, while `stepFun w (1 / 4) = 1 ∈ [0, 1]`.

---

### 6. Complex-scalar breakdown of one-dimensional commutator curves in Appendix A (`Revision3-arXiv.tex:797–809`)

- **Compiled statement**: In the closing Remark of Appendix A (`Revision3-arXiv.tex:797–809`), stated in the ambient context of $M_d(\mathbb{C})$, the paper claims that $\mathcal{S}$ is a one-dimensional curve from $e^A e^B$ to $e^B e^A$ whenever (bullet 2, line 803) $[A, B] = s B$ or (bullet 3, lines 805–808) $A = \begin{pmatrix} x & 1 \\ 0 & x \end{pmatrix}, B = \begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$ with $a \neq b$.
- **Note**: The algebraic conjugation identity `exp_conj_of_commutator_smul_complex` and word-product formula `wordExpProd_of_commutator_smul_complex` hold for all $s \in \mathbb{C}$, and the one-dimensional real-segment characterization holds whenever $s \in \mathbb{R}$ (`productClosureSet_of_commutator_smul`) or $a - b \in \mathbb{R}$ (`productClosureSet_upperTriangular_diagonal_of_sub_real`, including `a, b : ℝ`). However, for non-real complex scalars $s \in \mathbb{C} \setminus \mathbb{R}$ or $a - b \in \mathbb{C} \setminus \mathbb{R}$, $\mathcal{S}$ fails to be a one-dimensional curve from $e^A e^B$ to $e^B e^A$:
  - For $A = \operatorname{diag}(2\pi i, 0)$ and $B = E_{12}$ ($[A, B] = (2\pi i) B$, $s = 2\pi i \notin \mathbb{R}$), $e^A e^B = e^B e^A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, yet $w = ABAB$ gives $I_2$, $w = ABBA$ gives $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$, and $w = ABBBBAAA$ ($n = 4$) gives $\begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix} \in \mathcal{S}$, so $\mathcal{S}$ contains three affinely independent points not lying on any real affine line or inside $\{e^{\alpha B} e^A : \alpha \in \mathbb{R}\}$.
  - Even when $e^A e^B \ne e^B e^A$ (e.g., $s = \pi i$ with $A = \operatorname{diag}(\pi i, 0), B = E_{12}$), $e^A e^B = \begin{pmatrix} -1 & -1 \\ 0 & 1 \end{pmatrix}$ and $e^B e^A = \begin{pmatrix} -1 & 1 \\ 0 & 1 \end{pmatrix}$ have real $(1,2)$-entries while $w = ABBA$ yields $\begin{pmatrix} -1 & i \\ 0 & 1 \end{pmatrix} \in \mathcal{S}$, again outside $\{e^{\alpha B} e^A : \alpha \in \mathbb{R}\}$ and outside any real affine line.
  - Symmetrically, for bullet 3 with $x = 0, a = 2\pi i, b = 0$ ($a \neq b$ in $\mathbb{C}$), $e^A e^B = e^B e^A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ while $I_2$, $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$, and $\begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$ all lie in $\mathcal{S}$.
- **Counterexamples & formalization (`ProductSet.lean`, `CommutatorCurves.lean`)**: `erratum_remark_commutator_smul_complex_counterexample` ($s = 2\pi i$), `erratum_remark_commutator_smul_complex_distinct_counterexample` ($s = \pi i$), and `erratum_remark_upperTriangular_diagonal_complex_counterexample` ($x = 0, a = 2\pi i, b = 0$) verify these counterexamples in `M₂(ℂ)`, while `productClosureSet_of_commutator_smul`, `productClosureSet_upperTriangular_diagonal_of_sub_real`, `productClosureSet_upperTriangular_diagonal`, and `wordExpProd_of_commutator_smul_complex` formalize the exact real-scalar 1D curve theorems and the general complex algebraic formula.

## Source & Attribution

- **Title**: *Product of exponentials concentrates around the exponential of the sum*
- **Author(s)**: Michael Anshelevich, Austin Pritchett
- **Copyright**: Copyright © 2022 Michael Anshelevich, Austin Pritchett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00613 (`arXiv:2207.00613v2`); arXiv math.CO (2022); compiled TeX source `Revision3-arXiv.tex` (initial arXiv publication date `2022-07-01`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, example, lemma, proposition, theorem, corollary, and mathematical remark in Sections 1–5 and Appendix Section A of `Revision3-arXiv.tex` (alongside its supporting lattice-path figures `path.pdf`, `shaded-path.pdf`, and `distance-path.pdf`) is formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2207_00613`.

Analytic estimates are proved at full generality in any complete real normed algebra `[NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]`, and specialized to complex square matrices `Matrix ι ι ℂ` under the operator norm (`Matrix.Norms.Operator`), Frobenius norm (`Matrix.Norms.Frobenius`), and arbitrary continuous matrix norms or seminorms `Seminorm ℂ (Matrix ι ι ℂ)`.

Six minor statement discrepancies identified in the compiled LaTeX source (including machine-checked Lean counterexamples and amended formulations) are documented in `## Formalization Notes`.

## Canonical Shared Carriers Reused

- Matrix and Banach-algebra exponentials: `NormedSpace.exp`, `Matrix.exp_diagonal`, `Matrix.exp_add_of_commute`, `Matrix.det_exp`, `Matrix.exp_mul_exp_neg`, `Matrix.exp_neg_mul_exp`
- Matrix norms and seminorms: `Matrix.Norms.Operator`, `Matrix.Norms.Frobenius`, `Seminorm ℂ (Matrix ι ι ℂ)`
- Lipschitz continuity, combinatorics, and asymptotics: `LipschitzWith`, `Nat.centralBinom`, `Nat.multinomial`, `Asymptotics.{IsLittleO, IsBigO, IsEquivalent}`, `Stirling.factorial_isEquivalent_stirling`
- Probability, Borel–Cantelli, and integration: `ProbabilityTheory.uniformOn`, `MeasureTheory.Measure.infinitePi`, `MeasureTheory.measure_limsup_atTop_eq_zero`, `intervalIntegral`, `MeasureTheory.volume`

## Module Organization

Root entry module: [`Papers/arxiv-2207.00613.lean`](Papers/arxiv_2207_00613/).

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2207_00613/Defs.lean) | Defs of $\mathcal{W}_n$, $\rho_{\mathrm{swap}}$, lattice paths, $\rho_1$, $\rho_\infty$, $F$, $L_w$, uniform/product measures | `BalancedWord2`, `stdWord2`, `swapDist2`, `stepFun`, `rho1`, `rhoInfty`, `wordExpProd`, `uniformWordMeasure2`, `productWordMeasure2` |
| [`MultiDefs.lean`](Papers/arxiv_2207_00613/MultiDefs.lean) | Section 5 defs of $\mathcal{W}_n^{(N)}$, $\overline{w}$, $\rho_1$, $\rho_\infty$, $\tau$, $F$, uniform/product measures | `BalancedWord`, `stdWord`, `swapDist`, `rho1Multi`, `rhoInftyMulti`, `tauStat`, `wordExpProdMulti`, `uniformWordMeasure`, `productWordMeasure` |
| [`WordsAndPaths.lean`](Papers/arxiv_2207_00613/WordsAndPaths.lean) | Section 2: `AABB` example, $\rho_1$ formulas, $\rho_\infty$ identities & formalization note, $\rho_1 \le \rho_\infty$, $\rho_1 = \rho_{\mathrm{swap}}/n^2$, Reflection Principle, Stirling corollary | `swapDist2_wordAABB_wordBBAA`, `rho1_eq_sum_abs_prefixCountA`, `rhoInfty_eq_two_div_sup_abs_prefixCountA`, `rho1_eq_inv_sq_mul_swapDist2`, `card_rhoInfty_stdWord2_ge_le`, `eventually_card_rhoInfty_stdWord2_div_le` |
| [`MatrixEstimates.lean`](Papers/arxiv_2207_00613/MatrixEstimates.lean) | Section 3 & Lie–Trotter formula: uniform bound & Frobenius formalization note, two-factor and one-swap estimates, $N$-matrix swap/Lie–Trotter bounds | `norm_wordExpProd_le_of_norm_one_le`, `norm_wordExpProd_le_max_one_norm_one_mul_exp`, `eventually_norm_exp_div_mul_exp_div_le`, `norm_wordExpProd_swapAt2_le`, `tendsto_lieTrotter`, `norm_lieTrotterMulti_sub_exp_sum_le` |
| [`MainResult.lean`](Papers/arxiv_2207_00613/MainResult.lean) | `Thm:Continuity`, Section 4: `Thm:Main`, Borel–Cantelli, a.s. convergence on $\mathcal{W}$, $H(\varepsilon)$ remark & formalization note, non-vacuity check | `lipschitzWith_wordExpProd`, `tendsto_proportion_wordExpProd_lt_sqrt_log_div`, `tendsto_proportion_seminorm_matrix_wordExpProd_lt_sqrt_log_div`, `borel_cantelli_eventually_notMem`, `ae_tendsto_wordExpProd`, `largeDevRate`, `erratum_remark_largeDev_stirling_counterexample`, `nonvacuity_matrix_fin_two_noncommuting` |
| [`SeveralMatrices.lean`](Papers/arxiv_2207_00613/SeveralMatrices.lean) | Section 5: $N=3$ example, $d_{\mathrm{swap}} \le \frac{1}{2} N^2 n^2 \rho_\infty$, $\frac{1}{2}\rho_\infty \le \tau + \frac{1}{n}$, multinomial reflection & tail formalization note, a.s. convergence | `rho1Multi_eq_and_swapDist_ne_example`, `swapDist_le_half_sq_mul_rhoInftyMulti`, `half_rhoInftyMulti_stdWord_le_tauStat_add_inv`, `card_rhoInftyMulti_stdWord_ge_le`, `tendsto_proportion_rhoInftyMulti_stdWord_ge_zero`, `ae_tendsto_wordExpProdMulti` |
| [`ProductSet.lean`](Papers/arxiv_2207_00613/ProductSet.lean) | `Remark:Increasing` & Appendix A: monotone extension $F$, $\mathcal{S}$ compactness/connectedness/determinant, $E_{12}, E_{11}$, quasi-commuting curves | `MonotoneUnitFun`, `l1Dist_discretizeMonotone_le`, `extendedWordExpProd`, `productClosureSet`, `isCompact_productClosureSet`, `isConnected_productClosureSet`, `det_eq_on_productClosureSet`, `wordExpProd_matE12_matE11`, `extendedWordExpProd_matE12_matE11`, `productClosureSet_matE12_matE11`, `productClosureSet_of_commute_commutator` |
| [`CommutatorCurves.lean`](Papers/arxiv_2207_00613/CommutatorCurves.lean) | Appendix A remarks: 1D real-scalar curves for $[A, B] = s B$ and triangular/diagonal pairs, complex `wordExpProd` identity & complex formalization notes counterexamples | `wordExpProd_of_commutator_smul`, `wordExpProd_of_commutator_smul_complex`, `productClosureSet_of_commutator_smul`, `productClosureSet_upperTriangular_diagonal_of_sub_real`, `erratum_remark_commutator_smul_complex_counterexample` |

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using scoped Lean 4 compilation, linters, module-system checks, and axiom verification on `Papers.arxiv_2207_00613`.
