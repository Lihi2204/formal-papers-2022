# Formalization of `arXiv:2212.10979` — *On Gosper-Karaji algebraic Identities*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Hossein Teimoori Faal, *On Gosper-Karaji algebraic Identities* ([arXiv:2212.10979](https://arxiv.org/abs/2212.10979))
- **Source**: `GosperKarajiDec2022.tex` (`arXiv:2212.10979v1`, December 21, 2022)
- **Root module**: `Papers/arxiv_2212_10979.lean` (`Papers.arxiv_2212_10979`)
- **Reusable foundations**: `PaperLib.Algebra.GosperSummation.Defs`, `PaperLib.Algebra.GosperSummation.Decomposition`, `PaperLib.Algebra.GosperSummation.Algorithm`, `PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`, `PaperLib.Combinatorics.Derangements.Analytic`, `PaperLib.NumberTheory.Harmonic.Defs`, `PaperLib.NumberTheory.Harmonic.LinearEulerSum`, `TauCeti.FieldTheory.RatFunc.Mobius`
- **Scope**: Complete `sorry`-free formalization of all compiled sections (Sections 1–4, excluding `%`-commented draft lines) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven statement discrepancies found during formalization are refuted with compiled Lean counterexamples and repaired in `## Formalization Notes`.

## Formalization Notes

Seven statement discrepancies (with machine-checked counterexamples and amended theorems) and minor notation notes are documented in `## Formalization Notes`.

Source: `GosperKarajiDec2022.tex` (*"On Gosper-Karaji algebraic Identities"*, Hossein Teimoori Faal, `arXiv:2212.10979v1`, December 21, 2022).

Each mathematical discrepancy recorded below corresponds to a compiled statement in `GosperKarajiDec2022.tex` (strictly prior to `\end{document}` and excluding `%`-commented draft lines) and is accompanied by a machine-checked Lean 4 counterexample satisfying all standing assumptions, together with the repaired Lean 4 theorem. Minor bound-variable and notation typos are noted separately in [Minor Notation & Exposition Notes](#minor-notation--exposition-notes).

---

## Source & Attribution

- **Title**: *On Gosper-Karaji algebraic Identities*
- **Author(s)**: Hossein Teimoori Faal
- **Source**: [https://arxiv.org/abs/2212.10979](https://arxiv.org/abs/2212.10979) (`arXiv:2212.10979v1`, math.CO, 2022-12-21)
- **Copyright**: Copyright © 2022 Hossein Teimoori Faal (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2212_10979.lean`, `Papers/arxiv_2212_10979/*.lean`) and accompanying `README.md` are an AI-generated formalization adapted from the source preprint: informal definitions, lemmas, theorems, and examples were translated into Lean 4 declarations in `namespace Papers.arxiv_2212_10979` with machine-checked proofs (and statement discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Mathematical Overview

1. **Gosper's Indefinite Hypergeometric Summation Theory (`PaperLib/Algebra/GosperSummation/`)**:
   - Develops translation automorphisms on $K(X)$ via `RatFunc.translationAut`, shift-coprimality `Polynomial.IsShiftCoprime`, and eventual rational-ratio hypergeometric sequence certificates (`Seq.HasRationalRatioFrom`, `Seq.IsHypergeometric`).
   - Proves existence of Gosper's shift-coprime rational-function decomposition $z(X) = \frac{p(X)q(X)}{p(X-1)r(X)}$ over arbitrary fields (`Polynomial.exists_gosperDecomposition`, `RatFunc.exists_gosperDecomposition`), Gosper's polynomiality theorem over characteristic-zero fields (`RatFunc.isPolynomial_of_gosperEquation`), and the bidirectional decision theorem (`Seq.exists_hypergeometric_antidifference_iff_exists_gosperPoly`), alongside a harmonic non-summability proof (`Seq.not_exists_hypergeometric_antidifference_inv_nat` for $1/n$) and a characteristic-`2` sharpness witness (`RatFunc.not_isPolynomial_gosperEquation_zmod_two`).
2. **Karaji's 2D and 3D L-Summing Method (`KarajiSumming.lean`, `ZetaDerangements.lean`)**:
   - `KarajiSumming.lean` proves Karaji's cubic identity (`Papers.arxiv_2212_10979.karaji_sum_cubes`), the 2D and 3D L-summing identities over any additive commutative group (`Papers.arxiv_2212_10979.karaji_L_sum_2d`, `Papers.arxiv_2212_10979.karaji_L_sum_3d`), the univariate specialization (`Papers.arxiv_2212_10979.karaji_L_sum_univariate`), and refutes plus repairs Eq. (4) and Example 1.3 (Formalization notes 1–2).
   - `ZetaDerangements.lean` proves the quadratic Euler zeta series $\sum_{k=1}^\infty \zeta_k(s)/k^s = (\zeta^2(s) + \zeta(2s))/2$ (`Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`), the incomplete-Gamma integral and L-summing identities for derangements (`Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_integral`, `Papers.arxiv_2212_10979.incompleteGamma_eq_upperIncompleteGamma`, `Papers.arxiv_2212_10979.karaji_derangements_sum`), and refutes plus repairs Example 1.4 (Note 3).
3. **Hypergeometric Sequences & Gosper Correctness (`GosperAlgorithm.lean`, `GosperCorrectness.lean`)**:
   - `GosperAlgorithm.lean` verifies Section 2.1 Eq. (5) (`Papers.arxiv_2212_10979.isHypergeometric_real_iff_from_one`), Examples 2.1–2.2 ($n!$ and $\binom{n}{k}$ in $n$ and $k$), Remark 2.3 ($n^k$ in $k$, plus Note 4 showing $n^k$ is also hypergeometric in $n$, contrasted with $2^{n^2}$), creative telescoping, Eq. (6), and difference closure.
   - `GosperCorrectness.lean` proves Lemma 2.4 Eq. (7) (`Papers.arxiv_2212_10979.lemma24_gosper_decomposition`), both rational-function and pointwise real-sequence counterexamples for Theorem 2.5 (Note 5), and the amended Theorem 2.5 (`Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`, `Papers.arxiv_2212_10979.thm25_gosper_correctness`) with an unconditional joint-hypothesis witness (`Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`).
4. **General $m$-Dimensional Gosper-Karaji Framework & Examples (`GosperKaraji.lean`, `Examples.lean`, `ExamplesExtra.lean`)**:
   - `GosperKaraji.lean` derives the $m = 2$ and $m = 3$ multiplication-table formulas from 2D/3D Karaji L-summing (`Papers.arxiv_2212_10979.karaji_mulTable_2d_sum`, `Papers.arxiv_2212_10979.karaji_mulTable_3d_sum`), establishes the general $m$-dimensional remainder identity $t_k R_m(s_k, t_k) = s_k^m - s_{k-1}^m$ (`Papers.arxiv_2212_10979.mul_gosperKarajiRemainder_eq_pow_sub_pow`, `Papers.arxiv_2212_10979.sum_Icc_mul_gosperKarajiRemainder`), refutes the printed $m=3$ and general-$m$ typos (Note 6), and proves Example 3.1.
   - `Examples.lean` and `ExamplesExtra.lean` prove all identities of Examples 4.1–4.4 (including Gosper solvability/obstruction proofs for $k$, $1/k$, $1/(k(k+1))$, and $(4k+1)k!/(2k+1)!$, plus Note 7).

## Source-to-Lean Correspondence

| Paper Item (`GosperKarajiDec2022.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Cubic sum (L106) & Eq. (1) | `KarajiSumming.lean` | `Papers.arxiv_2212_10979.karaji_sum_cubes`, `Papers.arxiv_2212_10979.karaji_L_sum_2d`, `Papers.arxiv_2212_10979.karaji_L_sum_2d_zero` |
| Sec. 1, Eq. (2) | `KarajiSumming.lean` | `Papers.arxiv_2212_10979.karaji_L_sum_univariate`, `Papers.arxiv_2212_10979.karaji_L_sum_univariate_mul`, `Papers.arxiv_2212_10979.karaji_L_sum_univariate_one` |
| Sec. 1, Ex. 1.1 (zeta) & Ex. 1.2 (derangements) | `ZetaDerangements.lean` | `Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`, `Papers.arxiv_2212_10979.incompleteGamma_eq_upperIncompleteGamma`, `Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_integral`, `Papers.arxiv_2212_10979.karaji_derangements_sum` |
| Sec. 1, Eq. (3), Eq. (4), Ex. 1.3 | `KarajiSumming.lean` | `Papers.arxiv_2212_10979.karaji_L_sum_3d`, `Papers.arxiv_2212_10979.erratum1_specialTwoDim_counterexample`, `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate`, `Papers.arxiv_2212_10979.erratum2_binomial_counterexample`, `Papers.arxiv_2212_10979.sum_Icc_mul_choose_eq`, `Papers.arxiv_2212_10979.sum_Icc_mul_choose_inner_eq` |
| Sec. 1, Ex. 1.4 (3D partial zeta) | `ZetaDerangements.lean` | `Papers.arxiv_2212_10979.erratum3_zeta_3d_counterexample`, `Papers.arxiv_2212_10979.tsum_partialZeta_sq_sub_div_cpow`, `Papers.arxiv_2212_10979.tsum_genHarmonic_sq_sub_div_rpow` |
| Sec. 2.1–2.4, Eq. (5)–(6), Ex. 2.1–2.2, Rem. 2.3 | `GosperAlgorithm.lean` | `Papers.arxiv_2212_10979.isHypergeometric_real_iff_from_one`, `Papers.arxiv_2212_10979.ex21_factorial_isHypergeometric`, `Papers.arxiv_2212_10979.ex22_choose_in_n_isHypergeometric`, `Papers.arxiv_2212_10979.ex22_choose_in_k_ratio`, `Papers.arxiv_2212_10979.ex23_pow_in_k_isHypergeometric`, `Papers.arxiv_2212_10979.erratum4_pow_in_n_isHypergeometric`, `Papers.arxiv_2212_10979.not_isHypergeometric_two_pow_sq`, `Papers.arxiv_2212_10979.sec2_hypergeometric_diff_sub_prev` |
| Sec. 2, Lemma 2.4 (Eq. (7)) & Thm. 2.5 | `GosperCorrectness.lean` | `Papers.arxiv_2212_10979.lemma24_gosper_decomposition`, `Papers.arxiv_2212_10979.erratum5_literal_thm25_counterexample`, `Papers.arxiv_2212_10979.erratum5_literal_thm25_pointwise_counterexample`, `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`, `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`, `Papers.arxiv_2212_10979.thm25_gosper_correctness` |
| Sec. 3, Multiplication table ($m = 2, 3$, general $m$) & Ex. 3.1 | `GosperKaraji.lean` | `Papers.arxiv_2212_10979.partialSumSeq`, `Papers.arxiv_2212_10979.karaji_mulTable_2d_sum`, `Papers.arxiv_2212_10979.gosperKarajiRemainder`, `Papers.arxiv_2212_10979.sum_Icc_mul_gosperKarajiRemainder`, `Papers.arxiv_2212_10979.karaji_mulTable_3d_sum`, `Papers.arxiv_2212_10979.erratum6_m3_counterexample`, `Papers.arxiv_2212_10979.erratum6_general_m_counterexample`, `Papers.arxiv_2212_10979.ex31_m2_nat`, `Papers.arxiv_2212_10979.ex31_m3_nat`, `Papers.arxiv_2212_10979.ex31_m4_nat` |
| Sec. 4, Ex. 4.1 (`t_k = k`) & Ex. 4.2 (`t_k = 1/k`) | `Examples.lean` | `Papers.arxiv_2212_10979.ex41_gosper_antidiff`, `Papers.arxiv_2212_10979.ex41_item1`, `Papers.arxiv_2212_10979.ex41_item2`, `Papers.arxiv_2212_10979.ex41_item3`, `Papers.arxiv_2212_10979.ex42_gosper_fail`, `Papers.arxiv_2212_10979.ex42_item1`, `Papers.arxiv_2212_10979.ex42_item2`, `Papers.arxiv_2212_10979.ex42_item3` |
| Sec. 4, Ex. 4.3 (`1/(k(k+1))`) & Ex. 4.4 (`(4k+1)k!/(2k+1)!`) | `ExamplesExtra.lean` | `Papers.arxiv_2212_10979.ex43_gosper_antidiff`, `Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample`, `Papers.arxiv_2212_10979.ex43_item1`, `Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`, `Papers.arxiv_2212_10979.ex43_item2_repaired`, `Papers.arxiv_2212_10979.ex43_item3`, `Papers.arxiv_2212_10979.ex44_gosper_antidiff`, `Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted`, `Papers.arxiv_2212_10979.ex44_item1`, `Papers.arxiv_2212_10979.ex44_item2` |

## Building

```bash
lake build
```

## Formalization note 1 — Missing Cross-Sum Term in Bivariate 3D L-Summing (Eq. (4))

1. **Source location**: `GosperKarajiDec2022.tex`, Section 1, Eq. (4) (lines 216–219):
   $$\sum_{k=0}^{n}\left(\sum_{i=0}^{k}\sum_{j=0}^{k}f(i,j)+\sum_{i=0}^{k}k f(k,j)-k f(k,k)\right)=(n+1)\sum_{i=0}^{n}\sum_{i=0}^{n}f(i,j).$$
2. **Discrepancy & counterexample**:
   - Substituting $a_{ijk} = f(i, j)$ into the 0-indexed 3D L-summing equation yields three face contributions $\sum_{i=0}^k \sum_{j=0}^k f(i, j) + (k + 1) \sum_{j=0}^k f(k, j) + (k + 1) \sum_{i=0}^k f(i, k)$ minus three edge intersections $\sum_{j=0}^k f(k, j) + (k + 1) f(k, k) + \sum_{i=0}^k f(i, k)$ plus $f(k, k)$, simplifying to
     $$\sum_{i=0}^k \sum_{j=0}^k f(i, j) + k \sum_{j=0}^k f(k, j) + k \sum_{i=0}^k f(i, k) - k f(k, k).$$
   - Beyond bound-variable typos (`\sum_{i=0}^k k f(k, j)` and `\sum_{i=0}^n \sum_{i=0}^n`), the printed LHS omits the entire second cross-sum term $k \sum_{i=0}^k f(i, k)$. For $n = 1$ and $f(0, 1) = 1$ (and $0$ elsewhere), the single-term LHS evaluates to $1 \neq 2 = 2 \sum_{i,j=0}^1 f(i, j)$.
3. **Compiled Lean counterexample** (`Papers/arxiv_2212_10979/KarajiSumming.lean`):
   - `Papers.arxiv_2212_10979.erratum1_specialTwoDim_counterexample`
4. **Repaired Lean theorems** (`Papers/arxiv_2212_10979/KarajiSumming.lean`):
   - `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate` (and
     `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate_mul`)

---

## Formalization note 2 — Binomial Sum Identity (Example 1.3)

1. **Source location**: `GosperKarajiDec2022.tex`, Section 1, Example 1.3 (lines 222–230):
   $$\sum_{k=0}^{n}\sum_{j=0}^{k}k{n\choose k}=3n^2 2^{n-3}+5n 2^{n-3}.$$
2. **Discrepancy & counterexample**:
   - The printed LHS evaluates to $\sum_{k=0}^n k(k + 1) \binom{n}{k} = n(n + 3) 2^{n-2} = (2n^2 + 6n) 2^{n-3}$. At $n = 2$, the LHS equals $10$ whereas the printed RHS equals $3(4) \cdot 2^{-1} + 5(2) \cdot 2^{-1} = 11$.
   - Replacing $\binom{n}{k}$ in the inner sum by $\binom{n}{j}$ produces $\sum_{k=0}^n \sum_{j=0}^k k \binom{n}{j} = 3n^2 2^{n-3} + 5n 2^{n-3}$ for all $n \in \mathbb{N}$ (over $\mathbb{Q}$).
3. **Compiled Lean counterexample** (`Papers/arxiv_2212_10979/KarajiSumming.lean`):
   - `Papers.arxiv_2212_10979.erratum2_binomial_counterexample`
4. **Repaired Lean theorems** (`Papers/arxiv_2212_10979/KarajiSumming.lean`):
   - `Papers.arxiv_2212_10979.sum_Icc_mul_choose_eq` (exact evaluation of the printed LHS)
   - `Papers.arxiv_2212_10979.sum_Icc_mul_choose_inner_eq` (exact identity matching the printed RHS)
   - `Papers.arxiv_2212_10979.karaji_L_sum_3d_bivariate_choose` (actual substitution $f(i, j) = \binom{i}{j}$ in the repaired Eq. (4))

---

## Formalization note 3 — 3D Partial-Zeta Identity (Example 1.4)

1. **Source location**: `GosperKarajiDec2022.tex`, Section 1, Example 1.4 (lines 234–241):
   $$\sum_{k=1}^{\infty}\left(\frac{\zeta_{k}(s)}{k^s}-\frac{\zeta_{k}(s)}{k^{2s}}\right)=\frac{\zeta^{2}(s)-\zeta(3s)}{2}.$$
2. **Discrepancy & counterexample**:
   - Substituting $a_{ijk} = i^{-s} j^{-s} k^{-s}$ into Eq. (3) produces three face sums $\sum_{k=1}^n \zeta_k(s)^2 / k^s$, three edge sums $\sum_{k=1}^n \zeta_k(s) / k^{2s}$, and the diagonal sum $\zeta_n(3s)$, giving
     $$\sum_{k=1}^\infty \left(\frac{\zeta_k(s)^2}{k^s} - \frac{\zeta_k(s)}{k^{2s}}\right) = \frac{\zeta^3(s) - \zeta(3s)}{3}$$
     for $\mathrm{Re}(s) > 1$. The source display omits the square on $\zeta_k(s)$ in the first term and writes exponent $2$ / denominator $2$ on the RHS instead of $3$.
   - At $s = 2$, using $\sum_{k=1}^\infty \zeta_k(2)/k^2 = (\zeta(2)^2 + \zeta(4))/2$ (Example 1.1), the printed equation reduces to $S_{2,4} = (\zeta(4) + \zeta(6))/2$; however $S_{2,4} \ge 1 + (1 + 1/4)/16 = 69/64 = 1.078125$, whereas $(\zeta(4) + \zeta(6))/2 = (\pi^4/90 + \pi^6/945)/2 < 69/64$ (since $\pi < 3.15$).
3. **Compiled Lean counterexample** (`Papers/arxiv_2212_10979/ZetaDerangements.lean`):
   - `Papers.arxiv_2212_10979.erratum3_zeta_3d_counterexample`
4. **Repaired Lean theorems** (`Papers/arxiv_2212_10979/ZetaDerangements.lean`):
   - `Papers.arxiv_2212_10979.sum_partialZeta_sq_sub_div_cpow`
   - `Papers.arxiv_2212_10979.hasSum_partialZeta_sq_sub_div_cpow`
   - `Papers.arxiv_2212_10979.tsum_partialZeta_sq_sub_div_cpow`
   - `Papers.arxiv_2212_10979.tsum_genHarmonic_sq_sub_div_rpow`

---

## Formalization note 4 — Hypergeometricity of $n^k$ in Variable $n$ (Remark 2.3)

1. **Source location**: `GosperKarajiDec2022.tex`, Section 2, Remark 2.3 (lines 296–309):
   *"It is worth to note that the sequence $a_{n,k} = n^k$, for natural numbers $n$ and $k$, is a hypergeometric sequence in $k$. But, it is not hypergeometric in $n$."*
2. **Discrepancy & counterexample**:
   - For every fixed natural number $k \in \mathbb{N}$ and all $n \ge 1$, $a_{n,k} = n^k \neq 0$ and the consecutive ratio
     $$\frac{(n + 1)^k}{n^k} = \frac{p(n)}{q(n)}, \qquad p(X) = (X + 1)^k,\quad q(X) = X^k,$$
     is a rational function of $n$ with $q(n) \neq 0$. Hence $n \mapsto n^k$ **is** hypergeometric in $n$ for every $k \in \mathbb{N}$ (for instance $k = 2$). (Genuine non-hypergeometric sequences in $n$ include $2^{n^2}$, whose ratio $2^{2n+1}$ grows faster than any rational function.)
3. **Compiled Lean counterexamples** (`Papers/arxiv_2212_10979/GosperAlgorithm.lean`):
   - `Papers.arxiv_2212_10979.erratum4_pow_in_n_hasRationalRatio`
   - `Papers.arxiv_2212_10979.erratum4_pow_in_n_isHypergeometric`
   - `Papers.arxiv_2212_10979.erratum4_sq_in_n_counterexample`
4. **Contrast non-hypergeometric witness** (`Papers/arxiv_2212_10979/GosperAlgorithm.lean`):
   - `Papers.arxiv_2212_10979.not_isHypergeometric_two_pow_sq`

---

## Formalization note 5 — Missing Antidifference Hypothesis and Numerator in Theorem 2.5

1. **Source location**: `GosperKarajiDec2022.tex`, Section 2, Theorem 2.5 (lines 384–404):
   *"Let $\frac{t(n)}{t(n-1)}$ be a rational function as above. Then $f(n) = t(n) \frac{p(n)}{q(n+1) t(n)}$, is a polynomial for which $p(n) = q(n+1) f(n) - r(n) f(n-1)$."*
2. **Discrepancy & counterexample**:
   - The printed formula writes $t(n)$ in place of a hypergeometric antidifference $s(n)$ in the numerator (making $t(n)$ cancel so $f(n) = p(n)/q(n+1)$) and omits the hypothesis that $t$ possesses a hypergeometric antidifference $s$.
   - For $t(n) = n$ with Gosper decomposition $(p, q, r) = (X, 1, 1)$ of $n / (n - 1)$, $p(X) / q(X + 1) = X$ (and pointwise $f_{\mathrm{seq}}(n) = t(n) p(n) / (q(n+1) t(n)) = n$) fails the Gosper equation $X - (X - 1) = 1 \neq X$ (already at $n = 2$: $2 \neq 1$). For $t(n) = 1 / n$ with Gosper decomposition $(p, q, r) = (1, X - 1, X)$ of $(n - 1) / n$, $p(X) / q(X + 1) = X^{-1}$ (and pointwise $f_{\mathrm{seq}}(n) = n^{-1}$) is neither a polynomial nor a solution of the Gosper equation (at $n = 2$: $1 \neq -1$).
3. **Compiled Lean counterexamples** (`Papers/arxiv_2212_10979/GosperCorrectness.lean`):
   - `Papers.arxiv_2212_10979.erratum5_literal_thm25_counterexample` (rational-function form)
   - `Papers.arxiv_2212_10979.erratum5_literal_thm25_pointwise_counterexample` (pointwise real-sequence form)
4. **Repaired Lean theorems** (`PaperLib/Algebra/GosperSummation/Algorithm.lean` & `Papers/arxiv_2212_10979/GosperCorrectness.lean`):
   - `RatFunc.isPolynomial_of_gosperEquation`
   - `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`
   - `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`
   - `Papers.arxiv_2212_10979.thm25_gosper_correctness`

---

## Formalization note 6 — Cubic and General $m$-Dimensional Remainder Equations in Section 3

1. **Source location**: `GosperKarajiDec2022.tex`, Section 3 (lines 466–468 and 474–479):
   $$t_k R_k = s_n^3, \quad t_k R_k = 3s_k^2 - 3s_k t_k + t_k^2,$$
   $$t_k R_k = s_n^m, \quad t_k R_k = \binom{m}{1} s_k^{m-1} - \binom{m}{2} s_k^{m-1} t_k + \cdots + (-1)^m \binom{m}{m} t_k^m.$$
2. **Discrepancy & counterexample**:
   - The first equations omit the outer sum $\sum_{k=1}^n$ (violated already at $n = 2, k = 1, t \equiv 1$: $1 \neq 8$).
   - The second equations write $t_k R_k$ where $R_k$ belongs (missing the factor $t_k$: for $t \equiv 2, k = 1, m = 3$, $t_1 R_1 = 8 \neq 4 = 3s_1^2 - 3s_1 t_1 + t_1^2$), and the general $m$-dimensional expansion keeps exponent $m - 1$ instead of $m - j$ on $s_k$ and uses sign $(-1)^m$ instead of $(-1)^{m-1}$ on the last term (for $m = 3, t \equiv 1, k = 2$, $t_2 R_2 = 7 \neq -1 = 3(2)^2 - 3(2)^2(1) - 1^3$).
   - The exact identity for all $m \ge 1$ is $t_k R_m(s_k, t_k) = s_k^m - s_{k-1}^m$ with
     $$R_m(s, t) = \sum_{j=1}^m (-1)^{j-1} \binom{m}{j} s^{m-j} t^{j-1}.$$
3. **Compiled Lean counterexamples** (`Papers/arxiv_2212_10979/GosperKaraji.lean`):
   - `Papers.arxiv_2212_10979.erratum6_m3_counterexample`
   - `Papers.arxiv_2212_10979.erratum6_general_m_counterexample`
4. **Repaired Lean theorems** (`Papers/arxiv_2212_10979/GosperKaraji.lean`):
   - `Papers.arxiv_2212_10979.gosperKarajiRemainder`, `Papers.arxiv_2212_10979.mul_gosperKarajiRemainder_eq_pow_sub_pow`, `Papers.arxiv_2212_10979.sum_Icc_mul_gosperKarajiRemainder`, `Papers.arxiv_2212_10979.karaji_mulTable_3d_sum`

---

## Formalization note 7 — Quadratic Identity in Example 4.3 (Item 2)

1. **Source location**: `GosperKarajiDec2022.tex`, Section 4, Example 4.3, item 2 (lines 722–727):
   $$\sum_{k=1}^n \frac{1}{\binom{k+1}{1}^2} + \frac{1}{4} \sum_{k=1}^n \frac{1}{\binom{k+1}{2}^2} = 1 - \frac{1}{(n + 1)^2}.$$
2. **Discrepancy & counterexample**:
   - At $n = 1$, the printed LHS evaluates to $1/4 + (1/4) \cdot 1 = 1/2$, while the printed RHS evaluates to $1 - 1/4 = 3/4$.
   - For $t_k = \frac{1}{k(k+1)}$ and $s_k = 1 - \frac{1}{k+1} = \frac{k}{k+1}$, applying the $m = 2$ Gosper-Karaji identity $t_k(2s_k - t_k) = s_k^2 - s_{k-1}^2$ yields
     $$2 \sum_{k=1}^n \frac{1}{\binom{k+1}{1}^2} - \frac{1}{4} \sum_{k=1}^n \frac{1}{\binom{k+1}{2}^2} = \left(1 - \frac{1}{n + 1}\right)^2 = \frac{\binom{n}{1}^2}{\binom{n+1}{1}^2}.$$
   - Separately, $1 - (n+1)^{-2}$ equals the telescoping sum $\sum_{k=1}^n \frac{2k + 1}{k^2 (k + 1)^2}$.
3. **Compiled Lean counterexample** (`Papers/arxiv_2212_10979/ExamplesExtra.lean`):
   - `Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`
4. **Repaired Lean theorems** (`Papers/arxiv_2212_10979/ExamplesExtra.lean`):
   - `Papers.arxiv_2212_10979.ex43_item2_repaired`, `Papers.arxiv_2212_10979.ex43_item2_repaired_choose`, `Papers.arxiv_2212_10979.ex43_item2_rhs_telescoping`

---

## Minor Notation & Exposition Notes

These minor typographical or expository points in `GosperKarajiDec2022.tex` are handled cleanly in the formalization without weakening any mathematical statement:

- **Bound-variable typos in Section 1**: Eq. (2) (line 164) writes $\sum_{i=0}^n f(k)$ instead of $\sum_{i=0}^n f(i)$; Example 1.2 writes $f(i) = \Gamma(n+1, -1) = e \times D_n$ (line 192) and $\sum_{i=1}^n D(k)$ (line 197) instead of $i$; Eq. (3) (line 211) writes $\sum_{j=1}^k a_{ikk}$ instead of $\sum_{i=1}^k a_{ikk}$. All corresponding Lean declarations (`Papers.arxiv_2212_10979.karaji_L_sum_univariate`, `Papers.arxiv_2212_10979.karaji_derangements_sum`, `Papers.arxiv_2212_10979.karaji_L_sum_3d`) use the intended bound indices.
- **Example 1.1 domain of convergence** (lines 173–175): writes `$s \in \Re(s)$` where $\mathrm{Re}(s) > 1$ (or $s > 1$ for real $s$) is intended; formalized for `s : ℂ` with `1 < s.re` (`Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`) and `s : ℝ` with `1 < s` (`Papers.arxiv_2212_10979.tsum_genHarmonic_div_rpow`).
- **Equation numbering in Section 2** (lines 259–261, 338–353, 369–372): `GosperKarajiDec2022.tex` assigns equation numbers `(5)` to the hypergeometric ratio display $t_{n+1}/t_n = p(n)/q(n)$ (lines 259–261), `(6)` to the difference-ratio identity $(f_{k+1}/f_k) = (F_{k+1}/F_k - 1)/(1 - F_{k-1}/F_k)$ (lines 338–353), and `(7)` to the Gosper rational-function decomposition in Lemma 2.4 (lines 369–372). All three are formalized (`Papers.arxiv_2212_10979.isHypergeometric_real_iff_from_one`, `Papers.arxiv_2212_10979.sec2_ratio_diff_sub_prev`, `Papers.arxiv_2212_10979.lemma24_gosper_decomposition`).
- **Example 2.2 index range in $k$** (lines 292–293): $\binom{n}{k}$ is hypergeometric in $k$ on the nonzero support $0 \le k < n$ (`Papers.arxiv_2212_10979.ex22_choose_in_k_ratio`, `Papers.arxiv_2212_10979.ex22_choose_in_k_rec`), while vanishing for $k > n$ (`Papers.arxiv_2212_10979.ex22_not_isHypergeometric_choose_in_k`).
- **Section 2 & 3 forward vs. backward antidifference indexing** (lines 314–320, 418–423): prose states $f_k = F_{k+1} - F_k$ while the displayed telescoping sum writes $(F_k - F_0) - (F_{k-1} - F_0) = F_n$ (for $F_0 = 0$, matching $f_k = F_k - F_{k-1}$ used in Lemma 2.4, Theorem 2.5, and Section 3). Both forward (`Papers.arxiv_2212_10979.sec2_creative_telescoping_succ`, `Papers.arxiv_2212_10979.sec2_hypergeometric_diff_succ`, `Papers.arxiv_2212_10979.sum_Icc_sub_succ`) and backward (`Papers.arxiv_2212_10979.sec2_creative_telescoping_prev_of_zero`, `Papers.arxiv_2212_10979.sec2_hypergeometric_diff_sub_prev`, `Papers.arxiv_2212_10979.sum_Icc_sub_prev`) identities and closure theorems are proved.
- **Section 4 Maple transcripts & Example 4.3/4.4 swap** (lines 697–705, 795–796, 801): Example 4.3 reports `gosper(1/(k(k+1))) = FAIL` and $s_k = 2 - k! / (2k + 1)!$, while Example 4.4's Maple box prints `sumtools[gosper](1/(k*(k+1)))` returning $1 - 1/(k+1)$. In Lean, `Papers.arxiv_2212_10979.ex43_gosper_antidiff` certifies that $1 / (k(k + 1))$ admits the hypergeometric antidifference $1 - 1/(k+1)$ (`Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample` refutes $2 - k!/(2k+1)!$ for $1/(k(k+1))$ at $k = 1$), `Papers.arxiv_2212_10979.ex44_gosper_antidiff` certifies the hypergeometric antidifference $-k!/(2k+1)!$ for $(4k+1)k!/(2k+1)!$, and `Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted` shows why the $+2$-shifted partial sum $2 - k!/(2k+1)!$ is not itself hypergeometric. Example 4.4's lead-in mentions $m = 1, 2, 3$ while only items $1$ and $2$ appear in the compiled text (`% \item` on line 830 is commented out).
