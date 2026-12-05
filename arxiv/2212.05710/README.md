# The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings

## Formalization Notes

The following six statement discrepancies appear in `main.tex` (`arXiv:2212.05710v1`). Each item is documented below with a compiling Lean 4 counterexample on genuine members of the corresponding harmonic mapping class in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`, alongside the amended statement proved in the formalization.

### 1. Target-domain boundary distance $d(f(0), \partial f(\mathbb{D}))$ vs. $d(f(0), \partial\mathbb{D})$

- **Source location**: Section 2.1, Theorem 2.1 (p. 8) and Corollary 2.1 (p. 9); Section 2.2, Theorem 2.2 (p. 11) and Corollary 2.2 (p. 11); Section 2.3, Theorem 2.3 (p. 14) and Corollary 2.3 (p. 14).
- **Note**: The theorem and corollary statements write $S^f_{\mu,\lambda,m,N}(r) \le d(f(0), \partial\mathbb{D})$, whereas the proofs (equations (2.2), (2.10), (2.18), (2.19), and (2.22)) establish $S^f_{\mu,\lambda,m,N}(r) \le d(f(0), \partial f(\mathbb{D}))$, the Euclidean distance from $f(0) = 0$ to the boundary of the image domain $f(\mathbb{D})$. For the extremal mappings $f_0 \in \mathcal{P}^0_{\mathcal{H}}(0)$, $f_{1/2} \in \mathcal{P}^0_{\mathcal{H}}(1/2)$, and $f^*_0 \in \mathcal{W}^0_{\mathcal{H}}(0)$, one has $f(0) = 0$ and hence $d(f(0), \partial\mathbb{D}) = 1$, whereas $d(f(0), \partial f(\mathbb{D})) < 1$.
- **Counterexample and formalization**:
  - Counterexamples: `errata_th2_1_target_domain_dist`, `errata_th2_2_target_domain_dist`, and `errata_th2_3_target_domain_dist` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended statements: `refinedBohrRogosinskiSum_le_of_isCloseToConvexPAlpha` (`ClassPAlpha.lean`), `refinedBohrRogosinskiSum_le_of_isClassPM` (`ClassPM.lean`), `refinedBohrRogosinskiSum_le_of_isClassWAlpha` (`ClassWAlphaThm.lean`), and Corollaries 2.1–2.3 bound $S^f_{\mu,\lambda,m,N}(z, r)$ by `boundaryDistAtZero (harmonicMap h g)`.

### 2. The $n = 1$ summand in $G^N_{\alpha, t}(r)$ (Theorem 2.1)

- **Source location**: Section 2.1, Theorem 2.1 (p. 8) and equation (2.6) (p. 9).
- **Note**: The auxiliary finite sum is defined as
  $$G^N_{\alpha, t}(r) := \frac{4(1-\alpha)^2 r^N}{1-r}\mathrm{sgn}(t)\sum_{n=1}^t \frac{1}{n^2},$$
  which uses $4(1-\alpha)^2$ at $n = 1$ instead of $(|a_1| + |b_1|)^2 = 1$ (since $a_1 = 1, b_1 = 0$ for $f \in \mathcal{H}_0$, whereas Lemma 2.1 bounds $|a_n| + |b_n| \le \frac{2(1-\alpha)}{n}$ only for $n \ge 2$). When $\alpha \in (1/2, 1)$, $\mu > 0$, and $N \ge 5$ ($t \ge 2$), one has $4(1-\alpha)^2 < 1$, so at the unique root $R_{\mathrm{paper}} \in (0, 1)$ of the printed equation $\Phi^{N,m,\alpha}_{1,\mu,\lambda,t}(r) = 0$, the extremal mapping $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ satisfies
  $$S^{f_\alpha}_{\mu,\lambda,m,N}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) = d(f_\alpha(0), \partial f_\alpha(\mathbb{D})) + \mu\bigl(1 - 4(1-\alpha)^2\bigr)\frac{R_{\mathrm{paper}}^N}{1 - R_{\mathrm{paper}}} > d(f_\alpha(0), \partial f_\alpha(\mathbb{D})),$$
  violating the main inequality of Theorem 2.1 (e.g., at $\alpha = 3/4, \mu = 1, \lambda = 0, m = 1, N = 5$). Conversely, when $\alpha \in [0, 1/2)$ and $\mu > 0$, $4(1-\alpha)^2 > 1$, so $R_{\mathrm{paper}}$ lies strictly below the sharp Bohr–Rogosinski radius.
- **Counterexample and formalization**:
  - Counterexamples: `paperGAlpha`, `paperPhiPAlphaUnseparated`, `existsUnique_paperPhiPAlphaUnseparated_root`, `errata_th2_1_n1_main_ineq_false`, `errata_th2_1_n1_concrete_witness`, and `errata_th2_1_n1_sharpness_defect` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended definitions and theorems: `correctedGAlpha`, `phiPAlpha`, `bohrRadiusPAlpha`, `refinedBohrRogosinskiSum_le_of_isCloseToConvexPAlpha` (`ClassPAlpha.lean`), and `sharpness_refinedBohrRogosinskiSum_PAlpha` (`ClassPAlphaExtremal.lean`) separate the $n = 1$ summand $1$ from $4(1-\alpha)^2 \sum_{n=2}^t \frac{1}{n^2}$.

### 3. The $n = 1$ summand in $\Phi^N_{M,t}(r)$ (Theorem 2.2)

- **Source location**: Section 2.2, Theorem 2.2 (p. 11) and equation (2.15) (p. 12).
- **Note**: The auxiliary sum is written as
  $$\Phi^N_{M,t}(r) := \frac{4M^2 r^N}{1-r}\mathrm{sgn}(t)\sum_{n=1}^t \frac{1}{n^2(n-1)^2},$$
  whose $n = 1$ summand has denominator $1^2 \cdot 0^2 = 0$. For $f \in \mathcal{P}^0_{\mathcal{H}}(M)$, the normalization $a_1 = 1, b_1 = 0$ gives $(|a_1| + |b_1|)^2 = 1$, while the bound $(|a_n| + |b_n|)^2 \le \frac{4M^2}{n^2(n-1)^2}$ applies for $n \ge 2$ (matching Corollary 2.2(iii)–(iv) at $t = 1$).
- **Counterexample and formalization**:
  - Counterexample: `errata_th2_2_n1_denominator_zero` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended definition and theorem: `correctedPhiPM` and `refinedBohrRogosinskiSum_le_of_isClassPM` in `Papers/arxiv_2212_05710/ClassPM.lean` separate the $n = 1$ term $1$ from $\sum_{n=2}^t \frac{4M^2}{n^2(n-1)^2}$.

### 4. Sharpness defect for $f^*_\alpha$ from the $n = 1$ summand in Theorem 2.3

- **Source location**: Section 2.3, Theorem 2.3 (p. 14) and equation (2.24) (p. 15).
- **Note**: In $\Phi^{N,m,\alpha}_{3,\mu,\lambda,t}(r)$, the sum $\frac{r^N}{1-r}\sum_{n=1}^t \frac{4\mu\,\mathrm{sgn}(t)}{(\alpha n^2 + (1-\alpha)n)^2}$ evaluates at $n = 1$ to $4\mu$, whereas $(|a_1| + |b_1|)^2 = 1$ gives $\mu$. Because $1 < 4$, the upper bound $S^f_{\mu,\lambda,m,N}(r) \le d(f(0), \partial f(\mathbb{D}))$ remains valid on $[0, R_{\mathrm{paper}}]$, but for $\mu > 0$ and $N \ge 3$ ($t \ge 1$) the extremal function $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ satisfies
  $$S^{f^*_\alpha}_{\mu,\lambda,m,N}(R, R) = d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D})) - 3\mu\frac{R^N}{1-R} < d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$$
  at the root $R$, so equation (2.24) does not hold as an equality when $\mu > 0$.
- **Counterexample and formalization**:
  - Counterexamples: `paperPhiWAlphaUnseparated` and `errata_th2_3_sharpness_n1_defect` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended definition and theorems: `phiWAlpha`, `refinedBohrRogosinskiSum_le_of_isClassWAlpha` (`ClassWAlphaThm.lean`), and `sharpness_refinedBohrRogosinskiSum_WAlpha` (`ClassWAlphaExtremalCor.lean`) separate the $n = 1$ term $1$ from $\sum_{n=2}^t \frac{4}{(\alpha n^2 + (1-\alpha)n)^2}$, restoring exact sharpness for all $\mu \ge 0$.

### 5. Unseparated $n = 1$ summands and sharpness defects in Corollary 2.3(i)–(ii)

- **Source location**: Section 2.3, definition of $\mathcal{C}_{m, N}(r)$ and Corollary 2.3(i)–(ii) (p. 14).
- **Note**: In Corollary 2.3(i) ($N = 1, t = 0$), $\mathcal{C}_{m, 1}(r)$ includes the $n = 1$ linear term $\frac{2r}{\alpha + (1-\alpha)} = 2r$ instead of $(|a_1| + |b_1|)r = r$, and the quadratic $\lambda$ series $\sum_{n=1}^\infty \frac{4r^{2n}}{(\alpha n^2 + (1-\alpha)n)^2}$ includes $4r^2$ at $n = 1$ instead of $(|a_1| + |b_1|)^2 r^2 = r^2$. Consequently, at the unique root $R_{\mathrm{paper}} \in (0, 1)$ of the printed equation in Corollary 2.3(i),
  $$S^{f^*_\alpha}_{\mu,\lambda,m,1}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) = d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D})) - R_{\mathrm{paper}} - 3\lambda\frac{R_{\mathrm{paper}}^2}{1 - R_{\mathrm{paper}}} < d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$$
  for all $\alpha \in [0, 1)$, $m \ge 1$, and $\mu, \lambda \ge 0$ (even $\lambda = 0$), and $R_{\mathrm{paper}}$ lies strictly below the true sharp radius across $\mathcal{W}^0_{\mathcal{H}}(\alpha)$, giving a counterexample to best-possibility. Likewise, in Corollary 2.3(ii) ($N = 2, t = 0$), the quadratic $\lambda$ series includes $4r^2$ instead of $r^2$ at $n = 1$, so whenever $\lambda > 0$,
  $$S^{f^*_\alpha}_{\mu,\lambda,m,2}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) = d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D})) - 3\lambda\frac{R_{\mathrm{paper}}^2}{1 - R_{\mathrm{paper}}} < d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D})),$$
  again refuting best-possibility.
- **Counterexample and formalization**:
  - Counterexamples: `paperPhiWAlphaN1Unseparated`, `paperPhiWAlphaN2Unseparated`, `errata_cor_2_3_i_sharpness_n1_defect`, and `errata_cor_2_3_ii_sharpness_n1_defect` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended definitions and theorems: `phiWAlphaN1`, `phiWAlphaN2`, `bohrRadiusWAlphaN1`, `bohrRadiusWAlphaN2`, `existsUnique_bohrRadiusWAlphaN1`, `existsUnique_bohrRadiusWAlphaN2`, `cor_2_3_N1`, `cor_2_3_N2`, `sharpness_cor_2_3_N1`, and `sharpness_cor_2_3_N2` in `Papers/arxiv_2212_05710/ClassWAlphaExtremalCor.lean` separate the $n = 1$ terms ($r$ in the $N = 1$ linear tail and $r^2$ in the $t = 0$ quadratic tail), establishing unique roots and genuine sharpness.

### 6. Omitted factor $\mu$ in Corollary 2.3(iii)–(iv)

- **Source location**: Section 2.3, Corollary 2.3(iii)–(iv) (p. 14).
- **Note**: For $N = 3$ and $N = 4$ ($t = 1$), the determining equations in Corollary 2.3(iii)–(iv) print $+\frac{r^3}{1-r}$ and $+\frac{r^4}{1-r}$ without the factor $\mu$ (in contrast to Corollary 2.1(iii)–(iv) on p. 9 and Corollary 2.2(iii)–(iv) on p. 11, which both include $+\mu\frac{r^3}{1-r}$ and $+\mu\frac{r^4}{1-r}$). When $\mu > 1$, omitting $\mu$ shifts the root strictly to the right so the inequality fails on $f^*_\alpha$ at the printed root.
- **Counterexample and formalization**:
  - Counterexample: `errata_cor_2_3_iii_missing_mu` in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`.
  - Amended definitions and theorems: `phiWAlphaN3`, `phiWAlphaN4`, `bohrRadiusWAlphaN3`, `bohrRadiusWAlphaN4`, `cor_2_3_N3`, `cor_2_3_N4`, `sharpness_cor_2_3_N3`, and `sharpness_cor_2_3_N4` in `Papers/arxiv_2212_05710/ClassWAlphaExtremalCor.lean` include the factor $\mu$ in front of $\frac{r^3}{1-r}$ and $\frac{r^4}{1-r}$.

## Source & Attribution

- **Title**: *The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
- **Author(s)**: Molla Basir Ahamed
- **Copyright**: Copyright © 2022 Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05710 (`arXiv:2212.05710v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2212.05710v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2212_05710`.

Every formalizable result in Section 2 of the paper is formalized, including unique root existence in $(0, 1)$, the main refined Bohr–Rogosinski inequalities, and sharpness on concrete extremal mappings across both $N \ge 5$ (Theorems 2.1–2.3) and $N = 1, 2, 3, 4$ (Corollaries 2.1–2.3):

- **Section 2.1 ($\mathcal{P}^0_{\mathcal{H}}(\alpha)$)**: Coefficient and growth estimates (Lemmas 2.1–2.2), the main refined Bohr–Rogosinski inequality and unique determining root $R^{m,N,t}_{1,\mu,\lambda}(\alpha)$ (Theorem 2.1), sharpness via the extremal mapping $f_\alpha$, and unique roots, inequalities, and sharpness for the small-$N$ cases $N = 1, 2, 3, 4$ (Corollary 2.1).
- **Section 2.2 ($\mathcal{P}^0_{\mathcal{H}}(M)$)**: Coefficient and growth estimates (Lemmas 2.3–2.4), the main refined Bohr–Rogosinski inequality and unique determining root $R^{m,N,t}_{2,\mu,\lambda}(M)$ (Theorem 2.2), sharpness via the extremal mapping $f_M$, and unique roots, inequalities, and sharpness for the small-$N$ cases $N = 1, 2, 3, 4$ (Corollary 2.2).
- **Section 2.3 ($\mathcal{W}^0_{\mathcal{H}}(\alpha)$), preliminaries**: The analytic characterization $f = h + \overline{g} \in \mathcal{W}^0_{\mathcal{H}}(\alpha) \iff h + \varepsilon g \in \mathcal{W}(\alpha)$ for all $|\varepsilon| = 1$ (Lemma 2.5) and the coefficient and growth estimates (Lemmas 2.6–2.7).
- **Section 2.3 ($\mathcal{W}^0_{\mathcal{H}}(\alpha)$), main results**: The main refined Bohr–Rogosinski inequality and unique determining root $R^{m,N,t}_{3,\mu,\lambda}(\alpha)$ (Theorem 2.3), sharpness via the extremal mapping $f^*_\alpha$, and unique roots, inequalities, and sharpness for the small-$N$ cases $N = 1, 2, 3, 4$ (Corollary 2.3).

Six statement discrepancies in `arXiv:2212.05710v1` (target-domain boundary distance $d(f(0), \partial f(\mathbb{D}))$ vs. $d(f(0), \partial\mathbb{D})$, the unseparated $n = 1$ summands in $G^N_{\alpha, t}(r)$, $\Phi^N_{M,t}(r)$, $\Phi^{N,m,\alpha}_{3,\mu,\lambda,t}(r)$, and Corollary 2.3(i)–(ii), and the missing factor $\mu$ in Corollary 2.3(iii)–(iv)) are amended in the main theorems and corollaries and accompanied by compiling counterexamples in `Papers/arxiv_2212_05710/ErrataCounterexamples.lean`; see `## Formalization Notes`.

## Module Structure

| Source Section / Item | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1–2 definitions, eq. (2.1) | `Papers/arxiv_2212_05710/Basic.lean` | `IsNormalizedHarmonicZero`, `refinedBohrRogosinskiSum`, `boundaryDistAtZero`, `existsUnique_root_Ioo_of_strictMono` |
| Section 2 series & dilogarithm identities | `Papers/arxiv_2212_05710/SeriesIdentities.lean` | `tsum_pow_div_nat_ge_two`, `tsum_pow_div_nat_mul_pred`, `tsum_pow_sq_div_nat_sq_mul_pred_sq` |
| Section 2.1, Lemmas 2.1–2.2, Theorem 2.1 | `Papers/arxiv_2212_05710/ClassPAlpha.lean` | `IsCloseToConvexPAlpha`, `phiPAlpha`, `bohrRadiusPAlpha`, `refinedBohrRogosinskiSum_le_of_isCloseToConvexPAlpha` |
| Section 2.1 extremal mapping & sharpness | `Papers/arxiv_2212_05710/ClassPAlphaExtremal.lean` | `extremalPAlphaFst`, `boundaryDistAtZero_extremalPAlpha`, `sharpness_refinedBohrRogosinskiSum_PAlpha` |
| Section 2.1, Corollary 2.1 ($N = 1, 2, 3, 4$) | `Papers/arxiv_2212_05710/ClassPAlphaCor.lean` | `existsUnique_bohrRadiusPAlphaN1`–`N4`, `cor_2_1_N1`–`N4`, `sharpness_cor_2_1_N1`–`N4` |
| Section 2.2, Lemmas 2.3–2.4, Theorem 2.2 | `Papers/arxiv_2212_05710/ClassPM.lean` | `IsClassPM`, `phiPM`, `bohrRadiusPM`, `refinedBohrRogosinskiSum_le_of_isClassPM` |
| Section 2.2 extremal mapping, sharpness & Corollary 2.2 | `Papers/arxiv_2212_05710/ClassPMExtremalCor.lean` | `extremalPMFst`, `sharpness_refinedBohrRogosinskiSum_PM`, `existsUnique_bohrRadiusPMN1`–`N4`, `cor_2_2_N1`–`N4`, `sharpness_cor_2_2_N1`–`N4` |
| Section 2.3, Lemmas 2.5–2.7 | `Papers/arxiv_2212_05710/ClassWAlpha.lean` | `IsClassWAlpha`, `isClassWAlpha_iff_forall_unit_isClassWAnalytic`, `norm_taylorCoeffZero_add_le`, `radial_lower_le_norm_harmonicMap` |
| Section 2.3, Theorem 2.3 | `Papers/arxiv_2212_05710/ClassWAlphaThm.lean` | `phiWAlpha`, `bohrRadiusWAlpha`, `refinedBohrRogosinskiSum_le_of_isClassWAlpha` |
| Section 2.3 extremal mapping, sharpness & Corollary 2.3 | `Papers/arxiv_2212_05710/ClassWAlphaExtremalCor.lean` | `extremalWAlphaFst`, `sharpness_refinedBohrRogosinskiSum_WAlpha`, `existsUnique_bohrRadiusWAlphaN1`–`N4`, `cor_2_3_N1`–`N4`, `sharpness_cor_2_3_N1`–`N4` |
| Source discrepancy counterexamples | `Papers/arxiv_2212_05710/ErrataCounterexamples.lean` | `errata_th2_1_target_domain_dist`, `errata_th2_1_n1_main_ineq_false`, `errata_th2_1_n1_concrete_witness`, `errata_th2_2_n1_denominator_zero`, `errata_th2_3_sharpness_n1_defect`, `errata_cor_2_3_i_sharpness_n1_defect`, `errata_cor_2_3_ii_sharpness_n1_defect`, `errata_cor_2_3_iii_missing_mu` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_05710
lake exe axioms --module Papers.arxiv_2212_05710
```
