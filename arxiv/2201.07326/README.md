# Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shalosh B. Ekhad and Doron Zeilberger, *Automated Counting and
Statistical Analysis of Labeled Trees with Degree Restrictions* (`arXiv:2201.07326v2`, Feb. 1, 2022
revision), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified statement discrepancies between the compiled LaTeX source
`main.tex` (`arXiv:2201.07326v2`, Feb. 1, 2022 revision) and
the true mathematical statements proved in Lean 4. Each entry gives the source location, a
concise explanation of the discrepancy, the Lean counterexample witnessing it on the intended
mathematical domain, and the amended theorem.

---

### 1. Index Shift in the Singleton Forbidden-Degree Sum (`main.tex:122, 126, 131`)

- **Source location**: `main.tex` (`arXiv:2201.07326v2`), lines `118–132` (Part II).
- **Description of discrepancy**:
  For a singleton forbidden degree $F = \{r\}$ ($r \ge 1$) on labeled trees with $n \ge 2$ vertices,
  `main.tex:118` correctly writes the generating-function formula
  $$(n - 2)! \cdot [z^{n - 2}] \left(e^z - \frac{z^{r - 1}}{(r - 1)!}\right)^n.$$
  In the intermediate rewrite on `main.tex:122`, the exponent $r - 1$ of $z$ inside the subtracted
  term is printed as $z^r$:
  $$(n - 2)! \cdot [z^0] \left(e^z - \frac{z^r}{(r - 1)!}\right)^n \cdot \frac{1}{z^{n - 2}}.$$
  This typo propagates into the binomial expansion on `main.tex:126` ($z^{n - 2 - rk}$ in place of
  $z^{n - 2 - (r - 1)k}$) and into the displayed closed-form sum on `main.tex:131`:
  $$\sum_{k = 0}^{\lfloor (n - 2)/r \rfloor} (-1)^k \binom{n}{k} \frac{1}{(r - 1)!^k} \frac{(n - 2)!\,(n - k)^{n - 2 - rk}}{(n - 2 - rk)!}.$$
  Because $(r - 1)k$ is replaced by $rk$, the displayed sum disagrees with the true count of
  labeled trees on $n$ vertices avoiding degree $r$ for $r \ge 2$, $n \ge 3$ (and at $r = 1$, where
  $\lfloor (n - 2)/r \rfloor = n - 2$ truncates the $k \in \{n - 1, n\}$ terms of $(e^z - 1)^n$,
  whereas the repaired upper limit $\lfloor (n - 2)/(r - 1) \rfloor$ requires $r \ge 2$ to avoid
  division by zero).
- **Lean counterexample**:
  - `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_two_three_ne_unshifted_sum` in
    [`DegreeEnumeration.lean`](Papers/arxiv_2201_07326/DegreeEnumeration.lean): for $(r, n) = (2, 3)$ (satisfying all
    standing assumptions $r \ge 2$, $n \ge 2$), every $3$-vertex labeled tree is a path whose center
    has degree $2$, so `degreeAvoidingTreeCount {2} 3 = 0`, whereas the literal `main.tex:131`
    sum evaluates to $3$ (`0 ≠ 3`).
  - `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_two_four_ne_unshifted_sum` in
    [`DegreeEnumeration.lean`](Papers/arxiv_2201_07326/DegreeEnumeration.lean): for $(r, n) = (2, 4)$, there are $4$ labeled
    stars $K_{1,3}$ avoiding degree $2$ (`degreeAvoidingTreeCount {2} 4 = 4`), whereas the literal
    `main.tex:131` sum evaluates to $8$ (`4 ≠ 8`).
- **Formalized statement**:
  Replacing $rk$ by $(r - 1)k$ gives the exact single-sum formula
  $$\sum_{k = 0}^{\lfloor (n - 2)/(r - 1) \rfloor} (-1)^k \binom{n}{k} \frac{1}{(r - 1)!^k} \frac{(n - 2)!\,(n - k)^{n - 2 - (r - 1)k}}{(n - 2 - (r - 1)k)!}$$
  for all $r \ge 2$ and $n \ge 2$, formalized in
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_eq_sum` (and uniformly for all
  $r \ge 1$, $n \ge 2$ in
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_eq_sum_range`).

---

### 2. Denominator of the Limiting Correlation Coefficient (`main.tex:181–191`)

- **Source location**: `main.tex` (`arXiv:2201.07326v2`), lines `179–192` (Part III, Interesting Theorem, fifth bullet).
- **Description of discrepancy**:
  From the asymptotic variance and covariance formulas on `main.tex:168` and `main.tex:176`,
  $$\mathrm{Var}(X_d) \sim \frac{(d - 1)!\,e^{-1} - (d^2 - 4d + 5)e^{-2}}{(d - 1)!^2}\,n, \qquad \mathrm{Cov}(X_{d_1}, X_{d_2}) \sim \frac{2d_1 + 2d_2 - d_1 d_2 - 5}{(d_1 - 1)!(d_2 - 1)!\,e^2}\,n,$$
  the true limiting Pearson correlation coefficient for $1 \le d_1 \ne d_2$ simplifies to
  $$\frac{2d_1 + 2d_2 - d_1 d_2 - 5}{\sqrt{\bigl((d_1 - 1)!\,e - (d_1^2 - 4d_1 + 5)\bigr)\bigl((d_2 - 1)!\,e - (d_2^2 - 4d_2 + 5)\bigr)}} = \frac{2d_1 + 2d_2 - d_1 d_2 - 5}{e \sqrt{\bigl((d_1 - 1)! - (d_1^2 - 4d_1 + 5)e^{-1}\bigr)\bigl((d_2 - 1)! - (d_2^2 - 4d_2 + 5)e^{-1}\bigr)}}.$$
  In `main.tex:181–191`, factoring $(d_1 - 1)!(d_2 - 1)!\,e^2$ into the denominator square root
  instead produced
  $$\frac{2d_1 + 2d_2 - d_1 d_2 - 5}{\sqrt{\bigl(\sqrt{(d_1 - 1)!} - (d_1^2 - 4d_1 + 5)e^{-1}\bigr)\bigl(\sqrt{(d_2 - 1)!} - (d_2^2 - 4d_2 + 5)e^{-1}\bigr)}},$$
  replacing $(d_i - 1)!$ with $\sqrt{(d_i - 1)!}$ and dropping the outer factor $e$ (in the true
  expanded form above, $e$ multiplies the first term $(d_i - 1)!$ inside each factor, whereas
  factoring $e^2$ out of the square root leaves an outer factor $e$).
- **Lean counterexample**:
  For $(d_1, d_2) = (2, 3)$, which satisfies the stated hypothesis $1 < d_1 < d_2$, both inner
  factors $\sqrt{1!} - (2^2 - 8 + 5)e^{-1} = 1 - e^{-1} > 0$ and
  $\sqrt{2!} - (3^2 - 12 + 5)e^{-1} = \sqrt{2} - 2e^{-1} > 0$ are strictly positive
  (`Papers.arxiv_2201_07326.paperDisplayedCorr_radicand_pos_two_three` in
  [`MomentAnalysis.lean`](Papers/arxiv_2201_07326/MomentAnalysis.lean)), so the printed expression has a genuine positive
  radicand; yet it evaluates to $-1 / \sqrt{(1 - e^{-1})(\sqrt{2} - 2e^{-1})} \approx -1.527 < -1$,
  violating Cauchy–Schwarz (`Papers.arxiv_2201_07326.paperDisplayedCorr_lt_neg_one_two_three`) and
  failing to match the true limiting correlation
  (`Papers.arxiv_2201_07326.tendsto_corr_ne_paperDisplayedCorr_two_three`).
- **Formalized statement**:
  The exact limiting correlation `degreeLimitingCorr d₁ d₂` satisfies `|degreeLimitingCorr d₁ d₂| < 1`
  (`abs_degreeLimitingCorr_lt_one`) and equals both displayed amended forms above
  (`degreeLimitingCorr_eq`, `degreeLimitingCorr_eq_exp_neg_one`); empirical correlations converge to
  it (`tendsto_degreeCorr`, `tendsto_degreeCorr_of_one_lt_lt`), and the standardized pair converges
  in distribution to the centered bivariate Gaussian with correlation matrix `bivariateCorrMatrix d₁ d₂`
  (`tendstoInDistribution_stdDegreeVec`, `tendstoInDistribution_empStdDegreeVec` in
  [`AsymptoticNormality.lean`](Papers/arxiv_2201_07326/AsymptoticNormality.lean)).

## Source & Attribution

- **Title**: *Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2022 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07326 (`arXiv:2201.07326v2`, Feb. 1, 2022 revision); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all mathematical theorems, generating-function identities, closed-form
enumeration sums, finite-`n` and asymptotic moments, and univariate and joint bivariate central limit
theorems from `main.tex` (`arXiv:2201.07326v2`) in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), without external pillar axioms or `sorry`.

- **Rigorous proofs vs. experimental sketches**: For the univariate and joint bivariate central limit
  theorems (`Part III`), the preprint's *Sketch of Proof* suggests comparing finitely many computer-algebra
  moments; the formalization instead provides complete proofs for all `1 ≤ d` and `1 ≤ d₁ ≠ d₂` via
  the Prüfer–Poisson conditioning correspondence, compact Fourier inversion, Stirling's formula,
  quadratic characteristic-function expansion, and Cramér–Wold / Slutsky transfer.
- **Computational script claims out of scope**: Interactive Maple procedures (`ETSIM.txt`, `LTseq`,
  `LTrec`, `InfoLT`, `LTseqF`, `LTFpaper`, `LTmom2am`) and external non-rigorous estimated-asymptotics
  output files hosted outside the preprint are outside the scope of the Lean formalization.
- **Verified statement discrepancies (`arXiv:2201.07326v2`)**: Two indexing/simplification discrepancies
  in displayed expressions of `main.tex` (`main.tex:122,126,131` and `main.tex:181-191`) are
  documented alongside compiling Lean counterexamples and amended theorems in
  `## Formalization Notes`.

## Modules & Source Correspondence

All declarations live in `namespace Papers.arxiv_2201_07326` and are re-exported by
`Papers.arxiv_2201_07326` (`Papers/arxiv_2201_07326.lean`):

| Module | Mathematical Content | `main.tex` Coverage (`arXiv:2201.07326v2`) |
|:--- |:--- |:--- |
| [`DegreeEnumeration.lean`](Papers/arxiv_2201_07326/DegreeEnumeration.lean) | Canonical `SimpleGraph (Fin n)` tree sets, Cayley's `n^(n-2)` formula, `1 ∈ P` leaf necessity, multivariate weight enumerator, Important Theorem `(n-2)! [z^(n-2)] (...)^n`, P-recursiveness and D-finiteness for finite `P`, forbidden-degree generating functions, single/double/triple closed-form sums (`T1rn`/`T2rn`/`T3rn`), univariate degree-count PGF and iterated Euler-derivative moment identities, small-`n` benchmarks and singleton-sum counterexamples. | `main.tex:56` (Cayley), `79-83` (Important Theorem), `85-95` (Part I), `108-135` (Part II), `200-217` (weights & PGF) |
| [`MomentAnalysis.lean`](Papers/arxiv_2201_07326/MomentAnalysis.lean) | Uniform measure `uniformTreeMeasure n` on `LabeledTree n`, `degreeCountRV`, leaf specialization, vertex degree sum over `1..n`, Prüfer multiplicity bijection and measure preservation, exact finite-`n` mean, factorial second moment, variance, and covariance, `O(1)` asymptotic expansions (`degreeMeanCoeff`, `degreeVarCoeff > 0`, `degreeCovCoeff`), Pearson correlation convergence (`degreeLimitingCorr`, strict bound `< 1`), and `(d₁, d₂) = (2, 3)` limiting-correlation counterexample. | `main.tex:147-150` (sample space & `X_d`), `160-169` (`E[X_d]`, `Var(X_d)`), `174-192` (`Cov`, correlation) |
| [`AsymptoticNormality.lean`](Papers/arxiv_2201_07326/AsymptoticNormality.lean) | Positive definiteness of `bivariateCovMatrix` and `bivariateCorrMatrix`, diagonal congruence, Prüfer–multinomial–conditioned Poisson Fourier CLT, joint bivariate asymptotic normality (`centeredDegreeVec`, `stdDegreeVec`, `empStdDegreeVec`) to `multivariateGaussian`, univariate CLTs (`tendstoInDistribution_*DegreeRV`), Rényi's `d = 1` leaf CLT, and intended-domain non-vacuity witness `(d₁, d₂) = (2, 3)`. | `main.tex:172` (univariate CLTs), `179-192` (bivariate CLTs) |
