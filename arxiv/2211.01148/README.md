# On Infinite Series of Bessel Functions of the First Kind

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2211.01148v1` (*On Infinite Series of Bessel functions of the First
Kind: $\sum_\nu J_{N\nu+p}(x), \sum_\nu (-1)^\nu J_{N\nu+p}(x)$* by Suk Hyun Sung and Robert
Hovden).

## Source & Attribution

- **Title**: *On Infinite Series of Bessel functions of the First Kind: $\sum_\nu J_{N\nu+p}(x), \sum_\nu (-1)^\nu J_{N\nu+p}(x)$*
- **Author(s)**: Suk Hyun Sung, Robert Hovden
- **Copyright**: Copyright © 2022 Suk Hyun Sung, Robert Hovden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01148 (`arXiv:2211.01148v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formal mathematical statement in the compiled manuscript (`main.tex`,
Introduction, Sections 1–2, Theorems 1–2, Corollaries 1–2, and the post-Corollary 2 generating and
folded series remarks) is formalized with zero `sorry`s, zero external megatheorem axioms, and zero
unproven conjecture hypotheses:

- **General arithmetic-progression Bessel series (Introduction & Sections 1–2, Theorems 1–2)**:
  Unconditional absolute summability of `n ↦ Complex.besselJ n x` over `ℤ`, discrete orthogonality
  of `N`-th roots of unity and odd half-step `N`-th roots of unity, and closed-form `HasSum`,
  `Summable`, and `tsum` evaluations for both $\sum_{\nu=-\infty}^{\infty} J_{N\nu+p}(x)$ and
  $\sum_{\nu=-\infty}^{\infty} (-1)^\nu J_{N\nu+p}(x)$ for all positive integers $N \ge 1$,
  integers $p \in \mathbb{Z}$, and complex or real $x$, together with the general-offset $N = 3$
  formula from the Introduction.
- **Tabulated closed-form series for $1 \le N \le 6$ (Corollaries 1–2)**:
  All $21$ non-alternating closed forms in Corollary 1 and all $21$ alternating closed forms in
  Corollary 2 (`1 ≤ N ≤ 6`, `0 ≤ p < N`), proved in both `HasSum` and `tsum` forms over `ℂ`
  (`Complex.besselJ`) and `ℝ` (`Real.besselJ`), including repaired expressions for $(N, p) = (6, 1)$
  and $(N, p) = (6, 5)$ in Corollary 1.
- **Generating specialization and folded half-infinite alternating series (Section 2 remarks)**:
  Specialization of the Laurent generating series at $t = 1$, the folded even alternating series
  $J_0(x) + 2\sum_{\nu=1}^{\infty} (-1)^\nu J_{2\nu}(x) = \cos(x)$, and the repaired folded odd
  alternating series $2\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x)$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2211.01148v1`) | Lean Module | Key Formalized Contents |
| :--- | :--- | :--- |
| Introduction & Sections 1–2 (`Theorem 1`, `Theorem 2`) | `Papers.arxiv_2211_01148.GeneralSeries` | `summable_norm_besselJ_int`, `sum_rootsOfUnity_zpow`, `sum_odd_rootsOfUnity_zpow`, `hasSum_besselJ_mul_add`, `tsum_besselJ_mul_add`, `tsum_real_besselJ_mul_add`, `hasSum_neg_one_pow_mul_besselJ_mul_add`, `tsum_neg_one_pow_mul_besselJ_mul_add`, `tsum_neg_one_pow_mul_real_besselJ_mul_add`, `hasSum_besselJ_three_mul_add`, `tsum_besselJ_three_mul_add` |
| Section 1 (`Corollary 1`, $1 \le N \le 6$) | `Papers.arxiv_2211_01148.NonAlternatingTable` | General-offset formulas for $N = 4, 5, 6$ and all $21$ closed-form non-alternating series (`hasSum_besselJ_one_zero` through `tsum_real_besselJ_six_five`), including repaired `(6, 1)` and `(6, 5)` expressions |
| Section 2 (`Corollary 2`, $1 \le N \le 6$ & remarks) | `Papers.arxiv_2211_01148.AlternatingTable` | General-offset formulas for $N = 2, 3, 4, 5, 6$, all $21$ closed-form alternating series (`hasSum_neg_one_pow_mul_besselJ_one_zero` through `tsum_neg_one_pow_mul_real_besselJ_six_five`), `tsum_besselJ_mul_one_pow`, `besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_succ`, `two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin` |
| Compiled-source discrepancy counterexamples & benchmarks | `Papers.arxiv_2211_01148.ErrataCounterexamples` | `not_tsum_besselJ_six_mul_add_one_eq_missing_x`, `not_tsum_besselJ_six_mul_add_five_eq_missing_x`, `not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin` (complex and real), and concrete nonzero evaluations |
| Top-level paper export | `Papers.arxiv_2211_01148` | Re-exports all four paper modules |

## Formalization Notes

Three minor repairable typographical omissions in `arXiv:2211.01148v1` (with no broken downstream
dependents) are refuted by machine-checked counterexamples and proved in repaired form (see
[Formalization Notes](#formalization-notes) for full derivations):

1. **Corollary 1, $(N, p) = (6, 1)$** (`main.tex:164`): omits $x$ in
   $\frac{1}{\sqrt{3}}\sin(\frac{\sqrt{3}}{2})$. Disproved at $x = 0$ by
   `Papers.arxiv_2211_01148.not_tsum_besselJ_six_mul_add_one_eq_missing_x` and
   `Papers.arxiv_2211_01148.not_tsum_real_besselJ_six_mul_add_one_eq_missing_x`; repaired to
   $\frac{1}{\sqrt{3}}\sin(\frac{x\sqrt{3}}{2})$ in `Papers.arxiv_2211_01148.tsum_besselJ_six_one`
   and `Papers.arxiv_2211_01148.tsum_real_besselJ_six_one`.
2. **Corollary 1, $(N, p) = (6, 5)$** (`main.tex:168`): omits $x$ in
   $-\frac{1}{\sqrt{3}}\sin(\frac{\sqrt{3}}{2})$. Disproved at $x = 0$ by
   `Papers.arxiv_2211_01148.not_tsum_besselJ_six_mul_add_five_eq_missing_x` and
   `Papers.arxiv_2211_01148.not_tsum_real_besselJ_six_mul_add_five_eq_missing_x`; repaired to
   $-\frac{1}{\sqrt{3}}\sin(\frac{x\sqrt{3}}{2})$ in `Papers.arxiv_2211_01148.tsum_besselJ_six_five`
   and `Papers.arxiv_2211_01148.tsum_real_besselJ_six_five`.
3. **Section 2 post-Corollary 2 odd folded series** (`main.tex:281`):
   omits the factor of $2$ in $\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x)$. Disproved at
   $x = \pi / 2$ (and whenever $\sin(x) \ne 0$) by
   `Papers.arxiv_2211_01148.not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin` and
   `Papers.arxiv_2211_01148.not_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_eq_sin`;
   repaired to $2\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x)$ in
   `Papers.arxiv_2211_01148.two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin` and
   `Papers.arxiv_2211_01148.two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_eq_sin`.

This document records three formula discrepancies identified while formalizing **Suk Hyun Sung and
Robert Hovden**, *"On Infinite Series of Bessel functions of the First Kind:
$\sum_\nu J_{N\nu+p}(x), \sum_\nu (-1)^\nu J_{N\nu+p}(x)$"* (`arXiv:2211.01148v1`, submitted
2022-11-01, `main.tex`). All three are minor repairable typographical
omissions with no broken downstream dependents. Each entry cites the exact compiled-source location
in `arXiv:2211.01148v1`, explains the mathematical discrepancy, points to machine-checked Lean
counterexamples on `Complex.besselJ` and `Real.besselJ`, and gives the repaired theorem proved in
Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Omitted Factor $x$ in Corollary 1 Table Entry $(N, p) = (6, 1)$

- **Source location (`arXiv:2211.01148v1`)**:
  Section 1, Corollary 1 table, row $N = 6, p = 1$ (`main.tex`,
  line 164).
- **Statement discrepancy**:
  The table prints the closed form for $\sum_{\nu=-\infty}^{\infty} J_{6\nu+1}(x)$ as
  \[
    \frac{1}{\sqrt{3}}\sin\left(\frac{\sqrt{3}}{2}\right),
  \]
  omitting the variable $x$ inside the argument of $\sin$. By Theorem 1 at $N = 6, p = 1$, the
  terms for $q = 1, 5$ and $q = 2, 4$ yield
  \[
    \frac{1}{6}\left[2\cos\left(\frac{x\sqrt{3}}{2} - \frac{\pi}{3}\right)
      + 2\cos\left(\frac{x\sqrt{3}}{2} - \frac{2\pi}{3}\right)\right]
    = \frac{1}{\sqrt{3}}\sin\left(\frac{x\sqrt{3}}{2}\right).
  \]
  At $x = 0$, every index $6\nu + 1$ ($\nu \in \mathbb{Z}$) is nonzero, so $J_{6\nu+1}(0) = 0$ and
  the left-hand side sums to $0$, whereas $0 < \frac{\sqrt{3}}{2} < \pi$ gives
  $\frac{1}{\sqrt{3}}\sin\left(\frac{\sqrt{3}}{2}\right) > 0$.
- **Lean counterexamples**:
  `Papers.arxiv_2211_01148.not_tsum_besselJ_six_mul_add_one_eq_missing_x` (over `ℂ`) and
  `Papers.arxiv_2211_01148.not_tsum_real_besselJ_six_mul_add_one_eq_missing_x` (over `ℝ`) in
  `Papers/arxiv_2211_01148/ErrataCounterexamples.lean`, evaluated at $x = 0$ via
  `Papers.arxiv_2211_01148.besselJ_six_mul_add_one_zero`.
- **Repaired formulation**:
  \[
    \sum_{\nu=-\infty}^{\infty} J_{6\nu+1}(x) = \frac{1}{\sqrt{3}}\sin\left(\frac{x\sqrt{3}}{2}\right),
  \]
  proved for all $x \in \mathbb{C}$ and $x \in \mathbb{R}$ in
  `Papers.arxiv_2211_01148.hasSum_besselJ_six_one`,
  `Papers.arxiv_2211_01148.tsum_besselJ_six_one`,
  `Papers.arxiv_2211_01148.hasSum_real_besselJ_six_one`, and
  `Papers.arxiv_2211_01148.tsum_real_besselJ_six_one`
  (`Papers/arxiv_2211_01148/NonAlternatingTable.lean`).

---

### 2. Omitted Factor $x$ in Corollary 1 Table Entry $(N, p) = (6, 5)$

- **Source location (`arXiv:2211.01148v1`)**:
  Section 1, Corollary 1 table, row $N = 6, p = 5$ (`main.tex`,
  line 168).
- **Statement discrepancy**:
  The table prints the closed form for $\sum_{\nu=-\infty}^{\infty} J_{6\nu+5}(x)$ as
  \[
    -\frac{1}{\sqrt{3}}\sin\left(\frac{\sqrt{3}}{2}\right),
  \]
  likewise omitting the variable $x$ inside the argument of $\sin$. By Theorem 1 at $N = 6, p = 5$,
  the terms for $q = 1, 5$ and $q = 2, 4$ yield
  \[
    \frac{1}{6}\left[2\cos\left(\frac{x\sqrt{3}}{2} - \frac{5\pi}{3}\right)
      + 2\cos\left(\frac{x\sqrt{3}}{2} - \frac{10\pi}{3}\right)\right]
    = -\frac{1}{\sqrt{3}}\sin\left(\frac{x\sqrt{3}}{2}\right).
  \]
  At $x = 0$, every index $6\nu + 5$ ($\nu \in \mathbb{Z}$) is nonzero, so the left-hand side sums
  to $0$, whereas $-\frac{1}{\sqrt{3}}\sin\left(\frac{\sqrt{3}}{2}\right) < 0$.
- **Lean counterexamples**:
  `Papers.arxiv_2211_01148.not_tsum_besselJ_six_mul_add_five_eq_missing_x` (over `ℂ`) and
  `Papers.arxiv_2211_01148.not_tsum_real_besselJ_six_mul_add_five_eq_missing_x` (over `ℝ`) in
  `Papers/arxiv_2211_01148/ErrataCounterexamples.lean`, evaluated at $x = 0$ via
  `Papers.arxiv_2211_01148.besselJ_six_mul_add_five_zero`.
- **Repaired formulation**:
  \[
    \sum_{\nu=-\infty}^{\infty} J_{6\nu+5}(x) = -\frac{1}{\sqrt{3}}\sin\left(\frac{x\sqrt{3}}{2}\right),
  \]
  proved for all $x \in \mathbb{C}$ and $x \in \mathbb{R}$ in
  `Papers.arxiv_2211_01148.hasSum_besselJ_six_five`,
  `Papers.arxiv_2211_01148.tsum_besselJ_six_five`,
  `Papers.arxiv_2211_01148.hasSum_real_besselJ_six_five`, and
  `Papers.arxiv_2211_01148.tsum_real_besselJ_six_five`
  (`Papers/arxiv_2211_01148/NonAlternatingTable.lean`).

---

### 3. Omitted Factor of $2$ in Folded Half-Infinite Odd Alternating Series

- **Source location (`arXiv:2211.01148v1`)**:
  Section 2, discussion immediately following Corollary 2 (`main.tex`,
  line 281).
- **Statement discrepancy**:
  After rewriting the $N = 2, p = 0$ alternating series as
  $\sum_{\nu=-\infty}^{\infty} (-1)^\nu J_{2\nu}(x) = J_0(x) + 2\sum_{\nu=1}^{\infty} (-1)^\nu J_{2\nu}(x) = \cos(x)$,
  the text writes for $N = 2, p = 1$:
  \[
    \sum_{\nu=-\infty}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x),
  \]
  omitting the factor of $2$ in front of the one-sided sum $\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x)$.
  For every integer $m \ge 0$, the negative-index term $\nu = -m - 1$ satisfies
  \[
    (-1)^{-m-1} J_{2(-m-1)+1}(x) = (-1)^{-m-1} J_{-(2m+1)}(x)
    = (-1)^{-m-1} (-1)^{2m+1} J_{2m+1}(x) = (-1)^m J_{2m+1}(x)
  \]
  by the integer-order reflection identity $J_{-n}(x) = (-1)^n J_n(x)$. Hence the negative-index
  and nonnegative-index halves contribute equally, giving
  \[
    \sum_{\nu=-\infty}^{\infty} (-1)^\nu J_{2\nu+1}(x)
    = 2\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x),
  \]
  and therefore $\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \frac{1}{2}\sin(x) \ne \sin(x)$
  whenever $\sin(x) \ne 0$ (for example, at $x = \pi / 2$, where the one-sided sum equals $1 / 2$
  while $\sin(\pi / 2) = 1$).
- **Lean counterexamples**:
  `Papers.arxiv_2211_01148.not_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_eq_sin` (over `ℂ`)
  and `Papers.arxiv_2211_01148.not_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_eq_sin`
  (over `ℝ`) at $x = \pi / 2$ (`Papers.arxiv_2211_01148.tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_pi_div_two`),
  together with the general nonzero-sine inequalities
  `Papers.arxiv_2211_01148.tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero`
  and `Papers.arxiv_2211_01148.tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat_ne_sin_of_sin_ne_zero`
  (`Papers/arxiv_2211_01148/ErrataCounterexamples.lean`).
- **Repaired formulation**:
  \[
    2\sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \sin(x),
    \qquad
    \sum_{\nu=0}^{\infty} (-1)^\nu J_{2\nu+1}(x) = \frac{1}{2}\sin(x),
  \]
  proved for all $x \in \mathbb{C}$ and $x \in \mathbb{R}$ in
  `Papers.arxiv_2211_01148.two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin`,
  `Papers.arxiv_2211_01148.hasSum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`,
  `Papers.arxiv_2211_01148.tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`, and their real
  counterparts (`Papers/arxiv_2211_01148/AlternatingTable.lean`).
