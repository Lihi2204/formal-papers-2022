# Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor mathematical discrepancies identified in the compiled source of Marilena Jianu, Leonard Dăuș, Vlad-Florin Drăgoi, and Valeriu Beiu, *Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots* (`arXiv:2208.14173v1`), together with their Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2208_14173`.

---

### 1. Unshifted Binomial Coefficient in Equation `(14)`

- **Location**: Section 3, Equation `(14)` (`RootsConsecutive-arXiv.tex`, line 258).
- **Published statement**: Following Equation `(12)` (lines 249–250),
  $$\mathrm{Rel}(2, n; p) = \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j + 1}{j} p^{n-j} (1 - p)^j = p^n \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j + 1}{j} \left(\frac{1 - p}{p}\right)^j = p^n P_n(z),$$
  Equation `(14)` (line 258) writes
  $$P_n(z) = \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j}{j} z^j, \quad n = 0, 1, \dots$$
- **Note**: The binomial coefficient in Equation `(14)` drops $+1$ from the upper index $\binom{n - j + 1}{j}$ of Equation `(12)`. For every $n \ge 1$, the unshifted sum $\sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j}{j} z^j$ equals $P_{n-1}(z)$ rather than $P_n(z)$; in particular, at $n = 1$ it evaluates to $1$ whereas $P_1(z) = 1 + z$ by Equation `(16)`.
- **Counterexample and amended statement**:
  - `Papers.arxiv_2208_14173.counterexample_eq3_unshifted` (`CaseKTwo.lean`): proves that at $n = 1$, $\sum_{j=0}^{\lfloor (1+1)/2 \rfloor} \binom{1 - j}{j} z^j = 1 \ne 1 + z = P_1(z)$.
  - `Papers.arxiv_2208_14173.auxPoly_two_unshifted_sum_eq` (`CaseKTwo.lean`): proves that for all $n \ge 1$, $\sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j}{j} z^j = P_{n-1}(z)$.
  - `Papers.arxiv_2208_14173.auxPoly_two_eq_sum_choose` (`CaseKTwo.lean`): proves the amended identity $P_n(z) = \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j + 1}{j} z^j$ for all $n \ge 0$, consistent with Equation `(12)`.

---

### 2. Exponent $z^n$ in the Fibonacci–Jacobsthal Reciprocal Identity, Equation `(27)`

- **Location**: Section 3, Equation `(27)` (`RootsConsecutive-arXiv.tex`, line 337).
- **Published statement**: For the Fibonacci polynomials $F_1(z) = 1$, $F_2(z) = z$, $F_{n+2}(z) = z F_{n+1}(z) + F_n(z)$ and Jacobsthal polynomials $J_1(z) = 1$, $J_n(z) = P_{n-2}(z)$ ($n \ge 2$), Equation `(27)` states
  $$F_n(z) = z^n J_n\!\left(\frac{1}{z^2}\right).$$
- **Note**: Because $F_n(z)$ has degree $n - 1$ for $n \ge 1$ (as shown in Table 1, lines 349–355: $F_1(z) = 1$, $F_2(z) = z$, $F_3(z) = z^2 + 1$, etc.), the reciprocal scaling factor is $z^{n-1}$ rather than $z^n$ (equivalently, $z F_n(z) = z^n J_n(1/z^2)$).
- **Counterexample and amended statement**:
  - `Papers.arxiv_2208_14173.counterexample_eq23_exponent_n` (`CaseKTwo.lean`): proves that at $n = 1$ and $z = 2$, $F_1(2) = 1 \ne 2 = 2^1 J_1(1/2^2)$.
  - `Papers.arxiv_2208_14173.fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval` and `mul_fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval` (`CaseKTwo.lean`): prove that for all $n \ge 1$ and $z \ne 0$, $F_n(z) = z^{n-1} J_n(1/z^2)$ and $z F_n(z) = z^n J_n(1/z^2)$.

---

### 3. Extremal-Modulus Root Index in Remark 4

- **Location**: Section 3, Remark 4 (`RootsConsecutive-arXiv.tex`, lines 394–399).
- **Published statement**: Remark 4 states that for each $n \ge 2$, the largest root of $\mathrm{Rel}(2, n; p)$ in absolute value is obtained for those $j \ne \frac{n+2}{3}$ that minimize the denominator $\left|\cos^2\frac{j\pi}{n+2} - \frac{1}{4}\right|$:
  $$j = \begin{cases} \lfloor n/3 \rfloor + 1, & \text{if } n \not\equiv 1 \pmod 3, \\ \lceil n/3 \rceil + 1, & \text{if } n \equiv 1 \pmod 3. \end{cases}$$
- **Note**: Because $p_{n,j} = 1 + \frac{1}{4\cos^2(j\pi/(n+2)) - 1}$, the "+1" shift breaks the equivalence between minimizing $d_{n,j} = \left|\cos^2\frac{j\pi}{n+2} - \frac{1}{4}\right|$ and maximizing $|p_{n,j}|$: for $j < (n+2)/3$ the denominator $4\cos^2\frac{j\pi}{n+2} - 1$ is positive so $|p_{n,j}| = 1 + \frac{1}{4 d_{n,j}}$, whereas for $j > (n+2)/3$ the denominator is negative so $|p_{n,j}| = \frac{1}{4 d_{n,j}} - 1$. As a consequence:
  1. At $n = 4$ ($4 \equiv 1 \pmod 3$), the formula gives $j = \lceil 4/3 \rceil + 1 = 3$, which lies outside the valid root index range $1 \le j \le \lfloor (4+1)/2 \rfloor = 2$; the unique nonzero root of $\mathrm{Rel}(2, 4; p)$ is $p_{4,1} = 3/2$ at $j = 1 = \lfloor 4/3 \rfloor$.
  2. For every $n = 3m + 1 \ge 4$ ($n \equiv 1 \pmod 3$), the angles for $j = m = \lfloor n/3 \rfloor$ and $j = m + 2 = \lceil n/3 \rceil + 1$ are symmetric around $\pi/3$ ($\frac{\pi}{3} \mp \delta$ with $\delta = \frac{\pi}{3(m+1)}$). Although $j = m + 2$ minimizes $\left|\cos^2\frac{j\pi}{n+2} - \frac{1}{4}\right|$ for $m \ge 2$, the positive root $p_{3m+1,m} > 0$ at $j = m$ always satisfies $|p_{3m+1,m}| - |p_{3m+1,m+2}| = 2 - \frac{1}{4\cos^2\delta - 1} \ge \frac{3}{2} > 0$.
  3. For $n \in \{3, 6, 9\}$ ($n = 3m$ with $1 \le m \le 3$), $j = m + 1 = \lfloor n/3 \rfloor + 1$ minimizes $\left|\cos^2\frac{j\pi}{n+2} - \frac{1}{4}\right|$, but $|p_{n,m}| > |p_{n,m+1}|$ (for example, at $n = 6$, $|p_{6,2}| = 2 > \sqrt{2} = |p_{6,3}|$).
- **Counterexamples and amended statements**:
  - `Papers.arxiv_2208_14173.counterexample_remark4_n_eq_four` (`CaseKTwoRoots.lean`): proves that at $n = 4$, `remark4Index 4 = 3 ∉ Finset.Icc 1 2` and the unique nonzero root of $\mathrm{Rel}(2, 4; p)$ is $p_{4,1} = 3/2$.
  - `Papers.arxiv_2208_14173.counterexample_remark4_n_eq_six` (`CaseKTwoRoots.lean`): proves that at $n = 6$, `denomDist 6 3 < denomDist 6 2` while $|p_{6,3}| = \sqrt{2} < 2 = |p_{6,2}|$.
  - `Papers.arxiv_2208_14173.relPolyTwoRoot_mod_three_eq_one_gt` (`CaseKTwoRoots.lean`): proves that $|p_{3m+1,m+2}| < |p_{3m+1,m}|$ for all $m \ge 1$.
  - `Papers.arxiv_2208_14173.denomDist_remark4Index_le` (`CaseKTwoRoots.lean`): proves that for every $n \ge 2$ with $n \ne 4$, Remark 4's index `remark4Index n` minimizes $\left|\cos^2\frac{j\pi}{n+2} - \frac{1}{4}\right|$ over all valid indices $j \in \{1, \dots, \lfloor (n+1)/2 \rfloor\}$ with $3j \ne n + 2$.
  - `Papers.arxiv_2208_14173.abs_relPolyTwoRoot_le_maxRootIndex` (`CaseKTwoRoots.lean`): proves that for every $n \ge 2$, the repaired index `maxRootIndex n` ($j = \lfloor n/3 \rfloor$ when $n \equiv 1 \pmod 3$ or $n \in \{3, 6, 9\}$, and $j = \lfloor n/3 \rfloor + 1$ otherwise) maximizes $|p_{n,j}|$ over all valid indices $j \in \{1, \dots, \lfloor (n+1)/2 \rfloor\}$ with $3j \ne n + 2$.

---

### 4. Index Shift $z_{n+1, j}$ in Equation `(29)`

- **Location**: Section 3, Equation `(29)` (`RootsConsecutive-arXiv.tex`, line 372).
- **Published statement**: Relying on $z = (1 - p)/p$ from Equation `(13)` and $z_{n,j} = -\frac{1}{4\cos^2(j\pi/(n+2))}$ from Equation `(25)`, Equation `(29)` states
  $$p_{n,j} = \frac{1}{1 + z_{n+1, j}} = 1 + \frac{1}{4\cos^2\frac{j\pi}{n+2} - 1}, \quad j = 1, 2, \dots, \left\lfloor \frac{n+1}{2} \right\rfloor,\; j \ne \frac{n+2}{3}.$$
- **Note**: The middle expression writes $z_{n+1, j}$ in place of $z_{n, j}$. Inverting $z_{n,j} = (1 - p)/p$ gives $p_{n,j} = \frac{1}{1 + z_{n,j}} = 1 + \frac{1}{4\cos^2(j\pi/(n+2)) - 1}$, matching the rightmost expression in Equation `(29)`, whereas replacing $z_{n,j}$ with $z_{n+1,j}$ shifts the cosine argument to $\frac{j\pi}{n+3}$. In particular, at $n = 2$ and $j = 1$, $p_{2,1} = 2$ is a root of $\mathrm{Rel}(2, 2; p) = 2p - p^2$, whereas $\frac{1}{1 + z_{3,1}} < 2$ is not a root of $\mathrm{Rel}(2, 2; p)$.
- **Counterexample and amended statement**:
  - `Papers.arxiv_2208_14173.counterexample_eq26_index_shift` (`CaseKTwoRoots.lean`): proves that $p_{2,1} = 2$, $1 / (1 + z_{3,1}) < p_{2,1}$, and $1 / (1 + z_{3,1})$ is not a root of $\mathrm{Rel}(2, 2; p)$.
  - `Papers.arxiv_2208_14173.relPolyTwoRoot_eq_one_div_one_add_auxPolyTwoRoot` (`CaseKTwoRoots.lean`): proves the repaired relation $p_{n,j} = \frac{1}{1 + z_{n,j}}$ for all $1 \le j \le \lfloor (n + 1)/2 \rfloor$ with $3j \ne n + 2$.

## Source & Attribution

- **Title**: *Consecutive k-out-of-n:F Systems Have Unbounded Roots*
- **Author(s)**: Marilena Jianu, Leonard Dăuș, Vlad-Florin Drăgoi, Valeriu Beiu
- **Copyright**: Copyright © 2022 Marilena Jianu, Leonard Dăuș, Vlad-Florin Drăgoi, Valeriu Beiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14173 (`arXiv:2208.14173v1`); arXiv cs.DM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a Lean 4 formalization of `arXiv:2208.14173v1` (Sections 1–3, Figure 1, and Table 1) in `namespace Papers.arxiv_2208_14173`, building on the global Beraha–Kahane–Weiss theorem for polynomial recurrences formalized in `PaperLib.Analysis.Polynomial.RecurrenceZeroLimits` (together with `LocalZeroLimits`, `RecurrenceBinet`, `RecurrenceDominance`, `RecurrenceMontelEnvelope`, and `RecurrenceModulusTie`). All analytical definitions, graph-theoretic and probabilistic reliability formulations, recurrence identities, explicit formulas, table entries, theorems, and mathematical remarks in Sections 1–3 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or conditional hypotheses. Numerical plots and experimental simulation discussions in Figures 2 and 3 (Section 3, lines 383–391, and Section 4, lines 409–429, comparing linear vs. circular consecutive-$2$-out-of-$n$:$F$ systems empirically) lie outside the proved analytical claims. Four minor typographical discrepancies in Equations `(14)`, `(27)`, and `(29)` and in Remark 4 are documented with Lean 4 counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 & Fig. 1 | Linear consecutive-$k$-out-of-$n$:$F$ system graph $G = (V, E)$, component configurations, two-terminal $S$–$T$ reachability equivalence, i.i.d. Bernoulli($p$) reliability probability | `Papers/arxiv-2208.14173/SystemModel.lean` | `consecutiveSystemGraph`, `HasConsecutiveFailures`, `IsWorkingConfig`, `isWorkingConfig_iff_reachable`, `relPoly_eval_eq_bernoulliHomMeasure_real`, `relPoly_eval_eq_bernoulliHomMeasure_real_reachable`, `consecutiveSystemGraph_fig1_reachable` |
| Section 2, Eqs. `(1)`–`(5)` & `(9)`–`(11)` | Reliability polynomial $R_n(p) = \mathrm{Rel}(k, n; p)$, transformed polynomial $P_n(z)$ with $R_n(p) = p^n P_n((1-p)/p)$, characteristic equation at $z = -1$, periodicity of $P_n(-1)$ mod $k+1$ | `Papers/arxiv-2208.14173/SystemModel.lean` | `relPoly`, `relPoly_eq_sum_workingConfigs`, `auxPoly`, `relPoly_eval_eq_pow_mul_auxPoly_eval`, `charPolyAux`, `charRootNegOne`, `auxPoly_eq_shifted_sum`, `not_isRoot_neg_one_auxPoly_mul_add_one` |
| Section 2, Eqs. `(6)`–`(8)` & Theorems 1–2 | General order-$k$ polynomial recurrences, Binet expansion, limit of zeros, global Beraha–Kahane–Weiss theorem (promoted to `PaperLib/Analysis/Polynomial/{LocalZeroLimits,RecurrenceBinet,RecurrenceDominance,RecurrenceMontelEnvelope,RecurrenceModulusTie,RecurrenceZeroLimits}.lean`), verification of minimality, separability, and global non-proportionality for $P_n(z)$, convergence to $z = -1$, and unboundedness of roots of $\mathrm{Rel}(k, n; p)$ for $k \ge 2$ | `Papers/arxiv-2208.14173/UnboundedRoots.lean`, `PaperLib/Analysis/Polynomial/RecurrenceZeroLimits.lean` | `polyRecurrence`, `polyRecurrence_eval_eq_sum_of_isRoot`, `Polynomial.IsLimitOfZeros`, `Polynomial.beraha_kahane_weiss_recurrence`, `beraha_kahane_weiss_polyRecurrence`, `auxPoly_minimal`, `separable_charPolyAux_neg_one`, `nondeg_charPolyAux`, `isLimitOfZeros_auxPoly_neg_one`, `not_isBounded_relPolyRootUnion` |
| Section 3, Eqs. `(12)`–`(21)`, `(26)`–`(28)` & Table 1 | Case $k = 2$: binomial sum expansions, Binet closed forms for $P_n(z)$ and $\mathrm{Rel}(2, n; p)$, value $P_n(-1/4) = (n+2)/2^{n+1}$, Jacobsthal and Fibonacci polynomial identities and roots | `Papers/arxiv-2208.14173/CaseKTwo.lean` | `coeff_auxPoly_two`, `auxPoly_two_eq_sum_choose`, `relPoly_two_eq_sum_choose`, `auxPoly_two_eval_eq_binet_coeffs`, `auxPoly_two_eval_eq_binet`, `auxPoly_two_eval_neg_quarter`, `relPoly_two_eval_eq_binet`, `jacobsthalPoly`, `fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval`, `fibonacciPolyRoot_def`, `isRoot_fibonacciPoly_fibonacciPolyRoot` |
| Section 3, Eqs. `(22)`–`(25)`, `(29)`, Theorem 3 & Remark 4 | Explicit roots $z_{n,j}$ of $P_n(z)$ and $p_{n,j}$ of $\mathrm{Rel}(2, n; p)$, root simplicity and reality, root closure $\overline{\mathcal{R}} = (-\infty, 0] \cup [4/3, \infty)$, denominator minimization and extremal-modulus root index | `Papers/arxiv-2208.14173/CaseKTwoRoots.lean` | `auxPolyTwoRoot`, `one_div_fibonacciPolyRoot_sq`, `isRoot_auxPoly_two_iff_ratio_pow_eq_one`, `isRoot_auxPoly_two_complex_iff`, `closure_auxPolyTwoRootSet_eq`, `relPolyTwoRoot`, `counterexample_eq26_index_shift`, `isRoot_relPoly_two_complex_iff`, `rootMultiplicity_relPoly_two_complex_eq_one`, `relPolyTwoRoot_injOn`, `closure_relPolyTwoRootSet_eq`, `relPoly_two_roots_real_simple_and_closure`, `denomDist_remark4Index_le`, `abs_relPolyTwoRoot_le_maxRootIndex` |
