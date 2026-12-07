# On Some Products Taken Over the Prime Numbers (`arXiv:2207.07957v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"On some products taken over the prime numbers"* by Abdelmalek
Bedhouche and Bakir Farhi (`arXiv:2207.07957v1`).

## Formalization Notes

This document records two minor statement discrepancies encountered while formalizing
`arXiv:2207.07957v1` (*"On some products taken over the prime numbers"*, Abdelmalek Bedhouche and
Bakir Farhi, submitted 2022-07-16), together with their formal counterexamples and sharp repaired
statements in `Papers/arxiv_2207_07957/`. Neither discrepancy affects any of the paper's main
specializations or asymptotic theorems (`Corollary 2.4`, `Proposition 2.5`, `Corollary 2.6`,
Sections 3–4, or the asymptotic bounds in Section 5).

---

### 1. Section 2, Theorem 2.1 (`\label{t1}`, pp. 3–5): Finiteness of Contributing Primes Under Divisibility Monotonicity

- **Source location (`arXiv:2207.07957v1`)**: `main.tex`, lines
  138–151 (`\begin{thm}\label{t1}`).
- **Source statement**: Let $f : \mathbb{N}^* \to \mathbb{R}_+$ satisfy
  $f(\mathbb{N}^* \setminus \{1\}) \subset \mathbb{R}_+^*$, and suppose that
  $\widetilde{f}(n) = f(n) / \log n$ on $\mathbb{N}^* \setminus \{1\}$ is nondecreasing from the
  divisibility partial order $(\mathbb{N}^* \setminus \{1\}, \mid)$ to $(\mathbb{R}_+^*, \le)$.
  Then for every $x \in \mathbb{R}_+$,
  $$\prod_{p\text{ prime}} p^{\lfloor x / f(p) \rfloor} = \mathrm{lcm}\Big\{i_1 \cdots i_k ~;~ k \in \mathbb{N},\; i_1, \dots, i_k \in \mathbb{N}^*,\; f(i_1) + \dots + f(i_k) \le x\Big\}.$$
- **Mathematical note**: Because distinct prime numbers are pairwise incomparable under
  divisibility ($p \nmid q$ for primes $p \neq q$), monotonicity of $\widetilde{f}$ with respect to
  divisibility alone does not force $f(p) \to +\infty$ along the primes. Define
  $f : \mathbb{N}^* \to \mathbb{R}_+$ by $f(1) = 0$, $f(p) = \frac{1}{2}$ for every prime $p$, and
  $f(n) = \log n$ for every composite integer $n \ge 4$. Then $f(\mathbb{N}^* \setminus \{1\})
  \subset (0, +\infty)$, and whenever $a, b \in \mathbb{N}^* \setminus \{1\}$ satisfy $a \mid b$,
  either $a = b$ or $b$ is composite with $\widetilde{f}(b) = 1 > \frac{1}{2 \log 2} \ge
  \widetilde{f}(a)$. However, at $x = 1$, every prime $p$ satisfies
  $\lfloor x / f(p) \rfloor = 2 \ge 1$, so infinitely many primes carry positive exponent on the
  left-hand side, while the right-hand set contains $p^2$ for every prime $p$ and therefore has no
  positive common multiple in $\mathbb{N}^*$.
- **Formal counterexample (`Papers/arxiv_2207_07957/LcmProduct.lean`)**:
  - `Papers.arxiv_2207_07957.boundedPrimeCounterexample` (with hypothesis proofs
    `boundedPrimeCounterexample_nonneg`, `boundedPrimeCounterexample_pos_of_two_le`, and
    `boundedPrimeCounterexample_div_log_dvd_mono`),
  - `Papers.arxiv_2207_07957.not_isNatural_supernaturalPiProd_boundedPrimeCounterexample`,
  - `Papers.arxiv_2207_07957.infinite_boundedFactorProducts_boundedPrimeCounterexample`,
  - `Papers.arxiv_2207_07957.not_exists_pos_common_multiple_boundedPrimeCounterexample`.
- **Formal resolution (`Papers/arxiv_2207_07957/LcmProduct.lean`)**:
  1. At the level of $p$-adic valuations and formal prime products (`TauCeti.Supernatural`), the
     authors' proof in lines 182–219 holds unconditionally with the exact hypotheses of
     Theorem 2.1 (`Papers.arxiv_2207_07957.isGreatest_multiplicity_boundedFactorProducts` and
     `Papers.arxiv_2207_07957.supernaturalPiProd_eq_iSup_ofNat`).
  2. In $\mathbb{N}^*$, both sides are finite positive integers if and only if
     `{p : ℕ | p.Prime ∧ f p ≤ x}.Finite`
     (`Papers.arxiv_2207_07957.finite_boundedFactorProducts_iff` and
     `Papers.arxiv_2207_07957.isNatural_supernaturalPiProd_iff`), under which
     `Papers.arxiv_2207_07957.piProd_eq_sLcm` establishes the natural-number equality.
  3. Under the usual-order monotonicity assumptions of `Remarks 2.3` and
     `Corollary 2.4`, finiteness of `{p : ℕ | p.Prime ∧ f p ≤ x}` holds
     automatically, so `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_log_mono`,
     `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_log_mono_three`, and
     `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_self_mono` require no extra hypothesis.

---

### 2. Section 5 (p. 17): Boundary Primes $p \le \sqrt{n + 1}$ in $\mathscr{A}'_n$

- **Source location (`arXiv:2207.07957v1`)**: `main.tex`, lines
  1038–1048 (unnumbered display following the definition of $\mathscr{A}'_n$).
- **Source statement**: For $n \in \mathbb{N}^*$, setting
  $$\mathscr{A}'_n := \left\{\left\lfloor \frac{n}{k} + 1 \right\rfloor ~;~ k \in \mathbb{N}^*,\; k < \sqrt{n + 1} + 1\right\} \cap \mathscr{P},$$
  the text writes
  $$\prod_{\substack{p\text{ prime} \\ \sqrt{n + 1} < p \le n + 1}} p^{\vartheta_p(\sigma_n / n!)} = \prod_{p \in \mathscr{A}'_n} p.$$
- **Mathematical note**: `Theorem 3.4` shows that **for primes $p$ already in the
  interval $\sqrt{n + 1} < p \le n + 1$**, one has $\vartheta_p(\sigma_n / n!) = 1 \iff p \in
  \mathscr{A}'_n$. However, for the largest admissible index $k = \lfloor \sqrt{n + 1} \rfloor <
  \sqrt{n + 1} + 1$, the integer $\lfloor n / k + 1 \rfloor$ can be a prime $\le \sqrt{n + 1}$,
  which belongs to $\mathscr{A}'_n$ without appearing in the left-hand product. Specifically, for
  every prime $q$, taking $n = q^2 - 1 \in \mathbb{N}^*$ and $k = q < q + 1 = \sqrt{n + 1} + 1$
  gives $\lfloor (q^2 - 1) / q + 1 \rfloor = q \in \mathscr{A}'_{q^2 - 1}$ with $q = \sqrt{n + 1}$
  (for example, at $n = 3$, $\sigma_3 / 3! = 4$, so the left-hand product over $2 < p \le 4$ is
  $3^0 = 1$, whereas $\mathscr{A}'_3 = \{2\}$ gives $\prod_{p \in \mathscr{A}'_3} p = 2$; similarly
  at $n = 5$, the left-hand product is $3$ while $\mathscr{A}'_5 = \{2, 3\}$ has product $6$).
- **Formal counterexample (`Papers/arxiv_2207_07957/ArithmeticAnalyticBridge.lean`)**:
  - `Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_ne_prod_primeFloorNearSet_three`
    ($n = 3$),
  - `Papers.arxiv_2207_07957.prod_large_primes_ne_prod_primeFloorNearSet_sq_sub_one` (infinite family
    $n = q^2 - 1$ for every prime $q$).
- **Formal resolution (`Papers/arxiv_2207_07957/ArithmeticAnalyticBridge.lean`)**:
  Intersecting $\mathscr{A}'_n$ with $\{p : p > \sqrt{n + 1}\}$ yields the exact identity for all
  $n \in \mathbb{N}^*$ (`Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_eq`), while the
  left-hand product divides the unfiltered product $\prod_{p \in \mathscr{A}'_n} p$
  (`Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_dvd`), so both the unconditional
  $c_4^{\sqrt{n \log n}}$ upper bound and the conditional $c_2^{\sqrt{n}} \le \sigma_n / n! \le
  c_4^{\sqrt{n}}$ bounds in Section 5 remain valid.

## Source & Attribution

- **Title**: *On some products taken over the prime numbers*
- **Authors**: Abdelmalek Bedhouche and Bakir Farhi (Laboratoire de Mathématiques appliquées,
  Faculté des Sciences Exactes, Université de Bejaia, 06000 Bejaia, Algeria)
- **Copyright**: Copyright © 2022 Abdelmalek Bedhouche and Bakir Farhi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2207.07957 (`arXiv:2207.07957v1`, submitted 2022-07-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2207_07957.lean` and
  `Papers/arxiv_2207_07957/*.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2207.07957v1`. Mathematical definitions,
  statements, and proofs from the preprint have been translated and formalized in Lean 4. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2207_07957.SigmaSqrtErrorConjecture` (`Conjecture 4.3`, `main.tex:533`) and
  `Papers.arxiv_2207_07957.PrimeFloorCountConjecture` (`Conjecture 4.10`, `main.tex:925`) are
  defined as `Prop` predicates;
  `Papers.arxiv_2207_07957.sigmaSqrtErrorConjecture_of_primeFloorCountConjecture`,
  `Papers.arxiv_2207_07957.exists_prod_large_primes_rpow_bounds_of_conjecture`, and
  `Papers.arxiv_2207_07957.exists_sigma_div_factorial_rpow_bounds_of_conjecture` take
  `(h : Papers.arxiv_2207_07957.PrimeFloorCountConjecture)` as an explicit hypothesis.

## Mathematical Scope

All proved definitions, lemmas, propositions, theorems, corollaries, applications, and section
identities across Sections 1–5 of `arXiv:2207.07957v1` are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
external `megatheorem` assumptions:

1. **Prime-Free Least Common Multiple Expressions (Section 2)**:
   Expressions of the form $\pi_f(x) = \prod_{p\text{ prime}} p^{\lfloor x / f(p) \rfloor}$ are
   represented as least common multiples of products $i_1 \cdots i_k$ of positive integers
   satisfying $f(i_1) + \dots + f(i_k) \le x$, specialized to $f(m) = \log m$, $m$, $m^\alpha$
   ($\alpha \ge 1$), and $m - 1$, and used to prove stabilization of the diagonals
   $d_{n, k} = q_{n + k, k}$ at $k = n$, yielding
   $\sigma_n = \mathrm{lcm}\{i_1 \cdots i_n : i_r \ge 1,\; \sum_r i_r \le 2n\}$.
2. **Arithmetic Study of $\rho_n$ and $\sigma_n$ (Section 3)**:
   Divisibility relations among $\rho_n = \prod_{p \le n} p^{\lfloor n / p \rfloor}$,
   $\sigma_n = \prod_{p \le n + 1} p^{\lfloor n / (p - 1) \rfloor}$, $n!$, and $(2n)!$; the odd
   recurrence $\sigma_{2n + 1} = 2 \sigma_{2n}$; optimal factorial/LCM bounds
   $(n + 1)! \mid \sigma_n \mid n! \, \mathrm{lcm}(1, \dots, n + 1)$; the asymptotic equivalence
   $\log \sigma_n \sim n \log n$; and the exact criterion for $\vartheta_p(\sigma_n / n!) \in
   \{0, 1\}$ on $\sqrt{n + 1} < p \le n + 1$ via primes of the form $\lfloor n / k + 1 \rfloor$.
3. **Analytic Estimates and Open Conjectures (Section 4)**:
   With $\mathrm{c} = \sum_{p\text{ prime}} \frac{\log p}{p(p - 1)} > 0$, unconditional proofs of
   $\log \rho_n = n \log n - (\mathrm{c} + 1) n + O(\sqrt{n})$, the Chebyshev $\theta$-function
   sum formulas for $\log \rho_n$, $\log \sigma_n$, and $\log \sigma_n - \log \rho_n =
   \mathcal{S}(n)$, the asymptotic $\mathcal{S}_2(n) = \mathrm{c} \, n + O(\sqrt{n})$, the
   prime-counting bound $\mathrm{Card}\,\mathscr{A}_n = O(\sqrt{n / \log n})$, and
   $\log \sigma_n = n \log n - n + O(\sqrt{n \log n})$. The two open conjectures proposed by the
   authors (`Conjecture 4.3` and `Conjecture 4.10` in the paper) are formalized as `Prop`
   definitions (`Papers.arxiv_2207_07957.SigmaSqrtErrorConjecture` and
   `Papers.arxiv_2207_07957.PrimeFloorCountConjecture`), and the paper's conditional deduction
   of the former from the latter is proved under standard Lean axioms.
4. **Connection Between Arithmetic and Analytic Estimates (Section 5)**:
   Factorization of $\sigma_n / n!$ at $\sqrt{n + 1}$, the digit-length estimate
   $p^{\vartheta_p(\sigma_n / n!)} \le p n$, Chebyshev exponential bounds on primes
   $p \le \sqrt{n + 1}$, the filtered prime-product formula over $\mathscr{A}'_n$, unconditional
   $c_4^{\sqrt{n \log n}}$ upper bounds on $\sigma_n / n!$, and conditional two-sided
   $c_2^{\sqrt{n}} \le \sigma_n / n! \le c_4^{\sqrt{n}}$ bounds under
   `Papers.arxiv_2207_07957.PrimeFloorCountConjecture`.

Two minor statement discrepancies in `arXiv:2207.07957v1` (finiteness of contributing primes under
divisibility-only monotonicity in Theorem 2.1, and boundary primes $p = \sqrt{n + 1}$ in
$\mathscr{A}'_n$ in Section 5) are documented alongside compiling counterexamples and adjusted formulations
in [Formalization Notes](#formalization-notes).

## Module Layout

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_07957/Defs.lean` | Sections 1, 2, 4, 5 | Core definitions (`supernaturalPiProd`, `piProd`, `boundedFactorProducts`, `sLcm`, `qLcm`, `dLcm`, `rho`, `sigma`, `primeSeriesConst`, `primeHigherPowSum`, `primeFloorSum`, `primeFloorSet`, `primeFloorNearSet`) and open conjecture predicates |
| `Papers/arxiv_2207_07957/LcmProduct.lean` | Section 1 (`(1.3)`–`(1.4)`), Section 2 | Lemma 2.2, Theorem 2.1 (unconditional supernatural & valuation forms, sharp natural-number criterion, and counterexample), Remarks 2.3, Corollary 2.4, Applications 1–4, Proposition 2.5, Corollary 2.6 |
| `Papers/arxiv_2207_07957/Arithmetic.lean` | Section 1 (`(1.1)`–`(1.2)`), Section 3 | Legendre's formulas for $n!$, Proposition 3.1, Proposition 3.2, Corollary 3.3, Theorem 3.4, and concrete valuation benchmarks |
| `Papers/arxiv_2207_07957/AnalyticRho.lean` | Section 4 (first half) | Lemma 4.4, Chebyshev prime-counting bound, Proposition 4.5, Theorem 4.1, and Proposition 4.6 |
| `Papers/arxiv_2207_07957/AnalyticSigma.lean` | Section 4 (second half) | Proposition 4.7, injectivity and cardinality of $\mathscr{A}_n$, Proposition 4.8, Proposition 4.9, conditional proof of Conjecture 4.3 from Conjecture 4.10, Proposition 4.11, and Theorem 4.2 |
| `Papers/arxiv_2207_07957/ArithmeticAnalyticBridge.lean` | Section 5 | Prime-factorization split of $\sigma_n / n!$, small-prime Chebyshev bound `(5.2)`, filtered $\mathscr{A}'_n$ identity and boundary counterexamples, unconditional and conditional exponential bounds |
| `Papers/arxiv_2207_07957.lean` | Full paper | Top-level umbrella re-exporting all modules |
