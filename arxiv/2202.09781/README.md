# Some New Results About $q$-Trinomial Coefficients (`arXiv:2202.09781v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yifan Chen, Chang Xu, and Xiaoxia Wang, *"Some new results about
$q$-trinomial coefficients"*, `arXiv:2202.09781v2` (*Proceedings of the American Mathematical
Society*, 2023).

## Formalization Notes

The notes below record two boundary-case discrepancies encountered when formalizing Yifan Chen,
Chang Xu, and Xiaoxia Wang, *"Some new results about $q$-trinomial coefficients"*,
`arXiv:2202.09781v2` (`main.tex`; DOI:
https://doi.org/10.1090/proc/16375, *Proceedings of the American Mathematical Society*, 2023).
Each item cites the compiled source location in `arXiv:2202.09781v2`, explains the mathematical
mechanism at the boundary parameter value, points to a compiling counterexample on canonical
carriers, and points to the amended statement proved under standard Lean axioms.

---

### 1. Boundary $n = 0$ in Lemma 2.1 (Eq. (2.1))

- **Source location**: `main.tex` (`arXiv:2202.09781v2`),
  Section 2, Lemma 2.1 (Eq. (2.1), lines 200–211), recalling the finite
  pentagonal identity of J.-C. Liu (*Czechoslovak Math. J.* **142** (2017), 525–531).
- **Statement comparison**: Lemma 2.1 quantifies over "any non-negative integer $n$":
  \[
    (1 - q^n) \sum_{k=0}^{\lfloor n/2 \rfloor}
      \frac{(-1)^k q^{k(k-1)/2}}{1 - q^{n-k}} \begin{bmatrix} n - k \\ k \end{bmatrix}_q
    = \begin{cases}
        (-1)^m (1 + q^m) q^{m(3m-1)/2}, & \text{if } n = 3m, \\
        (-1)^m q^{m(3m+1)/2}, & \text{if } n = 3m + 1, \\
        (-1)^m q^{m(3m-1)/2}, & \text{if } n = 3m - 1.
      \end{cases}
  \]
  At $n = 0$ (which falls in the $n = 3m$ branch with $m = 0$), the two pentagonal exponents
  $m(3m - 1)/2$ and $m(3m + 1)/2$ coalesce at $0$, so the right-hand side evaluates to
  $(-1)^0 (1 + q^0) q^0 = 2$. On the left-hand side, after cancelling $(1 - q^n)/(1 - q^{n-0}) = 1$
  on the $k = 0$ summand to form the denominator-free polynomial sum
  \[
    1 + \sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^k q^{k(k-1)/2}
      \left(\begin{bmatrix} n - k \\ k \end{bmatrix}_q
        + q^{n-k} \begin{bmatrix} n - k - 1 \\ k - 1 \end{bmatrix}_q\right),
  \]
  specializing to $n = 0$ yields an empty sum for $k \ge 1$ and evaluates to $1 \neq 2$ in
  $\mathbb{Z}[q]$ (while in $\mathbb{Q}(q)$ the factor $1 - q^0 = 0$ vanishes directly). All
  subsequent applications of Lemma 2.1 in Section 2 (Lemma 2.2 and Theorems 1.1–1.3) assume
  $n \ge 1$ and are unaffected.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_09781.lem1_counterexample_zero_cleared` (in $\mathbb{Z}[X]$, showing the
    cleared polynomial sum at $n = 0$ does not equal $(-1)^0 (1 + X^0) X^0 = 2$) in
    `Papers/arxiv_2202_09781/Supercongruences.lean`.
  - `Papers.arxiv_2202_09781.lem1_counterexample_zero_ratFunc` (in $\mathbb{Q}(X)$ at $n = 0$)
    in `Papers/arxiv_2202_09781/Supercongruences.lean`.
- **Amended statements**:
  - `Papers.arxiv_2202_09781.lem1_liu_pentagonal_ratFunc` and
    `Papers.arxiv_2202_09781.lem1_liu_pentagonal_field` (for all integers $n \ge 1$), together
    with the three residue-class specializations `lem1_liu_pentagonal_three_mul` ($m \ge 1$),
    `lem1_liu_pentagonal_three_mul_add_one` ($m \ge 0$), and `lem1_liu_pentagonal_three_mul_sub_one`
    ($m \ge 1$) in `Papers/arxiv_2202_09781/Supercongruences.lean`.

---

### 2. Boundary $a = b + 2$ in Theorem 1.6 (Eq. (1.10))

- **Source location**: `main.tex` (`arXiv:2202.09781v2`),
  Section 1, Theorem 1.6 (Eq. (1.10), lines 182–187) and Section 5 sketch of proof
  (lines 412–429).
- **Statement comparison**: Theorem 1.6 states that for any integer $a \ge 2$, positive integer $b$
  satisfying $a \le b + 2$, and positive odd integer $n$,
  \[
    \left(\!\!\binom{an - 1}{bn - 1}\!\!\right)_q
    \equiv \binom{a}{b} + \binom{a - 1}{b} \left(\frac{n + 1}{3}\right) q^{n(n-1)/6}
    \pmod{\Phi_n(q)}.
  \]
  In the Section 5 proof (lines 414–426), the $q$-trinomial coefficient is expanded over
  $0 \le k \le \lfloor (a - b)n / 2 \rfloor$, and the factor congruences
  \[
    \begin{bmatrix} an - 1 \\ k \end{bmatrix}_q \equiv (-1)^k q^{-k(k+1)/2} \pmod{\Phi_n(q)},
    \qquad
    \begin{bmatrix} an - k - 1 \\ k + bn - 1 \end{bmatrix}_q
    \equiv (-1)^{k-1} \binom{a - 1}{b} q^{-3k(k-1)/2} \begin{bmatrix} 2k - 1 \\ k \end{bmatrix}_q
    \pmod{\Phi_n(q)}
  \]
  require $1 \le k \le n - 1$ so that the denominators $(1 - q)\cdots(1 - q^k)$ and
  $(1 - q^{bn+1})\cdots(1 - q^{bn+k-1})$ are coprime to $\Phi_n(q)$. When $a \le b + 1$, one has
  $\lfloor (a - b)n / 2 \rfloor \le \lfloor n / 2 \rfloor \le n - 1$, and Theorem 1.6 holds as
  stated. When $a = b + 2$, however, the upper summation limit is $\lfloor 2n / 2 \rfloor = n$, and
  the boundary summand $k = n$ contributes
  \[
    q^{n(n + bn - 1)} \begin{bmatrix} (b + 2)n - 1 \\ n \end{bmatrix}_q
      \begin{bmatrix} (b + 1)n - 1 \\ (b + 1)n - 1 \end{bmatrix}_q
    \equiv 1 \cdot \binom{b + 1}{1} \cdot 1 = b + 1 = a - 1 \pmod{\Phi_n(q)}
  \]
  by the $q$-Lucas theorem (whereas all terms with $\lfloor n/2 \rfloor < k \le n - 1$ vanish modulo
  $\Phi_n(q)$). For example, at $(a, b, n) = (3, 1, 3)$ (satisfying $a \ge 2$, $b \ge 1$,
  $a = 3 \le b + 2$, and $n = 3$ odd, with $\Phi_3(q) = 1 + q + q^2$) and a primitive cube root of
  unity $\omega$, one has $\left(\binom{8}{2}\right)_\omega = 5 + 2\omega$, while the right-hand
  side of Eq. (1.10) evaluates to $\binom{3}{1} + \binom{2}{1}\left(\frac{4}{3}\right)\omega =
  3 + 2\omega$, differing by $a - 1 = 2$. Note that the compatibility remark on lines 188–192 sets
  $b = a - 1$ ($a = b + 1$) and therefore holds as stated (`remark_thm5_thm6_compatibility`).
- **Lean counterexamples**:
  - `Papers.arxiv_2202_09781.thm6_counterexample_eq_add_two` (in $\mathbb{Z}[X]$ at
    $(a, b, n) = (3, 1, 3)$) in `Papers/arxiv_2202_09781/ContiguousCongruences.lean`.
  - `Papers.arxiv_2202_09781.thm6_counterexample_eq_add_two_laurent` (in `LaurentPolynomial ℤ`
    at $(a, b, n) = (3, 1, 3)$) in `Papers/arxiv_2202_09781/ContiguousCongruences.lean`.
- **Amended statements**:
  - `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic_poly`,
    `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic_poly_ring`, and
    `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic`: the stated congruence for all
    $2 \le a \le b + 1$, $b \ge 1$, and odd $n \ge 1$.
  - `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic_eq_add_two_poly` and
    `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic_eq_add_two_laurent`: the exact
    congruence at $a = b + 2$ adding $a - 1$.
  - `Papers.arxiv_2202_09781.thm6_qTrinom_mod_cyclotomic_repaired`: unified congruence for all
    $2 \le a \le b + 2$, $b \ge 1$, and odd $n \ge 1$ in
    `Papers/arxiv_2202_09781/ContiguousCongruences.lean`.

## Source & Attribution

- **Title**: *Some new results about $q$-trinomial coefficients*
- **Author(s)**: Yifan Chen, Chang Xu, Xiaoxia Wang
- **Copyright**: Copyright © 2023 Yifan Chen, Chang Xu, Xiaoxia Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09781 (`arXiv:2202.09781v2`); DOI: https://doi.org/10.1090/proc/16375; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, intermediate lemma, theorem, corollary, and compatibility remark of
`arXiv:2202.09781v2` is proved inside `namespace Papers.arxiv_2202_09781` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external
megatheorems and two boundary-case adjustments documented in `## Formalization Notes`:

1. **Cyclotomic $q$-supercongruences modulo $\Phi_n(q)^2$** (Theorems 1.1, 1.2, and 1.3, plus
   Liu's $a = 1, 2$ cases): polynomial divisibilities by `(Polynomial.cyclotomic n ℤ) ^ 2` in
   `ℤ[X]` (and over any commutative ring `R`) for the Andrews–Baxter $q$-trinomial coefficients
   $\left(\binom{2n}{0}\right)_q$, $\left(\binom{an}{an - n}\right)_q$, and
   $\left(\binom{an}{an - 2n}\right)_q$, proved both in unified pentagonal form via $R_n(q)$ and
   in the three residue-class branches $n = 3m$, $n = 3m + 1$, and $n = 3m - 1$.
2. **Shifted central $q$-binomial sums modulo $\Phi_n(q)$** (Theorem 3.1, Eq. (3.1), and Lemma
   3.2): Laurent-polynomial congruences modulo `(Polynomial.cyclotomic n ℤ).toLaurent` in
   `LaurentPolynomial ℤ` (and `LaurentPolynomial R`) for
   $\sum_{k=0}^{n-j-1} q^{-k(k+1+j)} \binom{2k+j}{k}_q$ when $n$ is odd and $0 \le j \le n - 1$,
   proved via primitive $n$-th root evaluations and the Ekhad–Zeilberger–Krattenthaler–Warnaar
   finite pentagonal identity.
3. **Contiguous $q$-trinomial congruences modulo $\Phi_n(q)$** (Theorems 1.4, 1.5, and 1.6, and
   both Section 1 compatibility remarks): congruences modulo $\Phi_n(q)$ for
   $\left(\binom{an-1}{an-n+j}\right)_q$, $\left(\binom{an-1}{an-2n+j}\right)_q$, and
   $\left(\binom{an-1}{bn-1}\right)_q$ for odd $n$, including the exact $+ (a - 1)$ boundary
   contribution at $a = b + 2$ in Theorem 1.6.

## Canonical Carriers & Shared Prerequisites

- Polynomial, rational-function, and Laurent-polynomial $q$-analogues are stated on `R[X]`,
  `RatFunc ℚ`, `Localization.AtPrime (QAnalogue.cyclotomicIdeal n)`, and `LaurentPolynomial R`
  using `Polynomial.cyclotomic`, `legendreSym`, `TauCeti.laurentEval`, and `QAnalogue.qBinom` /
  `QAnalogue.qTrinom` / `QAnalogue.pentagonalR`.
- General paper-independent $q$-series prerequisites reside in
  `PaperLib.NumberTheory.QSeries.QTrinomial` (Andrews–Baxter $q$-trinomial coefficients and the
  Ekhad–Zeilberger and Liu finite pentagonal identities),
  `PaperLib.NumberTheory.QSeries.CyclotomicQBinom` ($q$-Lucas modulo $\Phi_n(X)$ and the
  quadratic $q$-Lucas supercongruence modulo $\Phi_n(X)^2$), and
  `PaperLib.NumberTheory.QSeries.CentralQBinom` ($R_n(X) \equiv 1 \pmod{\Phi_n(X)}$ and Liu's
  central $q$-binomial congruence in $\mathbb{Q}[X]_{(\Phi_n(X))}$).

## Section-to-Module Mapping

| Source section & equations (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2202_09781.*`) |
|:--- |:--- |:--- |
| Sec. 1 (Eqs. (1.2)–(1.4), Theorems 1.1–1.3 / Eqs. (1.5)–(1.7)) & Sec. 2 (Lemma 2.1 / Eq. (2.1), Lemma 2.2, Eqs. (2.2)–(2.10)) | `Papers/arxiv_2202_09781/Supercongruences.lean` | `eq2_qTrinom_sum`, `qTrinom_eval_one_eq_coeff_laurent`, `lem1_counterexample_zero_cleared`, `lem1_liu_pentagonal_ratFunc`, `prop1_liu_central_qBinom`, `thm2_qTrinom_mod_cyclotomic_sq`, `eq25_liu_qTrinom_zero`, `eq4_liu_qTrinom_two_mul`, `thm3_qTrinom_mod_cyclotomic_sq`, `thm8_qTrinom_two_mul_zero` |
| Sec. 3 (Theorem 3.1, Eq. (3.1), Lemma 3.2, Eqs. (3.2)–(3.3)) | `Papers/arxiv_2202_09781/CentralSums.lean` | `cyclotomic_toLaurent_int_dvd_iff_laurentEval`, `lem2_ekhad_zeilberger`, `thm7_sum_shifted_central_qBinom`, `eq22_sum_central_qBinom`, `eq23_qBinom_mul_sub_one_mod_cyclotomic`, `eq24_qBinom_an_sub_n_mod_cyclotomic` |
| Sec. 1 (Theorems 1.4–1.6 / Eqs. (1.8)–(1.10), compatibility remarks) & Secs. 3–5 (Eqs. (4.1)–(4.5)) | `Papers/arxiv_2202_09781/ContiguousCongruences.lean` | `thm4_qTrinom_contiguous_one`, `eq32_qTrinom_three_part_split`, `thm5_qTrinom_contiguous_two`, `remark_thm4_zero_congr_thm5_n`, `thm6_qTrinom_mod_cyclotomic_poly`, `thm6_qTrinom_mod_cyclotomic_eq_add_two_poly`, `thm6_qTrinom_mod_cyclotomic_repaired`, `thm6_counterexample_eq_add_two`, `remark_thm5_thm6_compatibility` |
| Paper umbrella | `Papers/arxiv_2202_09781.lean` | Re-exports all three modules |
