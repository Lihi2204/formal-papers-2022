# Formalization of *On some results on Practical Numbers* (`arXiv:2212.03673`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All compiled theorem, proposition, lemma, and corollary statements in Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla, *On some results on Practical Numbers* (`main.tex`, staged source `arXiv:2212.03673` dated `2022-12-07`; no explicit version tag `vN` is recorded in `SOURCE_LICENSE.txt`) hold as stated (with the standard positive-integer condition `1 ≤ m` made explicit in Lemma 3.1).

During formalization, four intermediate proof-step discrepancies were identified in the compiled LaTeX proofs, repaired in the main Lean proof modules, and confirmed via formal counterexamples on genuine mathematical carriers in [`Errata.lean`](Papers/arxiv_2212_03673/Errata.lean).

### 1. CRT Modulus in the Proof of Proposition 2.1 (`main.tex` lines 56, 58)

- **Source passage**: In the proof of Proposition 2.1 (`main.tex` lines 56 and 58), with $d = \gcd\{P(1), P(2), \dots\} = p_1^{a_1} \cdots p_k^{a_k}$ and $T$ the primes $\le \sigma(d) + 1$ not dividing $d$, the proof constructs a residue class $n \pmod{d \prod_{t \in T} t}$ so that the highest power of $p_i$ dividing $P(n)$ is $p_i^{a_i}$, and then takes a sufficiently large $m \equiv n \pmod{d \prod_{t \in T} t}$ to obtain $P(m) = d q$ with $q > 1$ having no prime factor $\le \sigma(d) + 1$.
- **Note**: For primes $p_i \mid d$ ($a_i \ge 1$), congruence modulo $d \prod_{t \in T} t$ only fixes $m \pmod{p_i^{a_i}}$, which is insufficient to prevent $p_i^{a_i + 1} \mid P(m)$ (and hence $p_i \mid q$).
- **Counterexample (`Papers.arxiv_2212_03673.erratum_poly_cong_modulus_counterexample`, `Papers.arxiv_2212_03673.erratum_poly_cong_modulus_witness_eight`)**: Take the monic quadratic $P(X) = X^2 - X$. Here $d = \gcd\{P(1), P(2), \dots\} = 2$ ($a_1 = 1$), $\sigma(2) + 1 = 4$, $T = \{3\}$, and $d \prod_{t \in T} t = 6$. The residue $n = 2$ satisfies $v_2(P(2)) = v_2(2) = 1$ and $3 \nmid P(2)$, yet for every $k \ge 1$ the integer $m = 2^{2k+1}$ (starting at $m = 8$, where $P(8) = 56$) satisfies $m \equiv 2 \pmod 6$, $4 \mid P(m)$, and $P(m) = 2^{2k+1}(2^{2k+1} - 1)$ is practical.
- **Formalization**: Solving the simultaneous congruences modulo $\prod_{p \mid d \text{ or } p \le \sigma(d)+1} p^{v_p(d) + 1}$ (in `LinearForms.lean`) prevents $p_i^{a_i + 1} \mid P(m)$ for all $p_i \mid d$ as well as $t \mid P(m)$ for all $t \in T$.

### 2. Reversed Divisor-Sum Inequality in the Forward Proof of Theorem 2.5 (`main.tex` line 110)

- **Source passage**: In the forward direction of Theorem 2.5 (`main.tex` line 110), assuming $p_i > \sigma(p_1^{m_q(p_1)} \cdots p_{i-1}^{m_q(p_{i-1})}) + 1$ with $m_q(p_i) > 0$ and writing $q(n) = p_1^{a_1} \cdots p_{i-1}^{a_{i-1}} p^k Q$ where $p \ge p_i$ is the smallest prime factor of $q(n)$ at least $p_i$, the proof writes:
  $$p \ge p_i > \sigma(p_1^{a_1} \cdots p_{i-1}^{a_{i-1}}) + 1 \ge \sigma(p_1^{m_q(p_1)} \cdots p_{i-1}^{m_q(p_{i-1})}) + 1.$$
- **Note**: By definition of $m_q(p_j)$, every exponent satisfies $a_j \le m_q(p_j)$, so $p_1^{a_1} \cdots p_{i-1}^{a_{i-1}} \mid p_1^{m_q(p_1)} \cdots p_{i-1}^{m_q(p_{i-1})}$ and the second inequality runs in the opposite direction:
  $$\sigma(p_1^{a_1} \cdots p_{i-1}^{a_{i-1}}) + 1 \le \sigma(p_1^{m_q(p_1)} \cdots p_{i-1}^{m_q(p_{i-1})}) + 1.$$
- **Counterexample (`Papers.arxiv_2212_03673.erratum_quad_sigma_ineq_counterexample`)**: Take $q(X) = 22050 X^2 + 2 = 2 \cdot 3^2 \cdot 5^2 \cdot 7^2 X^2 + 2$. Then $m_q(2) = 2$, $m_q(3) = m_q(5) = m_q(7) = m_q(11) = 0$, and $m_q(13) = \infty$ (since $q(5) = 551252 = 13 \cdot 42404$ and $13 \nmid q'(5)$; here the 6th prime is $p_6 = 13$, i.e. 0-indexed `Nat.nth Nat.Prime 5 = 13`, giving $13 > \sigma(2^2) + 1 = 8$ and obstruction number $52$). At $n = 2$, $q(2) = 88202 > 52$ has $a_1 = v_2(88202) = 1 < 2 = m_q(2)$ and $a_2 = a_3 = a_4 = a_5 = 0$, yielding $\sigma(2^1) + 1 = 4 < 8 = \sigma(2^2) + 1$.
- **Formalization**: Using the correct inequality $\sigma(p_1^{a_1} \cdots p_{i-1}^{a_{i-1}}) + 1 \le \sigma(p_1^{m_q(p_1)} \cdots p_{i-1}^{m_q(p_{i-1})}) + 1 < p_i \le p$ (in `QuadraticForms.lean`) directly contradicts Stewart's criterion whenever $q(n) > \prod_{j < i} p_j^{m_q(p_j)}$.

### 3. Bounding Chain and Positivity in the Backward Proof of Theorem 2.5 (`main.tex` lines 113–115)

- **Source passage**: In the backward direction of Theorem 2.5 (`main.tex` lines 113–115), writing $q(n) = a n^2 + b n + c$ ($a > 0$), the proof chooses primes $t_1, \dots, t_s \in Q$ with $\prod_{j=1}^s (1 + 1/t_j) > a + b + c$, picks $1 \le n \le D$ with $D \mid q(n)$, and chains:
  $$\sigma(D) = D\left(\frac{\sigma(D)}{D}\right) \ge n \prod_{j=1}^s \left(1 + \frac{1}{t_j}\right) > n(a + b + c) \ge \frac{an^2 + bn + c}{n} \ge \frac{q(n)}{n} \ge \frac{q(n)}{D}.$$
- **Note**:
  1. When $b < 0$ or $c < 0$, $n(a + b + c)$ need not bound $(a n^2 + b n + c)/n = a n + b + c/n$ from above (even when $a + b + c > 0$ and $q(n) > 0$), and when $a + b + c \le 0$ the product condition $\prod(1 + 1/t_j) > a + b + c$ imposes no positive lower bound at all.
  2. Taking $1 \le n \le D$ fails to ensure $q(n) > 0$: $q(n)$ may be $0$ (not practical) or negative (where $q(n)/n \ge q(n)/D$ also fails).
- **Counterexamples (`Papers.arxiv_2212_03673.erratum_quad_upper_bound_counterexample`, `Papers.arxiv_2212_03673.erratum_quad_nonpos_eval_counterexample`)**:
  1. $q(X) = 6 X^2 - 5 X + 1$ has $a = 6 > 0$, $m_q(2) = \infty$ (via Hensel lifting from $q(1) = 2$, $q'(1) = 7$), practical obstruction number $2$, $a + b + c = 2 > 0$, and $q(2) = 15 > 0$, yet at $n = 2$ one has $2(6 - 5 + 1) = 4 < 15/2 = q(2)/2$.
  2. $q_0(X) = X^2 - 1$ has $a = 1 > 0$, $m_{q_0}(2) = \infty$, and practical obstruction number $2$, yet at $n = 1$ one has $q_0(1) = 0$ (not practical).
- **Formalization**: Choosing $\prod_{j=1}^s (1 + 1/t_j) > 4(|a| + |b| + |c|) + 1$ and selecting $n \in [D, 2D)$ above an explicit growth threshold $N_0$ ensuring $0 < n \le q(n)$ for all $n \ge N_0$ (in `QuadraticForms.lean`) yields $q(n) / D \le 4(|a| + |b| + |c|) D < \sigma(D)$ cleanly.

### 4. Missing $P = 2$ Check in the $j = 2, 3, 6$ Cases of Theorem 3.3 (`main.tex` lines 187, 190, 199)

- **Source passage**: In the proof of Theorem 3.3 (`main.tex` lines 187, 190, 199), to show infinitely many $8k + j$ cannot be written as $x^2 + P$ with $P$ practical:
  - For $j = 2$ (line 187), the proof takes $m = 24n + 2$ with $24n + 1$ not a square and claims $4 \nmid m - x^2$ and $3 \nmid m - x^2$ imply $m - x^2$ is not practical.
  - For $j = 3$ (line 190) and $j = 6$ (line 199), the proof takes $m = 24n + 11$ and $m = 24n + 14$ respectively with the same deduction.
- **Note**: A practical number $P$ with $4 \nmid P$ and $3 \nmid P$ may still equal $P = 1$ or $P = 2$. In particular, $P = 2$ is practical and satisfies $4 \nmid 2$, $3 \nmid 2$, and occurs infinitely often in all three families.
- **Counterexamples (`Papers.arxiv_2212_03673.erratum_sq_plus_practical_*`)**:
  - For $j = 2$: $146 = 24 \cdot 6 + 2$ has $24 \cdot 6 + 1 = 145$ non-square and $146 = 12^2 + 2$, and more generally every $n = 6t^2$ ($t \ge 1$) satisfies $(12t)^2 < 24n + 1 < (12t + 1)^2$ (non-square) while $24n + 2 = (12t)^2 + 2$.
  - For $j = 3$: $11 = 24 \cdot 0 + 11 = 3^2 + 2$, and infinitely many $24(6t^2 + 3t) + 11 = (12t + 3)^2 + 2$.
  - For $j = 6$: $38 = 24 \cdot 1 + 14 = 6^2 + 2$, and infinitely many $24(6t^2 + 6t + 1) + 14 = (12t + 6)^2 + 2$.
- **Formalization**: Adding $m \equiv 4 \pmod 5$ (using $120t + 74$, $120t + 59$, and $120t + 14$ for $j = 2, 3, 6$ in `SquarePlusPractical.lean`) excludes both $P = 1$ and $P = 2$ since neither $4 - 1 = 3$ nor $4 - 2 = 2$ is a quadratic residue modulo $5$.

## Source & Attribution

- **Title**: On some results on Practical Numbers (metadata title: *On Some Results on Practical Numbers*)
- **Authors**: Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
- **Copyright**: Copyright © 2022 Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla (no explicit copyright line appears in `main.tex`; copyright is retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2212.03673](https://arxiv.org/abs/2212.03673) (`arXiv:2212.03673v1`, publication date `2022-12-07`; explicit version suffix `vN` is not recorded in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (Legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_03673.lean`, `Papers/arxiv_2212_03673/*.lean`), together with `README.md`, is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the preprint into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers **every** compiled theorem, proposition, lemma, and corollary in `main.tex` unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only, with zero `sorry`s and zero external axioms). All paper declarations live strictly inside `namespace Papers.arxiv_2212_03673`.

All main mathematical objects are modeled using canonical types: `Nat.IsPractical` (built on divisor subset sums and Stewart's criterion), `Polynomial ℤ`, `Nat.IsPalindromicInBase 10`, `ZMod`, and `ℕ∞`. In particular, Lemma 2.4's appeal to the Prime Ideal Theorem for $\sum_{p \in Q} 1/p = \infty$ is proved completely inside Lean via Chebotarev/Frobenius modular root density (`Polynomial.hasDirichletDensity_modRootPrimeSet_of_separable`) when the discriminant is nonzero and prime-reciprocal divergence (`Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop`) when the discriminant vanishes.

Every compiled theorem statement in the source paper holds as written (with the standing positive-integer domain condition `1 ≤ m` made explicit in Lemma 3.1). Four intermediate proof-step discrepancies found in the compiled proofs (Section 2 CRT modulus, Theorem 2.5 divisor-sum inequality and upper-bound chain, and Section 3 `j = 2, 3, 6` progressions) are amended in the formal proofs and documented with compiling counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2212_03673/Errata.lean).

## Source-to-Module Map

All declarations below live inside `namespace Papers.arxiv_2212_03673`.

| Source location (`main.tex`) | Result | Module & Main Declarations |
|:--- |:--- |:--- |
| — | Shared bounds, Stewart obstructions, CRT helper | [`Basic.lean`](Papers/arxiv_2212_03673/Basic.lean): `Papers.arxiv_2212_03673.two_mul_sub_one_le_sigma_one`, `Papers.arxiv_2212_03673.isPractical_mul_prime_pow`, `Papers.arxiv_2212_03673.not_isPractical_mul_of_primeFactors_gt`, `Papers.arxiv_2212_03673.exists_eq_two_pow_of_not_two_pow_dvd`, `Papers.arxiv_2212_03673.dvd_two_pow_of_not_two_pow_dvd`, `Papers.arxiv_2212_03673.exists_isGreatest_isPractical_dvd`, `Papers.arxiv_2212_03673.exists_modEq_finset_prime_pow` |
| Section 2, Prop. 2.1 (lines 52–59) | Non-constant integer polynomials take non-practical positive values | [`LinearForms.lean`](Papers/arxiv_2212_03673/LinearForms.lean): `Papers.arxiv_2212_03673.exists_not_isPractical_eval`, `Papers.arxiv_2212_03673.exists_ge_not_isPractical_eval` |
| Subsec. 2.1, Thm. 2.2 (lines 63–83) | Dichotomy/trichotomy for practical numbers in `a * n + b` | [`LinearForms.lean`](Papers/arxiv_2212_03673/LinearForms.lean): `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_exists_prime_not_dvd`, `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_singleton`, `Papers.arxiv_2212_03673.existsUnique_isPractical_linearForm_of_isPractical`, `Papers.arxiv_2212_03673.not_exists_isPractical_linearForm_of_not_isPractical`, `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_empty`, `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_iff`, `Papers.arxiv_2212_03673.isPractical_linearForm_trichotomy` |
| Subsec. 2.1, Cor. 2.3 (lines 85–91) | Infinitely many practical numbers in `a * n + b` for odd `a > 0` | [`LinearForms.lean`](Papers/arxiv_2212_03673/LinearForms.lean): `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_odd` |
| Subsec. 2.2, `m_q(p)` & Hensel preamble (line 95) | Maximal $p$-adic congruence exponent and existence of `m_q(p) = ∞` | [`QuadraticModExp.lean`](Papers/arxiv_2212_03673/QuadraticModExp.lean): `Papers.arxiv_2212_03673.quadModMaxExp`, `Papers.arxiv_2212_03673.quadModExp`, `Papers.arxiv_2212_03673.exists_prime_quadModMaxExp_eq_top` |
| Subsec. 2.2, Lemma 2.4 (lines 97–99) | Divergence of `∑ 1/p` and `∏ (1 + 1/p)` over primes dividing some `q(n)` | [`QuadraticModExp.lean`](Papers/arxiv_2212_03673/QuadraticModExp.lean): `Papers.arxiv_2212_03673.not_summable_inv_prime_dvd_quad`, `Papers.arxiv_2212_03673.tendsto_prod_one_add_inv_quad_divisible`, `Papers.arxiv_2212_03673.tendsto_prod_one_add_inv_quadratic_divisible`, `Papers.arxiv_2212_03673.exists_finset_prime_gt_prod_one_add_inv_gt` |
| Subsec. 2.2, Thm. 2.5 (lines 103–105) | Necessary and sufficient criterion for quadratic polynomials to represent infinitely many practical numbers | [`QuadraticModExp.lean`](Papers/arxiv_2212_03673/QuadraticModExp.lean): `Papers.arxiv_2212_03673.quadObstructionIdx`, `Papers.arxiv_2212_03673.quadObstructionNumber`; [`QuadraticForms.lean`](Papers/arxiv_2212_03673/QuadraticForms.lean): `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff`, `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff_obstruction` |
| Subsec. 2.2, Lemma 2.6 & Cor. 2.7 (lines 118–134) | 2-adic lifting and infinitely many practical values for `a * n ^ 2 + b * n + c` (`2 ∤ a * b`, `2 ∣ c`) | [`QuadraticForms.lean`](Papers/arxiv_2212_03673/QuadraticForms.lean): `Papers.arxiv_2212_03673.exists_two_pow_dvd_quad`, `Papers.arxiv_2212_03673.infinite_isPractical_quad_of_odd_odd_even` |
| Subsec. 2.3, Prop. 2.8 (lines 138–146) | Infinitely many base-10 palindromic practical numbers | [`Palindromes.lean`](Papers/arxiv_2212_03673/Palindromes.lean): `Papers.arxiv_2212_03673.repEight`, `Papers.arxiv_2212_03673.repEight_strictMono`, `Papers.arxiv_2212_03673.isPalindromicInBase_ten_repEight`, `Papers.arxiv_2212_03673.isPractical_repEight`, `Papers.arxiv_2212_03673.infinite_isPalindromicInBase_ten_isPractical` |
| Sec. 3, Lemma 3.1 (lines 150–155) | Practicality of `2 ^ k * m` (`1 ≤ k`, `1 ≤ m ≤ 2 ^ (k + 1)`) | [`SquarePlusPractical.lean`](Papers/arxiv_2212_03673/SquarePlusPractical.lean): `Papers.arxiv_2212_03673.isPractical_two_pow_mul` |
| Sec. 3, Lemma 3.2 (lines 156–170) | Existence of `1 ≤ x ≤ 2 ^ k - 1` with `x ^ 2 ≡ m [MOD 2 ^ (k + 2)]` for `m ≡ 1 [MOD 8]` | [`SquarePlusPractical.lean`](Papers/arxiv_2212_03673/SquarePlusPractical.lean): `Papers.arxiv_2212_03673.exists_sq_modEq_two_pow_add_two` |
| Sec. 3, Thm. 3.3 (lines 172–204) | `8 * k + 1` as a square plus a practical number, and obstructions for `8 * k + j` (`j ≠ 1`) | [`SquarePlusPractical.lean`](Papers/arxiv_2212_03673/SquarePlusPractical.lean): `Papers.arxiv_2212_03673.exists_sq_add_isPractical_eight_mul_add_one`, `Papers.arxiv_2212_03673.infinite_not_exists_sq_add_isPractical`, `Papers.arxiv_2212_03673.square_plus_practical_mod_eight` |
| Sec. 2, 2.2, 3 (proofs) | Compiling counterexamples for four proof-step discrepancies | [`Errata.lean`](Papers/arxiv_2212_03673/Errata.lean) (summarized in [Formalization Notes](#formalization-notes)) |
