# The Meta-C-finite Ansatz (`arXiv:2206.14852v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert Dougherty-Bliss**, *"The Meta-C-finite Ansatz"* (`arXiv:2206.14852v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies observed in `main.tex` (**Robert Dougherty-Bliss**, *"The Meta-C-finite Ansatz"*, `arXiv:2206.14852v1`, 2022-06-29), together with the compiling counterexample theorems and amended statements in `namespace Papers.arxiv_2206_14852`.

---

### 1. Trailing-Coefficient Sign in Proposition 1

- **Source location**: Section 2 (*Uniform recurrences*), Proposition 1, `main.tex` lines 126–137 (`arXiv:2206.14852v1`).
- **Printed statement**: For a C-finite sequence $a(n)$ of order $d > 0$, the uniform recurrence
  $$a(nm) = \sum_{k = 1}^d c_k(m) a((n - k)m)$$
  has trailing coefficient $c_d(k) = \omega^k$, where $\omega$ is $(-1)^d$ times the constant coefficient of the characteristic polynomial of $a(n)$.
- **Mathematical note**: If $\prod_{j = 1}^d (x - r_j)$ is the monic characteristic polynomial of $a(n)$, then its constant term is $(-1)^d r_1 \cdots r_d$, so $\omega = r_1 \cdots r_d$. In the decimated annihilator $\prod_{j = 1}^d (x - r_j^m) = x^d - \sum_{k = 1}^d c_k(m) x^{d - k}$ (`main.tex` line 157), the constant term is $(-1)^d (r_1 \cdots r_d)^m = (-1)^d \omega^m$. Moving this constant term to the right-hand side of the recurrence negates its sign, yielding
  $$c_d(m) = -(-1)^d \omega^m = (-1)^{d + 1} \omega^m.$$
  This sign factor $(-1)^{d + 1}$ matches the general Fibonacci uniform recurrence in the introduction of `arXiv:2206.14852v1` (`main.tex` line 47), $F_{mn} = L_m F_{m(n - 1)} + (-1)^{m + 1} F_{m(n - 2)}$, where $d = 2$ and $\omega = (-1)^2 (-1) = -1$. Whenever $d$ is even, $(-1)^{d + 1} = -1$, so $\omega^m$ has the opposite sign.
- **Counterexamples in Lean**: `prop1_unrepaired_false_on_fib_complex` (over $\mathbb{C}$), `prop1_unrepaired_false_on_fib` (over $\mathbb{Q}$), and `prop1_unrepaired_false_on_fib_charZero` in `Papers/arxiv-2206.14852/UniformRecurrences.lean`, proving on the Fibonacci sequence ($d = 2$, minimal polynomial $x^2 - x - 1$, $\omega = -1$, guarded to $n \ge 2$) that no coefficient sequences $c_1, c_2$ satisfy both $F_{nm} = c_1(m) F_{(n - 1)m} + c_2(m) F_{(n - 2)m}$ for all $n \ge 2$ and $c_2(k) = \omega^k$.
- **Amended statements in Lean**: `uniformRecCoeff_order_eq_neg_one_pow_mul_det`, `uniform_recurrence_of_isSolution`, `uniform_recurrence_minRecurrence`, `uniform_recurrence`, and `uniform_recurrence_of_ne_zero` in `Papers/arxiv-2206.14852/UniformRecurrences.lean`.

---

### 2. Perrin Initial Value and Proposition 2 Summation Formula

- **Source location**: Section 2 (*Example: Perrin numbers*), `main.tex` lines 178–191, and Section 3 (*Uniform sums*), Proposition 2, `main.tex` lines 276–284 (`arXiv:2206.14852v1`).
- **Printed statements**:
  1. Line 181 defines $P(0) = 0, P(1) = 0, P(2) = 2$ with $P(n + 3) = P(n + 1) + P(n)$, and lines 185–191 state that $p \mid P(p)$ for every prime $p$ and $P(mn) = P(m) P(m(n - 1)) + c(m) P(m(n - 2)) + P(m(n - 3))$ (the Perrin meta-recurrence), where $c(m)$ is OEIS A078712.
  2. Proposition 2 (lines 276–284) states
     $$\sum_{0 \le k < n} P(mn) = \frac{(P(n) - 3)(1 - P(m) - c(m)) + P(n + 1)(1 - P(m)) + P(n + 2) - 2}{P(m) + c(m)}.$$
- **Mathematical note**:
  1. The standard Perrin sequence (OEIS A001608) has initial term $P(0) = 3$ rather than $P(0) = 0$ (indeed, Proposition 2 subtracts $P(0) = 3$ in $(P(n) - 3)$). With $P(0) = 0$, the sequence begins $0, 0, 2, 0, 2, 2, 2, 4, 4, 4, \dots$, so at the prime $p = 5$ one has $P(5) = 2$ ($5 \nmid 2$), and substituting this sequence into every occurrence of $P$ in the Perrin meta-recurrence fails at $m = 3, n = 3$ ($P(9) = 4 \ne 0 \cdot 2 + (-2) \cdot 0 + 0 = 0$).
  2. In Proposition 2 (on the standard Perrin sequence $P(0) = 3$ with positive stride $m \ge 1$, so $P(m) + c(m) \ge 1 > 0$; note that $P(0) + c(0) = 3 + (-3) = 0$), the summand $P(mn)$ is independent of the summation variable $k$ instead of $P(mk)$, the numerator terms $P(n), P(n + 1), P(n + 2)$ omit the stride factor $m$, and the constant $-2$ is the $m = 1$ specialization of $-(P(m)(1 - P(m)) + P(2m))$. Applying shift-operator division of $x^3 - P(m) x^2 - c(m) x - 1$ by $x - 1$ gives
     $$\sum_{0 \le k < n} P(mk) = \frac{(P(mn) - 3)(1 - P(m) - c(m)) + P(m(n + 1))(1 - P(m)) + P(m(n + 2)) - (P(m)(1 - P(m)) + P(2m))}{P(m) + c(m)}.$$
- **Counterexamples in Lean**: `perrinPaper_counterexamples` and `perrin_prop2_unrepaired_counterexamples` in `Papers/arxiv-2206.14852/Perrin.lean`.
- **Amended statements in Lean**: `prime_dvd_perrin`, `perrin_mul_recurrence` (alongside `perrinPaper_mul_recurrence`, showing any solution to the Perrin recurrence satisfies the Perrin meta-recurrence when the first coefficient is standard `perrin m`), `perrin_add_perrinCoeff_pos`, `sum_range_perrin_mul`, and the $m = 1$ specialization `sum_range_perrin` in `Papers/arxiv-2206.14852/Perrin.lean`.

---

### 3. Tribonacci Meta-Recurrence Indices and Initial-Value Subscripts

- **Source location**: Section 2 (*Example: Tribonacci*), `main.tex` lines 226–238 (`arXiv:2206.14852v1`).
- **Printed statement**: Line 227 displays
  $$T_{nm} = c_1(m) T_{(n - 1)m} + c_2(m) T_{(n - 1)m} + T_{(n - 2)m},$$
  and line 236 lists initial values $c_2(1) = 1, c_1(2) = 1, c_1(3) = -5$ following line 231's $c_1(1) = 1, c_1(2) = 3, c_1(3) = 7$.
- **Mathematical note**: Line 227 repeats the shifted index $(n - 1)m$ and stops at $(n - 2)m$ instead of $(n - 1)m, (n - 2)m, (n - 3)m$ (matching the six explicit recurrences on lines 218–223); no integer sequences $c_1(m), c_2(m)$ satisfy the printed relation for all $n \ge 3$ even at $m = 1$ (since $n = 3$ gives $1 = c_1(1) + c_2(1)$, whereas $n = 5$ would then give $T_5 = 1 \cdot T_4 + T_3 = 3 \ne 4$). Likewise, in line 236, $c_1(2) = 1$ and $c_1(3) = -5$ are typographical subscripts for $c_2(2) = 1$ and $c_2(3) = -5$.
- **Counterexamples in Lean**: `tribonacci_unrepaired_counterexamples` in `Papers/arxiv-2206.14852/Tribonacci.lean`.
- **Amended statements in Lean**: `tribonacciCoeff₁`, `tribonacciCoeff₂`, `uniformRecCoeff_tribonacciRec_one`, `uniformRecCoeff_tribonacciRec_two` (formalizing the paper's 6-term finite-horizon verification argument), `uniformRecCoeff_tribonacciRec_three`, `tribonacci_mul_recurrence`, and `tribonacci_mul_recurrence_one_to_six` in `Papers/arxiv-2206.14852/Tribonacci.lean`.

---

### 4. Coefficient Order Bound in Proposition 4

- **Source location**: Section 4 (*Uniform products*), Proposition 4, `main.tex` lines 339–350 and 375–384 (`arXiv:2206.14852v1`).
- **Printed statement**: If $a(n)$ is C-finite of degree $d$ whose characteristic polynomial has $m$ distinct roots, then $P_{i, j}(n) = a(ni) a(nj)$ satisfies
  $$P_{i, j}(n) = \sum_{k = 1}^{m(2d - m)} c_k(i, j) P_{i, j}(n - k),$$
  where each $c_k(i, j)$ is C-finite and symmetric in $(i, j)$, and has order (with respect to $i$ or $j$) at most $\binom{d}{k}$.
- **Mathematical note**: In the degree-$D$ product-killer polynomial (`main.tex` line 366, with $D = m(2d - m)$),
  $$\prod_{1 \le u, v \le m} (x - r_u^i r_v^j)^{d_u + d_v + 1},$$
  the coefficient of $x^{D - k}$ sums products of $k$ factors chosen from the $D$ root pairs $(r_u^i r_v^j)$ counted with multiplicity $d_u + d_v + 1$. Distinct chosen pairs $(u_1, v_1), \dots, (u_k, v_k)$ can share the same first index $u$, so the exponential bases $\alpha = r_{u_1} \cdots r_{u_k}$ in $i$ range over degree-$k$ monomials with repetition (`Sym` / multisets of size $k$ drawn from the $m$ distinct roots), of which there are at most $\left(\!\binom{m}{k}\!\right) = \binom{m + k - 1}{k}$ (when $m \ge 1$) and also at most $\binom{m(2d - m)}{k}$ (the total number of $k$-element subsets of the $D$ linear factors). Thus the sharp upper bound on the minimal order of $c_k(i, j)$ in $i$ (and by symmetry in $j$) is
  $$\min\!\left(\binom{m(2d - m)}{k},\, \left(\!\binom{m}{k}\!\right)\right).$$
  On the Fibonacci sequence $F_n$ ($d = 2$, $m = 2$, $D = m(2d - m) = 4$) over $\mathbb{C}$ or $\mathbb{Q}$:
  - For $k \in \{3, 4\}$, $\binom{2}{k} = 0$ forces $c_3(1, 1) = c_4(1, 1) = 0$, which would imply $F_n^2$ satisfies a recurrence of order at most $2$, whereas $F_n^2$ has minimal order $3$.
  - Even restricting to $k \le d$, at $k = 2$ and $j = 1$ any 4-step recurrence $F_{ni} F_n = \sum_{k = 1}^4 c_k(i, 1) F_{(n - k)i} F_{n - k}$ for $n \ge 4$ uniquely determines $c_2(2, 1) = 6$, $c_2(3, 1) = 19$, and $c_2(4, 1) = 46$ (from $c_2(i, 1) = 5 F_i^2 + (-1)^i$, which has minimal order $3 = \binom{2 + 2 - 1}{2}$). Since $19^2 = 361 \ne 276 = 6 \cdot 46$, $i \mapsto c_2(i, 1)$ is not geometric and therefore has minimal order strictly greater than $\binom{2}{2} = 1$.
- **Counterexamples in Lean**:
  - Full range $1 \le k \le 4$ on positive strides ($i, j \ge 1, n \ge 4$): `prop4_unrepaired_false_on_fib_complex`, `prop4_unrepaired_false_on_fib`, and `prop4_unrepaired_false_on_fib_charZero` in `Papers/arxiv-2206.14852/UniformProducts.lean`.
  - Restricted index $k = 2 \le d$ on positive strides ($i, j \ge 1, n \ge 4$): `prop4_unrepaired_k_eq_two_false_on_fib_complex`, `prop4_unrepaired_k_eq_two_false_on_fib`, and `prop4_unrepaired_k_eq_two_false_on_fib_charZero` in `Papers/arxiv-2206.14852/UniformProducts.lean`.
- **Amended statements in Lean**: `uniform_product_recurrence`, `uniform_product_recurrence_of_ne_zero`, `uniform_product_recurrence_charZero`, and `uniform_product_recurrence_charZero_of_ne_zero` in `Papers/arxiv-2206.14852/UniformProducts.lean`.

## Source & Attribution

- **Title**: *The Meta-C-finite Ansatz*
- **Author(s)**: Robert Dougherty-Bliss
- **Copyright**: Copyright © 2022 Robert Dougherty-Bliss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14852 (`arXiv:2206.14852v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, corollaries, and worked mathematical examples in `arXiv:2206.14852v1` are formalized inside `namespace Papers.arxiv_2206_14852` on canonical `Mathlib`, `TauCeti`, and `PaperLib` linear-recurrence, polynomial, and field-theory carriers (`LinearRecurrence`, `LinearRecurrence.IsCFinite`, `LinearRecurrence.annihilatorIdeal`, `LinearRecurrence.minCharPoly`, `LinearRecurrence.minRecurrence`, `LinearRecurrence.decimate`, `LinearRecurrence.lucasV`, `Polynomial.rootSet`).

- **Non-theorem Boundaries**: Section 5 (*Computer demo*) presents interactive Maple commands for the companion `MetaCfinite` package (`mSect`, `MetaMSect`, `polysum`); every mathematical recurrence and summation identity displayed in Section 5 (the uniform Fibonacci recurrences, the Fibonacci partial sum $\sum_{k=0}^n F_k = F_{n+2} - 1$, and the uniform sum $\sum_{0 \le k < n} F(mk)$) and Section 6 (`fib_mul_sq_raw_eq_simplified_of_odd`) is formalized and proved in Lean, whereas Maple session syntax and the open algorithmic simplification question posed at the end of Section 6 (concerning automatic reduction of higher-power sums such as $\sum_{k=0}^{n-1} F_{mk}^5$) are non-theorem exposition.
- **Statement Discrepancies**: Four mathematical statement discrepancies in `arXiv:2206.14852v1` (in Proposition 1, the Perrin example and Proposition 2, the Tribonacci display, and Proposition 4) are documented alongside compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Lines | Contents |
|:--- | ---: |:--- |
| `Papers/arxiv-2206.14852.lean` | ~75 | Top-level umbrella re-exporting all paper modules. |
| `Papers/arxiv-2206.14852/Preliminaries.lean` | 612 | Section 1 (*The C-finite ansatz*): shift-operator annihilators (`X - 2` on $2^n$, $X^2 - X - 1$ on $F_n$), Binet-type exponential-polynomial closed forms and converse annihilation by $(X - r)^{d+1}$, concrete rational recurrence examples, order bounds for pure exponential sums, and injective ring-map / `AlgebraicClosure K` Galois descent for C-finite sequences. |
| `Papers/arxiv-2206.14852/UniformRecurrences.lean` | 751 | Section 2 (*Uniform recurrences*): `uniformRecCoeff`, companion trace/determinant formulas for $c_1(m)$ and $c_d(m)$, amended Proposition 1 (`uniform_recurrence`, `uniform_recurrence_of_ne_zero`, `uniform_recurrence_of_isSolution`), general second-order decimated annihilator, and Fibonacci counterexamples (`prop1_unrepaired_false_on_fib*`). |
| `Papers/arxiv-2206.14852/FibonacciLucas.lean` | 592 | Introduction, Sections 2, 3, 5, and 6: integer-indexed Lucas numbers (`intLucas`) and golden-ratio power formula, uniform recurrences for $F_{mn}$ (`fib_mul_recurrence`, $m = 1\dots 5$) and $F_{mn}^2$ (`fib_sq_mul_recurrence`), uniform Fibonacci sums (`sum_range_fib_mul`), Proposition 3 on odd-stride squared Fibonacci sums (`sum_range_fib_mul_sq_of_odd`, `sum_range_fib_mul_sq_raw`, `fib_mul_sq_raw_eq_simplified_of_odd`), and even-stride sharpness (`not_sum_range_fib_mul_sq_even`). |
| `Papers/arxiv-2206.14852/Perrin.lean` | 692 | Sections 2 and 3 (*Uniform sums*): shift-operator division-by-$(X - 1)$ telescoping sums (`telescoping_sum_of_mem_annihilatorIdeal`) and operator proof of $\sum_{k=0}^n F_k = F_{n+2} - 1$ (`sum_range_succ_fib_via_telescoping`), order-three uniform recurrence lemmas, Perrin sequence (`perrin`, `perrinCoeff`), prime divisibility $p \mid P(p)$ (`prime_dvd_perrin`), uniform Perrin recurrence (`perrin_mul_recurrence`), amended Proposition 2 (`sum_range_perrin_mul`, `sum_range_perrin`), and counterexamples (`perrinPaper_counterexamples`, `perrin_prop2_unrepaired_counterexamples`). |
| `Papers/arxiv-2206.14852/Tribonacci.lean` | 292 | Section 2 Tribonacci example: `tribonacci`, companion coefficient recurrences `tribonacciCoeff₁` and `tribonacciCoeff₂`, 6-term finite-horizon verification (`uniformRecCoeff_tribonacciRec_two`), repaired general and $m = 1\dots 6$ recurrences (`tribonacci_mul_recurrence`, `tribonacci_mul_recurrence_one_to_six`), and counterexamples (`tribonacci_unrepaired_counterexamples`). |
| `Papers/arxiv-2206.14852/ProductAnnihilator.lean` | 344 | Section 4 (*Uniform products*): polynomial composition decimation (`comp_X_pow_mem_annihilatorIdeal`), shift-difference product rule (`X_sub_C_pow_mem_annihilatorIdeal_mul`), primary coprime decomposition, and split-polynomial root-multiplicity factorization. |
| `Papers/arxiv-2206.14852/UniformProducts.lean` | 699 | Section 4, Proposition 4: Binet-product expansion (`exists_binet_product_expansion`), monic degree-$m(2d-m)$ product-killer polynomial (`productKillerPoly`), amended Proposition 4 over algebraically closed and characteristic-zero fields (`uniform_product_recurrence`, `uniform_product_recurrence_charZero`) with sharp order bound $\min\!\left(\binom{m(2d-m)}{k}, \left(\!\binom{m}{k}\!\right)\right)$, and Fibonacci counterexamples (`prop4_unrepaired_false_on_fib*`, `prop4_unrepaired_k_eq_two_false_on_fib*`). |
| `Papers/arxiv-2206.14852/ProductFactorization.lean` | 649 | Section 4, Corollary 1: diagonal/off-diagonal factorization $C_{i,j}(x) = L_{i+j}(x) R_{i,j}(x)$ over algebraically closed and characteristic-zero fields (`product_annihilator_factorization`, `product_annihilator_factorization_charZero`), equal-degree characterization $m = 2$ (`diag_deg_eq_offDiag_deg_iff`), and general second-order and Fibonacci–Lucas product annihilators (`second_order_product_annihilator`, `fib_product_annihilator`). |
