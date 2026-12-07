# Formalization of `arXiv:2203.16333v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luca Onnis, *"On some nested floor functions and their jump discontinuities"* (`arXiv:2203.16333v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2203.16333v1`).

### 1. Boundary Case $k = 1$ in Jump-Length Formulas

- **Location**: `main.tex` lines 195–199, Theorem `t4` (`main.tex` lines 244, 248), and Conjecture `conj7` (`main.tex` line 548).
- **Source statement**: The text writes
  $$\lim_{x \to k^-} f_n(x) = \frac{1}{k - 1}\bigl[(k - 2)k^n + 1\bigr], \qquad |J(k, f_n)| = k^n - \frac{1}{k - 1}\bigl[(k - 2)k^n + 1\bigr] = \frac{k^n - 1}{k - 1} \quad \forall k \in \mathbb{Z}^+,$$
  and similarly $|J(k, f_2)| = k + 1$ and $|J(k, f_3)| = k^2 + k + 1$ for all $k \in \mathbb{Z}^+$.
- **Note**: Theorem `t1` (`main.tex` line 99) restricts $k$ to $\mathbb{Z}^+ \setminus \{1\}$ ($k \ge 2$). At $k = 1$, the algebraic expression $\frac{1}{k - 1}[(k - 2)k^n + 1]$ has zero denominator, while on $(0, 1)$ we have $\lfloor x \rfloor = 0$ and hence $f_n(x) = 0$ for all $n \ge 1$, and on $[1, 2)$ we have $f_n(x) = 1$ for all $n \ge 1$. Therefore:
  $$\lim_{x \to 1^-} f_n(x) = 0, \qquad \lim_{x \to 1^+} f_n(x) = 1, \qquad |J(1, f_n)| = 1 \quad \forall n \ge 1,$$
  whereas the formulas $k + 1$ (for $n = 2$) and $k^2 + k + 1$ (for $n = 3$) evaluate to $2$ and $3$ at $k = 1$ (and under totalized real division $(1^n - 1)/(1 - 1) = 0 \ne 1$). In Theorem `t4` (`main.tex` line 248), the range $r \in \{1, \dots, k - 1\}$ is empty at $k = 1$.
- **Formalization**: `jumpLength_nestedFloor_nat` and `jumpLength_nestedFloor_two_nat` are stated for $k \ge 2$ (and `jumpLength_nestedFloor_two_rat` takes $k \ge 2$ since $1 \le r < k$ forces $k \ge 2$). At $k = 1$, `tendsto_nestedFloor_nhdsLT_one` and `jumpLength_nestedFloor_one` prove $\lim_{x \to 1^-} f_n(x) = 0$ and $|J(1, f_n)| = 1$, while `jumpLength_nestedFloor_nat_one_ne` and `jumpLength_nestedFloor_two_nat_one_ne` explicitly refute the literal $k = 1$ formulas (`Papers/arxiv_2203_16333/JumpTwo.lean`).

### 2. Boundary Case $k = 1$ in $|P(k, k + 1, f_n)| \to \infty$

- **Location**: Theorem 6 (Subsection 3.2 unlabelled Theorem, `main.tex` lines 444–450).
- **Source statement**: For any interval $[k, k + 1)$ with $k \in \mathbb{Z}^+$, $\lim_{n \to +\infty} |P(k, k + 1, f_n)| = \infty$.
- **Note**: For $k = 1$, the interval is $[1, 2)$, on which $f_n(x) = 1$ identically for every $n \ge 1$. Thus $f_n$ is continuous on $(1, 2)$, so $P(1, 2, f_n) = \{1\}$ and $|P(1, 2, f_n)| = 1$ for all $n \ge 1$ (note that the proof in `main.tex` line 521 explicitly restricts to $k \ge 2$).
- **Formalization**: `tendsto_ncard_discontSetIco_atTop` proves $\lim_{n \to \infty} |P(k, k + 1, f_n)| = +\infty$ for all $k \ge 2$, while `discontSetIco_one_two_eq` proves $P(1, 2, f_n) = \{1\}$ and $|P(1, 2, f_n)| = 1$ for all $n \ge 1$, and `not_tendsto_ncard_discontSetIco_one_atTop` explicitly refutes divergence at $k = 1$ (`Papers/arxiv_2203_16333/Hierarchy.lean`).

### 3. Conjecture `conj7`: Typo Normalization and Counterexample

- **Location**: Conjecture `conj7` (`main.tex` lines 537–558) and Subsection 3.3 (`main.tex` lines 571–592).
- **Source statement**: Conjecture `conj7` proposes that
  $$P(f_3) = P(f_1) \cup P(f_2) \cup \bigcup_{k=1}^{+\infty} \bigcup_{i=0}^{k-1} \bigcup_{p=0}^{k-1} \Bigl\{k + \frac{(k + 1)i + p}{k^2 + i}\Bigr\},$$
  together with jump-length clauses including $|J(p, f_3)| = 1$ for all $p \in P(f_3) \setminus P(f_2) \cap P(f_1)$ (`main.tex` line 556).
- **Note**:
  1. In `main.tex` line 556, $P(f_3) \setminus P(f_2) \cap P(f_1)$ is a typographical slip for $P(f_3) \setminus (P(f_1) \cup P(f_2)) = P(f_3) \setminus P(f_2)$ (using $P(f_1) \subset P(f_2)$ from Theorem `t5`), matching `main.tex` lines 574–576 (whereas $P(f_3) \setminus (P(f_2) \cap P(f_1)) = P(f_3) \setminus P(f_1)$ would include points of $P(f_2) \setminus P(f_1)$ whose $f_3$-jump is $k + 1 \ne 1$).
  2. For $k = 11$, $i = 5$, and $p = 10$ (satisfying $1 \le k$ and $0 \le i, p < k$), the conjectured formula produces
     $$x_0 = 11 + \frac{12 \cdot 5 + 10}{121 + 5} = 11 + \frac{70}{126} = 11 + \frac{5}{9} = \frac{104}{9}.$$
     Because $\frac{6}{11} < \frac{5}{9} < \frac{7}{11}$, the point $x_0$ lies in the open interval $\bigl(11 + \frac{6}{11}, 11 + \frac{7}{11}\bigr)$ rather than $\bigl[11 + \frac{5}{11}, 11 + \frac{6}{11}\bigr)$. On $\bigl(11 + \frac{6}{11}, 11 + \frac{7}{11}\bigr)$, $f_2(x) = 11^2 + 6 = 127$ and $127 \cdot \frac{104}{9} = 1467 + \frac{5}{9} \notin \mathbb{Z}$, so $f_3(x) = \lfloor 127 x \rfloor = 1467$ is constant on $(x_0 - \frac{1}{1143}, x_0 + \frac{1}{1143})$. Hence $f_3$ is continuous at $x_0$ and $x_0 \notin P(f_3)$.
  3. In `main.tex` line 591, the numerical check omits $+ i = + 1$ in writing $3^3 + 2\cdot 1\cdot 3 + 0 - 1 = 33$, though the general expression $k^3 + 2ik + i + p - 1$ (`main.tex` line 583) indeed evaluates to $33$.
- **Formalization**: `conjecture7Statement` formalizes Conjecture `conj7` (normalizing `main.tex` line 556 to `discontSet 3 \ discontSet 2` per `main.tex` lines 574–576). Independently of all three jump-length clauses (and thus of both the line 556 typo and the $k = 1$ jump discrepancy at `main.tex` line 548), `conjecture7_set_eq_false` directly refutes the conjectured set equality using the witness $(k, i, p) = (11, 5, 10)$, and `conjecture7_false` deduces `¬ conjecture7Statement` (`Papers/arxiv_2203_16333/Hierarchy.lean`). The numerical limit $\lim_{x \to (34/10)^-} f_3(x) = 33$ is proved in `tendsto_nestedFloor_three_thirtyfour_tenths`.

## Source & Attribution

- **Title**: *On some nested floor functions and their jump discontinuities*
- **Author(s)**: Luca Onnis
- **Copyright**: Copyright © 2022 Luca Onnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16333 (`arXiv:2203.16333v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All declarations live in `namespace Papers.arxiv_2203_16333` and are verified under standard Lean axioms:

1. **Nested Floor Limits & Power Generalization (`Papers/arxiv_2203_16333/Basic.lean`)**:
   - Defines `nestedFloor` ($f_n(x) = \lfloor x \lfloor x \cdots \lfloor x \rfloor \cdots \rfloor \rfloor$ for $n \ge 1$, with $f_0(x) = 1$), `nestedFloorReal`, `nestedPowFloor` ($f_{n,m}(x)$), `discontSet` ($P(f_n)$ over $x \ge 1$), `discontSetIco` ($P(a, b, f_n) = P(f_n) \cap [a, b)$), `jump`, and `jumpLength`.
   - Proves Example `ex1` (`tendsto_nestedFloor_two_nhdsLT_three`: $\lim_{x \to 3^-} f_2(x) = 5$), the Section 2 divisibility lemma (`divisibility_aux`), Theorem `t1` (`tendsto_nestedFloor_nhdsLT_nat`: $\lim_{x \to k^-} f_n(x) = \frac{1}{k-1}[(k-2)k^n + 1]$ for $k \ge 2, n \ge 1$), and the Section 4 power generalization (`tendsto_nestedPowFloor_nhdsLT_nat` and `tendsto_nestedPowFloor_example`).

2. **Jump Discontinuities of $f_1$ and $f_2$ (`Papers/arxiv_2203_16333/JumpTwo.lean`)**:
   - Proves $\lim_{x \to k^+} f_n(x) = k^n$ (`tendsto_nestedFloor_nhdsGT_nat`), $\lim_{x \to 1^-} f_n(x) = 0$ (`tendsto_nestedFloor_nhdsLT_one`), $|J(k, f_n)| = \frac{k^n - 1}{k - 1}$ for $k \ge 2$ (`jumpLength_nestedFloor_nat`), and the boundary value $|J(1, f_n)| = 1$ (`jumpLength_nestedFloor_one`, with counterexample `jumpLength_nestedFloor_nat_one_ne`).
   - Proves the $x = 10/3$ jump example (`tendsto_nestedFloor_two_ten_thirds`), the Section 3 Remark $P(f_1) = \mathbb{Z}^+$ (`discontSet_one_eq`, `jump_nestedFloor_one_nat`), Theorem `t4` classifying $P(f_2) = \bigcup_{k=1}^{\infty} \bigcup_{r=0}^{k-1} \{k + r/k\}$ and its jump lengths (`discontSet_two_eq`, `jumpLength_nestedFloor_two_nat`, `jumpLength_nestedFloor_two_nat_one_ne`, `jumpLength_nestedFloor_two_rat`), the $[4, 5)$ examples (`discontSetIco_two_four_five`), countability $\#P(f_2) = \aleph_0$ (`mk_discontSet_two_eq_aleph0`), and $|P(1, h, f_2)| = h(h - 1) / 2$ (`finite_and_ncard_discontSetIco_two_one_h`).

3. **Discontinuity Hierarchy, Growth & Conjecture 7 (`Papers/arxiv_2203_16333/Hierarchy.lean`)**:
   - Proves Theorem `t5` (`discontSet_subset_succ`, `discontSet_mono`, and strict inclusion `discontSet_ssubset_succ`: $P(f_1) \subsetneq P(f_2) \subsetneq \dots \subsetneq P(f_n)$).
   - Proves finiteness of $P(a, b, f_n)$ (`finite_discontSetIco`), existence of $k + k^{-(n-1)} \in P(k, k+1, f_n) \setminus P(k, k+1, f_{n-1})$ for $k \ge 2$ (`pow_inv_mem_discontSetIco`), divergence $\lim_{n \to \infty} |P(k, k+1, f_n)| = +\infty$ for $k \ge 2$ (`tendsto_ncard_discontSetIco_atTop`), and the $k = 1$ boundary identity $P(1, 2, f_n) = \{1\}$ (`discontSetIco_one_two_eq`, with counterexample `not_tendsto_ncard_discontSetIco_one_atTop`).
   - Verifies the explicit sets $P(2, 3, f_3)$ (`discontSetIco_two_three_three`) and $P(3, 4, f_2) \subsetneq P(3, 4, f_3)$ (`discontSetIco_three_four_two_and_three`), and formalizes Conjecture `conj7` (`conjecture7Statement`, `conjecture7Statement_def`) together with a direct disproof of its set-equality clause at $(k, i, p) = (11, 5, 10)$ (`conjecture7_set_eq_false`, `conjecture7_false`).
