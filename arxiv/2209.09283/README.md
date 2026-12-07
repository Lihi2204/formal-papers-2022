# Machine Learning Class Numbers of Real Quadratic Fields (`arXiv:2209.09283v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries, concrete arithmetic tables, and symbolic-classifier analyses in Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, and Eldar Sultanow, *Machine Learning Class Numbers of Real Quadratic Fields* (`arXiv:2209.09283v1`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies encountered while formalizing the compiled LaTeX source of Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, and Eldar Sultanow, *Machine Learning Class Numbers of Real Quadratic Fields*, `arXiv:2209.09283v1` (`MLCN.tex`, DOI: `10.1142/S2810939223500016`).

Every item below refers to compiled text prior to `\end{document}` in `MLCN.tex` (`arXiv:2209.09283v1`) and is accompanied by a compiling formal counterexample in `Papers/arxiv-2209.09283/Errata.lean` (with supporting class-number-`4` certificates in `Papers/arxiv-2209.09283/ErrataGhComp.lean`) stated on genuine real quadratic field carriers (`QuadField d`, `classNumberQuad d`, `zetaCoeffQuad d`, `countingG`, `countingGInter`, `sampleCollisions`, `symbolicScore12`, and `symbolicPredictor12`) under standard Lean axioms.

---

### 1. Table 1 Entries and Ordering Convention (`MLCN.tex`, Section 3.1, Table 1, lines 439–450)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 3.1, Example 3.4 and Table 1, lines 432 and 436–450.
- **Compiled source statement**: Line 432 and the caption of Table 1 (line 436) state that each cell lists the smallest square-free integer $d > 1$ such that $K_d = \mathbb{Q}(\sqrt{d})$ has class number $h_d$ given by the row and $(a_3, a_5, a_7)$ given by the column:
  1. Row $h_d = 1$, column $(0, 0, 2)$ (line 439) lists $19$.
  2. Row $h_d = 3$, column $(2, 2, 2)$ (line 449) lists $316$.
  3. Cells $(h_d = 2, (0, 1, 0))$ (line 440), $(h_d = 3, (0, 0, 2))$ (line 441), and $(h_d = 3, (2, 0, 0))$ (line 449) list $185$, $473$, and $733$, respectively.
- **Statement discrepancy and formalization**:
  1. For $d = 19$, $K_{19} = \mathbb{Q}(\sqrt{19})$ has $h_{19} = 1$ and $(a_3, a_5, a_7) = (2, 2, 0) \neq (0, 0, 2)$ (duplicating the $(h_d = 1, (2, 2, 0))$ entry on line 447). The smallest square-free integer $d > 1$ with $h_d = 1$ and $(a_3, a_5, a_7) = (0, 0, 2)$ is $d = 2$.
  2. The integer $316 = 4 \cdot 79$ is the fundamental discriminant $D = \mathrm{quadDisc}(79)$ rather than a square-free radicand; its square-free part $d = 79 < 316$ satisfies $h_{79} = 3$ and $(a_3, a_5, a_7) = (2, 2, 2)$, and no square-free integer $1 < d < 79$ realizes both $h_d = 3$ and $(a_3, a_5, a_7) = (2, 2, 2)$ (the only square-free $1 < d < 79$ with $(a_3, a_5, a_7) = (2, 2, 2)$ is $d = 46$, which has $h_{46} = 1$).
  3. Because LMFDB orders real quadratic fields by fundamental discriminant $D$ (`quadDisc d`) rather than radicand $d$, the entries $185$ ($D = 185$), $473$ ($D = 473$), and $733$ ($D = 733$) minimize $D$, whereas smaller square-free radicands $110 < 185$ ($D = 440$), $443 < 473$ ($D = 1772$), and $223 < 733$ ($D = 892$) already realize those three cells. Neither convention affects the counting identities in eq. (3.4) ($g_1(3,5,7) = 18$ for $X > 301$, $g_2(3,5,7) = 27$ for $X > 609$, and $g_3(3,5,7) = 16$ for $X > 7273$), proved in `CountingExamples.lean` (`countingG_one_3_5_7`, `countingG_two_3_5_7`, `countingG_three_3_5_7`) using `table1_h1_witnesses`, `table1_h2_witnesses`, and `table1_h3_witnesses` in `TableWitnesses.lean`.
- **Compiling counterexamples (`Papers/arxiv-2209.09283/Errata.lean`)**:
  - `Papers.arxiv_2209_09283.errata_table1_h1_0_0_2_d19`
  - `Papers.arxiv_2209_09283.errata_table1_h1_0_0_2_d2_smallest`
  - `Papers.arxiv_2209_09283.errata_table1_h3_2_2_2_d316`
  - `Papers.arxiv_2209_09283.errata_table1_h3_2_2_2_d79_smallest`
  - `Papers.arxiv_2209_09283.errata_table1_radicand_vs_discriminant_order`

---

### 2. Joint Counting Value $g_{1,3}(3, 5, 7)$ (`MLCN.tex`, Section 3.1, Example 3.6, line 471)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 3.1, Example 3.6, line 471.
- **Compiled source statement**: Line 471 displays
  $$g_{1,j}(3,5,7) = \begin{cases} 18, & j = 2,~X > 609, \\ 27, & j = 3,~X > 7273. \end{cases}$$
- **Statement discrepancy and formalization**: By definition (eq. (3.5), line 463), $g_{1,3}(3, 5, 7) \leq \min\{g_1(3, 5, 7), g_3(3, 5, 7)\}$ (noted on line 465), and eq. (3.4) on line 455 establishes $g_1(3, 5, 7) = 18$ and $g_3(3, 5, 7) = 16$ for $X > 7273$. By genus theory (Corollary 2.2), any square-free $d > 1$ with $h_d = 3$ satisfies $a_5 \neq 1$ (since $a_5 = 1$ with odd $h_d$ forces $d = 5$, $h_5 = 1$) and $\neg(a_3 = 1 \wedge a_7 = 1)$ (since $a_3 = a_7 = 1$ with odd $h_d$ forces $d = 21$, $h_{21} = 1$). Consequently, $g_{1,3}(3, 5, 7) \leq 16$ for **every** real cutoff $X$, and $g_{1,3}(3, 5, 7) = 16$ (rather than the typographical value $27$) for all $X > 7273$. Both $g_{1,2}(3, 5, 7) = 18$ (`countingGInter_one_two_3_5_7`) and the corrected evaluation $g_{1,3}(3, 5, 7) = 16$ (`countingGInter_one_three_3_5_7`) are proved in `CountingExamples.lean` and `Errata.lean`.
- **Compiling counterexamples (`Papers/arxiv-2209.09283/Errata.lean`)**:
  - `Papers.arxiv_2209_09283.errata_example_3_6_g13_ne_27`
  - `Papers.arxiv_2209_09283.errata_example_3_6_g13_eq_16_of_gt_7273`

---

### 3. Composite-Index Coefficient Range (3.7), Counting Bound (3.10), and $\Omega(740), \Omega(940)$ (`MLCN.tex`, Sections 3.2–3.3, lines 483, 502, 552)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 3.2, equations (3.7) (line 483) and (3.10) (line 502), and Section 3.3, Example 3.9 (lines 552–555).
- **Compiled source statement**:
  1. Line 478–483 bounds $a_n = \sum_{m \mid n} \chi_D(m)$ by $1 \pm \Omega(n)$ (where $\Omega(n)$ is the number of prime factors of $n$ counted with multiplicity) and concludes in eq. (3.7) that $a_n \in \{0, 1, \dots, \Omega(n) + 1\}$.
  2. Line 502 deduces eq. (3.10): $g_h(\ell, m, n) \leq (\Omega(\ell) + 2)(\Omega(m) + 2)(\Omega(n) + 2)$.
  3. Line 552 writes $\Omega(665) = \Omega(740) = \Omega(940) = 3$ when computing the upper bound $g_h(665, 740, 940) \leq 125$ in eq. (3.14).
- **Statement discrepancy and formalization**:
  1. The divisor sum $a_n = \sum_{m \mid n} \chi_D(m)$ runs over all $\tau(n)$ positive divisors of $n$ (not merely prime-factor-count summands), so when every prime factor of $n$ splits in $K_d$, $a_n = \tau(n)$. Already on line 495 (eq. (3.9)), for distinct primes $p, q$ ($\Omega(pq) = 2$), $a_{pq} \in \{0, 1, 2, 4\}$ exceeds $\Omega(pq) + 1 = 3$; concretely, in $K_{73} = \mathbb{Q}(\sqrt{73})$ ($h_{73} = 1$), both $2$ and $3$ split and $a_6 = 4 > 3 = \Omega(6) + 1$.
  2. For square-free positive integers $\ell, m, n$, $a_k$ takes only values of the form $0$ or $2^j$ ($0 \leq j \leq \Omega(k)$), which is at most $\Omega(k) + 2$ distinct values, so eq. (3.10) holds unconditionally on square-free triples (`countingG_le_prod_cardFactors_add_two_of_squarefree` in `CountingFunctions.lean`). For general composite indices with higher prime powers, however, $a_k$ can realize strictly more than $\Omega(k) + 2$ distinct values: for $\ell = 60 = 2^2 \cdot 3 \cdot 5$ ($\Omega(60) = 4$), $a_{60} = a_4 a_3 a_5 \in \{0, 1, 2, 3, 4, 6, 12\}$ takes $7 > \Omega(60) + 2 = 6$ values. At $h = 4$ and $(\ell, m, n) = (60, 7, 11)$, $55$ square-free radicands $1 < d \leq 10545$ with $h_d = 4$ realize pairwise distinct triples $(a_{60}, a_7, a_{11})$, giving $g_4(60, 7, 11) \geq 55 > 54 = (\Omega(60) + 2)(\Omega(7) + 2)(\Omega(11) + 2)$ for every $X > 10545$. Replacing $\Omega(k) + 1$ by the divisor count $\tau(k)$ yields the unconditional bound $g_h(\ell, m, n) \leq (\tau(\ell) + 1)(\tau(m) + 1)(\tau(n) + 1)$ (`countingG_le_prod_divisors_add_one` in `CountingFunctions.lean`, and `zetaCoeffQuad_le_card_divisors` in `DedekindZeta.lean`).
  3. Since $740 = 2^2 \cdot 5 \cdot 37$ and $940 = 2^2 \cdot 5 \cdot 47$, the prime-factor counts with multiplicity are $\Omega(740) = \Omega(940) = 4$ rather than $3$ (whereas the numbers of distinct prime factors are $\omega(740) = \omega(940) = 3$). Because $665$, $740$, and $940$ share the prime factor $5$ and $740, 940$ share $2^2$, the joint value set of $(a_{665}, a_{740}, a_{940})$ has cardinality at most $115 \leq 125$, so all three numerical upper bounds in eq. (3.14) ($27$, $125$, and $126$) hold unconditionally for all $X$ and $h$ (`countingG_three_five_seven_le`, `countingG_665_740_940_le`, and `countingG_520_783_991_le` in `CountingFunctions.lean`).
- **Compiling counterexamples (`Papers/arxiv-2209.09283/Errata.lean` and `ErrataGhComp.lean`)**:
  - `Papers.arxiv_2209_09283.errata_anrangerefined_counterexample`
  - `Papers.arxiv_2209_09283.ghComp_witnesses`, `Papers.arxiv_2209_09283.errata_ghcomp_counterexample`
  - `Papers.arxiv_2209_09283.errata_example_3_9_cardFactors_740_940`

---

### 4. Prime-Square Coefficient Criterion (`MLCN.tex`, Section 3.2, after eq. (3.8), line 492)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 3.2, line 492 (immediately following eq. (3.8)).
- **Compiled source statement**: Following $a_{p^2} = 1 + \chi_D(p) + \chi_D(p)^2 \in \{1, 3\}$ (eq. (3.8), line 490), line 492 states: *"In equation (3.8), we have $a_{p^2} = 3$ (resp. $a_{p^2} = 1$) if and only if $p$ is ramified (resp. unramified)."*
- **Statement discrepancy and formalization**: Since $\chi_D(p) = 0$ when $p$ ramifies, $\chi_D(p) = 1$ when $p$ splits, and $\chi_D(p) = -1$ when $p$ is inert, the formula $a_{p^2} = 1 + \chi_D(p) + \chi_D(p)^2$ evaluates to $1$ when $p$ is ramified ($1 + 0 + 0 = 1$) or inert ($1 - 1 + 1 = 1$), and to $3$ if and only if $p$ splits ($1 + 1 + 1 = 3$). In `DedekindZeta.lean`, `zetaCoeffQuad_prime_sq_eq_three_iff` and `zetaCoeffQuad_prime_sq_eq_one_iff` formalize the exact characterizations ($a_{p^2} = 3 \iff \chi_D(p) = 1$ and $a_{p^2} = 1 \iff \chi_D(p) = 0 \vee \chi_D(p) = -1$). Concretely, in $K_{10} = \mathbb{Q}(\sqrt{10})$ ($h_{10} = 2$), $2$ is ramified and $a_4 = 1 \neq 3$; in $K_{33} = \mathbb{Q}(\sqrt{33})$ ($h_{33} = 1$), $2$ is unramified (split) and $a_4 = 3 \neq 1$ (matching rows $d = 10$ and $d = 33$ of Table 3 on lines 596 and 598).
- **Compiling counterexamples (`Papers/arxiv-2209.09283/Errata.lean`)**:
  - `Papers.arxiv_2209_09283.errata_prime_sq_ramified_counterexample`
  - `Papers.arxiv_2209_09283.errata_prime_sq_unramified_counterexample`

---

### 5. Within-Class Collision at $[2, 4, 7]$ in Table 3 (`MLCN.tex`, Section 3.4, Table 3, line 610)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 3.4, Table 3 (lines 594–602) and the accompanying example (lines 607–611, specifically line 610).
- **Compiled source statement**: Line 587 defines a triple $[\ell, m, n]$ to provide $c$ collisions for a vector $(x, y, z)$ if the sample matrix contains $c$ rows with $(a_\ell, a_m, a_n) = (x, y, z)$. Line 610 states: *"On the other hand, the triple $[2, 4, 7]$, yields no collisions at any vector."*
- **Statement discrepancy and formalization**: In Table 3, both row $d = 5$ (line 595, $h_5 = 1$) and row $d = 61$ (line 597, $h_{61} = 1$) have $(a_2, a_4, a_7) = (0, 1, 0)$, giving $2$ collisions at $(0, 1, 0)$ within class number $1$. Meanwhile, $[2, 4, 7]$ has at most $1$ collision at every vector $v \neq (0, 1, 0)$ (`sampleCollisions_table3_2_4_7_le_one_of_ne`), has **zero cross-class collisions** between the $h_d = 1$ rows $\{5, 33, 61\}$ and the $h_d = 2$ rows $\{10, 15, 65, 1309\}$ (`disjoint_table3_class1_class2_2_4_7`), and the nearby triple $[2, 3, 7]$ has at most $1$ collision at every vector across all seven rows (`CountingFunctions.lean`).
- **Compiling counterexample (`Papers/arxiv-2209.09283/Errata.lean`)**:
  - `Papers.arxiv_2209_09283.errata_table3_2_4_7_collision`

---

### 6. Periodic-Interval Characterization for Symbolic Score $h_d^{(1,2)} < t$ (`MLCN.tex`, Section 4.2, eq. (4.5), lines 883–886)

- **Source reference**: `arXiv:2209.09283v1` (`MLCN.tex`, DOI `10.1142/S2810939223500016`), Section 4.2, eq. (4.5) and surrounding analysis, lines 859–865 and 882–886.
- **Compiled source statement**: For $h_d^{(1,2)} = 0.17257 \sin(1.5703\, p_1) + 0.72004\, n_d$ (eq. (4.3), line 860) and threshold $t = 1.5115$ (eq. (4.4), line 864), lines 882–886 state that in the case $n_d = 2$,
  $$h_d^{(1,2)} < t \iff 4n - 2.2724 < p_1 < 4n + 0.27174, \quad n \in \mathbb{Z}_{>0},$$
  and conclude that the allowed primes $p_1$ are precisely $p_1 \equiv 3 \pmod{4}$ and $p_1 = 2$, while $h_d^{(1,2)} \geq t$ selects the primes $p_1 \equiv 1 \pmod{4}$.
- **Statement discrepancy and formalization**: Solving $\sin(1.5703\, p_1) < (1.5115 - 1.44008)/0.17257 \approx 0.413861$ exactly gives a period of $2\pi / 1.5703 \approx 4.001264$ rather than $4$, because the learned frequency $1.5703$ differs slightly from $\pi / 2 \approx 1.5707963$. For all primes $p_1 < 2309$ — which includes **every** real quadratic field with $n_d = 2$ and discriminant $D \leq 2309^2 = 5{,}331{,}481$, and in particular the entire LMFDB completeness range $D < 2 \times 10^6$ — the interval condition (4.5) and congruence characterization hold verbatim (`symbolicScore12_two_lt_threshold_iff_interval_of_prime_lt_2309` and `symbolicPredictor12_eq_classNumberQuad_of_ramifiedPrimeCount_eq_two` in `SymbolicClassifiers.lean`). At the prime $p_1 = 2309 \equiv 1 \pmod{4}$, however, the accumulated phase shift $(1.5703 - \pi/2) \cdot 2309 \approx -1.1460$ moves $1.5703 \cdot 2309$ across $\pi - \arcsin(0.413861) \pmod{2\pi}$. Concretely, for the square-free radicand $d = 2309 \cdot 2333 = 5{,}386{,}897$ (product of two distinct primes congruent to $1 \pmod{4}$), $K_d$ has $n_d = 2$, smallest ramified prime $p_1 = 2309 \equiv 1 \pmod{4}$, and even class number $2 \mid h_d$ ($h_d \neq 1$), yet $h_d^{(1,2)} < 1.5115$ ($\phi(d) = 1$) while $p_1 = 2309$ lies outside $(4n - 2.2724, 4n + 0.27174)$ for every positive integer $n$.
- **Compiling counterexample (`Papers/arxiv-2209.09283/Errata.lean`)**:
  - `Papers.arxiv_2209_09283.errataSymbolicRadicand` (`2309 * 2333`)
  - `Papers.arxiv_2209_09283.errata_symbolic_interval_counterexample`

## Source & Attribution

- **Title**: *Machine Learning Class Numbers of Real Quadratic Fields*
- **Author(s)**: Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, Eldar Sultanow
- **Copyright**: Copyright © 2022 Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, Eldar Sultanow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09283 (`arXiv:2209.09283v1`); DOI: https://doi.org/10.1142/S2810939223500016; *International Journal of Data Science in the Mathematical Sciences*, vol. 01, No. 02, pp. 107–134 (2023).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2209.09283v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2209.09283v1` (`MLCN.tex`).
- **Formalized mathematical content** (Sections 1–5):
  1. **Dedekind zeta functions and analytic class number formula** (Sections 1 and 2.1): discriminant $D = \mathrm{quadDisc}(d)$, unique-factorization characterization $h_d = 1 \iff \mathrm{UFD}(\mathcal{O}_{K_d})$, ideal-indexed and $a_n$-indexed Dirichlet-series expansions on $\mathrm{Re}(s) > 1$, Euler product, factorization $\zeta_d(s) = \zeta(s)L(s,\chi_D)$ on $\mathrm{Re}(s) > 1$ and meromorphically on $\mathbb{C} \setminus \{1\}$, prime and composite coefficient formulas $a_n = \sum_{m \mid n} \chi_D(m)$, recovery of all $a_n$ from prime-index coefficients $(a_p)$, and the real and complex analytic class number formula $\lim_{s \to 1} (s - 1)\zeta_d(s) = 2 R_d h_d / \sqrt{D} = L(1, \chi_D)$.
  2. **Genus theory and ramification bounds** (Section 2.2): explicit narrow and ordinary genus fields $E_d^+ = \mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_t})$ and $E_d = E_d^+ \cap \mathbb{R}$, Galois-group and $2$-rank isomorphisms $\mathrm{Gal}(E_d^+/K_d) \simeq C_d^+/2C_d^+ \simeq (\mathbb{Z}/2\mathbb{Z})^{t-1}$ and $\mathrm{Gal}(E_d/K_d) \simeq C_d/2C_d \simeq (\mathbb{Z}/2\mathbb{Z})^s$ with $s \in \{t-1, t-2\}$ governed by whether $d$ is a sum of two squares, odd class-number criteria (Corollary 2.2), and the ramification lemmas for $h_d \in \{1, 2\}$ (Lemmas 2.3, 2.4, 2.5, 2.7, 2.8) together with infinite-family existence for $p \equiv 1 \pmod{4}$.
  3. **Counting functions, composite-index bounds, cost functions, and Gauss-cycle certificates** (Sections 3.1–3.5): exact definitions and identities for $f_h^v(\ell,m,n)$, $g_h(\ell,m,n)$, $g_{i,j}(\ell,m,n)$, pure bubbles, sample collisions, and separability cost $C_{i,j}(\ell,m,n)$; divisor-count and square-free $\Omega$-bounds on $g_h(\ell,m,n)$ together with unconditional verification of all three numerical bounds in eq. (3.14) ($27$, $125$, $126$); computable Gauss-cycle ordinary class-number certificates via indefinite binary quadratic forms and narrow Picard groups; and complete verification of Example 3.2, Table 1 (all $20$ genus-impossible cells and all realized $h_d \in \{1, 2, 3\}$ cells), eq. (3.4), Example 3.6, Table 3, Example 3.11, and Table 6.
  4. **Prime-index feature vectors and symbolic classifiers** (Sections 4.1–4.2, 5.1, 5.3): the $168$-dimensional feature vector $v(d) = (a_p)_{p \leq 1000} \in \{0, 1, 2\}^{168}$, recovery of $a_n$ ($1 \leq n \leq 1000$) from $v(d)$, detected ramified-prime counts, truncated Dirichlet sums $S_{\zeta_d}$ and $S_{\chi_D}$ and their exact harmonic-divisor identity, the symbolic classifier $h_d^{(1,2)}$ and predictor $\phi(d)$ for $h_d \in \{1, 2\}$ (eqs. (4.3)–(4.4)) with exact analytical verification for $n_d = 1$, $n_d \geq 3$, and $n_d = 2$ ($p_1 < 2309$, covering all $D \leq 2309^2$), and both symbolic classifiers $h_d^{(1,3)}$ (eqs. (5.1)–(5.2), including asymptotic convergence to $h_d$ as the truncation cutoff $N \to \infty$) and $\tilde{h}_d^{(1,3)}$ (eqs. (5.3)–(5.4), including strict positivity of its denominator for all square-free $d > 1$).
- **Empirical and statistical experiments outside formalization scope**: Large-scale external LMFDB enumerations (`> 385,000` real quadratic fields in Table 2, full-dataset heuristic bubble-search outputs in eq. (3.13), Example 3.11, and Tables 4–6, and empirical feature histograms in Tables 8–10 and 12–13), supervised gradient-boosting experiments (AutoMLjar, LightGBM, and CatBoost training/testing metrics, KS curves, permutation feature importance, calibration curves, and confusion matrices in Tables 7 and 11 and Figures 2–8 and 17–20), genetic programming search runs in HeuristicLab (Figures 9–11), and principal component analysis (PCA) visualizations in the Appendix (Figures 12–16) are empirical computations rather than mathematical theorems and are not formalized (though the exact rational cost formulas for the reported summary tuples in Example 3.11 and Table 6 are verified).

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2209_09283` and are re-exported by `Papers/arxiv-2209.09283.lean`:

| Module | Contents |
|:--- |:--- |
| `DedekindZeta.lean` | Quadratic fields `QuadField d`, discriminant `quadDisc d`, `classNumberQuad d`, `regulatorQuad d`, UFD criterion, real-line analytic class number formula, Euler product, and Dirichlet coefficients `zetaCoeffQuad d n`. |
| `DedekindZetaSeries.lean` | Ideal-indexed and `a_n`-indexed Dirichlet series on $\mathrm{Re}(s) > 1$, meromorphic continuation $\zeta_d(s) = \zeta(s)L(s,\chi_D)$ on $\mathbb{C} \setminus \{1\}$, and complex punctured-neighborhood analytic class number formula. |
| `GenusTheory.lean` | Explicit narrow and ordinary genus fields $E_d^+, E_d$, Galois and class-group $2$-rank isomorphisms, sum-of-two-squares $2$-rank dichotomy, and odd class-number characterizations (Corollary 2.2). |
| `GenusLemmas.lean` | Genus-theoretic class-number lemmas (Lemmas 2.3, 2.4, 2.5, 2.7, 2.8), infinite-family remark, and ordered ramified primes $p_1, p_2, p_3$. |
| `ClassNumberCert.lean` | Computable Gauss-cycle ordinary class-number certificates via indefinite binary quadratic forms (`PaperLib.NumberTheory.BinaryQuadraticForm.IndefiniteCycles`) and narrow Picard groups (`PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard`). |
| `TableWitnesses3.lean` | Small-index Kronecker/Dedekind-zeta evaluators and certified class-number-$3$ witnesses (`d = 229`, Table 1 $h_d = 3$ entries, and smaller-radicand witnesses `d = 443, 223`). |
| `TableWitnesses.lean` | Certified class-number-$1$ and class-number-$2$ witnesses for Section 2.2, Table 1, `d = 73` at $n = 6$, and all seven rows of Table 3. |
| `CountingFunctions.lean` | Counting functions $f_h^v$, $g_h$, $g_{i,j}$, divisor and square-free $\Omega$-bounds, unconditional bounds for eq. (3.14), separability cost $C_{i,j}$, pure bubbles, Table 3 collisions, Example 3.11, and Table 6. |
| `CountingExamples.lean` | Concrete ramification examples (`d = 7, 229`), Example 3.2, all $20$ genus-impossible cells of Table 1, exact values of $g_1, g_2, g_3, g_{1,2}, g_{1,3}$ at $[3, 5, 7]$, pure bubbles, and $C_{1,2}(3,5,7) = 2 < 8 = C_{1,3}(3,5,7)$. |
| `SymbolicClassifiers.lean` | $168$-dimensional prime-index feature vectors $v(d)$, truncated sums $S_{\zeta_d}$ and $S_{\chi_D}$, and analytical verification of the symbolic classifiers eqs. (4.3)–(4.4), (5.1)–(5.2), and (5.3)–(5.4). |
| `ErrataGhComp.lean` | Gauss-cycle certificates for $55$ square-free radicands $1 < d \leq 10545$ with $h_d = 4$ and pairwise distinct $(a_{60}, a_7, a_{11})$ triples. |
| `Errata.lean` | Compiling counterexample theorems on genuine real quadratic field carriers for all six statement discrepancies documented in `## Formalization Notes`. |

Reusable number-theoretic prerequisites used in this formalization live in `PaperLib/NumberTheory/QuadraticOrder/RealClassNumber.lean`, `PaperLib/NumberTheory/QuadraticOrder/PellUnits/NarrowPicard.lean`, and `PaperLib/NumberTheory/BinaryQuadraticForm/IndefiniteCycles.lean`, building on `Mathlib` and `TauCeti` (`NumberField`, `Ideal.absNorm`, `NumberField.dedekindZeta`, and `TauCeti.Multiquadratic`).
