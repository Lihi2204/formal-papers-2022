# Diophantine Equations $Y^n = f(X)$ over Function Fields (`arXiv:2207.03080v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anwesh Ray, *Diophantine equations of the form
$Y^n=f(X)$ over function fields* (`arXiv:2207.03080v2`, submitted 2022-07-07), formalizing all
results in the paper—including the Leitzel–Rosen primary-torsion bounds and the arithmetic
progression constancy criteria, together with compiling counterexamples and adjusted formulations for
the statement and deduction discrepancies documented in `## Formalization Notes`—under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Statement discrepancies and proof-step corrections identified while formalizing Anwesh Ray,
*Diophantine equations of the form $Y^n=f(X)$ over function fields* (`arXiv:2207.03080v2`,
2022-07-07, `main.tex`). Every item below includes a compiled
Lean 4 counterexample on genuine mathematical carriers satisfying the standing hypotheses,
paired with its sharp amended theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Strict-inequality direction in Definition 2.1(5) (`main.tex:261`)

- **Compiled statement**: Condition (5) of Definition 2.1 requires
  "suppose that $d(f) < d(g)$, then $d(f + g) = d(f)$."
- **Note**: Together with conditions (1)–(4) ($d(f) \ge 0$, $d(1) = 0$,
  $d(fg) = d(f) + d(g)$ for $f, g \neq 0$, and $d(f + g) \le \max\{d(f), d(g)\}$), condition (5)
  forces $d(x) = 0$ identically on every ring $A$ (`-1` has $d(-1) = 0$, and for any $g$ with
  $d(g) > 0$, $d(-1) < d(g)$ gives $d(g - 1) = 0$ and $d(g) \le \max\{d(1), d(g - 1)\} = 0$),
  ruling out all nontrivial pole-order valuations $d_{P_\infty}$ and $d_i$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2207_03080.literalDiscreteVal_eq_zero_of_ne_zero` and
  `Papers.arxiv_2207_03080.literalDiscreteVal_eq_zero` in
  `Papers/arxiv-2207.03080/Valuation.lean`.
- **Formalization**: Reverse the comparison to $d(g) < d(f) \implies d(f + g) = d(f)$, matching
  Lemma 2.3(3) (`main.tex:284`) and formalized as `Papers.arxiv_2207_03080.IsPoleOrderVal`
  (with concrete instances `isPoleOrderVal_poleOrderSubring` and `isPoleOrderVal_mvPolyVarDeg`).

### 2. Omitted $c \neq 0$ hypothesis in Lemma 2.2 (`main.tex:265–267`)

- **Compiled statement**: For $f, g, c \in A$ satisfying $f^q - g^q = c$, Lemma 2.2 concludes
  "$d(f), d(g) \le d(c)$. In particular, $f$ and $g$ are contained in $A_0$ if $c$ is contained
  in $A_0$."
- **Note**: Even under the corrected valuation axioms `IsPoleOrderVal`, the
  conclusion fails when $c = 0$: in $A = \mathbb{F}_3[X]$ with the degree pole-order valuation
  $d$ and $q = 2 \neq 3$, the elements $f = g = X$ and $c = 0$ satisfy $f^2 - g^2 = c \in A_0$,
  yet $d(X) = 1 > 0 = d(0)$ and $X \notin A_0$. (The proof divides $c$ by $e = g - f$ at
  `main.tex:269` and invokes $d(e) \le d(c)$, which requires $c \neq 0$.)
- **Lean counterexample**: `Papers.arxiv_2207_03080.lemma_2_1_counterexample_c_zero` in
  `Papers/arxiv-2207.03080/Valuation.lean`.
- **Formalization**: Add $c \neq 0$, formalized in `Papers.arxiv_2207_03080.lemma_2_1`,
  `lemma_2_1_mem_nonposSubring`, and `lemma_2_1_eq_zero_of_const`.

### 3. Disjoint-support claim in the proof of Theorem 2.4 (`main.tex:308`)

- **Compiled proof step**: For distinct $a_1, \dots, a_t \in \kappa$, the proof states:
  "Therefore, for $i \neq j$, the divisors $\mathrm{div}(X - a_i)$ and $\mathrm{div}(X - a_j)$
  have disjoint supports."
- **Note**: Whenever $X \in \mathcal{O}_F$ is non-constant, $X$ has a pole at
  $P_\infty$, hence so does $X - a_i$ for every $i$. Thus $P_\infty$ belongs to the support of
  every $\mathrm{div}(X - a_i)$. In particular, over $F = \mathbb{F}_3(T)$ with $X = T$,
  $a_1 = 0$, $a_2 = 1$, $P_\infty$ lies in both $\mathrm{supp}(\mathrm{div}(T))$ and
  $\mathrm{supp}(\mathrm{div}(T - 1))$.
- **Lean counterexample**: `Papers.arxiv_2207_03080.theorem_2_3_div_support_counterexample` in
  `Papers/arxiv-2207.03080/FunctionField.lean`.
- **Formalization**: Away from $P_\infty$, the zero divisors $\mathrm{div}_0(X - a_i)$ have
  disjoint supports (`Papers.arxiv_2207_03080.support_zeros_disjoint`), yielding
  $q^k \mid \mathrm{ord}_Q(X - a_i)$ for all $Q \neq P_\infty$; since $\deg(P_\infty) = 1$ and
  $\deg(\mathrm{div}(X - a_i)) = 0$, divisibility at $P_\infty$ follows automatically
  (`Papers.arxiv_2207_03080.theorem_2_3`).

### 4. Non-constant solutions at $n = 2 \cdot \ell^r$ and $\ell^r$ in Remark 2.5 and the Introduction (`main.tex:236, 321`)

- **Compiled claims**:
  - Remark 2.5 bullet 3 (`main.tex:321`) states that "Theorem 2.4 implies that $Y^n = f(X)$ has
    no non-constant solutions for all but finitely many natural numbers $n$."
  - The Introduction remark after Theorem 3.2 (`main.tex:236`) states that "for any prime $p$,
    there are only finitely many numbers $n$, that are not powers of $\ell$, for which
    $Y^n = f(X)$ has solutions in $F_\infty^{(p)}$" (even when restricting to non-constant
    solutions in $\mathcal{O}_\infty^{(p)}$).
- **Note**: Over $\kappa = \mathbb{F}_3$, $F = \mathbb{F}_3(T)$ ($\ell = 3$,
  $h_F = 1$, $P_\infty$ of degree $1$), the polynomial $f(X) = X^2(X - 1)^2$ satisfies all
  hypotheses of Theorem 2.4 for every prime $q \notin \{2, 3\}$. Yet for every $r \ge 0$, both
  $n = 2 \cdot 3^r$ (not a power of $3$) and $n = 3^r$ admit non-constant solutions
  $(T^{3^r}, T(T - 1))$ and $(T^{3^r}, T^2(T - 1)^2)$ in $\mathcal{O}_F$, and hence in
  $\mathcal{O}_\infty^{(p)}$ for every prime $p$ (e.g. $p = 5$). Similarly, $f(X) = X(X - 1)$
  satisfies Theorem 2.4 for every prime $q \neq 3$ yet admits non-constant solutions for every
  $n = 3^r$.
- **Lean counterexamples**: `Papers.arxiv_2207_03080.remark_2_5_part3_counterexample` and
  `remark_2_5_part3_counterexample_pow_char` in `Papers/arxiv-2207.03080/FunctionField.lean`, and
  `Papers.arxiv_2207_03080.intro_finiteness_counterexample` in
  `Papers/arxiv-2207.03080/ConstantTower.lean`.
- **Formalization**: Finiteness holds for prime exponents $q$
  (`Papers.arxiv_2207_03080.remark_2_5_part3_prime`) and for positive integers $n$ divisible by
  a prime $q \neq \ell$ satisfying $q \nmid h_F$ and failing to divide at least two exponents
  $n_i$ (`Papers.arxiv_2207_03080.remark_2_5_part3_repaired`, as well as
  `theorem_3_2_part1_pow` and `theorem_3_2_part2_pow` in `ConstantTower.lean`).

### 5. Omitted $p = q$ hypothesis in Theorem 3.2(2) and the Introduction Main Theorem (`main.tex:230, 344–352`)

- **Compiled statements**: Both the Introduction statement (`main.tex:218–232`) and Theorem 3.2
  (`main.tex:344–352`) allow arbitrary primes $p, q$ with $q \neq \ell$ ("not necessarily
  distinct") and state in part (2): "Suppose that $p \nmid h_F$, then the
  only solutions $(X, Y)$ to $Y^p = f(X)$ in $\mathcal{O}_\infty^{(p)}$ are constant."
- **Note**: Part (2) fails without $p = q$ (which is silently assumed in the
  proof at `main.tex:358` and stated explicitly in Section 5 at `main.tex:441`). Over
  $F = \mathbb{F}_5(T)$ ($\ell = 5$, $h_F = 1$), with $p = 2$, $q = 3 \neq 5$, and
  $f(X) = X^2(X - 1)^2$, all stated hypotheses hold ($2 \nmid 1$ and $3 \nmid 2$), yet
  $(X, Y) = (T, T(T - 1)) \in \mathcal{O}_F \subset \mathcal{O}_\infty^{(2)}$ is a non-constant
  solution to $Y^2 = f(X)$.
- **Lean counterexample**: `Papers.arxiv_2207_03080.theorem_3_2_part2_counterexample` in
  `Papers/arxiv-2207.03080/ConstantTower.lean`.
- **Formalization**: Add $p = q$ (`Papers.arxiv_2207_03080.theorem_3_2_part2`). Note also that
  constants in $\mathcal{O}_\infty^{(p)}$ are elements of $\bigcup_n \kappa_n^{(p)}$ (elements
  algebraic over $\kappa$), not necessarily in $\kappa$ itself: for $F = \mathbb{F}_3(T)$,
  $p = 2$, $q = 5$, and $f(X) = X(X - 1)$, any root $\alpha \in \mathbb{F}_9 \setminus \mathbb{F}_3$
  of $X^2 - X - 1$ gives the solution $(\alpha, 1) \in \mathcal{O}_\infty^{(2)}$ to
  $Y^5 = f(X)$ (`Papers.arxiv_2207_03080.theorem_3_2_non_base_constant_witness`).

### 6. Omitted $m \neq \ell^v$ hypothesis and separable root count in Section 5 (`main.tex:395, 407, 435, 456`)

- **Compiled statements**: Condition (3)(b) in Theorems 5.1, 5.2, and 5.3 assumes only
  "$q > m$ and $d \not\equiv 0, \pm 1 \pmod{\ell}$", omitting the hypothesis that $m$ is not a
  power of $\ell$. In addition, the proof of Theorem 5.1 (`main.tex:407`) asserts "$t = d \ge 2$"
  in the separable case $\ell \nmid \Delta$.
- **Note**:
  - When $m = \ell^v$, $f(X) = \sum_{i=1}^d (X + ir)^m$ can collapse via the Frobenius map to
    $d(X - c)^m$ with only one distinct root ($t = 1$), allowing non-constant solutions. For
    $\ell = 5$, $d = 2$, $m = 5$, $r = 1$, and $q = 7$, $f(X) = (X + 1)^5 + (X + 2)^5 = 2(X - 1)^5$
    splits over $\mathbb{F}_5$, $7 > 5$, and $2 \not\equiv 0, \pm 1 \pmod 5$, yet $(T^7 - 4, 3T^5)$
    is a non-constant solution to $Y^7 = f(X)$ in $\mathbb{F}_5[T]$ and $\mathcal{O}_{\mathbb{F}_5(T)}$,
    and $(T^{7^k} + 1, c_k T^5)$ yields non-constant solutions in $\mathcal{O}_\infty^{(2)}$ for
    every $k \ge 0$ and in $\mathcal{O}_\infty^{(7)}$ for $k = 1$.
  - In the separable case $\ell \nmid \Delta$, $f(X)$ has degree $m$ and hence $t = m$ distinct
    roots, not $t = d$: for example, at $\ell = 5$, $d = 3$, $m = 2$, $r = 1$, one has
    $\Delta = -24 \not\equiv 0 \pmod 5$ and $f(X) = 3(X + 1)(X + 3)$ has $2 = m \neq d = 3$
    distinct roots.
- **Lean counterexamples**: `Papers.arxiv_2207_03080.arithProg_prime_pow_counterexample` and
  `arithProg_separable_root_count_ne_d` in `Papers/arxiv-2207.03080/ArithmeticProgression.lean`;
  `theorem_5_1_prime_pow_counterexample`, `theorem_5_2_prime_pow_counterexample`, and
  `theorem_5_3_prime_pow_counterexample` in `Papers/arxiv-2207.03080/ProgressionConstancy.lean`.
- **Formalization**: Add $\neg \exists v \in \mathbb{N},\, m = \ell^v$ to condition (3)(b) in
  `arithProgPoly_not_eq_C_mul_sub_pow`, `arithProgPoly_factorization`, `theorem_5_1`,
  `theorem_5_2_part1`, `theorem_5_2_part2`, `theorem_5_2`, `theorem_5_3_mvPolynomial`, and
  `theorem_5_3`, and replace $t = d$ with $t = m \ge 2$ in the separable branch.

### 7. $\mathcal{O}_F \implies F$ and $\mathcal{O}_\infty^{(p)} \implies F_\infty^{(p)}$ deductions and `p = q` typo (`main.tex:321, 357`)

- **Compiled claims**:
  - Remark 2.5 bullet 3 (`main.tex:321`) claims: *"since $q \nmid h_F$ for all but finitely many
    primes $q$, thus $Y^q = f(X)$ has no non-constant solutions in $F$ for all but finitely many
    primes $q$."*
  - The proof of Theorem 3.2(1) (`main.tex:357`) writes *"First, we consider
    the case when $p = q$."* (a typo for $p \neq q$) and deduces from Theorem 2.4: *"no
    non-constant solutions in $\mathcal{O}_\infty^{(p)}$. Hence, there are no non-constant
    solutions in $F_\infty$ as well."*
- **Note**: Theorem 2.4 constrains only $\mathcal{O}_F$-solutions (functions
  with no poles outside $P_\infty$), not arbitrary rational solutions in $F$ or $F_\infty^{(p)}$.
  Over $k = \mathbb{F}_5$, $F = \mathbb{F}_5(T)$, $P_\infty$ of degree $1$, $p = 3$, $q = 2 \neq 5$,
  and $f(X) = X(X - 1)$, one has $2 \nmid h_F = 1$ and $h_n(3, 2) = 1 < 2^1$ for every $n \ge 0$,
  so every solution to $Y^2 = f(X)$ in $\mathcal{O}_F$ and in $\mathcal{O}_\infty^{(3)}$ is
  constant; nevertheless, $(X_0, Y_0) = (1/(1 - T^2), T/(1 - T^2)) \in F^2 \subset (F_\infty^{(3)})^2$
  is a non-constant solution to $Y^2 = f(X)$ ($\mathrm{ord}_{P_\infty}(X_0) = 2 \neq 0$,
  $\mathrm{ord}_{P_\infty}(Y_0) = 1 \neq 0$).
- **Lean counterexamples**: `Papers.arxiv_2207_03080.remark_2_5_part3_field_counterexample` in
  `Papers/arxiv-2207.03080/FunctionField.lean` and
  `Papers.arxiv_2207_03080.theorem_3_2_field_deduction_counterexample` in
  `Papers/arxiv-2207.03080/ConstantTower.lean`.
- **Formalization**: Restrict the prime-finiteness deduction in Remark 2.5 bullet 3 to
  $\mathcal{O}_F$ (`Papers.arxiv_2207_03080.remark_2_5_part3_prime` and
  `remark_2_5_part3_repaired`), keep Theorem 3.2 scoped to $\mathcal{O}_\infty^{(p)}$ as in
  `main.tex:350–351` (`theorem_3_2_part1`, `theorem_3_2_part2`), and read the case header in
  `main.tex:357` as $p \neq q$.

### 8. Introduction polynomial power corollary (`main.tex:250`)

- **Compiled statement**: Immediately after Theorem 4.1 (`main.tex:250`), the Introduction asserts:
  *"It follows from the above result that if $n > 1$ is not a power of $\ell$, then $X^n = f(X)$
  does not have non-constant solutions in $A$."*
- **Note**:
  - First, $X^n = f(X)$ is a literal typo for $Y^n = f(X)$; literally, $Y$ is unconstrained, so
    for $f(X) = X^2(X - 1)^2$ and any $n > 0$, $(0, T_0) \in A^2$ solves $X^n = f(X)$ with $Y$
    non-constant.
  - Second, even for $Y^n = f(X)$, the hypothesis *"if $n > 1$ is not a power of $\ell$"* is
    false: over $K = \mathbb{F}_3$ ($\ell = 3$), $A = \mathbb{F}_3[T_0]$, $f(X) = X^2(X - 1)^2$
    satisfies Theorem 4.1 for every prime $q \notin \{2, 3\}$ (e.g., $q = 5$), yet for every
    $r \ge 0$, $n = 2 \cdot 3^r > 1$ is not a power of $3$ and admits the non-constant solution
    $(T_0^{3^r}, T_0(T_0 - 1)) \in A^2$.
- **Lean counterexample**: `Papers.arxiv_2207_03080.theorem_4_1_pow_cor_counterexample` in
  `Papers/arxiv-2207.03080/Valuation.lean`.
- **Formalization**: Replace $X^n = f(X)$ with $Y^n = f(X)$ and require $n > 0$ to admit a prime
  factor $q \neq \ell$ failing to divide at least two exponents $m_{i_0}, m_{j_0}$
  (`Papers.arxiv_2207_03080.theorem_4_1_pow_cor_mvPolynomial` and `theorem_4_1_pow_cor`).

## Source & Attribution

- **Title**: *Diophantine equations of the form $Y^n=f(X)$ over function fields*
- **Author(s)**: Anwesh Ray
- **Copyright**: Copyright © 2022 Anwesh Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03080 (`arXiv:2207.03080`, version `arXiv:2207.03080v2`, 2022-07-07); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- All theorems are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.IsFunctionField`,
  `TauCeti.Place`, `TauCeti.holomorphyRing`, `TauCeti.Divisor`, `TauCeti.constantCompositum`,
  `FunctionField.constantZpExtension`, `FunctionField.constantZpExtensionIntegers`,
  `MvPolynomial`).
- Several statement and deduction discrepancies in `arXiv:2207.03080v2` were found during
  formalization:
  - the strict-inequality sign in Definition 2.1(5) and omitted $c \neq 0$ in Lemma 2.2;
  - shared poles at $P_\infty$ in the support argument of Theorem 2.4;
  - non-constant solutions at $n = 2 \cdot \ell^r$ and $\ell^r$ in Remark 2.5, the Introduction
    tower remark, and the Introduction polynomial power corollary (`main.tex:250`, which also
    writes $X^n = f(X)$ for $Y^n = f(X)$);
  - invalid field-level deductions ($\mathcal{O}_F \implies F$ in Remark 2.5 bullet 3,
    `main.tex:321`, and $\mathcal{O}_\infty^{(p)} \implies F_\infty^{(p)}$ in Theorem 3.2(1),
    `main.tex:357`, after the typo *"when $p = q$"*);
  - the omitted $p = q$ hypothesis in Theorem 3.2(2) and the Introduction Main Theorem;
  - the omitted $m \neq \ell^v$ hypothesis in condition (3)(b) of Theorems 5.1–5.3 and the
    separable root count $t = m$ vs $t = d$ in the proof of Theorem 5.1.
  Each is shown not to hold as stated by a compiling Lean counterexample on genuine function fields or polynomial
  rings and paired with its sharp amended theorem; see `## Formalization Notes`.
- Standing hypotheses implicit in the prose ($a_0 \neq 0$ for the leading coefficient of $f(X)$,
  a degree-1 place $P_\infty$, exactness of the constant field `IsIntegrallyClosedIn k F`, and
  non-zero elements for additive pole-order identities under totalized `Place.ord`) are carried
  explicitly in the Lean signatures.

## Module Architecture

### Paper Modules (`Papers/arxiv-2207.03080/`)

- [`Papers/arxiv-2207.03080.lean`](Papers/arxiv_2207_03080/): Umbrella re-exporting all five
  paper modules.
- [`Valuation.lean`](Papers/arxiv_2207_03080/Valuation.lean): Pole-order valuation axioms (`IsLiteralDiscreteVal`
  disproof and repaired `IsPoleOrderVal`), `lemma_2_1` ($f^q - g^q = c$ bound for $c \neq 0$,
  with counterexample at $c = 0$), and Section 4 polynomial-ring constancy (`theorem_4_1`,
  `theorem_4_1_mvPolynomial`, `theorem_4_1_pow_cor`, `theorem_4_1_pow_cor_counterexample`).
- [`FunctionField.lean`](Papers/arxiv_2207_03080/FunctionField.lean): Pole-order valuations on holomorphy rings
  (`poleOrder`, `poleOrderSubring`, `lemma_2_2_part1`–`part3`), $q$-torsion stabilization
  (`classGroupTorsionCount`, `exists_least_torsionStabilization`), Section 2 function-field
  constancy (`theorem_2_3`, `theorem_2_3_of_minimal`, `support_zeros_disjoint`), and Remark 2.5
  repairs and counterexamples (`remark_2_5_part1`, `remark_2_5_part2`,
  `remark_2_5_part3_counterexample`, `remark_2_5_part3_field_counterexample`,
  `remark_2_5_part3_prime`, `remark_2_5_part3_repaired`).
- [`ConstantTower.lean`](Papers/arxiv_2207_03080/ConstantTower.lean): Constant $\mathbb{Z}_p$-tower $q$-primary torsion
  (`constantLayerPrimaryTorsionCard`), Leitzel–Rosen bounds (`theorem_3_1_part1`,
  `theorem_3_1_part2`), Section 3 and Introduction constancy theorems (`theorem_3_2_part1`,
  `theorem_3_2_part1_pow`, repaired `theorem_3_2_part2`, `theorem_3_2_part2_pow`), and
  counterexamples (`theorem_3_2_part2_counterexample`, `theorem_3_2_field_deduction_counterexample`,
  `theorem_3_2_non_base_constant_witness`, `intro_finiteness_counterexample`).
- [`ArithmeticProgression.lean`](Papers/arxiv_2207_03080/ArithmeticProgression.lean): Polynomials
  $f(X) = \sum_{i=1}^d (X + ir)^m$ (`arithProgPoly`, `arithProgDisc`), exact top coefficients,
  Sylvester-matrix discriminant separability (`arithProgPoly_separable_of_not_dvd_discr`),
  sharp non-$m$-th-power criterion for $m \neq \ell^v$ (`arithProgPoly_not_eq_C_mul_sub_pow`),
  and unified factorization (`arithProgPoly_factorization`).
- [`ProgressionConstancy.lean`](Papers/arxiv_2207_03080/ProgressionConstancy.lean): Section 5 constancy theorems
  (`theorem_5_1`, `theorem_5_2_part1`, `theorem_5_2_part2`, `theorem_5_2`,
  `theorem_5_3_mvPolynomial`, `theorem_5_3`), sharpness counterexamples at $m = \ell^v$, and
  joint non-vacuity checks (`section5_nonvacuity_witness`).

### Reusable Library Extensions (`PaperLib/NumberTheory/FunctionField/`)

- [`ConstantZpExtension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/FunctionField/ConstantZpExtension.lean):
  Finite constant layers $\kappa_n^{(p)}$ and $F_n^{(p)}$, unique degree-1 places over $P_\infty$,
  the union $F_\infty^{(p)}$, its integral closure $\mathcal{O}_\infty^{(p)}$, and algebraic
  constants in the tower.
- [`ConstantClassNumber.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/FunctionField/ConstantClassNumber.lean):
  $q$-primary torsion cardinality, Rosen's mod-$p$ class number congruence
  (`classNumber_mod_prime_constantCompositum_pow`), and the Leitzel–Rosen uniform $q$-primary
  torsion bound (`exists_bound_qPrimaryTorsionCard_constantCompositum_pow`) via the curve
  Riemann hypothesis and zeta-polynomial integrality.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Primary Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Definition 2.1 (Section 2) | `IsLiteralDiscreteVal`, `IsPoleOrderVal`, `nonposSubring` | Repaired (see `## Formalization Notes`) |
| Lemma 2.2 (Section 2) | `lemma_2_1`, `lemma_2_1_eq_zero_of_const`, `lemma_2_1_counterexample_c_zero` | Repaired ($c \neq 0$) |
| Lemma 2.3 (Section 2) | `lemma_2_2_part1`, `lemma_2_2_part2`, `lemma_2_2_part3` | Formalized |
| Theorem 2.4 (Section 2) | `theorem_2_3`, `theorem_2_3_of_minimal`, `theorem_2_3_div_support_counterexample` | Formalized (support proof fixed) |
| Remark 2.5 (Section 2) | `remark_2_5_part1`, `remark_2_5_part2`, `remark_2_5_part3_prime`, `remark_2_5_part3_repaired`, `remark_2_5_part3_field_counterexample` | Repaired on $\mathcal{O}_F$ (see `## Formalization Notes`) |
| Theorem 3.1 (Section 3) | `theorem_3_1_part1`, `theorem_3_1_part2` | Formalized directly |
| Theorem 3.2 & Intro Main Theorem | `theorem_3_2_part1`, `theorem_3_2_part2`, `theorem_3_2_part2_counterexample`, `theorem_3_2_field_deduction_counterexample`, `intro_finiteness_counterexample` | Repaired ($p = q$ in part 2; $\mathcal{O}_\infty^{(p)}$ domain; see `## Formalization Notes`) |
| Theorem 4.1 (Section 4) | `theorem_4_1_mvPolynomial`, `theorem_4_1` | Formalized |
| Intro Polynomial Power Corollary (`main.tex:250`) | `theorem_4_1_pow_cor_mvPolynomial`, `theorem_4_1_pow_cor`, `theorem_4_1_pow_cor_counterexample` | Repaired (see `## Formalization Notes`) |
| Theorem 5.1 (Section 5) | `theorem_5_1`, `theorem_5_1_of_stabilization`, `theorem_5_1_prime_pow_counterexample` | Repaired ($m \neq \ell^v$) |
| Theorem 5.2 (Section 5, tower) | `theorem_5_2_part1`, `theorem_5_2_part2`, `theorem_5_2`, `theorem_5_2_prime_pow_counterexample` | Repaired ($m \neq \ell^v$) |
| Theorem 5.3 (Section 5, poly ring) | `theorem_5_3_mvPolynomial`, `theorem_5_3`, `theorem_5_3_prime_pow_counterexample` | Repaired ($m \neq \ell^v$) |
