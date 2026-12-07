# Some New Classes of (Almost) Perfect $c$-Nonlinear Permutations (`arXiv:2208.01004v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohit Pal, *"Some new classes of (almost) perfect $c$-nonlinear
permutations"* (`arXiv:2208.01004v1`).

## Formalization Notes

The notes below record two statement discrepancies in Mohit Pal, *"Some new classes of (almost)
perfect $c$-nonlinear permutations"* (`arXiv:2208.01004v1`,
`main.tex`), together with their formal counterexamples under
standard Lean axioms and sharp amended statements in Lean 4.

---

### 1. Section 3, Theorem 3.1 (`main.tex:211-275`, `arXiv:2208.01004v1`)

#### Source Statement and Proof Step

In Section 3 (`main.tex:211-213`), Theorem 3.1 states:

> Let $q = 2^t$ and $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$, where
> $\gamma \in \mathbb{F}_q^*$ and $n, t > 0$ are integers. Then $g$ is P$c$N over
> $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$.

In Case 3 of the proof (`main.tex:257-274`, for $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$),
setting $C = (1 + c)^{-1}$ and $B = C(b + \gamma a + \mathrm{Tr}_{q^{2n}/q}(a^{q^2+1}))$, the
$c$-derivative equation $g(X + a) + c g(X) = b$ is reduced to the linear equation over
$\mathbb{F}_q$ (`main.tex:271-274`):
$$v = v C_1 + B_1, \quad
  C_1 := \frac{1}{\gamma} \mathrm{Tr}_{q^{2n}/q}\left((C^{q^4} + C) a^{q^2}\right), \quad
  B_1 := \frac{1}{\gamma} \mathrm{Tr}_{q^{2n}/q}\left((B^{q^4} + B) a^{q^2}\right),$$
followed by the conclusion: *"From above equation we get a unique solution for $v$."*

#### Discrepancy Analysis

In characteristic $2$, the affine linear equation $v = v C_1 + B_1$ (equivalently
$(1 + C_1) v = B_1$) in $v \in \mathbb{F}_q$ has a unique solution if and only if $C_1 \ne 1$.
Inside $\mathbb{F}_{q^{2n}}$, the subfield fixed by $x \mapsto x^{q^4}$ is
$$E_4 := \{c \in \mathbb{F}_{q^{2n}} \mid c^{q^4} = c\} = \mathbb{F}_{q^{\gcd(4, 2n)}},$$
which equals $\mathbb{F}_{q^4}$ when $n$ is even ($4 \mid 2n$) and $\mathbb{F}_{q^2}$ when $n$ is
odd ($\gcd(4, 2n) = 2$, since $\mathbb{F}_{q^4}$ does not embed into $\mathbb{F}_{q^{2n}}$ for
odd $n$).

* **When $c \in E_4 \setminus \mathbb{F}_2$** (which includes all
  $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ whenever $n = 1$ or $n = 2$):
  $C = (1 + c)^{-1} \in E_4$, so $C^{q^4} + C = 0$ and therefore $C_1 = 0 \ne 1$ for
  every $a \in \mathbb{F}_{q^{2n}}$. In this regime, $v = B_1$ is uniquely determined and $g$ is
  indeed P$c$N over $\mathbb{F}_{q^{2n}}$.
* **When $c \in \mathbb{F}_{q^{2n}} \setminus E_4$** (which is nonempty for every $n \ge 3$,
  since $\gcd(4, 2n) \le 4 < 6 \le 2n$): $C = (1 + c)^{-1} \notin E_4$, so $C^{q^4} + C \ne 0$.
  Because the relative trace $\mathrm{Tr}_{q^{2n}/q} : \mathbb{F}_{q^{2n}} \to \mathbb{F}_q$ is
  surjective and the Frobenius power $a \mapsto a^{q^2}$ is a bijection on $\mathbb{F}_{q^{2n}}$,
  there exists a direction $a \in \mathbb{F}_{q^{2n}}$ such that $C_1 = 1$. At $b = g(a)$ we have
  $B = 0$ and $B_1 = 0$, so the reduced equation $v = v C_1 + B_1$ becomes $v = v$, which is
  satisfied by all $q = 2^t$ elements $v \in \mathbb{F}_q$. Each $v \in \mathbb{F}_q$ yields a
  distinct solution $X \in \mathbb{F}_{q^{2n}}$, giving ${}_c \Delta_g(a, b) = q = 2^t$ and hence
  ${}_c \Delta_g = 2^t \ge 2 > 1$.

#### Formal Counterexamples and Amended Statements (`Papers.arxiv_2208_01004.SecondClass`)

* **Universal disproof for all $n \ge 3$
  (`Papers.arxiv_2208_01004.exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`)**:
  for every $t \ge 1$, every $n \ge 3$, every characteristic-$2$ field $F$ of cardinality
  $(2^t)^{2n}$, and every $\gamma \in \mathbb{F}_q^\times$, there exists
  $c \in F \setminus \mathbb{F}_2$ such that ${}_c \Delta_g = 2^t$ and $g$ is not P$c$N.
* **Concrete counterexamples**:
  * `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample`: on `GaloisField 2 6`
    ($t = 1$, $q = 2$, $n = 3$ odd, where $E_4 = \mathbb{F}_{2^2}$ and $\gamma = 1$), there exists
    $c \in \mathbb{F}_{2^6} \setminus \mathbb{F}_2$ with ${}_c \Delta_g = 2 \ne 1$ and
    $\neg \mathrm{IsPerfectCNonlinear}\ (\mathrm{GaloisField}\ 2\ 6)\ g\ c$.
  * `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample_even_galoisField_two_eight`:
    on `GaloisField 2 8` ($t = 1$, $q = 2$, $n = 4$ even, where $E_4 = \mathbb{F}_{16} \subsetneq
    \mathbb{F}_{2^8}$ genuinely embeds), there exists $c \in \mathbb{F}_{2^8} \setminus
    \mathbb{F}_{16}$ with ${}_c \Delta_g = 2$ and $g$ not P$c$N.
  * `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample_galoisField_two_twelve`: on
    `GaloisField 2 12` ($t = 2$, $q = 4 > 2$, $n = 3$, $\gamma \in \mathbb{F}_4 \setminus
    \mathbb{F}_2$), there exists $c \in \mathbb{F}_{4^6} \setminus \mathbb{F}_2$ with
    ${}_c \Delta_g = 4$, so $g$ is neither P$c$N nor AP$c$N.
* **Exact $c$-differential uniformity outside $E_4$
  (`Papers.arxiv_2208_01004.cDiffUniformity_secondClassFun_eq_of_notMem_fq4`,
  `Papers.arxiv_2208_01004.not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`)**:
  for every $t, n > 0$, $\gamma \in \mathbb{F}_q^\times$, and
  $c \in \mathbb{F}_{q^{2n}} \setminus E_4$, ${}_c \Delta_g = 2^t$ and $g$ is not P$c$N.
* **Repaired P$c$N theorems and iff characterization
  (`Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun_of_n_le_two`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun_iff`,
  `Papers.arxiv_2208_01004.frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd`)**:
  for $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$, $g$ is P$c$N over $\mathbb{F}_{q^{2n}}$
  if and only if $c^{q^4} = c$, i.e., $c \in \mathbb{F}_{q^{\gcd(4, 2n)}} \setminus \mathbb{F}_2$
  (which holds for all $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ whenever $n \le 2$).

---

### 2. Section 4, Theorem 4.1 (`main.tex:282,286` vs `main.tex:106,319`, `arXiv:2208.01004v1`)

#### Source Statement and Proof Step

In the introduction (`main.tex:106`) and throughout the proof of Theorem 4.1 (`main.tex:319,340`),
the trace parameter for odd $n$ is defined with exponent $2^{i+1}$ on $\gamma^{-1}$:
$$T_1 := \mathrm{Tr}_{q^2/q}\left(\frac{1}{\gamma^{2^{i+1}}}\right), \quad
  T_1^{\frac{q-1}{\gcd(2^{i+1}-1, 2^t-1)}} \ne 1.$$
However, in the introductory sentence of Section 4 (`main.tex:282`) and in the statement of
Theorem 4.1 (`main.tex:286`), the exponent on $\gamma$ inside the trace is printed as
$2^i + 1$ rather than $2^{i+1}$:
$$\mathrm{Tr}_{q^2/q}\left(\frac{1}{\gamma^{2^i+1}}\right)^{\frac{q-1}{\gcd(2^{i+1}-1, 2^t-1)}}
  \ne 1.$$

#### Discrepancy Analysis

When expanding $X^{2^i(q^2+1)}$ for $X = (u + C v + B)/\gamma$ with $\gamma \in \mathbb{F}_{q^2}^*$,
one has $\gamma^{q^2+1} = \gamma^2$ and therefore $\gamma^{2^i(q^2+1)} = (\gamma^2)^{2^i} =
\gamma^{2^{i+1}}$ (`main.tex:309-311`). For odd $n$, the linearized equation for $u \in \mathbb{F}_q$
is $u^{2^{i+1}} T_1 + u = \text{const}$ with $T_1 = \mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})$, which
is a bijection on $\mathbb{F}_q$ if and only if
$T_1^{\frac{q-1}{\gcd(2^{i+1}-1, 2^t-1)}} \ne 1$.

Because $2^i + 1 \ne 2^{i+1}$ for all $i > 0$, an element $\gamma \in \mathbb{F}_{q^2}^*$ can
satisfy the printed condition
$\mathrm{Tr}_{q^2/q}(\gamma^{-(2^i+1)})^{\frac{q-1}{\gcd(2^{i+1}-1, 2^t-1)}} \ne 1$ while having
$T_1 = \mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}}) = 1$. Specifically, for $t = 2$ ($q = 4$), $i = 1$
($\gcd(i, t) = 1$, $(q - 1)/\gcd(2^{i+1}-1, 2^t-1) = 3/3 = 1$), and any odd $n \ge 1$, taking
$\beta \in \mathbb{F}_{16}^*$ with $\beta^4 + \beta + 1 = 0$ and $\gamma = \beta^{-1}$ yields:
$$\mathrm{Tr}_{16/4}\left(\frac{1}{\gamma^{2^1+1}}\right) = \mathrm{Tr}_{16/4}(\beta^3) =
  \beta^2 + \beta + 1 \ne 1,$$
while
$$T_1 = \mathrm{Tr}_{16/4}\left(\frac{1}{\gamma^{2^{1+1}}}\right) = \mathrm{Tr}_{16/4}(\beta^4) =
  \beta^{16} + \beta^4 = \beta + \beta^4 = 1.$$
For this $\gamma$, every $u \in \mathbb{F}_4$ satisfies $h(u / \gamma) = u + u T_1 = 0$, so $h$ has
at least $4$ roots in $\mathbb{F}_{4^{2n}}$, is not a permutation polynomial, and satisfies
${}_c \Delta_h(0, 0) \ge 4$ for every $c \in \mathbb{F}_{4^{2n}}$.

#### Formal Counterexamples and Amended Statements (`Papers.arxiv_2208_01004.ThirdClass`, `ErrataAndWitnesses`)

* **Counterexamples to the printed exponent $\gamma^{2^i+1}$
  (`Papers.arxiv_2208_01004.thirdClassFun_printed_exponent_counterexample`,
  `Papers.arxiv_2208_01004.thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve`)**:
  for $t = 2$, $i = 1$, and any odd $n \ge 1$ (instantiated concretely on `GaloisField 2 12` for
  $n = 3$), there exists $\gamma \in \mathbb{F}_{16}^\times$ satisfying the printed condition
  $\mathrm{Tr}_{16/4}(\gamma^{-(2^1+1)})^{(4-1)/\gcd(2^2-1, 2^2-1)} \ne 1$ such that
  `thirdClassPoly (2 ^ 2) n 1 γ` is not a permutation polynomial and ${}_c \Delta_h \ge 4$ for
  every $c \ne 1$ (counterexample to both (i) for $c \in \mathbb{F}_{16} \setminus \mathbb{F}_2$ and (ii)
  for $c \in \mathbb{F}_{4^6} \setminus \mathbb{F}_{16}$).
* **Amended Theorem 4.1 with the intended exponent $\gamma^{2^{i+1}}$
  (`Papers.arxiv_2208_01004.bijective_thirdClassFun`,
  `Papers.arxiv_2208_01004.isPermutation_thirdClassPoly`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_thirdClassFun`,
  `Papers.arxiv_2208_01004.cDiffUniformity_thirdClassFun_le_two`,
  `Papers.arxiv_2208_01004.thirdClassFun_pcn_and_cDiffUniformity_le_two`)**:
  under the condition that either $n$ is even, or $n$ is odd and
  $\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$ (equivalently
  $\mathrm{Tr}_{q^2/q}(\gamma^{-1})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$,
  `Papers.arxiv_2208_01004.thirdClass_trace_pow_ne_one_iff`), $h$ permutes $\mathbb{F}_{q^{2n}}$,
  is P$c$N for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$, and satisfies
  ${}_c \Delta_h \le 2$ for all $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$ when
  $\gcd(i, t) = 1$.

## Source & Attribution

- **Title**: *Some new classes of (almost) perfect $c$-nonlinear permutations*
- **Author(s)**: Mohit Pal
- **Copyright**: Copyright © 2022 Mohit Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01004 (`arXiv:2208.01004v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem in `arXiv:2208.01004v1` (Sections 1–4) is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
megatheorems, stated on the canonical shared carriers `FiniteField.cDiffDeriv`,
`FiniteField.cDiffCount`, `FiniteField.cDiffUniformity`, `FiniteField.IsPerfectCNonlinear`,
`FiniteField.IsAlmostPerfectCNonlinear`, `Function.differentialUniformity`,
`Polynomial.IsPermutation`, and `TauCeti.frobeniusFixedSubfield`:

1. **$c$-Differential Uniformity Bridges, Relative Traces, and Liang's Lemma (Section 1 & Lemma 2.1)**:
   * Bridges for the canonical $c$-differential uniformity definitions: the characterization
     `isPerfectCNonlinear_zero_iff_bijective` (and `isPerfectCNonlinear_zero_iff_isPermutation`)
     showing that a function (or polynomial) over a finite field is P$0$N if and only if it is a
     permutation, and `cDiffUniformity_one_eq_differentialUniformity` showing agreement with
     classical differential uniformity `Function.differentialUniformity` at $c = 1$.
   * Relative trace sums and polynomials $\mathrm{Tr}_{q^m/q}(X) = \sum_{j=0}^{m-1} X^{q^j}$
     (`traceSum`, `tracePoly`), their bridge to `Algebra.trace` (`traceSum_eq_algebraMap_trace`),
     and their $\mathbb{F}_q$-linearity, Frobenius invariance, and tower transitivity
     `traceSum_two_mul` in relation to `TauCeti.frobeniusFixedSubfield F 2 d`.
   * **Lemma 2.1**: over a finite field $F$ of prime characteristic $p$ and
     cardinality $q = p^t$, for any $i > 0$, $\alpha \in F^\times$, and $\beta \in F$, the affine
     $p$-linearized trinomial $X^{p^i} - \alpha X - \beta$ has $0$, $1$, or $p^{\gcd(i, t)}$ roots
     in $F$ (`trinomial_root_card_eq`, `trinomial_polynomial_roots_card_eq`), and at most $2$ roots
     when $p = 2$ and $\gcd(i, t) = 1$ (`trinomial_root_card_le_two_of_char_two`,
     `frobeniusFixedSubfield_trinomial_root_card_le_two`).
2. **The First Permutation Class $f$ (Section 2, Theorem 2.2)**:
   * **Theorem 2.2**: for $q = 2^t$ and $\gamma \in \mathbb{F}_{q^2}^\times$,
     $f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$ (`firstClassPoly`, `firstClassFun`)
     permutes $\mathbb{F}_{q^{2n}}$ (`bijective_firstClassFun`, `isPermutation_firstClassPoly`), is
     P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$
     (`isPerfectCNonlinear_firstClassFun`), and satisfies ${}_c \Delta_f \le 2$ for all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$ when $\gcd(i, t) = 1$
     (`cDiffUniformity_firstClassFun_le_two`, `firstClassFun_pcn_and_cDiffUniformity_le_two`).
3. **The Second Permutation Class $g$ (Section 3, Theorem 3.1)**:
   * **Theorem 3.1**: for $q = 2^t$ and $\gamma \in \mathbb{F}_q^\times$,
     $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ (`secondClassPoly`, `secondClassFun`)
     permutes $\mathbb{F}_{q^{2n}}$ (`bijective_secondClassFun`, `isPermutation_secondClassPoly`).
     Let $E_4 := \{c \in \mathbb{F}_{q^{2n}} \mid c^{q^4} = c\} = \mathbb{F}_{q^{\gcd(4, 2n)}}$
     (so $E_4 = \mathbb{F}_{q^4}$ when $n$ is even, and $E_4 = \mathbb{F}_{q^2}$ when $n$ is odd,
     `frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd`). By the exact fiber bijection
     `secondClass_cDerivative_fiberEquiv`, $g$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all
     $c \in E_4 \setminus \mathbb{F}_2$ (`isPerfectCNonlinear_secondClassFun`, covering all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ when $n \le 2$ via
     `isPerfectCNonlinear_secondClassFun_of_n_le_two`), whereas for every
     $c \in \mathbb{F}_{q^{2n}} \setminus E_4$ (nonempty for every $n \ge 3$) its $c$-differential
     uniformity equals ${}_c \Delta_g = 2^t = q \ge 2$
     (`cDiffUniformity_secondClassFun_eq_of_notMem_fq4`,
     `not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`,
     `isPerfectCNonlinear_secondClassFun_iff`,
     `exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`,
     `secondClassFun_erratum_counterexample`,
     `secondClassFun_erratum_counterexample_even_galoisField_two_eight`,
     `secondClassFun_erratum_counterexample_galoisField_two_twelve`).
4. **The Third Permutation Class $h$ (Section 4, Theorem 4.1)**:
   * **Theorem 4.1**: for $q = 2^t$, $\gamma \in \mathbb{F}_{q^2}^\times$, and
     either $n$ even or $n$ odd with
     $\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$ (equivalently
     $\mathrm{Tr}_{q^2/q}(\gamma^{-1})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$,
     `thirdClass_trace_pow_ne_one_iff`),
     $h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$ (`thirdClassPoly`, `thirdClassFun`)
     permutes $\mathbb{F}_{q^{2n}}$ (`bijective_thirdClassFun`, `isPermutation_thirdClassPoly`), is
     P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$
     (`isPerfectCNonlinear_thirdClassFun`), and satisfies ${}_c \Delta_h \le 2$ for all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$ when $\gcd(i, t) = 1$
     (`cDiffUniformity_thirdClassFun_le_two`, `thirdClassFun_pcn_and_cDiffUniformity_le_two`).

Section 5 is a brief prose summary without additional numbered claims.

## Module Structure

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 & Lemma 2.1 | `Papers/arxiv_2208_01004/Basic.lean` | `isPerfectCNonlinear_zero_iff_bijective`, `isPerfectCNonlinear_zero_iff_isPermutation`, `cDiffUniformity_one_eq_differentialUniformity`, `traceSum`, `tracePoly`, `traceSum_eq_algebraMap_trace`, `traceSum_two_mul`, `trinomial_root_card_eq`, `trinomial_polynomial_roots_card_eq`, `trinomial_root_card_le_two_of_char_two`, `frobeniusFixedSubfield_trinomial_root_card_le_two` |
| Section 2, Theorem 2.2 | `Papers/arxiv_2208_01004/FirstClass.lean` | `firstClassPoly`, `firstClassFun`, `bijective_firstClassFun`, `isPermutation_firstClassPoly`, `isPerfectCNonlinear_firstClassFun`, `cDiffUniformity_firstClassFun_le_two`, `firstClassFun_pcn_and_cDiffUniformity_le_two` |
| Section 3, Theorem 3.1 | `Papers/arxiv_2208_01004/SecondClass.lean` | `secondClassPoly`, `secondClassFun`, `secondClass_cDerivative_fiberEquiv`, `bijective_secondClassFun`, `isPermutation_secondClassPoly`, `frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd`, `isPerfectCNonlinear_secondClassFun`, `isPerfectCNonlinear_secondClassFun_of_n_le_two`, `cDiffUniformity_secondClassFun_eq_of_notMem_fq4`, `not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`, `isPerfectCNonlinear_secondClassFun_iff`, `exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`, `secondClassFun_erratum_counterexample`, `secondClassFun_erratum_counterexample_even_galoisField_two_eight`, `secondClassFun_erratum_counterexample_galoisField_two_twelve` |
| Section 4, Theorem 4.1 | `Papers/arxiv_2208_01004/ThirdClass.lean` | `thirdClassPoly`, `thirdClassFun`, `thirdClass_trace_pow_ne_one_iff`, `bijective_thirdClassFun`, `isPermutation_thirdClassPoly`, `isPerfectCNonlinear_thirdClassFun`, `cDiffUniformity_thirdClassFun_le_two`, `thirdClassFun_pcn_and_cDiffUniformity_le_two` |
| Formalization notes Counterexamples & Non-Vacuity | `Papers/arxiv_2208_01004/ErrataAndWitnesses.lean` | `thirdClassFun_printed_exponent_counterexample`, `thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve`, `nonvacuous_firstClassFun_galoisField_two_eight`, `nonvacuous_secondClassFun_galoisField_two_eight`, `nonvacuous_thirdClassFun_even_galoisField_two_eight`, `nonvacuous_thirdClassFun_odd_galoisField_two_twelve` |
| Top-level umbrella | `Papers/arxiv_2208_01004.lean` | Re-exports `Basic`, `FirstClass`, `SecondClass`, `ThirdClass`, and `ErrataAndWitnesses` |
