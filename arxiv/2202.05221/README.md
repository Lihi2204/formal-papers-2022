# Signs Behaviour of Sums of Weighted Numbers of Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Signs behaviour of sums of weighted numbers of partitions"* by Filip
Gawron and Maciej Ulas (`arXiv:2202.05221v1`).

## Formalization Notes

All lemmas, corollaries, and theorems in Sections 1–3 of Filip Gawron and Maciej Ulas, *"Signs
behaviour of sums of weighted numbers of partitions"* (`arXiv:2202.05221v1`), hold as stated. In
Section 4 (*"Some problems and conjectures"*), five statement or numerical-observation discrepancies
appear in `main.tex` of `arXiv:2202.05221v1`; each is accompanied in
`Papers/arxiv_2202_05221/Conjectures.lean` by a Lean counterexample on canonical partition and
power-series carriers together with the sharp amended statement or conjecture.

### 1. Omission of $\mathrm{sign}(\cdot)$ in Conjecture 4.1 (`main.tex` lines 475–477, `arXiv:2202.05221v1`)

- **Source statement**: Conjecture 4.1 asks whether, for any $k \in \mathbb{N}$ and finite
  $A \subset \mathbb{N}_+$ with $\gcd(A) = 1$, the integer sequence $(S_{A,k}(n))_{n \in \mathbb{N}}$
  is eventually periodic.
- **Note**: Unlike the two-element theorem immediately preceding it (`main.tex` lines
  420–424) and the discussion of $A = \{1, 2, 6\}$ immediately following (`main.tex` line 480), the
  displayed text of Conjecture 4.1 omits $\mathrm{sign}(\cdot)$. The raw integer values
  $S_{A,k}(n)$ are unbounded in general: for $A = \{1\}$ ($\gcd(\{1\}) = 1$) and $k = 1$,
  $S_{\{1\}, 1}(n) = (-1)^n n$, and for $A = \{1, 2, 6\}$ ($\gcd(\{1, 2, 6\}) = 1$) and $k = 0$,
  $S_{\{1,2,6\}, 0}(12q) = q + 1$.
- **Lean counterexamples and repaired conjecture**:
  - `Papers.arxiv_2202_05221.not_eventuallyPeriodic_partSignedMoment_singleton_one`: disproves
    eventual periodicity of $n \mapsto S_{\{1\}, 1}(n)$.
  - `Papers.arxiv_2202_05221.not_eventuallyPeriodic_partSignedMoment_one_two_six_zero`: disproves
    eventual periodicity of $n \mapsto S_{\{1,2,6\}, 0}(n)$.
  - `Papers.arxiv_2202_05221.finiteCoprimeSignPeriodicConjecture`: formalizes the intended
    sign-periodicity conjecture for $n \mapsto \mathrm{sign}(S_{A,k}(n))$.

### 2. Strict-Positivity Threshold at $n = 3$ for $A = \{1, 2, 6\}$, $k = 0$ (`main.tex` line 481, `arXiv:2202.05221v1`)

- **Source statement**: For $A = \{1, 2, 6\}$, the display on line 481 states
  $(-1)^{\lfloor (n+1)/2 \rfloor} S_{0,A}(n) > 0$ for $n \ge 3$ (writing $S_{0,A}(n)$ for
  $S_{A,0}(n)$).
- **Note**: At $n = 3$, the $\{1, 2, 6\}$-partitions of $3$ are $(2, 1)$ (with $2$ parts)
  and $(1, 1, 1)$ (with $3$ parts), giving
  $S_{\{1,2,6\}, 0}(3) = (-1)^2 \cdot 1 + (-1)^3 \cdot 1 = 0$. Thus
  $(-1)^{\lfloor (3+1)/2 \rfloor} S_{\{1,2,6\}, 0}(3) = 0$, whereas strict positivity holds for all
  $n \ge 4$.
- **Lean counterexample and sharp amended theorem**:
  - `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_three` and
    `Papers.arxiv_2202_05221.not_pos_one_two_six_zero_three`: verify $S_{\{1,2,6\}, 0}(3) = 0$
    and refute strict positivity at $n = 3$.
  - `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_nonneg`: proves weak non-negativity
    $(-1)^{\lfloor (n+1)/2 \rfloor} S_{\{1,2,6\}, 0}(n) \ge 0$ for all $n \in \mathbb{N}$.
  - `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_pos`: proves strict positivity
    $(-1)^{\lfloor (n+1)/2 \rfloor} S_{\{1,2,6\}, 0}(n) > 0$ for every $n \ge 4$.

### 3. Omission of the Factor $t = -1$ in the Middle Expression of the $S_{\{1,2,6\}, 1}$ Series (`main.tex` line 486, `arXiv:2202.05221v1`)

- **Source statement**: For $A = \{1, 2, 6\}$, line 486 writes
  $$\sum_{n=0}^{\infty} S_{A,1}(n) x^n = \partial_t F(t, x)\big|_{t=-1} =
  -\frac{x(3x^6 + 2x^5 - x^4 - x^3 + x^2 + x + 1)}{(1+x)^2(1+x^2)(1+x^6)^2}.$$
- **Note**: Because $S_{A,1}(n) = \delta(f_{A,n})(t)\big|_{t=-1} =
  (t \partial_t f_{A,n}(t))\big|_{t=-1} = -f'_{A,n}(-1)$, evaluating $\partial_t F_A(t, x)$ at
  $t = -1$ without the factor $t = -1$ produces $-\sum_{n=0}^\infty S_{A,1}(n) x^n$ (whose $x^1$
  coefficient is $+1$, whereas $S_{\{1,2,6\}, 1}(1) = -1$). Both outer sides of line 486 are equal,
  and coincide with $(t \partial_t F_A(t, x))\big|_{t=-1}$.
- **Lean counterexample and amended identity**:
  - `Papers.arxiv_2202_05221.eval_neg_one_derivative_partBivariateSeries_one_two_six` and
    `Papers.arxiv_2202_05221.coeff_one_derivative_partBivariateSeries_one_two_six_ne`: show that
    $\partial_t F_{\{1,2,6\}}(t, x)\big|_{t=-1} = -\sum_{n=0}^\infty S_{\{1,2,6\}, 1}(n) x^n$ and
    that its degree-$1$ coefficient differs from $S_{\{1,2,6\}, 1}(1)$.
  - `Papers.arxiv_2202_05221.one_two_six_series_one`: proves the exact rational
    generating-function identity
    $$(1 + X)^2 (1 + X^2) (1 + X^6)^2 \sum_{n=0}^{\infty} S_{\{1,2,6\}, 1}(n) X^n =
    -X(3X^6 + 2X^5 - X^4 - X^3 + X^2 + X + 1)$$
    in $\mathbb{Z}\llbracket X \rrbracket$.

### 4. Eventual Sign Behaviour of $S_{\{1,2,6\}, k}(n)$ for $k \ge 2$ (`main.tex` line 488, `arXiv:2202.05221v1`)

- **Source statement**: For $A = \{1, 2, 6\}$, line 488 remarks that *"one can observe that
  $(-1)^n S_{A,k}(n) > 0$ for $k \ge 2$ and $n \gg 0$."*
- **Note**: Because $(1 + x^2)(1 + x^6) = (1 + x^2)^2 (1 - x^2 + x^4)$ vanishes to order $2$
  at $x = \pm i$ while $1 + x$ vanishes only to order $1$ at $x = -1$, applying $\delta_t^{(k)}$ to
  $F_{\{1,2,6\}}(t, x)$ at $t = -1$ produces a pole of order $k + 2$ at $x = \pm i$ whose
  $\Theta(n^{k+1})$ contribution eventually dominates the $\Theta(n^k)$ alternating term from
  $x = -1$ for every $k \in \mathbb{N}$. For $k = 2$, $(-1)^n S_{\{1,2,6\}, 2}(n) > 0$ holds on the
  initial range $1 \le n \le 26$ (with $S_{\{1,2,6\}, 2}(26) = 11$), but at $n = 27$ one has
  $S_{\{1,2,6\}, 2}(27) = 17$ so $(-1)^{27} S_{\{1,2,6\}, 2}(27) = -17 < 0$, and for every
  $n \ge 27$ the sequence instead obeys the period-4 sign law
  $(-1)^{\lfloor (n+1)/2 \rfloor} S_{\{1,2,6\}, 2}(n) > 0$. More generally, for every
  $k \in \mathbb{N}$, $S_{\{1,2,6\}, k}(12q + 2) < 0$ for arbitrarily large $q$.
- **Lean counterexamples and sharp amended theorems**:
  - `Papers.arxiv_2202_05221.exists_infinitely_many_neg_alternating_one_two_six`,
    `Papers.arxiv_2202_05221.not_eventually_pos_alternating_one_two_six`, and
    `Papers.arxiv_2202_05221.not_eventually_nonneg_alternating_one_two_six`: prove that for every
    $k \in \mathbb{N}$, $(-1)^n S_{\{1,2,6\}, k}(n) < 0$ for infinitely many $n \in \mathbb{N}$.
  - `Papers.arxiv_2202_05221.three_mul_partSignedMoment_one_two_six_two`,
    `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_twenty_six`,
    `Papers.arxiv_2202_05221.not_pos_period_four_one_two_six_two_twenty_six`,
    `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_twenty_seven`,
    `Papers.arxiv_2202_05221.neg_alternating_one_two_six_two_twenty_seven`,
    `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_pos`, and
    `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_one_two_six_two`: establish the exact cubic
    quasi-polynomial formula for $3 S_{\{1,2,6\}, 2}(n)$, the $n = 26$ and $n = 27$ transition
    values, and the sharp period-4 sign law
    $(-1)^{\lfloor (n+1)/2 \rfloor} S_{\{1,2,6\}, 2}(n) > 0$ for all $n \ge 27$.

### 5. Conjecture 4.4 at $m = 3$ and the Infinite-Factorial Consequence (`main.tex` lines 503–511, `arXiv:2202.05221v1`)

- **Source statement**: For $m \ge 2$ and $U_m = \{i! : i = 1, \dots, m\}$, Conjecture 4.4 predicts
  that $(-1)^{\lfloor (n+1)/2 \rfloor} S_{U_m, k}(n) \ge 0$ for $n \gg 0$ when
  $k \in \{0, \dots, m - 2\}$, and that $(-1)^n S_{U_m, k}(n) \ge 0$ for $n \gg 0$ when
  $k \ge m - 1$. Line 511 adds that Conjecture 4.4 would imply eventual period-4 sign periodicity
  for $A = \{i! : i \in \mathbb{N}_+\}$ (printing $S_{A,0}(n)$ in place of $S_{A,k}(n)$).
- **Note**: At $m = 3$, $U_3 = \{1!, 2!, 3!\} = \{1, 2, 6\}$, so the second clause ($k \ge 2$)
  was motivated by the observation on line 488 and is refuted for every $k \ge 2$ by Item 4 above
  (whereas for $m = 2$, $U_2 = \{1, 2\}$ satisfies Conjecture 4.4 unconditionally by Theorem 3.5).
  In addition, on line 511 a pointwise threshold $N_{m,k}$ in $n$ for each $U_m$ does not by itself
  yield a uniform threshold for $A = \{i! : i \in \mathbb{N}_+\}$ via finite truncation
  $U_m = A \cap [1, m!]$ unless $N_{m,k} < (m + 1)!$.
- **Lean disproof and repaired open conjectures**:
  - `Papers.arxiv_2202_05221.factorialPrefixSign_two`: proves the $m = 2$ instance
    ($U_2 = \{1, 2\}$) of the printed statement
    `Papers.arxiv_2202_05221.factorialPrefixSignConjecture`.
  - `Papers.arxiv_2202_05221.not_factorialPrefixSignConjecture`: proves
    `¬ Papers.arxiv_2202_05221.factorialPrefixSignConjecture` via $m = 3, k = 2$.
  - `Papers.arxiv_2202_05221.repairedFactorialPrefixSignConjecture` and
    `Papers.arxiv_2202_05221.repairedFactorialPrefixSign_three_le_two`: formulate the repaired open
    conjecture that $(-1)^{\lfloor (n+1)/2 \rfloor} S_{U_m, k}(n) > 0$ for $n \gg 0$ for every
    $m \ge 3$ and all $k \in \mathbb{N}$, and verify it at $m = 3$ for $0 \le k \le 2$.
  - `Papers.arxiv_2202_05221.factorialSetSignPeriodicFourConjecture`: formulates the standalone open
    period-4 sign-periodicity conjecture for $A = \{i! : i \in \mathbb{N}_+\}$ and arbitrary
    $k \in \mathbb{N}$.

## Source & Attribution

- **Title**: Signs behaviour of sums of weighted numbers of partitions
- **Authors**: Filip Gawron and Maciej Ulas
- **Copyright**: Copyright © 2022 Filip Gawron and Maciej Ulas (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2202.05221v1 (`arXiv:2202.05221v1`, submitted 10 February 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed and provided without warranties of
  any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules
  (`Papers/arxiv_2202_05221.lean` and `Papers/arxiv_2202_05221/*.lean`) and companion documentation
  (`README.md`) constitute an AI-generated adaptation of the preprint
  `arXiv:2202.05221v1`, translating its mathematical definitions, theorems, proofs, and open
  conjectures into machine-checked Lean 4 code. No endorsement by, or affiliation with, Filip
  Gawron or Maciej Ulas is implied.

## Mathematical Scope

For a subset $A \subseteq \mathbb{N}_+$, let $c_A(i, n)$ denote the number of $A$-partitions of $n$
with exactly $i$ parts, $f_{A,n}(t) = \sum_{i=0}^n c_A(i, n) t^i$ the $n$-th $A$-partition
polynomial, and
$$S_{A,k}(n) = \sum_{i=0}^{n} (-1)^i i^k c_A(i, n) = \delta^{(k)}(f_{A,n}(t))\big|_{t=-1},
\qquad \delta = t\frac{d}{dt}.$$

Every definition, lemma, corollary, theorem, remark, and concrete generating-function and
sign-behaviour statement in Sections 1–4 of `arXiv:2202.05221v1` (with counterexamples and sharp
repairs for Section 4 items noted in `## Formalization Notes`) is formalized on canonical `Nat.Partition`,
`Polynomial`, `PowerSeries`, and `Complex` carriers and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using zero megatheorem or custom axioms:

- **Section 1 (Introduction)**: $A$-partitions, $p_A(n)$, $c_A(i, n)$, $f_{A,n}(t)$, $F_A(t, x)$,
  $S_{A,k}(n)$, formal Euler infinite products in $R\llbracket X \rrbracket$ and
  $R[t]\llbracket x \rrbracket$, complex analytic unit-disc convergence on
  $\{z \in \mathbb{C} : \lVert z \rVert < 1\}$, and the even-minus-odd part-count interpretation of
  $S_{A,0}(n)$.
- **Section 2 (Basic observations)**: the polynomial Euler derivation $\delta(f) = t f'$ and its
  iterates $\delta^{(k)}$ (Lemma 2.1), the restricted divisor polynomials
  $p_{A,n}(t) = \sum_{a \in A(n)} t^{n/a}$ and $q_{A,n}(t) = \sum_{a \in A(n)} a t^{n/a}$ and their
  generating-function identities with $f_{A,n}(t)$ (Lemma 2.2 and Remark 2.3), and the double
  recurrence for $S_{A,k+1}(n)$ (Corollary 2.4).
- **Section 3 (Results)**: preservation of $(-1)^n S_{A,k}(n) \ge 0$ under disjoint binary and
  arbitrary (finite or infinite) unions (Lemma 3.1 and Corollary 3.2); alternating sign behaviour
  for subsets of odd integers (Lemma 3.3), dyadic scaling families $B = \bigcup_{j} 2^{p_j} A$ with
  $p_0 = 0$ (Theorem 3.4), initial intervals $\{1, \dots, m\}$ (Theorem 3.5), all positive integers
  $\mathbb{N}_+$ (Corollary 3.6), and geometric progressions $\{m^i : i \in \mathbb{N}\}$ when
  $m \ge 2$ is odd or a power of $2$, including binary partitions $m = 2$ (Corollary 3.7 and Remark
  3.8); and eventual sign periodicity of period $2ab$ ($k = 0$) and $2a(b - a)$ ($k > 0$) for
  two-element coprime sets $A = \{a, b\}$ (Theorem 3.9).
- **Section 4 (Some problems and conjectures)**: proved rational generating-function identities and
  sharp period-4 sign theorems for $A = \{1, 2, 6\}$ at $k = 0$ ($n \ge 4$), $k = 1$ ($n \ge 8$),
  and $k = 2$ ($n \ge 27$), proof that $(-1)^n S_{\{1,2,6\}, k}(n) < 0$ infinitely often for every
  $k \in \mathbb{N}$ (resolving the $k \ge 2$ numerical remark on `main.tex` line 488 and disproving
  the printed $k \ge m - 1$ clause of Conjecture 4.4 at $m = 3$; see `## Formalization Notes`), together with
  open `Prop` definitions for Conjecture 4.1 (sign periodicity), Problem 4.2, Conjecture 4.3, and
  the repaired period-4 conjectures for $U_m = \{1!, \dots, m!\}$ ($m \ge 3$) and
  $\{i! : i \in \mathbb{N}_+\}$. Open-ended qualitative prompts (Question 1.1 and Problems 4.5–4.6)
  ask *"What can be said..."* / *"Explain the behaviour..."* rather than stating closed propositions.

## Module Structure

| Module | Paper Section | Principal Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_05221/Defs.lean` | Section 1 & truncation | `Papers.arxiv_2202_05221.restrictedSet`, `partCount`, `partLengthCount`, `partPoly`, `partBivariateSeries`, `partSignedMoment`, formal & complex unit-disc Euler products |
| `Papers/arxiv_2202_05221/EulerDeriv.lean` | Section 2 (Lemma 2.1) | `Papers.arxiv_2202_05221.eulerDeriv`, iterates, linearity, degree preservation on $\mathbb{R}[t] \setminus \mathbb{R}$, iterated Leibniz rule, monomial-sum action (Lemma 2.1) |
| `Papers/arxiv_2202_05221/DivisorRecurrence.lean` | Section 2 (Lemma 2.2, Remark 2.3, Corollary 2.4) | `Papers.arxiv_2202_05221.divisorsIn`, `partDivisorPoly`, `partWeightedDivisorPoly`, Lemma 2.2, Remark 2.3, and Corollary 2.4 (`partSignedMoment_succ`) |
| `Papers/arxiv_2202_05221/AlternatingSigns.lean` | Section 3 (Lemma 3.1–Remark 3.8) | Disjoint unions (Lemma 3.1, Corollary 3.2), odd part sets (Lemma 3.3), dyadic unions (Theorem 3.4), $\{1,\dots,m\}$ (Theorem 3.5), $\mathbb{N}_+$ (Corollary 3.6), $\{m^i\}$ and $\{2^i\}$ (Corollary 3.7, Remark 3.8) |
| `Papers/arxiv_2202_05221/Periodicity.lean` | Section 3 (Theorem 3.9) | Two-element coprime sign periodicity (Theorem 3.9 for $k = 0$ and $k > 0$) and non-alternating witness for $\{2, 3\}$ |
| `Papers/arxiv_2202_05221/Conjectures.lean` | Section 4 | $A = \{1, 2, 6\}$ generating series, sharp period-4 bounds ($k = 0, 1, 2$), refutation of eventual alternating signs for all $k$, disproof of literal Conjecture 4.4, and Section 4 open conjectures/problem |
| `Papers/arxiv_2202_05221.lean` | Umbrella | Public re-export of all six modules |
