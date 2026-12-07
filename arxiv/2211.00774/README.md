# Distribution of Runs and Patterns in Four-State Trials (`arXiv:2211.00774v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Jungtaek Oh, *"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX statements of Jungtaek Oh, *"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`; published in *Kyungpook Mathematical Journal* 2024; 64(2): 287–301), together with compiling counterexamples on the canonical i.i.d. four-state product measure space in [`ErrataCounterexamples.lean`](Papers/arxiv_2211_00774/ErrataCounterexamples.lean) and the sharp amended theorems and boundary lemmas formalized in [`OrderKDistributions.lean`](Papers/arxiv_2211_00774/OrderKDistributions.lean) and [`RunLengthDistributions.lean`](Papers/arxiv_2211_00774/RunLengthDistributions.lean). Theorem numbers follow the compiled LaTeX section-numbered counters (`\newtheorem{theorem}{Theorem}[section]`).

---

### 1. Section 2.2, Theorem 2.2 (`\label{thm 2}`, `main.tex`, lines 299–321): Ratio Factor and Summation Upper Bounds

#### Note

In the displayed probability mass function for $P(E_n^k = x)$ (`arXiv:2211.00774v2`, Section 2.2, Theorem 2.2):

1. **Inverted probability ratio**: The final factor is printed as $\left(\frac{P_b}{P_d}\right)^{z_1 + \cdots + z_{k+1} + \cdots + z_{n - x(k+1)}}$ instead of $\left(\frac{P_d}{P_b}\right)^{z_1 + \cdots + z_{k+1} + \cdots + z_{n - x(k+1)}}$, whereas the proof in `main.tex` (lines 356–366) has $P_d^{z_1 + \cdots + z_{n - x(k+1)}}$ in the numerator and $P_b$ with negative exponent contribution.
2. **Upper limit $n - x(k + 1)$ on $i$ and $t$**: Both the trailing-run sum $\sum_{i=0}^{n - x(k+1)}$ and the block-length index $1 \le t \le n - x(k + 1)$ use $n - x(k + 1)$ in place of $n$. When $x \ge 1$, valid sequences can contain blocks of length $t > n - x(k + 1)$ (or end in a trailing run $i = k > n - x(k + 1)$ when $n - x(k + 1) < 0$).

#### Counterexamples

- **Ratio inversion (`erratum_thm2_ratio_inversion`)**: Take $(n, k, x) = (1, 1, 0)$ and $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$. The event $\{E_1^1 = 0\}$ consists of the three single-letter words $A, C, D$, so $P(E_1^1 = 0) = 1/4 + 1/8 + 1/2 = 7/8$, whereas the printed formula evaluates to $P_b(P_a/P_b + P_c/P_b + P_b/P_d) = (1/8)(2 + 1 + 1/4) = 13/32 \ne 7/8$.
- **Upper limit truncation (`erratum_thm2_upper_bound`)**: Take $(n, k, x) = (4, 1, 1)$ (satisfying $0 \le x \le \lfloor (n + 1)/(k + 1) \rfloor = 2$) and $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$. The event $\{E_4^1 = 1\}$ consists of six words of length $4$ (`BAAA`, `ABAA`, `AABA`, `AAAB`, `BBAB`, `BABB`), giving $P(E_4^1 = 1) = 6/16 = 3/8$. Restricting $t \le n - x(k + 1) = 2$ omits the block $O_3 = \mathrm{BBA}$ ($t = 3$) needed to form `BBAB`, yielding $5/16 \ne 3/8$.

#### Amended Statement

Formalized in `Papers.arxiv_2211_00774.prob_exactRuns_eq` (`OrderKDistributions.lean`), summing $i \in \{0, \dots, n\}$ and $1 \le t \le n$ with ratio factor $(P_d / P_b)^{\sum_{t=1}^n z_t}$.

---

### 2. Section 4.2, Theorem 4.2 (`\label{thm 6}`, `main.tex`, lines 638–679): Trailing-Run Upper Bound and Boundary Cases $\ell = 0$ / $x = 0$

#### Note

In Theorem 4.2 (`arXiv:2211.00774v2`, Section 4.2):

1. **Trailing-run upper bound**: The final disjunct in the inner summation condition (line 659) and the trailing-run range in the proof (lines 689, 719, 726) restrict $i$ by $0 \le i \le \min(\ell, n - x(\ell + 1))$. When the $x$-th run of length $\ell$ occurs at the right end of the $n$ trials with no following separator symbol, only $x - 1$ separator blocks of length $\ell + 1$ appear, so $n - x(\ell + 1)$ can be negative even though $i = \ell$ is realized.
2. **Non-degenerate support $1 \le \ell$, $1 \le x$ and boundary cases $\ell = 0$ / $x = 0$**: The multinomial formula applies on the non-degenerate support $1 \le \ell$ and $1 \le x$ (where the count equation $x_{\ell+1} + y_{\ell+1} + z_{\ell+1} + \mathbf{1}_{i=\ell} = x$ automatically enforces the disjunctive guard that at least one run of length $\ell$ appears). At $\ell = 0$, no `B`'s occur so $NL_n = 0$ almost surely (giving $P(L_n = 0 \wedge NL_n = x) = (1 - P_b)^n$ if $x = 0$ and $0$ otherwise), whereas at $\ell = 0, x = 0$ the condition $x_1 + y_1 + z_1 = x - 1 = -1$ when $i = \ell = 0$ has no nonnegative solution. Similarly, at $x = 0$ with $\ell \ge 1$, the event $\{L_n = \ell \wedge NL_n = 0\}$ is empty (so $P(L_n = \ell \wedge NL_n = 0) = 0$).

#### Counterexample

- **Trailing-run truncation (`erratum_thm6_trailing_bound`)**: Take $(n, \ell, x) = (3, 1, 2)$ and $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$. The word `BAB` has longest run length $L_3 = 1$ with multiplicity $NL_3 = 2$ and trailing run $i = \ell = 1$, giving $P(L_3 = 1 \wedge NL_3 = 2) = 1/8$. Since $n - x(\ell + 1) = 3 - 4 = -1 < 1$, the printed condition $0 \le i \le \min(\ell, n - x(\ell + 1))$ is vacuous and yields $0 \ne 1/8$.

#### Amended Statements

Formalized in `RunLengthDistributions.lean`:
- `Papers.arxiv_2211_00774.prob_longestRunRV_and_freq_eq` ($1 \le \ell$, $1 \le x$), summing over $0 \le i \le \ell$ without the $n - x(\ell + 1)$ truncation;
- `Papers.arxiv_2211_00774.prob_longestRunRV_zero_and_freq_eq` ($\ell = 0$, giving $(1 - P_b)^n$ if $x = 0$ and $0$ otherwise);
- `Papers.arxiv_2211_00774.prob_longestRunRV_and_freq_zero_eq` ($x = 0$, giving $(1 - P_b)^n$ if $\ell = 0$ and $0$ otherwise).

---

### 3. Section 4.3, Theorem 4.3 (`\label{thm 7}`, `main.tex`, lines 837–847): Omitted Prefactor $P_b^n$, Exponent Index Truncation, and Boundary Case $s = 0$

#### Note

In Theorem 4.3 (`arXiv:2211.00774v2`, Section 4.3):

1. **Omitted prefactor $P_b^n$ and truncated ratio exponents ($1 \le s \le n$)**: The displayed PMF for $P(M_n = s)$ (lines 842–844) omits the overall factor $P_b^n$ (present in Theorems 2.1–4.2 and 4.4) and sums the exponents in $(P_a/P_b)^{\cdots}$, $(P_c/P_b)^{\cdots}$, $(P_d/P_b)^{\cdots}$ only up to $n - s$ rather than $n$, omitting separator blocks $O_t, J_t, T_t$ of length $t \in \{n - s + 1, \dots, n\}$ (for example, $O_n = B^{n-1}A$ when $i = 0$).
2. **Boundary value $s = 0$**: The theorem states the formula for $0 \le s \le n$ (line 839). At $s = 0$, the disjunctive condition "$x_{s+1} \ge 1$ or $y_{s+1} \ge 1$ or $z_{s+1} \ge 1$ or $i = s$" reduces to $i = 0$, which holds for words with $x_2 + y_2 + z_2 \ge 1$ (which contain at least one `B` and therefore have $M_n \ge 1$). For $s = 0$, the event $\{M_n = 0\}$ is instead the event that no `B`'s occur, with probability $(1 - P_b)^n$.

#### Counterexamples

- **Omitted prefactor and exponent truncation (`erratum_thm7_prefactor_and_exponent`)**: Take $(n, s) = (2, 1)$ and $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$. The event $\{M_2 = 1\}$ consists of `AB` ($x_1 = 1, i = 1$) and `BA` ($x_2 = 1, i = 0$), giving $P(M_2 = 1) = 1/2$. Omitting $P_b^2$ and summing exponents only up to $n - s = 1$ yields $(P_a / P_b)^1 + (P_a / P_b)^0 = 2 \ne 1/2$.
- **Boundary value $s = 0$ (`erratum_thm7_zero_case`)**: Take $(n, s) = (2, 0)$ and $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$. Only `AA` has $M_2 = 0$, giving $P(M_2 = 0) = 1/4$, whereas `BA` ($x_2 = 1, i = 0$) satisfies $i = s = 0$ while having $M_2(\mathrm{BA}) = 1 \ne 0$.

#### Amended Statements

Formalized in `Papers.arxiv_2211_00774.prob_shortestRunRV_eq` ($1 \le s$, with overall factor $P_b^n$ and exponents summed over $t \in \{1\} \cup \{s + 1, \dots, n\}$) and `Papers.arxiv_2211_00774.prob_shortestRunRV_zero_eq` ($s = 0$, giving $P(M_n = 0) = (1 - P_b)^n$) in `RunLengthDistributions.lean`.

---

### 4. Section 4.4, Theorem 4.4 (`\label{thm 8}`, `main.tex`, lines 1030–1049): Trailing-Run Upper Bound, Ratio Factor, and Boundary Cases $s = 0$ / $x = 0$

#### Note

In Theorem 4.4 (`arXiv:2211.00774v2`, Section 4.4):

1. **Trailing-run summation range**: The outer sum is printed as $\sum_{i=0}^l$ (line 1035, with unquantified $l$) while the inner specification restricts $i \in \{0, s, s + 1, \dots, n - x(s + 1)\}$ (lines 1042, 1059). As in Theorem 4.2, $n - x(s + 1)$ can be negative when the $x$-th minimal run of length $s$ sits at the end of the word.
2. **Inverted probability ratio**: The final factor is printed as $\left(\frac{P_b}{P_d}\right)^{z_1 + z_{s+1} + \cdots + z_n}$ instead of $\left(\frac{P_d}{P_b}\right)^{z_1 + z_{s+1} + \cdots + z_n}$ (whereas line 1085 in the proof has $P_d^{z_1 + z_{s+1} + \cdots + z_n}$ in the numerator).
3. **Non-degenerate support $1 \le s$, $1 \le x$ and boundary cases $s = 0$ / $x = 0$**: Although `main.tex` states the formula for $0 \le s \le n$ and $0 \le x \le \lfloor (n + 1)/(s + 1) \rfloor$, at $s = 0$ the condition $i = s = 0$ admits words containing `B`'s (as in Theorem 4.3) and at $s = 0, x = 0$ gives the impossible constraint $x_1 + y_1 + z_1 = x - 1 = -1$; at $s \ge 1, x = 0$, the event $\{M_n = s \wedge NM_n = 0\}$ is empty because $M_n = s \ge 1$ forces $NM_n \ge 1$. Accordingly, the multinomial formula is formalized on $1 \le s$, $1 \le x$, and the boundary cases $s = 0$ and $x = 0$ are separated into companion lemmas paralleling `prob_shortestRunRV_zero_eq`.

#### Counterexample

- **Trailing-run bound and ratio inversion (`erratum_thm8_ratio_and_trailing_bound`)**:
  1. At $(n, s, x) = (3, 1, 2)$ with $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$, the word `BAB` satisfies $M_3 = 1 \wedge NM_3 = 2$ with $i = s = 1 > n - x(s + 1) = -1$, so $P(M_3 = 1 \wedge NM_3 = 2) = 1/8 \ne 0$.
  2. At $(n, s, x) = (2, 1, 1)$ with $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$, the six words `AB`, `BA`, `CB`, `BC`, `DB`, `BD` realize $\{M_2 = 1 \wedge NM_2 = 1\}$, giving $P(M_2 = 1 \wedge NM_2 = 1) = 2(1/32 + 1/64 + 1/16) = 7/32$, whereas replacing $(P_d/P_b)^{\sum z_t}$ by $(P_b/P_d)^{\sum z_t}$ yields $P_b^2 \cdot 2(P_a/P_b + P_c/P_b + P_b/P_d) = 13/128 \ne 7/32$.

#### Amended Statements

Formalized in `RunLengthDistributions.lean`:
- `Papers.arxiv_2211_00774.prob_shortestRunRV_and_freq_eq` ($1 \le s$, $1 \le x$), summing $i \in \{0, s, s + 1, \dots, n\}$ with ratio factor $(P_d / P_b)^{\sum z_t}$;
- `Papers.arxiv_2211_00774.prob_shortestRunRV_zero_and_freq_eq` ($s = 0$, giving $(1 - P_b)^n$ if $x = 0$ and $0$ otherwise);
- `Papers.arxiv_2211_00774.prob_shortestRunRV_and_freq_zero_eq` ($x = 0$, giving $(1 - P_b)^n$ if $s = 0$ and $0$ otherwise).

## Source & Attribution

- **Title**: *Distribution of runs and patterns in four state trials*
- **Author(s)**: Jungtaek Oh
- **Copyright**: Copyright © 2024 Jungtaek Oh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00774 (`arXiv:2211.00774v2`); DOI: https://doi.org/10.5666/KMJ.2024.64.2.287; *Kyungpook Mathematical Journal* 2024; 64(2): 287–301
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all sections, random variables, combinatorial block decompositions, probability mass function theorems, two-state Bernoulli specializations, waiting-time/longest-run duality, and the illustrative $n = 40$ sequence example in `arXiv:2211.00774v2`:

- **Four-state probability model & random variables** (`FourStateTrials.lean`): Four-state alphabet $\mathscr{S} = \{A, B, C, D\}$, categorical step law on the standard $3$-simplex, canonical infinite product probability measure $\mathscr{S}^{\mathbb{N}}$, cylinder-word probabilities for arbitrary i.i.d. four-state sequences, the eight run and waiting-time statistics $(N_n^k, E_n^k, W_1^k, W_r^k, L_n, NL_n, M_n, NM_n)$, the waiting-time / longest-run duality $P(W_1^k \le n) = P(L_n \ge k)$, and the $n = 40$ sequence evaluation from Section 1.
- **Multinomial fiber decompositions** (`MultinomialRunSum.lean`): Exact multinomial fiber identities over separator-block encodings $(O_t, J_t, T_t)$ and order-$k$ token encodings, relating finite-word probabilities to $(3n+1)$-nomial and $(3k+1)$-nomial profile sums.
- **Order-$k$ binomial and exact-length run distributions** (`OrderKDistributions.lean`): Theorem 2.1 ($N_n^k$), Remark 1 (two-state Bernoulli reduction to Philippou and Makri 1986, Theorem 2.1), and the amended Theorem 2.2 ($E_n^k$).
- **Order-$k$ geometric and negative binomial waiting-time distributions** (`WaitingTimeDistributions.lean`): Theorem 3.1 ($W_1^k$, plus concrete four-state kernel witness `witness_firstWaitingTime_eq`), Remark 2 (Philippou and Muwafi 1982, Theorem 3.1), Theorem 3.2 ($W_r^k$), and Remark 3 (Philippou 1984, Theorem 3.1(a)).
- **Longest and shortest run-length distributions and joint multiplicities** (`RunLengthDistributions.lean`): Theorem 4.1 ($L_n$, plus concrete four-state kernel witness `witness_longestRunRV_eq`), amended Theorem 4.2 ($(L_n, NL_n)$ on $1 \le \ell, 1 \le x$ together with $\ell = 0$ and $x = 0$ boundary lemmas), amended Theorem 4.3 ($M_n$, both $1 \le s$ and $s = 0$), and amended Theorem 4.4 ($(M_n, NM_n)$ on $1 \le s, 1 \le x$ together with $s = 0$ and $x = 0$ boundary lemmas).
- **Formalization notes counterexamples** (`ErrataCounterexamples.lean`): Compiling counterexamples on the canonical i.i.d. four-state product space for the four compiled statement discrepancies in Theorems 2.2, 4.2, 4.3, and 4.4 documented in `## Formalization Notes`.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Section Correspondence

| Source Reference (`arXiv:2211.00774v2`) | Lean Module (`Papers.arxiv_2211_00774.*`) | Main Declarations |
|---|---|---|
| Section 1: State space $\mathscr{S} = \{A,B,C,D\}$, i.i.d. trials, random variables $N_n^k, E_n^k, W_1^k, W_r^k, L_n, NL_n, M_n, NM_n$ | `FourStateTrials` | `TrialState`, `stateProb`, `stateSimplex`, `stepMeasure`, `canonicalMeasure`, `canonicalTrial`, `nonoverlapRuns`, `exactRuns`, `waitingTime`, `firstWaitingTime`, `longestRunRV`, `shortestRunRV`, `longestRunFreqRV`, `shortestRunFreqRV` |
| Section 1: Waiting-time / longest-run duality $P(W_1^k \le n) = P(L_n \ge k)$ | `FourStateTrials` | `prob_firstWaitingTime_le_eq_prob_le_longestRunRV` |
| Section 1: Illustrative $n = 40$ sequence evaluation | `FourStateTrials` | `example40Word`, `example40_statistics` |
| Sections 2–4: Block encodings $O_t, J_t, T_t$ and multinomial fiber sums | `MultinomialRunSum` | `ratioWeight`, `tripleProfiles`, `tripleMultinomial`, `orderKMultinomial`, `sum_sepToken_fibers`, `sum_orderKToken_fibers`, `sum_orderKWaiting_fibers`, `sum_tripleProfiles_twoState` |
| Section 2.1, Theorem 2.1 (`\label{thm 1}`): PMF of $N_n^k$ | `OrderKDistributions` | `prob_nonoverlapRuns_eq`, `prob_nonoverlapRuns_eq_zero_of_div_lt` |
| Section 2.1, Remark 1: Two-state specialization (Philippou & Makri 1986, Thm. 2.1) | `OrderKDistributions` | `prob_nonoverlapRuns_twoState_eq` |
| Section 2.2, Theorem 2.2 (`\label{thm 2}`): PMF of $E_n^k$ (repaired) | `OrderKDistributions` | `prob_exactRuns_eq` |
| Section 3.1, Theorem 3.1 (`\label{thm3}`): PMF of $W_1^k$ | `WaitingTimeDistributions` | `prob_firstWaitingTime_eq`, `witness_firstWaitingTime_eq` |
| Section 3.1, Remark 2: Two-state specialization (Philippou & Muwafi 1982, Thm. 3.1) | `WaitingTimeDistributions` | `prob_firstWaitingTime_twoState_eq` |
| Section 3.2, Theorem 3.2 (`\label{thm4}`): PMF of $W_r^k$ | `WaitingTimeDistributions` | `prob_waitingTime_eq` |
| Section 3.2, Remark 3: Two-state specialization (Philippou 1984, Thm. 3.1(a)) | `WaitingTimeDistributions` | `prob_waitingTime_twoState_eq` |
| Section 4.1, Theorem 4.1 (`\label{thm 5}`): PMF of $L_n$ | `RunLengthDistributions` | `prob_longestRunRV_eq`, `witness_longestRunRV_eq` |
| Section 4.2, Theorem 4.2 (`\label{thm 6}`): Joint PMF of $(L_n, NL_n)$ (repaired, plus $\ell = 0$ / $x = 0$ boundary lemmas) | `RunLengthDistributions` | `prob_longestRunRV_and_freq_eq`, `prob_longestRunRV_zero_and_freq_eq`, `prob_longestRunRV_and_freq_zero_eq` |
| Section 4.3, Theorem 4.3 (`\label{thm 7}`): PMF of $M_n$ for $1 \le s$ and $s = 0$ (repaired) | `RunLengthDistributions` | `prob_shortestRunRV_eq`, `prob_shortestRunRV_zero_eq` |
| Section 4.4, Theorem 4.4 (`\label{thm 8}`): Joint PMF of $(M_n, NM_n)$ (repaired, plus $s = 0$ / $x = 0$ boundary lemmas) | `RunLengthDistributions` | `prob_shortestRunRV_and_freq_eq`, `prob_shortestRunRV_zero_and_freq_eq`, `prob_shortestRunRV_and_freq_zero_eq` |
| Formalization notes counterexamples (Theorems 2.2, 4.2, 4.3, 4.4) | `ErrataCounterexamples` | `erratum_thm2_ratio_inversion`, `erratum_thm2_upper_bound`, `erratum_thm6_trailing_bound`, `erratum_thm7_prefactor_and_exponent`, `erratum_thm7_zero_case`, `erratum_thm8_ratio_and_trailing_bound` |
