# Sturm's Theorem with Endpoints (`arXiv:2208.07904v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sturm's Theorem with Endpoints*
- **Author(s)**: Philippe Pébay, J. Maurice Rojas, David C. Thompson
- **Copyright**: Copyright © 2022 Philippe Pébay, J. Maurice Rojas, David C. Thompson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07904 (`arXiv:2208.07904v1`); arXiv cs.SC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, notations, lemmas, theorems, and worked examples in
Section 1 of `arXiv:2208.07904v1` (`main.tex`). All declarations live
inside `namespace Papers.arxiv_2208_07904`, building on Mathlib's `Polynomial.sturmSeq` and
`List.signVariations` together with `TauCeti.Sturm` sign-variation and one-sided root-counting
APIs.

Note on compiled numbering: in `main.tex`, the `nota` environment is unnumbered
(`\renewcommand{\thenota}{\unskip}`), so the numbered items in Section 1 are **Example 1.1**,
**Theorem 1.2**, **Example 1.3**, and **Lemma 1.4**.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2208_07904.lean`](Papers/arxiv_2208_07904/) | Root export module re-exporting `Basic`, `KeyLemma`, and `SturmTheorem` |
| [`Papers/arxiv_2208_07904/Basic.lean`](Papers/arxiv_2208_07904/Basic.lean) | Unnumbered Notation (`sturmPoly`, `sturmSequence`, `sturmEvalSequence`, `realSign`, `signSeq`, `signAlternations`, `sturmVariations`), `IsSimpleRoot`, `IsMultipleRoot`, `halfOpenRootCount` ($N_f(a, b]$), and equivalence bridges to `Polynomial.sturmSeq` and `TauCeti.Sturm.signVariationsAt` |
| [`Papers/arxiv_2208_07904/KeyLemma.lean`](Papers/arxiv_2208_07904/KeyLemma.lean) | Lemma 1.4: `sign_alternation_simple_root` (1), `sturmSeq_stability_common_factor` & `sturmVariations_eq_sturmSeq_div_of_eval_ne_zero` (2, repaired), `matching_sign_flips_simple_node` (3), `propagation_of_zeroes` (4), combined `lemma_key`, and non-vacuity witness `lemma_key_nonvacuous` |
| [`Papers/arxiv_2208_07904/SturmTheorem.lean`](Papers/arxiv_2208_07904/SturmTheorem.lean) | Theorem 1.2: `refined_sturm_theorem_halfOpen`, `refined_sturm_theorem_halfOpen_nat`, `sturmVariations_eq_zero_of_multiple_root`, `refined_sturm_theorem`, and `refined_sturm_theorem_nonvacuous`; Example 1.1; Example 1.3; and disproofs `disproof_example_bad_literal`, `disproof_example_cubic_roots_literal`, and `counterexample_lemma_common_multiple_literal` |

## Main Formalized Results

- **Refined Sturm's Theorem (Theorem 1.2)**:
  - `refined_sturm_theorem_halfOpen` and `refined_sturm_theorem_halfOpen_nat`: for any nonzero
    polynomial $f \in \mathbb{R}[X] \setminus \{0\}$ and any $a \le b$ such that neither $a$ nor
    $b$ is a multiple root of $f$, the number of distinct real roots $N_f(a, b]$ in $(a, b]$ equals
    $V_f(a) - V_f(b)$.
  - `sturmVariations_eq_zero_of_multiple_root`: if $f(c) = f'(c) = 0$, then $V_f(c) = 0$.
  - `refined_sturm_theorem`: combined statement of Theorem 1.2(1)–(2) (including monotonicity
    $V_f(b) \le V_f(a)$ and the signed-integer equality).
  - `refined_sturm_theorem_nonvacuous`: unconditional non-degenerate witness with simple roots at
    both endpoints for part (1) and a multiple root for part (2).
- **Local Sign & Stability Properties (Lemma 1.4)**:
  - `sign_alternation_simple_root`: sign alternation between $p_0 = f$ and $p_1 = f'$ on
    $(c - \delta, c)$ and $(c, c + \delta)$ around a simple root $c$ of $f$.
  - `sturmSeq_stability_common_factor` and `sturmVariations_eq_sturmSeq_div_of_eval_ne_zero`:
    common-factor extraction from `Polynomial.sturmSeq f f'` and preservation of $V_f(c)$ at
    points $c$ with $g(c) \neq 0$.
  - `matching_sign_flips_simple_node`: opposite signs $\sigma(p_{i-1}) = -\sigma(p_{i+1})$ at and
    around an interior node $i \ge 1$ where $p_i(c) = 0$ and $p_{i+1}(c) \neq 0$.
  - `propagation_of_zeroes`: vanishing $p_j(c) = 0$ for all $j \ge i + 2$ whenever
    $p_i(c) = p_{i+1}(c) = 0$.
  - `lemma_key` and `lemma_key_nonvacuous`: combined statement of Lemma 1.4(1)–(4) and joint
    non-vacuity witness.
- **Worked Examples**:
  - Example 1.1: `example_bad_sturmSequence`,
    `example_bad_signs_and_variations`, `example_bad_root_count`,
    `example_bad_intended_interval_root_count`, and `disproof_example_bad_literal` for
    $f(x) = x^4 - 2x^2 + 1$.
  - Example 1.3: `example_cubic_roots`, `disproof_example_cubic_roots_literal`,
    `example_cubic_sturmSequence`, and `example_cubic_variations_and_endpoints` for
    $f(x) = x^3 - 5x^2 + 7x - 3$.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2208.07904v1` were identified and documented with
compiling standard-Lean-axioms disproofs and repaired statements below:
1. **Example 1.1 (`main.tex:180, 182`)**: `(-2, 1]` contains both roots
   $\{-1, 1\}$ of $x^4 - 2x^2 + 1$ ($N_f(-2, 1] = 2$, whereas $-1$ is the unique root on
   $(-2, 0]$), and the 5-term sign sequences retain two trailing zeros
   (`disproof_example_bad_literal`, `example_bad_root_count`,
   `example_bad_intended_interval_root_count`).
2. **Example 1.3 (`main.tex:215-216`)**: root set $\{1, 3\}$ (with $1$ multiple and $3$ simple)
   for $x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$, rather than $\{2, 3\}$ with $2$ multiple and $1$
   simple (`disproof_example_cubic_roots_literal`, `example_cubic_roots`).
3. **Lemma 1.4(2) (`main.tex:251-253`, `318-319`, `346-352`)**: exact signed
   remainder factorization
   `Polynomial.sturmSeq f f' = (Polynomial.sturmSeq (f / g) (f' / g)).map (g * ·)` rather than
   $P_f = \frac{1}{g} P_{f/g}$, $P_f = g \cdot P_{f/g}$, or
   $\sigma(P_f(c)) = \sigma(g(c)) \sigma(P_{f/g}(c))$
   (`counterexample_lemma_common_multiple_literal`, `sturmSeq_stability_common_factor`,
   `sturmVariations_eq_sturmSeq_div_of_eval_ne_zero`).

All line numbers below refer to the compiled source `main.tex` of
Philippe Pébay, J. Maurice Rojas, and David C. Thompson, *"Sturm's Theorem with Endpoints"*
(`arXiv:2208.07904v1`). In `main.tex`, the `nota` environment is unnumbered
(`\renewcommand{\thenota}{\unskip}`), so the numbered statements in Section 1 are Example 1.1,
Theorem 1.2, Example 1.3, and Lemma 1.4.

### 1. Example 1.1 (`main.tex:180, 182`): Right Endpoint in $(-2, 1]$ and Trailing Sign Zeros

- **Paper statement**: For $f(x_1) := x_1^4 - 2x_1^2 + 1$ with 5-term Sturm sequence
  $P_f(x_1) = (x_1^4 - 2x_1^2 + 1, 4x_1^3 - 4x_1, x_1^2 - 1, 0, 0)$, the text writes
  $\sigma(P_f(-2)) = (1, -1, 1)$, $\sigma(P_f(0)) = (1, 0, -1)$ (`main.tex:180`), and states that
  *"$-1$ is the only root of $f$ in the half-open interval $(-2, 1]$"* (`main.tex:182`).
- **Discrepancy**:
  1. Because $f(x) = (x - 1)^2(x + 1)^2$ and the right endpoint $1$ belongs to the half-open
     interval $(-2, 1]$, the distinct real roots of $f$ in $(-2, 1]$ are $\{-1, 1\}$, so
     $N_f(-2, 1] = 2$. On the interval $(-2, 0]$ matching the computed values $V_f(-2) = 2$ and
     $V_f(0) = 1$, $-1$ is indeed the unique root ($N_f(-2, 0] = 1 = V_f(-2) - V_f(0)$).
  2. Under the paper's definition $\sigma(s) := (\sigma(s_0), \ldots, \sigma(s_d))$
     (`main.tex:172-173`), the 5-term sign vectors retain the two trailing zeros:
     $\sigma(P_f(-2)) = (1, -1, 1, 0, 0)$ and $\sigma(P_f(0)) = (1, 0, -1, 0, 0)$.
- **Disproof & Repair**:
  - Disproved under standard Lean axioms in
    `Papers.arxiv_2208_07904.disproof_example_bad_literal` (`SturmTheorem.lean`).
  - Repaired in `Papers.arxiv_2208_07904.example_bad_signs_and_variations`,
    `Papers.arxiv_2208_07904.example_bad_root_count`, and
    `Papers.arxiv_2208_07904.example_bad_intended_interval_root_count` (`SturmTheorem.lean`).

### 2. Example 1.3 (`main.tex:215-216`): Root Set Typo $\{2, 3\}$ for $x^3 - 5x^2 + 7x - 3$

- **Paper statement**: States that for $f(x_1) := x_1^3 - 5x_1^2 + 7x_1 - 3$, *"the roots of
  $f(x_1)$ are precisely $\{2, 3\}$, with $2$ a multiple root and $1$ a simple root."*
- **Discrepancy**: $x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$, so $f(2) = -1 \neq 0$ and the real
  roots of $f$ are $\{1, 3\}$, with $1$ a multiple root and $3$ a simple root (as reflected in
  `main.tex:221-225`, where $V_f(1) = 0$, $V_f(2) = 1$, $V_f(3) = 0$, and $(1, 3]$ contains a
  root).
- **Disproof & Repair**:
  - Disproved under standard Lean axioms in
    `Papers.arxiv_2208_07904.disproof_example_cubic_roots_literal` (`SturmTheorem.lean`).
  - Repaired in `Papers.arxiv_2208_07904.example_cubic_roots` and
    `Papers.arxiv_2208_07904.example_cubic_variations_and_endpoints` (`SturmTheorem.lean`).

### 3. Lemma 1.4(2) (`main.tex:251-253`, `318-319`, `346-352`): Common-Divisor Identity

- **Paper statement**: States that if $g \in \mathbb{R}[x_1]$ divides both $p_0 = f$ and
  $p_1 = f'$ (for $f$ of positive degree), then $P_f = \frac{1}{g} P_{f/g}$ (`main.tex:251-253`),
  and in the proof of Theorem 1.2 (`main.tex:318-319`) asserts
  $\sigma(P_f(c) g(c)) = \sigma(P_{f/g}(c))$ and $\sigma(P_f(c)) = \sigma(g(c)) \sigma(P_{f/g}(c))$
  for all $c \in \mathbb{R}$.
- **Discrepancies**:
  1. Multiplying rather than dividing by $g$ would give $P_f = g \cdot P_{f/g}$ rather than
     $\frac{1}{g} P_{f/g}$ (since $g$ divides $p_0 = f$, so $g \cdot p_0 = g^2 (f/g) \neq f/g$
     when $\deg g \ge 1$).
  2. Even with $g$ in the numerator, dividing $(p_0, p_1) = (f, f')$ by $g$ yields the signed
     remainder sequence starting from $(f/g, f'/g)$, not $P_{f/g}$ starting from
     $(f/g, (f/g)')$, because $f'/g = (f/g)' + (g'/g)(f/g) \neq (f/g)'$ whenever $\deg g \ge 1$.
     For $f(x) = x^3 - 5x^2 + 7x - 3 = (x - 1)^2(x - 3)$ and $g(x) = x - 1$,
     $p_1(x) = f'(x) = (x - 1)(3x - 7)$ whereas $g(x)(f/g)'(x) = (x - 1)(2x - 4)$; at
     $c = 21/10$, $g(c) = 11/10 > 0$ yet $\sigma(p_1(c)) = -1 \neq +1 = \sigma(g(c)) \sigma((f/g)'(c))$.
- **Disproof & Repair**:
  - Disproved (refuting $g \cdot P_f = P_{f/g}$, $P_f = g \cdot P_{f/g}$, and the sign-vector
    identity at $c = 21/10$ under all standing and local hypotheses of Lemma 1.4(2)) under
    standard Lean axioms in
    `Papers.arxiv_2208_07904.counterexample_lemma_common_multiple_literal` (`SturmTheorem.lean`).
  - Repaired in `Papers.arxiv_2208_07904.sturmSeq_stability_common_factor` and
    `Papers.arxiv_2208_07904.sturmVariations_eq_sturmSeq_div_of_eval_ne_zero` (`KeyLemma.lean`),
    which establish
    `Polynomial.sturmSeq f f' = (Polynomial.sturmSeq (f / g) (f' / g)).map (g * ·)` and
    $V_f(c) = \mathrm{signVariationsAt}(\mathrm{sturmSeq}(f/g, f'/g), c)$ for $g(c) \neq 0$;
    Theorem 1.2 (`refined_sturm_theorem_halfOpen` / `refined_sturm_theorem`) is proved cleanly
    without relying on the broken $P_{f/g}$ identity.
