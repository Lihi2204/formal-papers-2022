# Formalization of `arXiv:2211.13215v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the two compiled statements in Milo Moses, *Partial Liouville sums over divisors* (`arXiv:2211.13215v2`, `Partial-Liouville-Sums.tex`) where the printed statement differs from the identity or equivalence used in the proof of Theorem 1.1, together with compiling Lean 4 counterexamples and amended statements in [`Errata.lean`](Papers/arxiv_2211_13215/Errata.lean).

### 1. Spurious Outer $x^{-1}$ Factor in Lemma 2.1

- **Source location**: `Partial-Liouville-Sums.tex`, Lemma 2.1.
- **Printed statement**: With $f_x(q) = \frac{q}{x} \sum_{n < x/q} a_{qn,x}$, $g_x(q) = \sum_{d \mid q} \mu(q/d) f_x(d)$, and $S_x(b/q) = x^{-1} \sum_{n < x} a_{n,x} e^{2\pi i n b / q}$, Lemma 2.1 prints
  $$g_x(q) = x^{-1} \sideset{}{^*}\sum_{b \bmod q} S_x(b/q).$$
- **Note**: Because $S_x(b/q)$ already carries the factor $x^{-1}$, the outer $x^{-1}$ on the right-hand side is spurious (in the proof, $x^{-1} \sum_{d \mid q} \sum^*_{b \bmod d} S_x(b/d)$ would carry $x^{-2}$, whereas the next line writes $x^{-1}$). The same normalization slip recurs in the proof of Corollary 2.1 (`Partial-Liouville-Sums.tex`): it writes $\limsup_{x \to \infty} x^{-2} \sum_{q < Q} \sum^*_{b \bmod q} |S_x(b/q)|^2$ (for example, when $a_{n,x} = 1$, the left-hand side is at least $|g(1)|^2/\varphi(1) = 1$ while the right-hand side tends to $0$), and prints $\frac{x + Q}{x^2}$ in place of $\frac{x + Q^2}{x^2}$ when invoking the Farey large sieve (which leaves the fixed-$Q$ limit superior as $x \to \infty$ unchanged).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2211_13215.lemma_printed_counterexample` and `not_lemma_printed`: at $x = 2$, $q = 1$, with $|a_{n,y}| \le 1$ ($a_{1,y} = 1$ and $0$ otherwise), $g_2(1) = 1/2 \ne 1/4 = 2^{-1} S_2(0/1)$.
  - `Papers.arxiv_2211_13215.lemma_printed_asymptotic_counterexample`: for the constant sequence $a_{n,x} = 1$ and $q = 1$, $g_x(1) \to 1$ whereas $x^{-1} S_x(0/1) \to 0$ as $x \to \infty$.
- **Amended statements in Lean**:
  - `moebiusAvgSumFromZero_eq_sum_coprime`, `moebiusAvgSumFromZero_eq_sum_Icc_coprime`, `moebiusAvgSumFromZero_eq_sum_units`, and `moebiusAvgSum_eq_sum_Icc_coprime` prove the exact identity
    $$g_x(q) = \sideset{}{^*}\sum_{b \bmod q} S_x(b/q).$$
  - `sum_Icc_norm_sq_moebiusAvgSumFromZero_div_totient_le` in [`LargeSieveStep.lean`](Papers/arxiv_2211_13215/LargeSieveStep.lean) proves the corrected finite-$x$ bound with $(Q^2 + \pi \lceil x \rceil_+)/x^2$ directly from Cauchy–Schwarz and `LargeSieve.farey_large_sieve`.

### 2. Summation Cutoff $n < x$ vs $n < x/q$ in Proposition 1

- **Source location**: `Partial-Liouville-Sums.tex`, Proposition 1.
- **Printed statement**: For a general $x$-dependent sequence $(a_{n,x})_{n \ge 1}$ (standing assumption $\limsup_{x \to \infty} x^{-1} \sum_{n < x} |a_{n,x}|^2 < \infty$), Proposition 1 states that $\lim_{x \to \infty} x^{-1} \sum_{n < x} a_{n,x} L(n, z)$ exists for all $z$ if and only if $\lim_{x \to \infty} x^{-1} \sum_{n < x} a_{qn,x}$ exists for all integers $q \ge 1$.
- **Note**: In the proof, the sum exchange produces $\sum_{n < x/d} a_{dn,x}$, not $\sum_{n < x} a_{dn,x}$. When $a_{n,x}$ is allowed to depend on $x$, values $a_{qn,x}$ with $x/q \le n < x$ enter the printed right-hand condition even though $L(n, z)$ only samples $a_{m,x}$ on $1 \le m < x$. Consequently, both directions of the printed equivalence fail even under the uniform bound $|a_{n,x}| \le 1$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2211_13215.proposition_forward_counterexample`: taking $a_{n,x} = \mathbf{1}_{n \ge x} (-1)^{\lfloor x \rfloor_+}$ gives $|a_{n,x}| \le 1$, $\sum_{1 \le n < x} a_{n,x} L(n, z) = 0$ identically, yet $x^{-1} \sum_{1 \le n < x} a_{2n,x}$ oscillates between $1/2$ and $-1/2$ as $x \to \infty$.
  - `Papers.arxiv_2211_13215.proposition_backward_counterexample`: taking $a_{n,x} = (-1)^{\lfloor x \rfloor_+ + n}$ on $[1, x)$, $-(-1)^{\lfloor x \rfloor_+ + n}$ on $[x, 2x)$, and $0$ for $n \ge 2x$ gives $|a_{n,x}| \le 1$ and $x^{-1} \sum_{1 \le n < x} a_{qn,x} \to 0$ for every $q \ge 1$, yet $x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, 3)$ oscillates between $-1/2$ and $1/2$.
  - `Papers.arxiv_2211_13215.not_proposition_printed`: combines both refutations under the standing $\limsup < \infty$ hypothesis.
- **Amended statements in Lean**:
  - `exists_tendsto_mul_liouvillePartialSum_iff`: proves the exact equivalence for general $(a_{n,x})_{n \ge 1}$ using the cutoff $1 \le n < x/q$ on the right-hand side.
  - `exists_tendsto_mul_liouvillePartialSum_iff_of_indep`: proves the printed $1 \le n < x$ equivalence verbatim when $a_{n,x} = a_n$ is independent of $x$ (via rescaling $x \mapsto x/q$).
  - `tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum`: extracts the limits of $f_x(d)$ from the convergence of $x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, z)$, which is all that Theorem 1.1 requires.

## Source & Attribution

- **Title**: *Partial Liouville sums over divisors*
- **Author(s)**: Milo Moses
- **Copyright**: Copyright © 2022 Milo Moses (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13215 (`arXiv:2211.13215v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable results in `Partial-Liouville-Sums.tex`—Theorem 1.1, Proposition 1 (repaired for $x$-dependent sequences and verbatim for $x$-independent sequences), Lemma 2.1 (repaired without the spurious outer $x^{-1}$ factor), and Corollary 2.1—are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Neither external axiomatized pillars nor unproven conjectures are assumed; both the Farey rational large sieve inequality (`LargeSieve.farey_large_sieve`) and the Prime Number Theorem bound for $\sum_{1 \le d < y} \lambda(d)/d$ (`ArithmeticFunction.exists_abs_sum_Ico_liouville_div_le_div_log`) are proved from first principles in the imported library modules.

Two printed statements in `Partial-Liouville-Sums.tex` (Lemma 2.1 and Proposition 1) exhibit minor statement discrepancies under $x$-dependent weights $a_{n,x}$ or normalization factors; their compiling bounded counterexamples and amended forms are documented in `## Formalization Notes` and proved in [`Errata.lean`](Papers/arxiv_2211_13215/Errata.lean).

## Module Overview

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 ($M(n,z)$, $L(n,z)$), §2 notation ($f_x$, $g_x$, $S_x$), sum exchange | [`Defs.lean`](Papers/arxiv_2211_13215/Defs.lean) | `moebiusPartialSum`, `liouvillePartialSum`, `liouvillePartialSum_three`, `expAvgSumFromZero`, `expAvgSum`, `avgMultipleSumFromZero`, `avgMultipleSum`, `moebiusAvgSumFromZero`, `moebiusAvgSum`, `avgMultipleSum_eq_sum_divisors_moebiusAvgSum`, `limsup_ereal_lt_top_iff_eventually_le`, `inv_mul_sum_Ico_mul_liouvillePartialSum_eq` |
| §2 Lemma 2.1 & Proposition 1 | [`Errata.lean`](Papers/arxiv_2211_13215/Errata.lean) | `lemma_printed_counterexample`, `not_lemma_printed`, `lemma_printed_asymptotic_counterexample`, `moebiusAvgSumFromZero_eq_sum_coprime`, `moebiusAvgSumFromZero_eq_sum_Icc_coprime`, `moebiusAvgSumFromZero_eq_sum_units`, `moebiusAvgSum_eq_sum_Icc_coprime`, `proposition_forward_counterexample`, `proposition_backward_counterexample`, `not_proposition_printed`, `tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum`, `exists_tendsto_mul_liouvillePartialSum_iff`, `exists_tendsto_mul_liouvillePartialSum_iff_of_indep` |
| §2 Corollary 2.1 | [`LargeSieveStep.lean`](Papers/arxiv_2211_13215/LargeSieveStep.lean) | `sum_Icc_norm_sq_moebiusAvgSumFromZero_div_totient_le`, `sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero`, `summable_norm_sq_div_totient_fromZero`, `summable_norm_sq_div_totient`, `tsum_norm_sq_div_totient_le_of_eventually_le` |
| §1–§2 Theorem 1.1 | [`MainTheorem.lean`](Papers/arxiv_2211_13215/MainTheorem.lean) | `tendsto_limit_liouvillePartialSum_atTop_zero`, `exists_limit_and_tendsto_zero_of_exists_limit`, `theorem_witness_alternating_sign` |
| Package root | [`../arxiv-2211.13215.lean`](Papers/arxiv_2211_13215/) | Re-exports `Defs`, `Errata`, `LargeSieveStep`, and `MainTheorem` |
