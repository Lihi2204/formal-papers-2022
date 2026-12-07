# New Binomial Fibonacci Sums (`arXiv:2210.12159v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all sections, lemmas, theorems, corollaries, and introductory preview identities of Kunle Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`).

## Source & Attribution

- **Title**: *New binomial Fibonacci sums*
- **Author(s)**: Kunle Adegoke, Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2022 Kunle Adegoke, Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12159 (`arXiv:2210.12159`, version `arXiv:2210.12159v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical result in Sections 1–8 of `main.tex` (`arXiv:2210.12159v1`) is formalized inside `namespace Papers.arxiv_2210_12159` (exported via `Papers/arxiv_2210_12159.lean`) and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

## Canonical Mathematical Carriers

- **Fibonacci and Lucas sequences on $\mathbb{Z}$**: Mathlib's two-sided Fibonacci sequence `Int.fib` (`F_j`) and the companion two-sided Lucas sequence `Int.lucas` (`L_j`) from `PaperLib.Data.Int.Lucas`, together with `Real.coe_intFib_eq`, `Real.coe_intLucas_eq`, and the Hoggatt and Vajda identities in `PaperLib.Data.Int.LucasBinet`.
- **Golden ratio and trigonometric analysis**: Mathlib's `Real.goldenRatio` (`φ`), `Real.goldenConj` (`ψ`), `Nat.choose`, `Ring.choose`, `Complex`, `Real.cos`, `Real.sin`, and `Real.arctan`.

## Module Map

| Module | Paper Coverage (`main.tex`) | Description |
| :--- | :--- | :--- |
| `Papers/arxiv_2210_12159.lean` | Umbrella | Re-exports all eleven modules of `Papers.arxiv_2210_12159`. |
| `Papers/arxiv_2210_12159/Preliminaries.lean` | Sections 1–2 (lines 82–227) | Quotient Binet formula, Adegoke's finite/series weighted power sums over $\mathbb{R}$ and $\mathbb{C}$, same-parity Vajda identities, golden-ratio power shifts, 30 low-degree $\varphi/\psi/\sqrt{5}$ evaluations, and ring binomial bisection. |
| `Papers/arxiv_2210_12159/PartOne.lean` | Section 3, Part 1 (lines 232–365) | Two-variable even-index binomial sums (Lemma 7) and $4k + s$, $2k + s$, and $6k + s$ specializations and corollaries. |
| `Papers/arxiv_2210_12159/PartOneScaled.lean` | Section 3, Part 2 (lines 366–458) & Preview 4 | Even-index binomial sums weighted by $5^k$, $5^{-k}$, $4^k$, $2^{n-2k+1}$, $4^{-k}$, $9^{-k}$, and $9^k$. |
| `Papers/arxiv_2210_12159/PartTwo.lean` | Section 4, Part 1 (lines 462–549) & Previews 1–2 | Two-variable odd-index binomial sums (Lemma 8) and unweighted $2k + s$ and $6k + s$ specializations and corollaries. |
| `Papers/arxiv_2210_12159/PartTwoScaled.lean` | Section 4, Part 2 (lines 550–602) | Odd-index binomial sums weighted by $4^k$, $4^{-k}$, $9^{-k}$, and $9^k$. |
| `Papers/arxiv_2210_12159/PartThree.lean` | Section 5, Part 1 (lines 606–656) | Alternating two-variable even- and odd-index binomial Fibonacci and Lucas cosine/sine identities (Lemma 9). |
| `Papers/arxiv_2210_12159/PartThreeParity.lean` | Section 5, Part 2 (lines 659–707) & Preview 5 | Arctangent reflection laws for $\varphi^r$ and $\psi^r$ (Lemma 10) and parity-split alternating even-binomial sums. |
| `Papers/arxiv_2210_12159/Quadratic.lean` | Section 6, Part 1 (lines 712–799) | Scalar even-binomial cosine sums (Lemma 12), unweighted $k + r$ quadratic sums, and $4^k$-weighted quadratic sums. |
| `Papers/arxiv_2210_12159/QuadraticHigher.lean` | Section 6, Part 2 (lines 800–881) & Preview 3 | Step-$2j$ quadratic sums, unweighted step-$3$ quadratic sums and odd-$n$ corollary, and $5^k$-weighted step-$3$ quadratic sums. |
| `Papers/arxiv_2210_12159/Cubic.lean` | Section 7 (lines 885–936) | Cubic Fibonacci–Lucas product linearizations (Lemma 13) and cubic even-binomial summation identities. |
| `Papers/arxiv_2210_12159/Quartic.lean` | Section 8 (lines 942–1033) | Quartic Fibonacci–Lucas product linearizations (Lemma 14) and quartic even-binomial summation identities. |

## Formalization Notes

- **Paper**: Kunle Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums*, `arXiv:2210.12159v1` (`arXiv:2210.12159`, math.CO, 2022)
- **Compiled source**: `main.tex`

During the Lean 4 formalization, eight minor typographical or boundary discrepancies in the compiled preprint `arXiv:2210.12159v1` were identified. In each case, the intended mathematical identity follows directly from the authors' proof and is proved in `namespace Papers.arxiv_2210_12159` alongside a compiling counterexample witnessing that the unedited printed statement does not hold at the indicated parameter values.

---

### 1. Section 1, Third Introductory Preview Display (`main.tex`, line 113)

- **Printed display**: Lists
  $$\sum_{k = 0}^n \binom{2n}{2k} F_{3k + r} F_{3k + s} = 2^{2n - 1} F_n F_{3n + r + s}$$
  without recording a parity condition on $n$ (whereas Corollary 29 in Section 6 explicitly assumes that $n$ is a positive odd integer).
- **Counterexample (`Papers.arxiv_2210_12159.QuadraticHigher`)**: At $n = 2$, $r = 0$, $s = 0$ ($n > 0$, $n$ even), the left-hand side equals $88$ while the right-hand side equals $64$ (`sum_two_mul_choose_two_mul_fib_three_mul_add_even_counterexample`).
- **Repaired statement**: Proved for all odd $n \in \mathbb{N}$ and $r, s \in \mathbb{Z}$ as `sum_two_mul_choose_two_mul_fib_three_mul_add_of_odd`.

### 2. Section 2, Lemma 4, Second Identity of Eq. (9)

- **Printed display**: Prints $(-1)^q - \beta^{2q} = \sqrt{5}\,\beta^q$, omitting the factor $F_q$ on the right-hand side.
- **Counterexample (`Papers.arxiv_2210_12159.Preliminaries`)**: At $q = 3$, $(-1)^3 - \psi^6 \neq \sqrt{5}\,\psi^3$ since $F_3 = 2 \neq 1$ (`neg_one_zpow_sub_goldenConj_two_mul_printed_counterexample`).
- **Repaired statement**: $(-1)^q - \psi^{2q} = \sqrt{5}\,\psi^q F_q$ for all $q \in \mathbb{Z}$ (`neg_one_zpow_sub_goldenConj_two_mul`).

### 3. Section 3, Theorem 1, Eqs. (23)–(24)

- **Printed display**: Stated for all non-negative integers $n$, including $n = 0$ on the two odd-length ($2n - 1$) sums $\sum_{k=0}^{n-1} \binom{2n-1}{2k} F_{j(4k+s)}$ and $\sum_{k=0}^{n-1} \binom{2n-1}{2k} L_{j(4k+s)}$.
- **Counterexample (`Papers.arxiv_2210_12159.PartOne`)**: At $n = 0$, the empty sum on the left-hand side vanishes, whereas evaluating the right-hand side over $\mathbb{R}$ with integer powers gives $2/5 \neq 0$ at $j = 1, s = 1$ (`two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib_zero_counterexample`) and $2 \neq 0$ at $j = 1, s = 0$ (`two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas_zero_counterexample`).
- **Repaired statement**: Both identities hold for all $0 < n$ and $s, j \in \mathbb{Z}$ (`two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intFib` and `two_mul_sum_two_mul_sub_one_choose_two_mul_four_mul_intLucas`).

### 4. Section 3, Theorem 10, Eqs. (33)–(34)

- **Printed display**: Stated for all non-negative integers $n$, obtained in the proof by substituting $2n - 1$ for a non-negative integer exponent in Eqs. (35)–(36).
- **Counterexample (`Papers.arxiv_2210_12159.PartOneScaled`)**: At $n = 0, s = 1$, using the generalized binomial coefficient $\binom{2n - 1}{2k} = \binom{-1}{0} = 1$ (`Ring.choose`), the left-hand side of Eq. (33) equals $8$ while the right-hand side equals $0$ (`eight_mul_sum_odd_choose_two_mul_div_five_pow_intFib_zero_counterexample`), and the left-hand side of Eq. (34) equals $2$ while the right-hand side equals $-5/2$ (`two_mul_sum_odd_choose_two_mul_div_five_pow_intLucas_zero_counterexample`).
- **Repaired statement**: Both identities hold for all $0 < n$ and $s \in \mathbb{Z}$ (`eight_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intFib_six_mul_add` and `two_mul_sum_two_mul_sub_one_choose_two_mul_div_five_pow_intLucas_six_mul_add`).

### 5. Section 4, Theorem 23

- **Printed display**: For $\sum_{k=1}^{\lceil n/2 \rceil} \binom{n}{2k-1} 9^k F_{6k+s}$ and its Lucas counterpart, prints the right-hand prefactor $2^{n-1}$. In the proof, substituting $x = j = 1$ and $z = r = 3$ into Lemma 8 (Eqs. (39)–(40)) produces $z^{2k-1} = 3^{2k-1} = 9^k / 3$, so multiplying by $3$ to match $9^k$ multiplies the right-hand side by $3$.
- **Counterexample (`Papers.arxiv_2210_12159.PartTwoScaled`)**: At $n = 1, s = 0$, the printed Fibonacci equation gives $72 \neq 24$ (`sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add_printed_counterexample`) and the printed Lucas equation gives $162 \neq 54$ (`sum_choose_two_mul_sub_one_nine_pow_intLucas_six_mul_add_printed_counterexample`).
- **Repaired statement**: Proved with right-hand prefactor $3 \cdot 2^{(n : \mathbb{Z}) - 1}$ for all $n \in \mathbb{N}$ and $s \in \mathbb{Z}$ (`sum_choose_two_mul_sub_one_nine_pow_mul_intFib_six_mul_add` and `sum_choose_two_mul_sub_one_nine_pow_mul_intLucas_six_mul_add`).

### 6. Section 5, Lemma 9 (Eqs. (43)–(44) and Unnumbered Odd-Binomial Displays)

- **Printed display**:
  1. The two unnumbered odd-binomial sine displays print prefactors $\alpha^{js}$ and $\beta^{js}$, whereas the proof uses $h(z) = z^{s+r}\sqrt{(x^2 + z^{2r})^n}\sin(n\arctan(z^r/x))$, whose evaluations at $\alpha^j z$ and $\beta^j z$ carry prefactors $\alpha^{j(r+s)}$ and $\beta^{j(r+s)}$.
  2. The statement does not record the positivity condition $x > 0$ required for $\arctan(y/x)$ to equal the principal polar angle of $x + i y$ in $(x + i y)^n$.
- **Counterexamples (`Papers.arxiv_2210_12159.PartThree`)**:
  1. At $j = r = s = n = x = z = 1$ ($x > 0$), the unedited $\alpha^{js}$ / $\beta^{js}$ sine displays evaluate to $\sqrt{5} \neq 2\sqrt{5}$ and $3 \neq 4$ (`sqrt_five_mul_sum_alt_choose_odd_intFib_printed_counterexample` and `sum_alt_choose_odd_intLucas_printed_counterexample`).
  2. At $x = -1$, all four identities fail (`sqrt_five_mul_sum_alt_choose_two_mul_intFib_neg_x_counterexample`, `sum_alt_choose_two_mul_intLucas_neg_x_counterexample`, `sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib_neg_x_counterexample`, and `sum_alt_choose_two_mul_sub_one_intLucas_neg_x_counterexample`).
- **Repaired statement**: Proved for all $0 < x$, $z \in \mathbb{R}$, $n \in \mathbb{N}$, and $j, r, s \in \mathbb{Z}$, with prefactors $\varphi^{j(r+s)}$ and $\psi^{j(r+s)}$ on the two sine identities (`sqrt_five_mul_sum_alt_choose_two_mul_intFib`, `sum_alt_choose_two_mul_intLucas`, `sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib`, and `sum_alt_choose_two_mul_sub_one_intLucas`).

### 7. Section 6, Theorem 26, Fourth Display

- **Printed display**: Prints $\binom{2n - 1}{2k + 1}$ instead of $\binom{2n - 1}{2k}$ in $2 \sum_{k=0}^{n-1} \binom{2n-1}{2k} 4^k L_{k+r} F_{k+s}$.
- **Counterexample (`Papers.arxiv_2210_12159.Quadratic`)**: At $n = 2, r = 0, s = 0$ ($n > 0$), the left-hand side with $\binom{2n - 1}{2k + 1}$ equals $8$ whereas the right-hand side equals $24$ (`two_mul_sum_odd_choose_odd_four_pow_lucas_mul_fib_printed_counterexample`).
- **Repaired statement**: Proved with $\binom{2n - 1}{2k}$ for all $0 < n$ and $r, s \in \mathbb{Z}$ as `two_mul_sum_two_mul_sub_one_choose_two_mul_four_pow_lucas_mul_fib`.

### 8. Section 6, Theorem 30, Eq. (62)

- **Printed display**: Both the theorem statement and the displayed proof step write $5^{k - 1}$ on the left-hand side when multiplying $5 F_{3k+r} F_{3k+s} = L_{6k+r+s} - (-1)^{k+s} L_{r-s}$ (Eq. (61)) by $\binom{n}{2k} 5^k$, which yields $5 \cdot 5^k = 5^{k + 1}$.
- **Counterexample (`Papers.arxiv_2210_12159.QuadraticHigher`)**: At $n = 2, r = 0, s = 0$ ($n > 0$), the printed left-hand side with $5^{k - 1}$ equals $4$ while the right-hand side equals $100$ (`sum_choose_two_mul_five_zpow_pred_fib_three_mul_add_printed_counterexample`).
- **Repaired statement**: Proved with weight $5^{k + 1}$ for all $n \in \mathbb{N}$ and $r, s \in \mathbb{Z}$ as `sum_choose_two_mul_five_pow_succ_fib_three_mul_add`.
