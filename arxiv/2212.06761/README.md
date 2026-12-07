# Some Notes on a Fibonacci–Lucas Identity (`arXiv:2212.06761v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Some notes on a Fibonacci–Lucas identity** by Kunle Adegoke, Robert
Frontczak, and Taras Goy (`arXiv:2212.06761v2`).

## Source & Attribution

- **Title**: *Some notes on a Fibonacci–Lucas identity*
- **Authors**: Kunle Adegoke, Robert Frontczak, and Taras Goy
- **Copyright**: Copyright © 2022 Kunle Adegoke, Robert Frontczak, and Taras Goy, retained under the
  Creative Commons Attribution 4.0 International License.
- **Source**: https://arxiv.org/abs/2212.06761 (`arXiv:2212.06761v2`, submitted 2022-12-12,
  revised 2023-12-09, `math.CO`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal text at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2212_06761/`,
  `Papers/arxiv_2212_06761.lean`, and `README.md` are an AI-generated Lean 4 formalization adapted
  from `arXiv:2212.06761v2`, translating the paper's definitions, summation identities, and proofs
  into formal Lean 4 code (including one constant-term typographical repair documented under
  `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

All five sections of `arXiv:2212.06761v2` are formalized inside `namespace Papers.arxiv_2212_06761`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
external pillar assumptions:

- **Two-sided summation conventions**: Because the paper indexes sums $\sum_{k=j}^n$ by arbitrary
  integers $j, n \in \mathbb{Z}$, every two-sided summation identity is proved in both standard
  closed-interval form (`Finset.Icc j n` for $j - 1 \le n$, plus `Finset.range` where natural) and
  Karr's two-sided oriented integer sum form (`Int.orientedSum j n` for arbitrary
  $j, n \in \mathbb{Z}$, with routine nonzero-base guards whenever negative integer exponents
  occur). Non-negative-index Section 4 identities (Lemma  and its Corollary)
  are proved directly for all $n \in \mathbb{N}$.
- **Canonical carriers**: Generalized Lucas sequences $u_k(y, z)$ and $v_k(y, z)$ are modeled via
  `LinearRecurrence.lucasUZ` and `LinearRecurrence.lucasVZ`; two-sided Fibonacci and Lucas
  polynomials via `Polynomial.fibonacciPolyZ` and `Polynomial.lucasPolyZ`; integer Fibonacci, Lucas,
  Pell, Pell–Lucas, Jacobsthal, and Jacobsthal–Lucas sequences via `Int.fib`, `Int.lucas`,
  `Int.pell`, `Int.pellLucas`, `Nat.jacobsthal`, and `Nat.jacobsthalLucas`; and two-sided Chebyshev
  polynomials via Mathlib's `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U`.

## Formalization Notes

### Constant Term in the Disconnected Lucas Polynomial Sum (Section 3, `main.tex` line 307)

- **Source location (`arXiv:2212.06761v2`)**: Section 3 (*Discussion*), `main.tex` lines 306–308
  (second unnumbered displayed equation immediately following Proposition 1).
- **Printed statement**:
  $$\sum_{k=0}^n x^k \bigl(x L_{k+1}(y) - L_k(y)\bigr) = x^{n+1} L_{n+1}(y) - x y.$$
- **Discrepancy**: Each summand rewrites as the forward difference
  $x^{k+1} L_{k+1}(y) - x^k L_k(y)$, so telescoping from $k = 0$ to $n$ subtracts the boundary
  term $x^0 L_0(y) = 2$ rather than $x^1 L_1(y) = x y$. Equivalently, dividing Proposition 1's
  second identity (`\eqref{main_Luc1}`)
  $$\sum_{k=0}^n x^k \bigl((y^2 + 4) F_k(y) + (x y - 2) L_{k+1}(y)\bigr) = y\bigl(x^{n+1} L_{n+1}(y) - 2\bigr)$$
  by $y$ (using $(y^2 + 4) F_k(y) - 2 L_{k+1}(y) = -y L_k(y)$) gives $-2$ rather than $-x y$ on
  the right-hand side. The printed equation therefore differs from the true sum whenever
  $x y \neq 2$. For instance, at $x = 3$, $y = 2$, and $n = 1$ (with $L_0(2) = 2$, $L_1(2) = 2$,
  $L_2(2) = 6$), the left-hand side evaluates to $(3 \cdot 2 - 2) + 3(3 \cdot 6 - 2) = 52$,
  whereas $x^{n+1} L_{n+1}(y) - x y = 9 \cdot 6 - 6 = 48$.
- **Lean counterexample and sharp characterization**:
  - `Papers.arxiv_2212_06761.lucasPoly_disconnected_printed_counterexample`
    (`Papers/arxiv_2212_06761/PolynomialSpecializations.lean`): verifies the concrete inequality at
    $x = 3$, $y = 2$, $n = 1$ on `Polynomial.lucasPolyZ ℂ`.
  - `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected_ne_printed`: proves that the printed
    right-hand side differs from the sum for all $x, y \in \mathbb{C}$ with $x y \neq 2$ and all
    integers $n \ge -1$.
- **Repaired statement**:
  $$\sum_{k=0}^n x^k \bigl(x L_{k+1}(y) - L_k(y)\bigr) = x^{n+1} L_{n+1}(y) - 2,$$
  formalized as `Papers.arxiv_2212_06761.sum_Icc_lucasPoly_disconnected` (closed-interval form,
  $-1 \le n$) and `Papers.arxiv_2212_06761.orientedSum_lucasPoly_disconnected` (two-sided
  oriented-sum form, $x \neq 0$, $n \in \mathbb{Z}$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.06761v2`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Foundational two-sided sums & Lucas sequences | `PaperLib/Algebra/LinearRecurrence/TwoSidedLucas.lean` | `Int.orientedSum`, two-sided telescoping, `LinearRecurrence.lucasUZ`, `LinearRecurrence.lucasVZ`, Binet, index-multiplication, and twist laws |
| Foundational Lucas polynomials & companion sequences | `PaperLib/NumberTheory/FibonacciPolynomial/Lucas.lean` | `Polynomial.lucasPoly`, `Polynomial.fibonacciPolyZ`, `Polynomial.lucasPolyZ`, `Int.lucas`, `Nat.pell` / `Int.pell`, `Nat.pellLucas` / `Int.pellLucas`, `Nat.jacobsthal`, `Nat.jacobsthalLucas` |
| Section 1 (*Motivation*), Section 2 (*Additional polynomial generalizations*), and Section 5 (*Conclusion*) | `Papers/arxiv_2212_06761/LucasGeneralizations.lean` | Reflection & Binet formulas, Edgar–Bhatnagar identity, Bhatnagar alternating identity, telescoping lemmas, main weighted and alternating generalized Lucas summation theorems, and Jacobsthal / Jacobsthal–Lucas sums |
| Section 3 (*Discussion*, lines 274–394) | `Papers/arxiv_2212_06761/PolynomialSpecializations.lean` | Two-sided polynomial bridges, Proposition 1, disconnected sums and line 307 repair, specializations at `y = 1, 2, 4` and cleared-denominator `x = 2 / y`, and even-indexed polynomial and numerical identities (–) |
| Section 3 (*Discussion*, lines 395–459) | `Papers/arxiv_2212_06761/DecimatedAlternatingSums.lean` | `m`-step decimated sums, `(-1)^(n-k)` alternating polynomial sums, alternating Fibonacci/Lucas/Pell/Pell–Lucas corollaries, and parity-split `m`-step sums (–) |
| Section 4 (*Extension to Chebyshev polynomials*) | `Papers/arxiv_2212_06761/ChebyshevIdentities.lean` | Negative-subscript recurrences, step lemmas, weighted Chebyshev summation theorem, quadratic-argument evaluation lemma, and alternating even/odd-index Chebyshev corollary |
| Paper umbrella | `Papers/arxiv_2212_06761.lean` | Public re-export of all four paper modules |
