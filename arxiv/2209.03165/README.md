# Formula for the $n$th $k$-Generalized Fibonacci-like Number (`arXiv:2209.03165v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Alexis B. Gemino, Alexander J. Balsomo, Geneveve M.
Parreño-Lachica, Dave Ryll B. Libre, and Marc Raniel A. Nuñeza, *Formula for the $n$th
$k$-Generalized Fibonacci-like Number* (`arXiv:2209.03165v1`).

## Source & Attribution

- **Title**: *Formula for the $n$th $k$-Generalized Fibonacci-like Number*
- **Author(s)**: John Alexis B. Gemino, Alexander J. Balsomo, Geneveve M. Parreño-Lachica, Dave Ryll B. Libre, Marc Raniel A. Nuñeza
- **Copyright**: Copyright © 2022 John Alexis B. Gemino, Alexander J. Balsomo, Geneveve M. Parreño-Lachica, Dave Ryll B. Libre, Marc Raniel A. Nuñeza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03165 (`arXiv:2209.03165v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate algebraic identities, companion operator and eigenvector expansions
(Equations `(1)`–`(3)`), low-order specializations ($k = 2, 3, 4$, Equations `(4)`–`(6)`),
product identity (Equation `(10)`), Dresden formula equivalence (Equation `(8)`), and the two main
closed-form theorems for $F_n^{(k)}$ (Theorem 1, Equation `(7)`) and $\mathfrak{F}_n^{(k)}$
(Theorem 2, Equation `(22)`) for $k \ge 2$ are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms, built on
canonical `Mathlib` and `PaperLib` carriers (`LinearRecurrence.nBonacciRecurrence`,
`LinearRecurrence.nBonacciCharPoly`, `LinearRecurrence.nBonacci`, `LinearRecurrence.binetSeq`,
`LinearRecurrence.companionMatrix`, `Int.kGenSeq`, `Int.kGenFib`, `Nat.kBonacci`).

## Formalization Notes

Two typographical discrepancies in the compiled LaTeX source (`main.tex`,
`arXiv:2209.03165v1`) are formalized alongside disproofs and repaired statements:

1. **Tetrabonacci Denominator Typography in Equation (6)** (`main.tex:194-205`,
   `arXiv:2209.03165v1`, Section *Results and Discussion*):
   In Equation `(6)`, the $n$-th tetrabonacci number $F_n^{(4)}$ is written as
   $$F_n^{(4)} = \frac{\lambda_1^n}{(\lambda_1 - \lambda_2)(\lambda_1 - \lambda_3)(\lambda_1 - \lambda_4)} + \frac{\lambda_2^n}{(\lambda_2 - \lambda_1)(\lambda_2 - \lambda_3)(\lambda_2 - \lambda_4)} + \frac{\lambda_3^n}{(\lambda_1 - \lambda_2)(\lambda_1 - \lambda_3)(\lambda_1 - \lambda_3)} + \frac{\lambda_4^n}{(\lambda_1 - \lambda_2)(\lambda_1 - \lambda_3)(\lambda_1 - \lambda_3)},$$
   where the third and fourth denominators repeat $(\lambda_1 - \lambda_2)(\lambda_1 - \lambda_3)^2$
   rather than $(\lambda_3 - \lambda_1)(\lambda_3 - \lambda_2)(\lambda_3 - \lambda_4)$ and
   $(\lambda_4 - \lambda_1)(\lambda_4 - \lambda_2)(\lambda_4 - \lambda_3)$. The symmetric
   denominators appear in the summary table immediately below on
   `main.tex:220` and in the general formula of Theorem 1
   (Equation `(7)` on `main.tex:232`).
   - **Disproofs**: `Papers.arxiv_2209_03165.tetrabonacci_printed_eq6_false_for_all_roots` in
     [GeneralizedFibonacci.lean](Papers/arxiv_2209_03165/GeneralizedFibonacci.lean) proves under standard Lean axioms that
     for every ordering $(\lambda_1, \lambda_2, \lambda_3, \lambda_4) \in \mathbb{C}^4$ of the roots
     of $\lambda^4 - \lambda^3 - \lambda^2 - \lambda - 1$, the printed Equation `(6)` fails for
     all $n \ge 4$; `Papers.arxiv_2209_03165.tetrabonacci_printed_eq6_counterexample` exhibits a
     standing-hypothesis non-vacuity and disproof witness over $\mathbb{C}$.
   - **Repaired formalization**: `Papers.arxiv_2209_03165.tetrabonacci_formula` in
     [GeneralizedFibonacci.lean](Papers/arxiv_2209_03165/GeneralizedFibonacci.lean) establishes the corrected formula with
     denominators $(\lambda_m - \lambda_j)$ ($j \neq m$) for all $n \ge 0$, together with all
     downstream results (Theorem 1 / Equation `(7)`, Equation `(8)`, Equation `(10)`, and
     Theorem 2 / Equation `(22)`).

2. **Sign Typography in Background Display of Binet's Formula** (`main.tex:52-55`,
   `arXiv:2209.03165v1`, Section *Introduction*):
   In the unnumbered introductory display for the Fibonacci sequence ($f_0 = 0$, $f_1 = 1$), the
   formula is printed as
   $$f_n = \frac{1}{\sqrt{5}} \left[\left(\frac{1+\sqrt{5}}{2}\right)^n + \left(\frac{1-\sqrt{5}}{2}\right)^n\right]$$
   with a $+$ sign between the two $n$-th powers in place of $-$.
   - **Counterexample**: `Papers.arxiv_2209_03165.fibonacci_binet_printed_counterexample` in
     [GeneralizedFibonacci.lean](Papers/arxiv_2209_03165/GeneralizedFibonacci.lean) verifies over $\mathbb{R}$ that at
     $n = 0$ the printed right-hand side evaluates to $2 / \sqrt{5} \neq 0 = f_0$.
   - **Repaired formalization**: `Papers.arxiv_2209_03165.fibonacci_binet_real` in
     [GeneralizedFibonacci.lean](Papers/arxiv_2209_03165/GeneralizedFibonacci.lean) proves the classical Binet formula with
     $-$ for all $n \ge 0$.

3. **Index Generality & Minor Intermediate Notation Slips** (`main.tex`,
   `arXiv:2209.03165v1`):
   - In Theorems 1 and 2 (Equations `(7)` and `(22)`), the preprint writes $(n \ge k \ge 2)$. Because
     the Lagrange–Vandermonde identities hold for all $n \ge 0$,
     `Papers.arxiv_2209_03165.kGenFib_formula` and `Papers.arxiv_2209_03165.kGenFibLike_formula`
     prove both closed forms for all `n : ℕ` (which strictly implies $n \ge k$), over arbitrary
     characteristic-zero fields in which $P(\lambda)$ splits into linear factors (as well as over
     arbitrary fields given $k$ distinct roots in `kGenFib_formula_of_injective` and
     `kGenFibLike_formula_of_injective`, and unconditionally over $\mathbb{C}$ via
     `exists_nondegenerate_kGenFib_complex` and `exists_nondegenerate_kGenFibLike_complex`).
   - Minor slips in intermediate proof lines (such as writing $P_3$ for $P_1$ on
     `main.tex:379` or $k^2 \lambda_1$ for $k \lambda_1^2$ on
     `main.tex:329`) do not affect the stated equations, which are
     formalized faithfully.

## Module Structure & Source Correspondence

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| [Recurrence.lean](Papers/arxiv_2209_03165/Recurrence.lean) | Abstract, Introduction, Methods (Eqs. (1)–(3)), Eq. (23) | `kGenFibRecurrence`, `kGenFibCharPoly`, `kGenFib`, `kGenFibLike`, `kGenFibLike_self`, `kGenFib_two_eq_nat_fib`, `kGenFib_nat_eq_kBonacci`, `kGenFib_int_eq_int_kGenFib`, `kGenFibShiftOp`, `kGenFibCompanionMatrix`, `kGenFibEigenvec`, `kGenFibShiftOp_pow_init_eq`, `kGenFibShiftOp_pow_apply`, `kGenFibShiftOp_eigenvec` |
| [RootsAndLagrange.lean](Papers/arxiv_2209_03165/RootsAndLagrange.lean) | Results and Discussion (root, Eq. (10), Eq. (27), & Lagrange preliminaries) | `X_sub_one_mul_kGenFibCharPoly`, `root_eq_sum_inv_pow`, `injective_of_kGenFibCharPoly_eq_prod`, `kGenFibCharPoly_eq_prod_iff`, `exists_injective_roots_kGenFibCharPoly_complex`, `exists_roots_kGenFibCharPoly_complex`, `kGenFibCharPoly_product_identity`, `inv_prod_sub_eq_nBonacciBinetCoeff`, `sum_pow_div_prod_sub_eq_zero_of_lt`, `sum_pow_div_prod_sub_eq_one`, `fibLikeWeightPoly`, `sum_X_pow_mul_fibLikeWeightPoly_div_prod_sub`, `linearIndependent_kGenFibEigenvec`, `basis_kGenFibEigenvec`, `quartic_root_eq_of_deriv_eq` |
| [GeneralizedFibonacci.lean](Papers/arxiv_2209_03165/GeneralizedFibonacci.lean) | Abstract, Introduction, Methods (Eqs. (2)–(3)), Results and Discussion (Eqs. (4)–(10), Theorem 1) | `fibonacci_formula`, `tribonacci_formula`, `tetrabonacci_formula`, `tetrabonacci_printed_eq6_false_for_all_roots`, `tetrabonacci_printed_eq6_counterexample`, `kGenFib_formula_of_injective`, `kGenFib_formula`, `kGenFib_formula_complex`, `kGenFib_product_identity`, `kGenFib_eq_dresden_formula`, `kGenFib_eq_nBonacciBinetCoeff_sum`, `kGenFibInit_eq_sum_eigenvec`, `kGenFibWindow_eq_sum_eigenvec`, `kGenFibTuple_eq_sum_eigenvec`, `fibonacci_shiftOp_pow_eq_sum_eigenvec_real`, `exists_nondegenerate_kGenFib_complex`, `fibonacci_binet_real`, `fibonacci_binet_printed_counterexample` |
| [GeneralizedFibonacciLike.lean](Papers/arxiv_2209_03165/GeneralizedFibonacciLike.lean) | Abstract, Methods (Eqs. (2)–(3)), Results and Discussion (Eqs. (21)–(22), Theorem 2) | `kGenFibLikeCoeff`, `kGenFibLikeCoeff_init`, `fibonacciLike_formula`, `fibonacciLike_formula_of_ne`, `tribonacciLike_formula`, `tribonacciLike_formula_of_ne`, `tetrabonacciLike_formula`, `tetrabonacciLike_formula_of_ne`, `kGenFibLike_formula_of_injective`, `kGenFibLike_formula`, `kGenFibLike_formula_Icc`, `kGenFibLike_formula_complex`, `kGenFibLike_formula_real_cast_complex`, `kGenFibLikeInit_eq_sum_eigenvec`, `kGenFibLikeWindow_eq_sum_eigenvec`, `kGenFibLikeTuple_eq_sum_eigenvec`, `exists_nondegenerate_kGenFibLike_complex` |

Root export module: [Papers/arxiv-2209.03165.lean](Papers/arxiv_2209_03165/), placing all
declarations inside `namespace Papers.arxiv_2209_03165`.
