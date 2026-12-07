# Ansatz in a Nutshell: Polynomial, $C$-Finite, Holonomic, and $C^2$-Finite Sequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2201.08035v2` inside `namespace Papers.arxiv_2201_08035`, proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing
Tipaluck Krityakierne and Thotsaporn Aek Thanatipanonda, *"Ansatz in a Nutshell: A comprehensive
step-by-step guide to polynomial, $C$-finite, holonomic, and $C^2$-finite sequences"*
(`arXiv:2201.08035v2`, licensed under CC BY 4.0; see [`README.md`](README.md) for full source
attribution). All other compiled propositions, corollaries, theorems, and worked examples hold as
stated under standard characteristic-zero field conventions.

---

### 1. Converse Direction from Homogeneous $DC$-Finite Equations (Theorem 19)

- **Compiled source location (`arXiv:2201.08035v2`)**: Section 3, Item 4 (*Generating function*),
  Theorem 19 and its proof (`ansatz.tex`, lines 1919–1953).
- **Statement in `arXiv:2201.08035v2`**: If $f(x) = \sum_{n=0}^\infty a_n x^n$ satisfies a
  homogeneous linear differential equation of order $r$ and polynomial degree $k$ in composite
  dilations,
  $$\sum_{\alpha} \left[ q_{\alpha,0}(x) f(\alpha x) + q_{\alpha,1}(x) f'(\alpha x) + \dots +
    q_{\alpha,r}(x) f^{(r)}(\alpha x) \right] = 0,$$
  where $f^{(j)}(\alpha x) = \frac{d^j f(\alpha x)}{dx^j}$, then $(a_n)_{n \ge 0}$ is a
  $C^2$-finite sequence of order at most $r + k$ and degree at most $r$.
- **Note**: Section 3, Item 1 (`ansatz.tex`, lines 1634–1637; reiterated in Section 3,
  Item 5 Remark, lines 1974–1991) defines a $C^2$-finite recurrence of order $r'$ by requiring its
  leading $C$-finite coefficient $C_{r',n}$ to be nonzero for **every** $n \ge 0$. Extracting
  coefficients of $x^{n+k}$ from the homogeneous $DC$-finite equation produces a nontrivial
  $C$-finite-coefficient recurrence of order $r' \le r + k$ and degree $\le r$ whose leading
  coefficient $C_{r'}$ is not identically zero, but $C_{r',n}$ may vanish at finitely many — or,
  when distinct dilations have equal modulus (such as $\alpha \in \{1, -1\}$), infinitely many —
  natural numbers $n$:
  1. **Failure of the $r + k$ order bound**: The polynomial $f(x) = x^2$ satisfies the order-$1$,
     degree-$0$ homogeneous $DC$-finite equation $\frac{d}{dx}(f(x)) - \frac{d}{dx}(f(-x)) = 0$
     ($r = 1, k = 0, r + k = 1$, since $f(-x) = (-x)^2 = x^2$). Its coefficient sequence
     $a = (0, 0, 1, 0, 0, \dots)$ satisfies no $C^2$-finite recurrence of order $\le 1$ with
     nowhere-zero leading coefficient (`C_0(2) = 0` at order $0$, and `C_1(1) = 0` at order $1$),
     although it is $C^2$-finite of order $3$ ($a_{n+3} = 0$).
  2. **Failure of $C^2$-finiteness at any order**: Let
     $c_m = \sum_{j=0}^m 2^{j^2} 3^{(m-j)^2}$ and define the even series
     $f(x) = \sum_{m=0}^\infty c_m x^{2m} = \sum_{n=0}^\infty e_n x^n$ ($e_{2m} = c_m$,
     $e_{2m+1} = 0$). Because $f(-x) = f(x)$, $f$ satisfies the order-$0$, degree-$0$ homogeneous
     $DC$-finite equation $f(x) - f(-x) = 0$ as well as the order-$r$, degree-$0$ equation
     $\frac{d^r}{dx^r}(f(x)) - \frac{d^r}{dx^r}(f(-x)) = 0$ for every $r \ge 0$ over nonzero
     dilations $S = \{1, -1\}$, where the extracted recurrence $(1 - (-1)^n) e_n = 0$ vanishes at
     every even $n$. Yet $(e_n)_{n \ge 0}$ is not $C^2$-finite of **any** order over $\mathbb{Q}$,
     $\mathbb{R}$, or $\mathbb{C}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2201_08035.counterexample_conv_c2finite_order_bound`
    (`Papers/arxiv_2201_08035/C2FiniteConverse.lean`)
  - `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_rat`,
    `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_real`, and
    `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_complex`
    (`Papers/arxiv_2201_08035/C2FiniteCounterexamples.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2201_08035.exists_isWeakC2Recurrence_of_isDCFiniteHomogEq`
    (`Papers/arxiv_2201_08035/C2FiniteConverse.lean`): extracts the nontrivial
    $C$-finite-coefficient recurrence (`IsWeakC2Recurrence`) of order $r' \le r + k$ and degree
    $\le r$.
  - `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq` and
    `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero`
    (`Papers/arxiv_2201_08035/C2FiniteConverse.lean`): prove `IsC2FiniteOfOrderDeg (r + k) r S a`
    whenever the ordinary-point leading sum
    $\sum_{\alpha \in S} [x^0] q_{\alpha,r}(x)\, \alpha^{n+r+k}$ vanishes nowhere on $\mathbb{N}$,
    and `IsC2FiniteOfOrderDeg r' r S a` whenever the top nonzero extracted coefficient
    `dcExtractedCoeff S q r'` ($r' \le r + k$) vanishes nowhere on $\mathbb{N}$.
  - `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj`,
    `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_real_pos`, and
    `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_complex_pos`
    (`Papers/arxiv_2201_08035/C2FiniteConverse.lean`): prove genuine $C^2$-finiteness
    (`IsC2FiniteSeq a`) over any characteristic-zero field whenever distinct dilations in $S$ share
    no nontrivial positive power ($\alpha^m = \beta^m \implies \alpha = \beta$ for all $m > 0$) via
    Skolem–Mahler–Lech, and in particular unconditionally whenever all dilation factors $\alpha \in
    S$ are positive real numbers (as in the paper's worked Section 3.4 examples with $S = \{1, 2\}$,
    and over $\{1, \frac{1+\sqrt{5}}{2}, \frac{1-\sqrt{5}}{2}\}$ in
    `binet_homog_converse_nonvacuous`).

---

### 2. Cauchy Product of Two $C^2$-Finite Sequences (Theorem 20(iii))

- **Compiled source location (`arXiv:2201.08035v2`)**: Section 3, Item 5 (*Closure properties*),
  Theorem 20(iii) (`ansatz.tex`, lines 1960–1972).
- **Statement in `arXiv:2201.08035v2`**: If $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 0}$ are
  $C^2$-finite sequences, then their Cauchy product $(\sum_{i=0}^n a_i b_{n-i})_{n \ge 0}$ is also
  a $C^2$-finite sequence (noting on line 1972 that the proof follows the holonomic argument of
  Theorem 15).
- **Note**: While parts (i) addition, (ii) Hadamard product, (iv) partial sum, and
  (v) linear subsequences hold unconditionally over every characteristic-zero field, the class of
  $C^2$-finite sequences is not closed under general Cauchy convolution (compare also A.
  Jimenez-Pastor, P. Nuspl, and V. Pillwein, *ISSAC 2021*, and P. Nuspl and V. Pillwein, *ISSAC
  2022*). Unlike $D$-finite series, differentiating a product $A(\alpha x) B(\beta x)$ introduces
  unboundedly many composite dilations unless one factor has rational generating function.
  Concretely, $a_n = 2^{n^2}$ and $b_n = 3^{n^2}$ satisfy the order-$1$, degree-$0$ $C^2$-finite
  recurrences $a_{n+1} - 2 \cdot 4^n a_n = 0$ and $b_{n+1} - 3 \cdot 9^n b_n = 0$ (with constant
  leading coefficient $1 \ne 0$), yet their Cauchy product
  $$c_n = \sum_{j=0}^n 2^{j^2} 3^{(n-j)^2}$$
  satisfies no linear recurrence over $\mathbb{C}$ with $C$-finite coefficients whose leading
  coefficient is nonzero infinitely often, and hence is not $C^2$-finite over $\mathbb{Q}$,
  $\mathbb{R}$, or $\mathbb{C}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2201_08035.not_exists_infinite_cFinite_rec_cauchyTwoThreePowSq_complex`,
    `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_rat`,
    `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_real`, and
    `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_complex`
    (`Papers/arxiv_2201_08035/C2FiniteCounterexamples.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2201_08035.IsC2FiniteSeq.cauchy_cFinite_right` and
    `Papers.arxiv_2201_08035.IsC2FiniteSeq.cauchy_cFinite_left`
    (`Papers/arxiv_2201_08035/C2FiniteClosure.lean`): proves that the Cauchy product of a
    $C^2$-finite sequence with any $C$-finite sequence is $C^2$-finite over every characteristic-zero
    field (with `isC2FiniteSeq_cauchy_twoPowSqSeq_three_pow` and
    `not_isHolonomicSeq_cauchy_twoPowSqSeq_three_pow` witnessing a genuinely non-holonomic
    instance $2^{n^2} \star 3^n$).

## Source & Attribution

- **Title**: *Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial, $C$-finite, holonomic, and $C^2$-finite sequences*
- **Author(s)**: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- **Copyright**: Copyright © 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08035 (`arXiv:2201.08035v2`, 2022-01-20); arXiv `math.CO` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2201_08035.lean` and `Papers/arxiv_2201_08035/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2201.08035v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized Version & Axiom Footprint**: Formalizes `arXiv:2201.08035v2` (`ansatz.tex`) under standard Lean axioms, with zero custom axioms and zero external pillar axioms.
- **Standing Algebraic Conventions**: Results requiring division by nonzero integers, polynomial interpolation on $\mathbb{N}$, rational-function nullspaces, or $p$-adic zero-set analysis are stated over arbitrary characteristic-zero fields (`[Field K] [CharZero K]`), with closed-form root splittings over `[IsAlgClosed K]` or explicit root sets `S : Finset K` of nonzero characteristic roots (`∀ α ∈ S, α ≠ 0`). Truncated natural-number degree bounds such as $r - 1$ are expressed cleanly via `R.degree < (r : WithBot ℕ)` alongside `1 ≤ r → R.natDegree ≤ r - 1` specializations.
- **Holonomic Leading-Coefficient Convention**: Following Subsection 2.3 (lines 830–836 and 1126) and Example 3 (`(n + 2) a_n + 2 a_{n+1} - n a_{n+2} = 0`), `Holonomic.lean` models both standard P-recursive recurrences (`IsHolonomicRecurrence`, `p (Fin.last r) ≠ 0`) and strict nowhere-zero recurrences on $\mathbb{N}$ (`IsStrictHolonomicRecurrence`, `∀ n : ℕ, (p (Fin.last r)).eval (n : K) ≠ 0`), proving their equivalence at the sequence-class level (`isStrictHolonomicSeq_iff_isHolonomicSeq`) via shifting past the largest natural-number root of the leading polynomial.
- **Refined Statements in Section 3 (`## Formalization Notes`)**: Two statements in Section 3 (Theorem 19 and Theorem 20(iii)) do not hold without hypotheses excluding degenerate leading $C$-finite coefficients or mixed quadratic-exponential convolution bases. Both counterexamples and the sharp amended theorems are proved in `C2FiniteConverse.lean`, `C2FiniteClosure.lean`, and `C2FiniteCounterexamples.lean`; see `## Formalization Notes`.
- **Informal / Non-Theorem Prose Outside Scope**: Embedded Maple sessions, the heuristic Birkhoff–Trjitzinsky formal-series ansatz walkthrough in Subsection 2.3 Item 6 (lines 1505–1620, apart from the exact undetermined-coefficients solution `eq_floorQuarterSq_of_holonomic`), the informal nonlinear-guessing discussion in Section 3 Item 3 (lines 1674–1700), and Open Problems 1–3 (lines 1656–1660, 2096–2098) contain no formal theorems.

## Module Overview

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_08035/PolynomialCFinite.lean` | §2.1 & §2.2 | Shift operator `shiftOp`; polynomial sequences (`IsPolySeqOfDeg`, `IsPolySeq`), Vandermonde guessing uniqueness, `(N - 1)^{k+1}` recurrence equivalence (Proposition 1), Newton binomial formula, power sums (Proposition 3), rational generating functions (Propositions 4 & 5), and polynomial closures; $C$-finite sequences (`IsCFiniteOfOrder`, `IsCFiniteOfOrderLe`), Hankel guessing and finite-horizon verification, rational generating functions (Propositions 7 & 8), quantitative closures (Theorem 9), exponential-polynomial closed forms (Propositions 10 & 11), and $\sum_{i=1}^n i^2$, $\lfloor(n/2)^2\rfloor$, and Fibonacci examples (including the nonlinear identity on line 740). |
| `Papers/arxiv_2201_08035/Holonomic.lean` | §2.3 (Items 1, 3, 4 & degree-bound remark) | `IsHolonomicRecurrence`, `IsStrictHolonomicRecurrence`, root-threshold shifting (`isStrictHolonomicSeq_iff_isHolonomicSeq`, `isHolonomicSeq_iff_isDFinite`), guessing matrix `holonomicGuessMatrix`, polynomial nullspace bound `exists_poly_nullspace_of_deg_bound` ($k \ge r v$), and quantitative $D$-finite ODE bridges (Theorem 12, Corollary 13, Theorem 14). |
| `Papers/arxiv_2201_08035/HolonomicClosure.lean` | §2.3 (Item 5) | Holonomic closure bounds (Theorem 15) for addition (`r + s`), Hadamard product (`r * s`), partial sums (`r + 1`), linear subsequences (`r`), and Cauchy products (`r₁ * r₂` differential order), plus formal derivative and antiderivative closure. |
| `Papers/arxiv_2201_08035/WorkedExamples.lean` | §2.3 (Worked examples) | Catalan, harmonic, factorial, floor-quarter-square, and abstract sequence (`1, 1, 5, 23, 135, 925, ...`) recurrences and ODEs, root-threshold sharpness on $X^2$, and explicit recurrences for $C_n + H_n$ (order $3$, degree $5$) and $C_n H_n$ (order $2$, degree $3$). |
| `Papers/arxiv_2201_08035/C2FiniteGenFunc.lean` | §3.1–3.4 | `IsC2FiniteRecurrence`, `IsC2FiniteOfOrder`, `IsC2FiniteSeq`, `twoPowSqSeq` ($2^{n^2}$), Fibonomial sequence $a_{n+1} = F_{n+2} a_n$ and its Israel–Somos cubic recurrence, exponential-polynomial degree `IsExpPolyOfDeg` / `IsPureCFiniteOfDeg`, dilated derivatives $f^{(j)}(\alpha x) = \frac{d^j(f(\alpha x))}{dx^j}$ (`dilatedDeriv`), inhomogeneous and homogeneous $DC$-finite equations (Theorem 17 and Corollary 18), and worked Section 3.4 examples. |
| `Papers/arxiv_2201_08035/C2FiniteConverse.lean` | §3.4 (Theorem 19) | Explicit extracted recurrence coefficients `dcExtractedCoeff`, weak recurrence extraction `exists_isWeakC2Recurrence_of_isDCFiniteHomogEq`, sharp ordinary-point converse `isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq` (and exact-order variant `isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero`), Skolem–Mahler–Lech torsion-free-dilation converse `isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj` (with positive-dilation specializations over $\mathbb{R}$ and $\mathbb{C}$), Fibonomial benchmark `binet_homog_converse_nonvacuous` over $\{1, \frac{1+\sqrt{5}}{2}, \frac{1-\sqrt{5}}{2}\}$, and the $f(x) = x^2$ order-bound counterexample `counterexample_conv_c2finite_order_bound`. |
| `Papers/arxiv_2201_08035/C2FiniteClosure.lean` | §1 (Fig. 1) & §3.5 | Strict four-class hierarchy `fourClassHierarchy_strict`; state-space closure theorem `isC2FiniteSeq_of_stateSpace` via Cassels' $p$-adic embedding and Strassmann's zero-set dichotomy; unconditional closure of `IsC2FiniteSeq` under addition, Hadamard product, partial sums, and linear subsequences (Theorem 20(i), (ii), (iv), (v)); repaired Cauchy-product closure with a $C$-finite factor; and worked Section 3.5 Examples 1 and 2. |
| `Papers/arxiv_2201_08035/C2FiniteCounterexamples.lean` | §3.4 & §3.5 (Counterexamples) | Proof that $a_n = 2^{n^2}$ and $b_n = 3^{n^2}$ are order-$1$ $C^2$-finite while their Cauchy product $\sum_{j=0}^n 2^{j^2} 3^{(n-j)^2}$ is not $C^2$-finite over $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$ (refuting unamended Theorem 20(iii)), and that its aerated even series $f(x) = \sum_{m \ge 0} c_m x^{2m}$ satisfies $f(x) - f(-x) = 0$ and $\frac{d}{dx}(f(x)) - \frac{d}{dx}(f(-x)) = 0$ while its coefficient sequence is not $C^2$-finite of any order (refuting unamended Theorem 19). |
| `Papers/arxiv_2201_08035.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2201_08035`. |
