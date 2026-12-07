# A Jacobi Symbol Criterion Involving $k$-Fibonacci and $k$-Lucas Numbers and Integer Points on Elliptic Curves (`arXiv:2203.11755v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of `arXiv:2203.11755v2`, proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies and proof-step notes observed when formalizing the compiled text of `main.tex` (`arXiv:2203.11755v2`, *A Jacobi Symbol Criterion Involving $k$-Fibonacci and $k$-Lucas numbers and Integer Points on Elliptic Curves* by Gérsica Freitas, Jean Lelis, and Elaine Silva). All references cite the compiled text strictly before `\end{document}`.

---

### 1. Quadratic Square Equivalence and Non-Coprime Jacobi Symbols (`Section 1`, Eq. (1.4), lines 160–164)

- **Source location**: `main.tex`, `arXiv:2203.11755v2`, Section 1, lines 160–164 (Eq. (1.4)):
  > *"Note that the equations (1.4) have solution if and only if $(\pm 4aF_{k,n}+\Delta)$ is a perfect square, where $\Delta=a^2(b+c)^2-4a^2bc=a^2(b-c)^2=d^2$. In this case, Jacobi symbol $\left(\frac{\pm4aF_{k,n}+d^2}{s}\right)=1$ is valid for all odd positive integers $s$."*

- **Statement discrepancies**:
  1. **Rational vs. integer solvability when $|a| > 1$**: Multiplying $a(x + b)(x + c) = \pm F_{k, n}$ by $4 a$ gives $(2 a x + a(b + c))^2 = \pm 4 a F_{k, n} + a^2(b - c)^2$. Thus, for general $a \in \mathbb{Z} \setminus \{0\}$, squareness of $\pm 4 a F_{k, n} + d^2$ in $\mathbb{Z}$ characterizes the existence of a **rational** root $x \in \mathbb{Q}$. Over $\mathbb{Z}$, squareness is necessary for all $a$, and both necessary and sufficient when $a = 1$ (the specialization $a = 1, b = 0, c = 3$ used in Section 3), whereas for $(k, n, a, b, c) = (1, 3, 8, 0, 0)$ one has $4 a F_{k, n} + d^2 = 4 \cdot 8 \cdot 2 + 0 = 64 = 8^2$ while $8 x^2 = 2$ has only rational roots $x = \pm 1 / 2 \notin \mathbb{Z}$.
  2. **Non-coprime modulus $s$**: When $\pm 4 a F_{k, n} + d^2$ is a square and an odd positive integer $s$ is not coprime to $\pm 4 a F_{k, n} + d^2$, the Jacobi symbol evaluates to $0$ rather than $1$. For $(k, n, a, b, c, s) = (1, 0, 1, 0, 3, 3)$, $x = 0$ solves $(x + 0)(x + 3) = F_{1, 0} = 0$, yet $\left(\frac{4 F_{1, 0} + 9}{3}\right) = \left(\frac{9}{3}\right) = 0 \neq 1$.

- **Compiling Lean witnesses** (`Papers/arxiv_2203_11755/JacobiCriterion.lean`):
  - `LinearRecurrence.isSquare_and_not_exists_int_mul_eq_kFib`
  - `LinearRecurrence.exists_int_mul_eq_kFib_and_jacobiSym_eq_zero`

- **Repaired Lean statements** (`Papers/arxiv_2203_11755/JacobiCriterion.lean`):
  - `LinearRecurrence.exists_rat_mul_eq_iff_isSquare`: exact rational solvability equivalence for all nonzero $a \in \mathbb{Z}$.
  - `LinearRecurrence.exists_int_mul_eq_iff_isSquare`: exact integer solvability equivalence when $a = 1$, together with necessity `LinearRecurrence.isSquare_four_mul_kFib_add_sq_of_eq` / `LinearRecurrence.isSquare_neg_four_mul_kFib_add_sq_of_eq` for all $a \in \mathbb{Z}$.
  - `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_ne_neg_one` and `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_ne_neg_one` (unconditional `jacobiSym ... s ≠ -1` for all $s \in \mathbb{N}$, which is the obstruction used in Section 3), plus `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_eq_one` and `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_eq_one` under the coprimality hypothesis $\gcd(\pm 4 a F_{k, n} + d^2, s) = 1$.

---

### 2. Parity Parameter `n` vs. Pell Index `m` and Nonzero Negative Roots (`Section 3`, `Theorem 2`, lines 272–276, 406, 454)

- **Source location**: `main.tex`, `arXiv:2203.11755v2`, Section 3:
  - Theorem 2 (lines 272–274, repeated in the proof conclusion on line 454):
    > *"If $(x,y)$ is a integer point on the elliptic curves $y^2=5x^2(x+3)^2+4(-1)^n$ then $(x,y,n)\in\{(-3,\pm 2,0),(-2,\pm4,3),(-1,\pm4,3),(0,\pm 2,0)\}$."*
  - Line 276 and line 406 (proof opening): refer to $(n, x) = (0, 0)$ as the sole solution to $F_n = x(x + 3)$ and $(x, y) = (0, \pm 2)$ as the sole integer points on $y^2 = 5 x^2 (x + 3)^2 \pm 4$.

- **Statement discrepancies**:
  1. **Parity of $n$ vs. Pell index $m$**: In $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$, the exponent $n$ enters the equation only via $(-1)^n$. Every even $n$ gives the four integer points $(-3, \pm 2), (0, \pm 2)$, and every odd $n$ gives the four integer points $(-2, \pm 4), (-1, \pm 4)$. In particular, $(x, y, n) = (0, 2, 2)$ and $(-2, 4, 1)$ satisfy the curve equation with $n \notin \{0, 3\}$. The literal index values $0$ and $3$ classify the **Pell Fibonacci–Lucas index** $m$ arising from $x(x + 3) = \pm F_m$ and $y = \pm L_m$ (with $m \equiv n \pmod 2$).
  2. **Additional integer solutions for $n = 0$ and the $\pm 4$ curves**: Over $x \in \mathbb{Z}$, $(n, x) = (0, -3)$ also solves $F_n = x (x + 3)$ alongside $(0, 0)$ (so $(0, 0)$ is unique only when $x \in \mathbb{N}$). Correspondingly, $y^2 = 5 x^2 (x + 3)^2 + 4$ has the four integer points $(-3, \pm 2), (0, \pm 2)$, and $y^2 = 5 x^2 (x + 3)^2 - 4$ has the four integer points $(-2, \pm 4), (-1, \pm 4)$.

- **Compiling Lean witness** (`Papers/arxiv_2203_11755/EllipticCurves.lean`):
  - `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_counterexamples`

- **Repaired Lean statements** (`Papers/arxiv_2203_11755/EllipticCurves.lean`):
  - `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff` (for `n : ℕ`) and `Int.sq_eq_five_mul_sq_add_four_mul_negOnePow_iff` (for `n : ℤ`): complete parity-indexed classifications.
  - `Int.sq_eq_five_mul_sq_add_four_iff` and `Int.sq_eq_five_mul_sq_sub_four_iff`: explicit `+4` and `-4` curves.
  - `Int.fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow`: exact classification of the Pell Fibonacci–Lucas triples $(x, y, m) \in \{(-3, \pm 2, 0), (-2, \pm 4, 3), (-1, \pm 4, 3), (0, \pm 2, 0)\}$.
  - `Nat.fib_eq_mul_add_three_iff` (over `ℕ × ℤ`, solutions `(0, -3)` and `(0, 0)`) and `Nat.fib_eq_mul_add_three_nat_iff` (over `ℕ × ℕ`, unique solution `(0, 0)`).

---

### 3. Boundary Case `w = 3` and Case 2 Multiplier Exponent in the Proof of Theorem 2 (`Section 3`, lines 365–370, 424–427, 443–446)

- **Source location**: `main.tex`, `arXiv:2203.11755v2`, Section 3:
  - Lines 292 and 406: write $n = 2 \cdot 2^w \cdot 5^2 \cdot 7 t$ with $w \ge 3$ and $t$ odd.
  - Lines 365–370: apply Lemma 3 to simplify $\left(\frac{\pm 8 F_k + 9 L_k}{469}\right) = \left(\frac{\pm 8 F_k + 9 L_k}{7}\right)\left(\frac{\pm 8 F_k + 9 L_k}{67}\right) = \left(\frac{\pm 8 F_k + 9 L_k}{67}\right)$ whenever $k \equiv 0 \pmod{16}$.
  - Lines 424–427 (Case 1, $t \equiv 1 \pmod 4$) and 443–446 (Case 2, $t \equiv 3 \pmod 4$): set $k = 2^w$ for $w \equiv 3 \pmod 8$ and evaluate modulo $67$ as if Lemma 3 applied.
  - Line 443: writes $k = 2^w$ and $g = 5^3 \cdot 7 t$.

- **Proof-step notes**:
  1. **Applicability of Lemma 3 at $w = 3$**: For $k = 2^w$, the hypothesis $16 \mid k$ of Lemma 3 holds iff $w \ge 4$. At $w = 3$, one has $k = 2^3 = 8 \not\equiv 0 \pmod{16}$, and modulo $7$ both $\pm 8 F_8 + 9 L_8 \equiv 3 \pmod 7$ give $\left(\frac{\pm 8 F_8 + 9 L_8}{7}\right) = -1$, so $\left(\frac{\pm 8 F_8 + 9 L_8}{469}\right) = -1$ rather than $+1$ (causing $-\left(\frac{\pm 8 F_8 + 9 L_8}{469}\right) = +1$, which does not yield the quadratic non-residue $-1$).
  2. **Multiplier exponent in Case 2**: In $n = 2 \cdot 2^w \cdot 5^2 \cdot 7 t$, choosing $k = 2^w$ requires $g = 5^2 \cdot 7 t$ rather than $5^3 \cdot 7 t$. (Both $5^2 \cdot 7 t$ and $5^3 \cdot 7 t$ satisfy $g \equiv 1 \pmod 4$ when $t \equiv 3 \pmod 4$, so only the factorization $n = 2 k g$ needs $5^2$.)

- **Compiling Lean witnesses and proof repair** (`Papers/arxiv_2203_11755/Mod67.lean`, `Papers/arxiv_2203_11755/EllipticCurves.lean`):
  - `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_8_469` and `Nat.jacobiSym_eight_fib_add_nine_lucas_8_469`: verify $\left(\frac{-8 F_8 + 9 L_8}{469}\right) = -1$ and $\left(\frac{8 F_8 + 9 L_8}{469}\right) = -1$ at $k = 8$ ($w = 3$).
  - `Nat.not_exists_pos_fib_eq_mul_add_three`: handles $w = 3$ separately using `k = 56 = 2^3 * 7` (`g = 5^2 * t ≡ 1 (mod 4)`) when `t % 4 = 1` via `Nat.jacobiSym_eight_fib_add_nine_lucas_56_469`, and `k = 200 = 2^3 * 5^2` (`g = 7 * t ≡ 1 (mod 4)`) when `t % 4 = 3` via `Nat.jacobiSym_eight_fib_add_nine_lucas_200_469`, and uses `g = 5^2 * 7 * t` for `w ≥ 4`.

## Source & Attribution

- **Title**: *A Jacobi Symbol Criterion Involving $k$-Fibonacci and $k$-Lucas numbers and Integer Points on Elliptic Curves*
- **Author(s)**: Gérsica Freitas, Jean Lelis, Elaine Silva (first author spelled *Gersica Freitas* in `main.tex`)
- **Copyright**: Copyright © 2022 the author(s), retained under the Creative Commons Attribution 4.0 International license (no separate explicit copyright line appears in `main.tex`).
- **Source**: [arXiv:2203.11755v2](https://arxiv.org/abs/2203.11755v2) (`https://arxiv.org/abs/2203.11755v2`, category `math.NT`, published `2022-03-22`; exact formalized version: `arXiv:2203.11755v2`; no DOI or journal reference is recorded in `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided as-is and without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2203_11755.lean`, the modules in `Papers/arxiv_2203_11755/`, `README.md`, and the supporting reusable theory modules cited below) is an AI-generated adapted work translating, formally proving, and (where noted in `## Formalization Notes`) sharpening the definitions, lemmas, and theorems of `arXiv:2203.11755v2`.
- **Non-endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers **every** compiled mathematical definition, identity, lemma, and theorem of Sections 1–3 of `main.tex`:

1. **General binary recurrences, Pell reduction, and the master Jacobi symbol criterion (Sections 1–2)**:
   - Formalizes non-degeneracy of integer binary recurrences $U_{n + 2} = A U_{n + 1} + B U_n$ (`LinearRecurrence.IsBinaryRecurrenceNondegenerate`), field-valued and complex Binet formulas (Eq. (1.1)), and the associate norm identity $V_n^2 - (A^2 + 4) U_n^2 = 4 (U_1^2 - A U_0 U_1 - U_0^2) (-1)^n$.
   - Establishes the $k$-Fibonacci and $k$-Lucas sequences (`LinearRecurrence.kFib`, `LinearRecurrence.kLucas`) over $\mathbb{Z}$, their $k$-Pell characterization, and the exact equivalence between integer points $(z, y)$ on the quartic genus-$1$ curves $y^2 = a^2 (k^2 + 4) (z + b)^2 (z + c)^2 + 4 (-1)^n$ (Eq. (1.3)) and $a (z + b)(z + c) = \pm F_{k, m}$, $y = \pm L_{k, m}$ with $m \equiv n \pmod 2$.
   - Characterizes when $\pm F_{k, n} = a (x + b)(x + c)$ (Eq. (1.4)) yields perfect-square discriminants and Jacobi symbol obstructions (`\neq -1` in general and `= 1` under coprimality), and proves the generalized Jacobi symbol criterion (`Theorem 1`)
     \[
       \left(\frac{\pm 4 a F_{k, 2n} + d^2}{L_{k, 2n}}\right)
         = -\left(\frac{\pm 8 a F_{k, n} + d^2 L_{k, n}}{64 a^2 + (k^2 + 4) d^4}\right)
     \]
     for all $a, d, k \in \mathbb{Z}$ with $d, k$ odd, $n \equiv \pm 2 \pmod 6$, and $\gcd(\pm 8 a F_{k, n} + d^2 L_{k, n}, 64 a^2 + (k^2 + 4) d^4) = 1$, together with intended-domain non-vacuity and hypothesis-sharpness witnesses.
2. **Modular sieve modulo $2800$, $7$-adic valuation, and modulo-$67$ tables (Section 3, Lemmas 1–4)**:
   - Proves McDaniel's bilateral congruence modulo $L_{2k}$ (`Lemma 1`) in full $\mathbb{Z}$ generality and specializes it to $(4 F_{2 k g} + 9 \mid L_{2k})$.
   - Proves the five-stage modular periodicity sieve (`Lemma 2`, Steps 1–5) via certified fast-doubling modular arithmetic: $4 F_n + 9$ being a square implies $n \equiv 0 \pmod{2800}$.
   - Proves the Fibonacci $7$-adic valuation formula $\nu_7(F_m) = \nu_7(m) + 1$ for $8 \mid m$ (via extended `emultiplicity`, `multiplicity`, and `padicValInt`) and deduces $(\pm 8 F_m + 9 L_m \mid 7) = 1$ for $16 \mid m$ (`Lemma 3`).
   - Proves the period-$136$ periodicity modulo $67$ of $F_n$ and $L_n$, the exponent-period-$8$ law for $2^w t \bmod 136$ ($w \ge 3$), all eight modulo-$67$ residue tables of `Lemma 4`, the modulo-$67$ Jacobi evaluations across all $(t \bmod 4, w \bmod 8)$ cases, and the modulo-$469$ evaluations at $k \in \{8, 56, 200\}$ for the $w = 3$ boundary case.
3. **Integer points on $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$ (Section 3, Theorem 2)**:
   - Classifies all solutions to $-F_n = x (x + 3)$ and proves `F_n = x * (x + 3)` has no solution with $n > 0$ (`Nat.not_exists_pos_fib_eq_mul_add_three`), discharging `w = 3` cleanly via $k = 56$ and $k = 200$ and `w ≥ 4` via `Mod2800` + `Mod67`.
   - Completely determines all integer points on $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$ (`Theorem 2`) for arbitrary `n : ℕ` (`Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff`) and `n : ℤ` (`Int.sq_eq_five_mul_sq_add_four_mul_negOnePow_iff`), showing $(x, y) \in \{(-3, \pm 2), (0, \pm 2)\}$ when `Even n` and $(x, y) \in \{(-2, \pm 4), (-1, \pm 4)\}$ when `Odd n`.

## Module Map & Source Correspondence

| Module | Source correspondence (`main.tex`, `arXiv:2203.11755v2`) | Key declarations |
|:--- |:--- |:--- |
| `PaperLib.Data.Int.Lucas` | Section 3, Lemma 1 in $\mathbb{Z}$ generality | `Int.lucas`, `Int.lucas_sq_sub_five_mul_fib_sq`, `Int.two_mul_lucas_two_mul`, `Int.fib_two_mul_mul_add_modEq_ite` |
| `PaperLib.Algebra.LinearRecurrence.MetallicPell` | Section 1 (Eq. (1.3)), Section 2 (Eqs. (2.1)–(2.3)) | `LinearRecurrence.horadam`, `LinearRecurrence.kFib`, `LinearRecurrence.kLucas`, `LinearRecurrence.sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff` |
| [`Papers/arxiv_2203_11755/JacobiCriterion.lean`](Papers/arxiv_2203_11755/JacobiCriterion.lean) | Sections 1–2 (Eqs. (1.1), (1.3), (1.4), Theorem 1) | `LinearRecurrence.IsBinaryRecurrenceNondegenerate`, `LinearRecurrence.horadam_int_eq_div_of_isBinaryRecurrenceNondegenerate`, `LinearRecurrence.sq_eq_mul_sq_add_four_mul_neg_one_pow_iff`, `LinearRecurrence.jacobiSym_four_mul_kFib_two_mul_add_sq`, `LinearRecurrence.jacobiSym_neg_four_mul_kFib_two_mul_add_sq` |
| [`Papers/arxiv_2203_11755/Mod2800.lean`](Papers/arxiv_2203_11755/Mod2800.lean) | Section 3, Lemmas 1–3 | `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine`, `Nat.dvd_2800_of_isSquare_four_mul_fib_add_nine`, `Nat.emultiplicity_seven_fib_of_eight_dvd`, `Nat.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven` |
| [`Papers/arxiv_2203_11755/Mod67.lean`](Papers/arxiv_2203_11755/Mod67.lean) | Section 3, Lemma 4 & Jacobi evaluations | `Nat.fib_add_136_mod_67`, `Nat.fib_two_pow_mod_67`, `Nat.lucas_two_pow_mul_sq_five_mul_seven_mod_67`, `Nat.jacobiSym_eight_fib_add_nine_lucas_56_469`, `Nat.jacobiSym_eight_fib_add_nine_lucas_200_469` |
| [`Papers/arxiv_2203_11755/EllipticCurves.lean`](Papers/arxiv_2203_11755/EllipticCurves.lean) | Section 3, Theorem 2 | `Nat.neg_fib_eq_mul_add_three_iff`, `Nat.not_exists_pos_fib_eq_mul_add_three`, `Nat.fib_eq_mul_add_three_iff`, `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff`, `Int.fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow` |
| [`Papers/arxiv_2203_11755.lean`](Papers/arxiv_2203_11755/) | Umbrella re-exporting all formalization submodules | Re-exports all four paper submodules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2203_11755
```
