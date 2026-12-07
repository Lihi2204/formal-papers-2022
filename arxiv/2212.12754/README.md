# Sárközy's Theorem in Various Finite Field Settings (`arXiv:2212.12754v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Anqi Li and Lisa Sauermann,
*"Sárközy’s Theorem in Various Finite Field Settings"* (`arXiv:2212.12754v2`,
*SIAM Journal on Discrete Mathematics*, 2024-04-29).

## Formalization Notes

- In Section 2 (Lemma 2.4, `main.tex:199-200`), grouping monomials of $P(u - v)$ by monomial
  factors $h$ of degree at most $(\deg P) / 2$ so that the exponents lie in $\{0, \ldots, q - 1\}^n$
  implicitly reduces each variable exponent modulo $x^q = x$ over $\mathbb{F}_q$ without increasing
  total degree; `matrix_rank_eval_sub_le` formalizes this reduction explicitly via `reduceExp`.
- In Section 4 (Corollary 1.5, `main.tex:119, 238-243`), $q = p^n$ requires $1 \le n$ (made explicit
  in `finiteFieldSarkozy_bound`, `finiteFieldSarkozy_bound_tExp`, and
  `finiteFieldSarkozy_bound_of_card_eq`), and `main.tex:241` writes "elements of $\mathbb{F}_p$ as
  polynomials of degree less than $n$ in $\mathbb{F}_p[\beta]$" where $\mathbb{F}_q$ is intended.

Source inspected: `main.tex` (Anqi Li and Lisa Sauermann,
*"Sárközy’s Theorem in Various Finite Field Settings"*, `arXiv:2212.12754v2`, *SIAM Journal on
Discrete Mathematics*, 2024-04-29).

All theorem, lemma, observation, and corollary statements (Lemma 2.1, Lemma 2.2, Observation 2.3,
Lemma 2.4, Theorem 1.3, Theorem 1.4, Equation (1), and Corollary 1.5) hold unconditionally as
stated. One justification remark in the proof of Theorem 1.4 regarding attainment of the infimum
in Equation (1) admits a boundary exception at $k = 1$, recorded below.

---

### 1. Attainment of the Infimum in Equation (1) in the Proof of Theorem 1.4 at $k = 1$

- **Exact source location**: `main.tex`, Section 3, proof of Theorem 1.4 (line 229).
- **Mathematical explanation of the discrepancy**:
  For $k = \deg F$, Equation (1) (`main.tex`, line 112) defines
  $$t_{q,k} = \inf_{0 < x < 1} \frac{1 + x + \cdots + x^{q - 1}}{x^{\frac{1}{2}(q - 1)(1 - 1 / (kd))}}, \qquad d = \min\{k, (q - 1)(1 + \log_q k)\}.$$
  Line 229 remarks unconditionally in the proof of Theorem 1.4 that *"the infimum in (1) is
  actually attained by some value $0 < x < 1$ (indeed, the expression on the right side goes to
  infinity for $x \to 0$, and the derivative of this expression is positive at $x = 1$)."*

  When $k \ge 2$, we have $d \ge 1$ and $kd \ge 2$, so the denominator exponent
  $\alpha = \frac{1}{2}(q - 1)(1 - 1 / (kd)) > 0$, the ratio diverges to $+\infty$ as $x \to 0^+$,
  and the infimum is indeed attained on $(0, 1)$. However, when $k = 1$ (a valid degree $1$
  polynomial $F \in \mathbb{F}_q[x]$ with constant term zero, e.g., $F(x) = x$), we have
  $\log_q 1 = 0$, $d = \min\{1, q - 1\} = 1$ (since $q \ge 2$), and thus $kd = 1$ and $\alpha = 0$.
  The ratio then simplifies to the strictly increasing polynomial $1 + x + \cdots + x^{q - 1}$, which
  exceeds $1$ for every $x \in (0, 1)$ while approaching $t_{q,1} = 1$ as $x \to 0^+$. Hence at
  $k = 1$, the infimum $t_{q,1} = 1$ is not attained at any point $x \in (0, 1)$.
- **Compiling Lean counterexample (`Papers/arxiv_2212_12754/Preliminaries.lean`)**:
  - `Papers.arxiv_2212_12754.tExp_one_eq_one`: for all `2 ≤ q`, `tExp q 1 = 1`.
  - `Papers.arxiv_2212_12754.one_lt_tExpRatio_one`: for all `2 ≤ q` and `x ∈ Set.Ioo (0 : ℝ) 1`,
    `1 < tExpRatio q 1 x`.
  - `Papers.arxiv_2212_12754.not_exists_tExpRatio_eq_tExp_one`: for all `2 ≤ q`,
    `¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, tExpRatio q 1 x = tExp q 1`.
- **Amended proof and downstream preservation (`Preliminaries.lean`, `PolyRingSarkozy.lean`)**:
  - `Papers.arxiv_2212_12754.exists_tExpRatio_eq_tExp_of_two_le` proves attainment of `tExp q k`
    on `(0, 1)` under the sharp condition `2 ≤ k`.
  - For `k = 1`, `card_le_one_of_degree_one` shows directly that every $f$-difference-free set has
    cardinality at most $1$ (since $f(x) = c_1 x$ with $c_1 \neq 0$ permits solving
    $p_1 - p_2 = f(b)$ directly), yielding $|A| \le 1 \le 1 \cdot t_{q,1}^n$ since $t_{q,1} = 1$.
    Accordingly, `polyRingSarkozy_bound_tExp`, `polyRingSarkozy_bound`,
    `green_polyRingSarkozy_bound_tExp`, `green_polyRingSarkozy_bound`, and
    `finiteFieldSarkozy_bound` all hold for all $k \ge 1$ without additional restrictions.

## Source & Attribution

- **Title**: *Sárközy’s Theorem in Various Finite Field Settings*
- **Author(s)**: Anqi Li, Lisa Sauermann
- **Copyright**: Copyright © 2024 Anqi Li, Lisa Sauermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12754v2 (`arXiv:2212.12754v2`); DOI:
  https://doi.org/10.1137/23m1563256; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2212_12754.lean` and
  `Papers/arxiv_2212_12754/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint (`arXiv:2212.12754v2`). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every finite-field and polynomial-ring definition, preliminary lemma, main theorem, corollary, and
counterexample construction in Sections 1–4 of `arXiv:2212.12754v2` is proved in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
open-conjecture hypotheses:

- **Section 2 — Preliminary polynomial, matrix-rank, and optimization tools
  (`Preliminaries.lean`)**:
  - Multivariate nonzero-sum weight polynomial (`exists_weight_poly_sum_ne_zero`, Lemma 2.1).
  - Vanishing finite-field power sums (`finiteField_sum_pow_lt_card_sub_one`, Observation 2.3).
  - Polynomial-method support and degree construction via weighted polynomial degree
    (`exists_poly_support_subset_range_of_sum_ne_zero`, Lemma 2.2).
  - Croot–Lev–Pach matrix rank bound `rank(P(u - v)) ≤ 2 · |{α ∈ {0,...,q-1}^n : ∑ α ≤ deg P / 2}|`
    (`matrix_rank_eval_sub_le`, Lemma 2.4).
  - Analytic definition and properties of the exponential base
    $$t_{q,k} = \inf_{0 < x < 1} \frac{1 + x + \cdots + x^{q-1}}{x^{\frac{1}{2}(q-1)(1 - 1/(kd))}}, \quad d = \min\{k, (q-1)(1 + \log_q k)\}$$
    (`tExpD`, `tExpExp`, `tExpRatio`, `tExp`, `tExp_pos`, `tExp_lt_card`, `tExp_one_eq_one`,
    `one_lt_tExpRatio_one`, `not_exists_tExpRatio_eq_tExp_one`,
    `exists_tExpRatio_eq_tExp_of_two_le`, Equation (1)).
- **Sections 1 and 3 — Polynomial-ring Sárközy theorems (`PolyRingSarkozy.lean`)**:
  - Polynomial-difference-free predicate `IsPolyDiffFree` and extremal function
    `polyRingSarkozyMax` ($\gamma_{q,k}(n)$).
  - Green's coprime-root theorem $\gamma_{q,k}(n) \le 2 \cdot t_{q,k}^n$ proved from Lemma 2.2
    with weight $\mu = 1$ (`green_polyRingSarkozy_bound_tExp`, `green_polyRingSarkozy_bound`,
    Theorem 1.3).
  - Li–Sauermann polynomial-ring theorem removing the coprime-root condition and proving
    $\gamma_{q,k}(n) \le c_{q,k} \cdot t_{q,k}^n$ with $0 < t_{q,k} < q$ and $c_{q,k} > 0$
    independent of $n$ (`polyRingSarkozy_bound_tExp`, `polyRingSarkozy_bound`, Theorem 1.4 and
    Equation (1)).
  - Necessity of the zero-constant-term hypothesis via $T^q - T + 1$
    (`exists_polyDiffFree_X_pow_card_sub_X_add_one`,
    `le_polyRingSarkozyMax_X_pow_card_sub_X_add_one`,
    `not_exists_power_saving_X_pow_card_sub_X_add_one`).
  - Separation and non-vacuity witnesses showing `X ^ p - X` over `ZMod p` fails Green's
    coprime-root assumption while satisfying `polyRingSarkozy_bound`
    (`zmod_X_pow_prime_sub_X_not_coprime`, `zmod_X_pow_prime_sub_X_bound`), together with concrete
    witnesses over `ZMod 2`.
- **Sections 1 and 4 — Finite-field Sárközy corollary (`FiniteFieldSarkozy.lean`)**:
  - Extension difference-free predicate `IsFieldPolyDiffFree` and extremal function
    `finiteFieldSarkozyMax` ($\eta_{F,f}(E)$).
  - Primitive-element power-basis reduction `finiteFieldSarkozyMax E f ≤ polyRingSarkozyMax f [E : F]`
    (`exists_isPolyDiffFree_of_isFieldPolyDiffFree`, `finiteFieldSarkozyMax_le_polyRingSarkozyMax`).
  - Uniform finite-field bounds over `GaloisField p n` (`finiteFieldSarkozy_bound_tExp`,
    `finiteFieldSarkozy_bound`) and over arbitrary finite fields of size $p^n$ (`1 ≤ n`) equipped
    with their canonical `ZMod p`-algebra structure (`finiteFieldSarkozy_bound_of_card_eq`,
    `fieldExtensionSarkozy_bound`, Corollary 1.5 and Equation (1)).
  - Concrete non-vacuity and contrast witnesses over `GaloisField 2 2` and `GaloisField 2 n`.
- **Historical integer-setting background (out of scope)**:
  - In Section 1 (`main.tex`, lines 82–90), Theorem 1.1 (Sárközy 1978,
    $\alpha(n)/n \to 0$ for square differences in $\{1, \dots, n\}$) and Theorem 1.2
    (Kamae–Mendès France 1978 generalization to $F \in \mathbb{Z}[x]$ with $F(0) = 0$) are quoted
    solely as classical integer-setting motivation and are neither proved in `arXiv:2212.12754v2`
    nor formalized here.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (`main.tex:127-202`) | Lemma 2.1 (`lem:weight1`), Lemma 2.2 (`lem:Poly`), Observation 2.3 (`obs:sum`), Lemma 2.4 (`lem:CLP`) | [`Papers/arxiv_2212_12754/Preliminaries.lean`](Papers/arxiv_2212_12754/Preliminaries.lean) | `exists_weight_poly_sum_ne_zero`, `finiteField_sum_pow_lt_card_sub_one`, `exists_poly_support_subset_range_of_sum_ne_zero`, `matrix_rank_eval_sub_le` |
| Section 1 (`main.tex:110-115`) & Section 3 (`main.tex:226-231`) | Equation (1) (`eq:t-exp`: $t_{q,k}$ formula, $t_{q,k} < q$, $k = 1$ behavior, $k \ge 2$ attainment) | [`Papers/arxiv_2212_12754/Preliminaries.lean`](Papers/arxiv_2212_12754/Preliminaries.lean) | `tExpD`, `tExpExp`, `tExpRatio`, `tExp`, `tExp_pos`, `tExp_lt_card`, `tExp_one_eq_one`, `one_lt_tExpRatio_one`, `not_exists_tExpRatio_eq_tExp_one`, `exists_tExpRatio_eq_tExp_of_two_le` |
| Section 1 (`main.tex:96-108`) & Section 3 (`main.tex:203-232`) | Theorem 1.3 (`thm:Green-S`), Theorem 1.4 (`thm:S`), Equation (1) (`eq:t-exp`), $T^q - T + 1$ necessity remark | [`Papers/arxiv_2212_12754/PolyRingSarkozy.lean`](Papers/arxiv_2212_12754/PolyRingSarkozy.lean) | `IsPolyDiffFree`, `polyRingSarkozyMax`, `green_polyRingSarkozy_bound_tExp`, `green_polyRingSarkozy_bound`, `polyRingSarkozy_bound_tExp`, `polyRingSarkozy_bound`, `exists_polyDiffFree_X_pow_card_sub_X_add_one`, `not_exists_power_saving_X_pow_card_sub_X_add_one`, `zmod_X_pow_prime_sub_X_not_coprime`, `zmod_X_pow_prime_sub_X_bound` |
| Section 1 (`main.tex:116-122`) & Section 4 (`main.tex:234-243`) | Corollary 1.5 (`cor:Fq`), Equation (1) (`eq:t-exp`) | [`Papers/arxiv_2212_12754/FiniteFieldSarkozy.lean`](Papers/arxiv_2212_12754/FiniteFieldSarkozy.lean) | `IsFieldPolyDiffFree`, `finiteFieldSarkozyMax`, `exists_isPolyDiffFree_of_isFieldPolyDiffFree`, `finiteFieldSarkozyMax_le_polyRingSarkozyMax`, `fieldExtensionSarkozy_bound`, `finiteFieldSarkozy_bound_tExp`, `finiteFieldSarkozy_bound`, `finiteFieldSarkozy_bound_of_card_eq` |
| Umbrella re-export | Re-exports all three modules under `namespace Papers.arxiv_2212_12754` | [`Papers/arxiv_2212_12754.lean`](Papers/arxiv_2212_12754/) | — |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_12754
lake exe axioms --module Papers.arxiv_2212_12754
```
