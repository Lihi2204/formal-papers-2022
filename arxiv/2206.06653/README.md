# Formalization of *C\*-algebraic Schoenberg Conjecture* (`arXiv:2206.06653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing K. Mahesh Krishna,
*"C\*-algebraic Schoenberg Conjecture"*, `arXiv:2206.06653v1` (14 June 2022, `SCHOENBERG.tex`),
together with their verified counterexamples and amended Lean statements.

---

### 1. Theorem 1.3 (, `SCHOENBERG.tex`, lines 127–134)

- **Source statement (`arXiv:2206.06653v1`, line 131)**:
  For a monic complex polynomial $P(z) = (z - a_1)\cdots(z - a_d)$ of degree $d \ge 2$ whose
  derivative $P'$ has zeros $b_1, \dots, b_{d-1}$, the third summand on the right-hand side of the
  Kushel–Tyaglov fourth-moment inequality is printed as
  $$\frac{1}{d^2}\left|\sum_{j=1}^d a_j^2 - \frac{1}{d^2}\left(\sum_{k=1}^d a_k\right)^2\right|^2$$
  with inner coefficient $\frac{1}{d^2}$.
- **Note**:
  In O. Kushel and M. Tyaglov, *"Circulants and critical points of polynomials"*, *J. Math. Anal.
  Appl.* **439**(2):634–650 (2016), the inner coefficient multiplying $\left(\sum_{k=1}^d a_k\right)^2$
  inside that term is $\frac{1}{d}$ rather than $\frac{1}{d^2}$:
  $$\frac{1}{d^2}\left|\sum_{j=1}^d a_j^2 - \frac{1}{d}\left(\sum_{k=1}^d a_k\right)^2\right|^2.$$
  With $\frac{1}{d^2}$ inside the absolute value, the printed inequality fails already at $d = 2$
  for $a_1 = 1 + i$, $a_2 = 1 - i$: here $P(z) = (z - (1 + i))(z - (1 - i)) = z^2 - 2z + 2$ has
  derivative $P'(z) = 2(z - 1)$ with unique zero $b_1 = 1$, so the left-hand side is $|b_1|^4 = 1$,
  whereas the printed right-hand side evaluates to
  $$-16 + 4 + \frac{1}{4}\left|0 - \frac{1}{4}\cdot 4\right|^2 + 20 - 8 = \frac{1}{4} < 1.$$
- **Lean counterexample and amended theorem (`ComplexPolynomials.lean`)**:
  - Printed right-hand side and counterexample:
    `Papers.arxiv_2206_06653.kushelTyaglovPrintedRHS`,
    `Papers.arxiv_2206_06653.isComplexDerivZeros_counterexample_two`,
    `Papers.arxiv_2206_06653.sum_norm_pow_four_counterexample_two`,
    `Papers.arxiv_2206_06653.kushelTyaglovPrintedRHS_counterexample_two`,
    `Papers.arxiv_2206_06653.not_kushel_tyaglov_printed`.
  - Amended theorem (with inner coefficient $\frac{1}{d}$, matching $\|M(a)^2\|_{\mathrm{F}}^2$ for
    Pereira's compression matrix $M(a)$):
    `Papers.arxiv_2206_06653.kushel_tyaglov` and
    `Papers.arxiv_2206_06653.kushel_tyaglov_roots`.

---

### 2. Conjecture 2.4 (, `SCHOENBERG.tex`, lines 187–201)

- **Source statement (`arXiv:2206.06653v1`, lines 189–199)**:
  Conjecture 2.4 formulates a C\*-algebraic analogue of Theorem 1.3. Lines 192 and 198 carry over
  the inner coefficient $\frac{1}{d^2}$ in
  $\sum_{j=1}^d a_j^2 - \frac{1}{d^2}\left(\sum_{k=1}^d a_k\right)^2$, and lines 189, 191, and 199
  write $n$ in place of the degree $d$ in $n \in \mathbb{N} \setminus \{1\}$ and in two summation
  upper limits $\sum_{j=1}^n$ over the $d$-tuple $a_1, \dots, a_d$.
- **Note**:
  Because $\mathcal{A} = \mathbb{C}$ is a commutative C\*-algebra, the printed $\frac{1}{d^2}$
  inner coefficient causes Conjecture 2.4 to fail even on $\mathcal{A} = \mathbb{C}$ at $d = 2$ for
  the same polynomial $P(z) = (z - (1 + i))(z - (1 - i))$. Replacing the inner $\frac{1}{d^2}$ by
  $\frac{1}{d}$ (and writing $d$ uniformly for the summation bound) restores agreement with the
  scalar Kushel–Tyaglov theorem on $\mathbb{C}$ and makes the conjecture hold on every commutative
  C\*-algebra for all $d \ge 2$. (Over noncommutative C\*-algebras such as $M_2(\mathbb{C})$, both
  variants fail at $d = 2$, as shown in `CStarPolynomials.lean`.)
- **Lean counterexample and amended statements (`CStarPolynomials.lean`, `CommutativeBridge.lean`)**:
  - Both formulations are defined:
    `Papers.arxiv_2206_06653.CStarKushelTyaglovConjecturePrintedAt` /
    `Papers.arxiv_2206_06653.CStarKushelTyaglovConjecturePrinted` (printed $\frac{1}{d^2}$ inner
    coefficient) and `Papers.arxiv_2206_06653.CStarKushelTyaglovConjectureAt` /
    `Papers.arxiv_2206_06653.CStarKushelTyaglovConjecture` /
    `Papers.arxiv_2206_06653.NonUnitalCStarKushelTyaglovConjectureAt` (repaired $\frac{1}{d}$
    inner coefficient).
  - Scalar C\*-algebra disproof of the printed $\frac{1}{d^2}$ variant at $d = 2$:
    `Papers.arxiv_2206_06653.not_cstarKushelTyaglovConjecturePrintedAt_complex_two`.
  - Validity of the $\frac{1}{d}$ formulation on all commutative C\*-algebras for all $d \ge 2$:
    `Papers.arxiv_2206_06653.commCStar_cstarKushelTyaglovConjectureAt` and
    `Papers.arxiv_2206_06653.nonUnitalCommCStar_kushelTyaglovConjectureAt`.

## Source & Attribution

- **Title**: *C\*-algebraic Schoenberg Conjecture*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2022 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06653 (`arXiv:2206.06653v1`, 14 June 2022); arXiv math.OA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Mathematical Summary

This directory formalizes the mathematical content of K. Mahesh Krishna, *"C\*-algebraic Schoenberg
Conjecture"*, `arXiv:2206.06653v1`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external megatheorems:

1. **Classical complex polynomial inequalities (Section 1)**:
   We prove all three cited complex polynomial derivative-zero inequalities in Lean with standard
   axioms via Pereira's projection-compression differentiator matrix
   $M(a) = Q_d \mathrm{diag}(a_1, \dots, a_d) Q_d$ ($Q_d = I_d - \frac{1}{d} J_d$) and Schur's
   eigenvalue–Frobenius inequality:
   - the **Schoenberg Conjecture / Malamud–Pereira theorem** (`schoenberg_malamud_pereira`,
     `schoenberg_malamud_pereira_roots`);
   - the **Kushel–Tyaglov theorem** (`kushel_tyaglov`, `kushel_tyaglov_roots`, repairing the
     printed inner coefficient $\frac{1}{d^2}$ to $\frac{1}{d}$; see `## Formalization Notes`);
   - the centered **de Bruin–Sharma Conjecture / Cheung–Ng theorem**
     (`de_bruin_sharma_cheung_ng`, `de_bruin_sharma_cheung_ng_roots`).

2. **C\*-algebraic polynomials, conjectures, and degree-$2$ theorems (Section 2)**:
   We formalize ordered linear-factor polynomials and formal hat-omission derivatives over both
   unital rings (`cstarPoly`, `cstarPolyDeriv`, `IsCStarDerivFactorization`) and general non-unital
   rings (`nonUnitalPoly`, `nonUnitalPolyDeriv`, `IsNonUnitalDerivFactorization`), establish their
   equivalence with ordinary polynomial evaluation/differentiation over commutative rings and with
   directional differentiation along $1$ in normed $\mathbb{R}$-algebras (`hasDerivAt_cstarPoly`),
   formalize Conjectures 2.1, 2.3, and 2.4 in both unital (`[CStarAlgebra A]`) and general
   (`[NonUnitalCStarAlgebra A]`) settings, and prove the degree-$2$ positive results (Theorem 2.2
   and the line 186 degree-$2$ observation for Conjecture 2.3) in full unital and non-unital
   generality.

3. **Resolution on commutative vs. noncommutative C\*-algebras**:
   - **Commutative C\*-algebras (positive for all $d \ge 2$)**: Using minimal unitization
     `Unitization ℂ A` and Gelfand duality (`gelfandStarTransform`), we prove that Conjecture 2.1,
     Conjecture 2.3, and the $\frac{1}{d}$ formulation of Conjecture 2.4 hold unconditionally for
     all $d \ge 2$ on every unital (`[CommCStarAlgebra A]`) and non-unital
     (`[NonUnitalCommCStarAlgebra A]`) commutative C\*-algebra.
   - **Noncommutative C\*-algebras (explicit counterexamples in $M_2(\mathbb{C})$)**: We construct
     explicit $2 \times 2$ complex matrix polynomials in `CStarMatrix (Fin 2) (Fin 2) ℂ` showing
     that Conjecture 2.4 (both the $\frac{1}{d}$ and printed $\frac{1}{d^2}$ variants) fails at
     $d = 2$ and that Conjectures 2.1 and 2.3 fail at $d = 3$.

---

## Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`namespace Papers.arxiv_2206_06653`) |
|:--- |:--- |:--- |
| Section 1: Conjecture 1.1, Conjecture 1.2, Theorem 1.3 | `ComplexPolynomials.lean` | `complexFactorPoly`, `IsComplexDerivZeros`, `pereiraProj`, `pereiraMatrix`, `schoenberg_malamud_pereira`, `schoenberg_malamud_pereira_roots`, `de_bruin_sharma_cheung_ng`, `de_bruin_sharma_cheung_ng_roots`, `kushel_tyaglov`, `kushel_tyaglov_roots`, `not_kushel_tyaglov_printed` |
| Section 2: C\*-polynomials, Conjecture 2.1, Theorem 2.2, Conjecture 2.3, line 186 observation, Conjecture 2.4, noncommutative disproofs | `CStarPolynomials.lean` | `cstarPoly`, `cstarPolyDeriv`, `IsCStarDerivFactorization`, `nonUnitalPoly`, `nonUnitalPolyDeriv`, `IsNonUnitalDerivFactorization`, `hasDerivAt_cstarPoly`, `CStarSchoenbergConjecture`, `CStarDeBruinSharmaConjecture`, `CStarKushelTyaglovConjecture`, `cstarSchoenbergConjectureAt_two`, `nonUnitalCStarSchoenbergConjectureAt_two`, `cstarDeBruinSharmaConjectureAt_two`, `nonUnitalCStarDeBruinSharmaConjectureAt_two`, `not_cstarSchoenbergConjecture`, `not_cstarDeBruinSharmaConjecture`, `not_cstarKushelTyaglovConjecture` |
| Scalar `ℂ` bridges, commutative C\*-algebra theorems (`d ≥ 2`), infinite-dimensional witnesses | `CommutativeBridge.lean` | `isCStarDerivFactorization_complex_iff`, `cstarSchoenbergConjectureAt_complex`, `cstarDeBruinSharmaConjectureAt_complex`, `cstarKushelTyaglovConjectureAt_complex`, `not_cstarKushelTyaglovConjecturePrintedAt_complex_two`, `commCStar_cstarSchoenbergConjectureAt`, `commCStar_cstarDeBruinSharmaConjectureAt`, `commCStar_cstarKushelTyaglovConjectureAt`, `nonUnitalCommCStar_schoenbergConjectureAt`, `nonUnitalCommCStar_deBruinSharmaConjectureAt`, `nonUnitalCommCStar_kushelTyaglovConjectureAt`, `iccWitness_joint_cstar_inequalities`, `prodWitness_degree_two_schoenberg`, `c0NatWitness_joint_nonUnital_inequalities` |
| Top-level umbrella export | `Papers/arxiv_2206_06653.lean` | Re-exports `ComplexPolynomials`, `CStarPolynomials`, and `CommutativeBridge` |
