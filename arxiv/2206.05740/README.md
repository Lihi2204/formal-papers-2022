# Generators for the elliptic curve $E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$ (`arXiv:2206.05740`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Khazali, H. Daghigh, and A. Alidadi, *"Generators for the elliptic curve
$E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$"* (`arXiv:2206.05740v2`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `sorry`-free proofs built on canonical `Mathlib` and `TauCeti` carriers
(`WeierstrassCurve`, `WeierstrassCurve.IsGlobalMinimal`, `Point.canonicalHeight`,
`PointModTorsion`, and `Module.Basis`).

In accordance with the source text (`main.tex:158`) and the counterexamples documented in
[Formalization Notes](#formalization-notes), Theorem 2.3 (`theorem2_3_lb` / `theorem2_3`) and Theorem 1.1
(`theorem1_1`) explicitly assume squarefreeness of the reduced discriminant
$\Delta' = 4p^6 - 27q^4$ (`Squarefree (deltaPrime p q)`), Theorem 2.3 additionally requires
$P \neq \mathcal{O}$, Theorem 3.1 (`theorem3_1` / `theorem3_1_points`) uses $\le$ in place of strict $<$ for the
general regulator bound (with strict $<$ proved under nonzero Néron–Tate pairing in
`theorem3_1_strict_of_pairing_ne_zero` and verified for $(P_1, P_2)$ in
`silvNeronTatePairing_pointP1_pointP2_neg`), and the index bound $v < 3$ in the proof of Theorem
1.1 is established for all primes $p \ge 17$ (repairing the $17 \le p < 41$ range omitted by the
source estimate).

## Source & Attribution

- **Title**: *Generators for the elliptic curve $E_{(p,q)} : y^2 = x^3 - p^2x + q^2$*
- **Author(s)**: M. Khazali, H. Daghigh, A. Alidadi
- **Copyright**: Copyright © 2022 M. Khazali, H. Daghigh, A. Alidadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05740 (`arXiv:2206.05740v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Curve.lean`](Papers/arxiv_2206_05740/Curve.lean): integral/rational Weierstrass models `curvePQ` and `curvePQRat`,
  reduced discriminant `deltaPrime`, Weierstrass invariants ($c_4, c_6, b_2, b_4, b_6, b_8, \Delta$),
  non-divisibility $3, 5 \nmid \Delta'$, Silverman's canonical height normalization
  `silvCanonicalHeight P = (1 / 2) * P.canonicalHeight`, global minimality (Proposition 2.1), and
  triviality of rational torsion (`torsion_curvePQRat_eq_bot`).
- [`Points.lean`](Papers/arxiv_2206_05740/Points.lean): the rational points `pointP1 = (0, q)` and `pointP2 = (-p, q)`,
  the sum `pointP1 + pointP2 = (p, -q)`, $2$-indivisibility of $P_1$, $P_2$, and $P_1 + P_2$,
  $\mathbb{Z}$-linear independence in $E_{(p,q)}(\mathbb{Q})$ and modulo torsion, and oddness
  $2 \nmid v$ of the index determinant (`not_two_dvd_det_of_span`).
- [`HeightBounds.lean`](Papers/arxiv_2206_05740/HeightBounds.lean): Archimedean doubling estimates ($x(2Q) > p - 1$ and
  $1 < z < 5$), arithmetic duplication gcd bound $\gcd(F, G) \mid 4$ under
  `Squarefree (deltaPrime p q)`, upper bounds (Theorem 2.2 plus sharper one-doubling bounds
  `oneDoublingUB1`/`oneDoublingUB2`), and lower bound (Theorem 2.3, repaired with
  `Squarefree (deltaPrime p q)` and $P \neq \mathcal{O}$).
- [`BasisExtension.lean`](Papers/arxiv_2206_05740/BasisExtension.lean): $2$-dimensional Gauss lattice reduction for
  Theorem 3.1 (`theorem3_1`, `theorem3_1_points`), literal-hypothesis `theorem2_2` and
  `theorem2_3`, strict regulator bound under nonzero Néron–Tate pairing, verification of
  $\langle P_1, P_2 \rangle < 0$, index bound $< 3$ for all $p \ge 17$ (`sharp_rhs_lt_three`),
  and the main basis-extension theorem (Theorem 1.1).
- [`Errata.lean`](Papers/arxiv_2206_05740/Errata.lean): joint non-vacuity witness at $(p, q) = (17, 7)$ (`nonvacuity_17_7`)
  and verified counterexamples supporting the statement repairs and numeric-gap fixes.

## Source Correspondence

| Compiled TeX Item | Location | Lean Declaration(s) | Notes |
| :--- | :--- | :--- | :--- |
| Model $E_{(p,q)}$, $\Delta = 16\Delta'$, $c_4, c_6, b_i$ | `main.tex:128-168` | `curvePQ`, `curvePQRat`, `deltaPrime`, `curvePQ_c₄`, ... | Exact Weierstrass invariants |
| $3 \nmid \Delta'$, $5 \nmid \Delta'$ | `main.tex:158` | `not_three_dvd_deltaPrime`, `not_five_dvd_deltaPrime` | Unconditional for $3 \nmid p$, $5 \nmid p, q$ |
| Proposition 2.1 | `main.tex:161-166` | `isGlobalMinimal_curvePQRat` | Proved unconditionally for primes $p, q > 5$ |
| Theorem 2.2 | `main.tex:171-194` | `theorem2_2`, `theorem2_2_pointP1`, `theorem2_2_pointP2` | Plus sharper `oneDoublingUB1`, `oneDoublingUB2` |
| Theorem 2.3 | `main.tex:196-208` | `theorem2_3`, `theorem2_3_lb` | Repaired with `Squarefree (deltaPrime p q)` and `P ≠ 0` |
| Theorem 3.1 | `main.tex:214-225` | `theorem3_1_points`, `theorem3_1`, `theorem3_1_strict_of_pairing_ne_zero` | Uses $\le$ in general; $<$ holds when $\langle P'_1, P'_2 \rangle \neq 0$ |
| Theorem 1.1 | `main.tex:133-137` | `theorem1_1`, `theorem1_1_modTorsion` | Assumes `Squarefree (deltaPrime p q)` (`main.tex:158`); proved for all $p \ge 17$ |

## Formalization Notes

This section records verified statement discrepancies between the compiled source preprint
(`main.tex`, `arXiv:2206.05740v2`) and the formalized theorems,
together with machine-checked counterexamples and repairs in [`Errata.lean`](Papers/arxiv_2206_05740/Errata.lean) and
[`BasisExtension.lean`](Papers/arxiv_2206_05740/BasisExtension.lean), proved under standard Lean axioms.

### 1. Squarefreeness of $\Delta' = 4p^6 - 27q^4$ (`main.tex:158`)

- **Source statement**: Section 2 (`main.tex:158`) writes *"In a past research [Khazali–Daghigh 2019], we
  demonstrated that 3 and 5 $\nmid \Delta'$, but $\Delta'$ has no squares in this article"*, while
  omitting any squarefreeness condition from the statements of Theorem 1.1 (`main.tex:133-137`) and
  Theorem 2.3 (`main.tex:196-201`).
- **Counterexample**: Squarefreeness of $\Delta'$ does not follow from $p, q > 5$ being primes with
  $p > 2\sqrt[4]{2}\,q$. For $(p, q) = (113, 17)$, all hypotheses hold while
  $11^2 \mid \Delta'(113, 17) = 8327804755369$.
- **Lean verification**: `Papers.arxiv_2206_05740.not_squarefree_deltaPrime_113_17` and
  `Papers.arxiv_2206_05740.not_squarefree_deltaPrime_forall`.
- **Resolution**: `Squarefree (deltaPrime p q)` is included as an explicit hypothesis in
  `theorem2_3_lb`, `theorem2_3`, `theorem1_1_modTorsion`, and `theorem1_1` (matching the Section 2
  standing restriction), with joint non-vacuity verified at $(p, q) = (17, 7)$ in
  `nonvacuity_17_7`. Proposition 2.1 (`isGlobalMinimal_curvePQRat`) and Theorem 2.2 (`theorem2_2`)
  are proved unconditionally without `Squarefree (deltaPrime p q)`.

### 2. Missing Hypotheses in Theorem 2.3 (`main.tex:196-201`)

- **Source statement**: Theorem 2.3 (`main.tex:196-201`) asserts
  $\hat{h}(P) > \frac{1}{8}\log(\frac{p^4}{2}) - \frac{1}{3}\log(2) = LB$ for every
  $P \in E_{(p,q)}(\mathbb{Q})$ whenever $p, q > 5$ are primes with $p > 2\sqrt[4]{2}\,q$.
- **Counterexamples**:
  1. Even when $\Delta'(p, q)$ is squarefree (for instance $(p, q) = (17, 7)$), the identity point
     $P = \mathcal{O}$ has $\hat{h}(\mathcal{O}) = 0 < LB(17)$
     (`errata_theorem23_identity_point`, `not_theorem23_with_squarefree_at_zero`).
  2. When $\Delta'(p, q)$ is not squarefree, the local height sum in `main.tex:204-207` omits odd
     primes $r$ with $r^2 \mid \Delta'$, which can contribute negative local height
     $\hat{\lambda}_r(P) < 0$. On $E_{(137, 41)}$ (where $11^2 \mid \Delta'(137, 41)$), the
     infinite-order rational point $Q = (-1, 143)$ satisfies $\hat{h}(Q) < LB(137)$
     (`errata_theorem23_137_41`, `not_theorem23_unguarded`).
- **Resolution**: `theorem2_3_lb` and `theorem2_3` add the explicit hypotheses
  `Squarefree (deltaPrime p q)` and `P ≠ 0`.

### 3. Numeric Index Bound $v < 3$ in Proof of Theorem 1.1 (`main.tex:231-232`)

- **Source statement**: In the proof of Theorem 1.1 (`main.tex:231-232`), the authors bound the
  index by $v \le \frac{2}{\sqrt{3}}\frac{\sqrt{UB1 \cdot UB2}}{LB}$ and state *"The result of
  the calculation for all prime numbers $p \geqslant 41$ is $v < 3$"*.
- **Discrepancy**: The theorem hypothesis $p > 2\sqrt[4]{2}\,q$ with $q \ge 7$ allows primes
  $17 \le p \le 37$ (such as $(17, 7)$), for which the unrefined ratio using `UB1` and `UB2`
  exceeds $3$: proved for $p = 17$ and $p = 37$ in `errata_paper_rhs_gt_three_17`,
  `errata_paper_rhs_gt_three_37`, and `not_paper_rhs_lt_three_forall`.
- **Resolution**: `HeightBounds.lean` establishes sharper one-doubling upper bounds
  `oneDoublingUB1` and `oneDoublingUB2`, and `BasisExtension.lean` proves
  `(2 / √3) √(oneDoublingUB1 p * oneDoublingUB2 p) / theorem23_lb p < 3` for every $p \ge 17$
  (`sharp_rhs_lt_three`), recovering Theorem 1.1 across the entire range $p > 2\sqrt[4]{2}\,q$
  (while `paper_rhs_lt_three_of_fortyone_le` confirms the paper's estimate for $p \ge 41$).

### 4. Height Normalization and Regulator Inequality (`main.tex:148`, `main.tex:222`)

- **Canonical height normalization (`main.tex:148`)**: `main.tex:148` writes
  $\hat{h}(P) = \lim_{n \to \infty} h(2^n P) / 4^n$ without explicitly specifying the factor
  $\frac{1}{2}$ relative to the $x$-coordinate logarithmic height $h(x(P))$. Using the unhalved
  limit (`Point.canonicalHeight`), $P_1 = (0, 7)$ on $E_{(17, 7)}$ violates Theorem 2.2
  (`errata_unhalved_height_gt_ub1`, `not_unhalved_height_le_ub1`). Subsequent local-height formulas
  (`main.tex:154-207`) use Silverman's half-normalized height
  `silvCanonicalHeight P = (1 / 2) * P.canonicalHeight`, which is used throughout this
  formalization.
- **Strict inequality in Theorem 3.1 (`main.tex:222`)**: `main.tex:222` states
  $R(P'_1, P'_2) < \hat{h}(P'_1)\hat{h}(P'_2)$ for arbitrary independent points modulo torsion.
  By polarization, $R(P'_1, P'_2) = \hat{h}(P'_1)\hat{h}(P'_2) - \langle P'_1, P'_2 \rangle^2$,
  so strict inequality holds iff $\langle P'_1, P'_2 \rangle \neq 0$ (equality holds for
  orthogonal vectors in positive-definite $\mathbb{Z}$-bilinear forms, illustrated on
  $\mathbb{Z}^2$ in `errata_orthogonal_regulator_eq`). Accordingly, `theorem3_1` and
  `theorem3_1_points` prove $\le$, `theorem3_1_strict_of_pairing_ne_zero` proves strict $<$ under
  `⟨p₁, p₂⟩ ≠ 0`, and `silvNeronTatePairing_pointP1_pointP2_neg` proves $\langle P_1, P_2 \rangle < 0$
  on $E_{(p,q)}$.
