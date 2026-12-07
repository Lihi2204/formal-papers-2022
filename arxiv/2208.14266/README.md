# Sets Avoiding Full-Rank Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohamed Omar**, *Sets Avoiding Full-Rank Three-Point Patterns in
$(\mathbb{F}_q^n)^k$ Are Exponentially Small*, `arXiv:2208.14266v1` (`arXiv:2208.14266`, August 30,
2022).

## Source & Attribution

- **Title**: *Sets Avoiding Full-Rank Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small*
- **Author(s)**: Mohamed Omar
- **Copyright**: Copyright © 2022 Mohamed Omar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14266 (`arXiv:2208.14266`, formalized version `arXiv:2208.14266v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate reduction, example, theorem, and corollary in `arXiv:2208.14266v1`
is formalized inside `namespace Papers.arxiv_2208_14266` and verified strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms
or unproved conjecture hypotheses. In particular, Tao's diagonal tensor slice-rank theorem for
order-`k` tensors (`k ≥ 2`), Naslund's generating-function bound on degree-bounded monomials, and
the explicit estimates $0.8414 q \leq c_q \leq 0.9184 q$ (`3 ≤ q`) from Proposition 4.12 of
Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017) are all proved from first
principles.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_14266/Defs.lean` | Core definitions and APIs for order-`k` slice rank (`IsSlice`, `HasSliceRankLeK`, `enatSliceRank`, `sliceRank`), matrix-generated `(m + 1)`-point and three-point patterns (`matrixAction`, `IsRPointPattern`, `AvoidsRPointPattern`, `IsFullRankPattern`, `IsThreePointPattern`, `AvoidsThreePointPattern`, `IsFullRankThreePointPattern`), the slice-rank exponential base (`sliceRankObj`, `sliceRankConst`, `lowDegreeMonomialCount`), and finite-field plane quadratic geometry (`planeDot`, `planeDistSq`, `IsRightIsoscelesTriple`, `AvoidsRightIsosceles`, `IsEquilateralTriangle`, `AvoidsEquilateralTriangles`, `planeSpread`). |
| `Papers/arxiv_2208_14266/SliceRank.lean` | Equivalence with ternary `HasSliceRankLe` (`hasSliceRankLeK_three_iff_hasSliceRankLe`), Tao's diagonal tensor slice-rank theorem (`tao_slice_rank`, ), the $(\mathbb{Z}/3\mathbb{Z})^3$ quadratic slice-rank-`2` example (`not_isSlice_elemSymmTwoF3`, `sliceRank_elemSymmTwoF3`), arity sharpness at `k = 1` (`sliceRank_const_one_finOne`), and the finite-field reduced polynomial slice-rank bound (`sliceRank_eval_mvPolynomial_le`). |
| `Papers/arxiv_2208_14266/ConstantBounds.lean` | Generating-function / Chernoff bounds on `lowDegreeMonomialCount` (`lowDegreeMonomialCount_le_rpow`, `lowDegreeMonomialCount_le_sliceRankConst_pow`), attainment of $\min_{0 < x < 1}$ (`exists_isMinOn_sliceRankObj`), the `r ≥ 4` Chernoff threshold (`card_le_rPointChernoffObj_of_four_le`), exact benchmark $c_2 = 3 / 2^{2/3}$ (`sliceRankConst_two`), and $0.8414 q \leq c_q \leq 0.9184 q$ for all $q \geq 3$ (`sliceRankConst_bounds`). |
| `Papers/arxiv_2208_14266/PatternGeometry.lean` | Full-rank `(m + 1)`-point indicator polynomial `patternIndicatorPoly` and diagonalization on pattern-avoiding sets (`eval_patternIndicatorPoly_diagonal`), generating matrices and reductions for right-angled isosceles triples, $45^\circ$ isosceles triples and spread over $\mathbb{F}_7$, equilateral triangles (including the $\mathbb{F}_{11}$ example), and non-vacuity subspace constructions (`xAxisFinset`). |
| `Papers/arxiv_2208_14266/MainTheorem.lean` | General `(m + 1)`-point bounds (`avoiding_fullRankRPoint_card_le_monomialCount`, `avoiding_fullRankRPoint_card_le_chernoff`), the main theorem (`main_theorem`, `main_theorem_of_three_le_card`, `avoiding_fullRankThreePoint_card_le`, ), Kovač's right-angled isosceles corollary (`corollary_right_isosceles`, ), the $45^\circ$ extension (`avoiding_fortyFiveDeg_card_le`), the equilateral triangle corollary (`corollary_equilateral`, ), and intended-domain non-vacuity witnesses (`main_and_isosceles_nonvacuity_f5`, `equilateral_corollary_nonvacuity_f11`). |
| `Papers/arxiv_2208_14266.lean` | Top-level umbrella module re-exporting all modules of the formalization. |

## Formalization Notes

All numbered theorems and corollaries in `arXiv:2208.14266v1` (,
, , and ) hold as stated under
the paper's standing assumptions. We record one typographical discrepancy in an illustrative
display equation in Section 2:

1. **Extraneous square roots in the illustrative spread denominator (`Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, Section 2, lines 185–188, `arXiv:2208.14266v1`)**:
   In the geometric discussion following Corollary 3 for $q = 7$ and
   $M_2 = \begin{pmatrix} 5 & -5 \\ 5 & 5 \end{pmatrix}$, the display formula for the finite-field
   spread at the first vertex is printed as
   $$1 - \frac{\left(m \cdot (5m - 5n) + n \cdot (5m + 5n)\right)^2}{\sqrt{m \cdot m + n \cdot n}\,\sqrt{(5m - 5n) \cdot (5m - 5n) + (5m + 5n) \cdot (5m + 5n)}},$$
   followed by the statement that this expression simplifies to $1 - 5^2$, citing B. Lund, T. Pham,
   and L. A. Vinh, *Distinct spreads in vector spaces over finite fields*, Discrete Applied
   Mathematics 239 (2018), 154–158. In the cited definition of finite-field spread (the quadratic
   analogue of $\sin^2 \theta = 1 - \frac{(u \cdot v)^2}{\|u\|^2 \|v\|^2}$), the denominator is the
   product of squared norms $(u \cdot u)(v \cdot v)$ without square roots. With square roots in the
   denominator, the numerator is homogeneous of degree $4$ in $(m, n)$ whereas the denominator has
   degree $2$: for example, over $\mathbb{F}_7$ at $n = 1$ with $d = (m, n') = ([2], [0])$, both
   squared norms equal $4 = (\pm 2)^2 \neq 0$, yet for every pair of square roots $r_1, r_2 \in
   \mathbb{F}_7$ satisfying $r_1^2 = 4$ and $r_2^2 = 4$, the printed expression evaluates to either
   $6$ (when $r_1 = r_2$) or $3$ (when $r_1 = -r_2$), neither of which equals $1 - 5^2 = 4$ in
   $\mathbb{F}_7$ (`Papers.arxiv_2208_14266.spread_sqrt_denominator_discrepancy_f7` in
   `Papers/arxiv_2208_14266/PatternGeometry.lean`). Using the standard square-root-free spread
   `planeSpread u v = 1 - (planeDot u v) ^ 2 / (planeDot u u * planeDot v v)`, the identity
   `planeSpread d (matrixAction (fortyFiveDegM₂ 5) d) = 1 - 5 ^ 2` holds for all non-isotropic
   vectors $d \in (\mathbb{F}_7^n)^2$ (`Papers.arxiv_2208_14266.planeSpread_fortyFiveDeg_f7`).
