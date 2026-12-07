# Position of the Centroid of a Planar Convex Body (`arXiv:2202.01815v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Lassak, *Position of the centroid of a planar convex body*
(`arXiv:2202.01815v4`, `arXivCentroid.tex`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Result

For every planar convex body $A \subset \mathbb{R}^2$ (`Convex.IsConvexBody A`) and every
affine-regular hexagon $H_A$ inscribed in $A$ with center $c$
(`IsInscribedAffineRegularHexagon H c A`), the centroid of $A$ lies in the homothety
$\frac{4}{21} H_A$ of ratio $4 / 21$ centered at $c$:

- `Papers.arxiv_2202_01815.centroid_mem_homothety_hexagon`:
  $\mathrm{centroid}(A) \in \{ \frac{4}{21}(x - c) + c \mid x \in H_A \}$.
- `Papers.arxiv_2202_01815.sharpnessPentagon`,
  `Papers.arxiv_2202_01815.exists_sharpness_pentagon`,
  `Papers.arxiv_2202_01815.four_div_21_optimal`:
  the pentagon $P(2) = \bar{a}_2 a_3 a_4 a_5 a_6$ with inscribed canonical hexagon
  $H_0 = a_1 \dots a_6$ centered at $(0, 0)$ has centroid $(0, 4/21)$ on the boundary of
  $\frac{4}{21} H_0$, establishing that no smaller ratio $r < 4/21$ holds in general.

## Module Map

- `Papers/arxiv-2202.01815.lean`: root export module importing all six formalization modules.
- `Papers/arxiv-2202.01815/HeptagonAlgebra.lean`: threshold cubic $w^3 + w^2 - 2w - 4$ and root
  $w_0$ (`lassakCubicPoly`, `lassakW0`), heptagon centroid formula Eq. (2) (`heptagonCenY`),
  truncation equivalence Eq. (3) (`partTwo_integral_le_iff`), derivative and maximizer $z_w$
  Eqs. (4)–(5) (`hasDerivAt_heptagonCenY`, `lassakZw`), bivariate bound Eqs. (6)–(7)
  (`heptagonCenY_le_four_div_21`), Parts 5, 7, 8 estimates (`two_thirds_p1Y_eq_heptagonCenY`,
  `triangleP1A6M1CenY_le`, `heptagonCenY_one_le`, `heptagonCenY_one_le_two_thirds_m1`),
  Part 7 cleared-radical equivalences (`part7_cleared_radical_eq`, `part7_ineq_iff_quintic`), and
  counterexamples for printed algebraic proof discrepancies (`not_printed_eq4_deriv`,
  `not_part5_linear_lower_bound`, `not_part7_h_equiv`).
- `Papers/arxiv-2202.01815/SegmentMonotonicity.lean`: ray-from-vertex vertical moment bounds on
  planar triangles (`triangle_subset_secondCoord_le`, `triangle_sdiff_secondCoord_ge`) used in
  Parts 5, 7, and 8.
- `Papers/arxiv-2202.01815/HexagonStar.lean`: planar centroid coordinates and finite-union
  decomposition Eq. (1) (`cenX_biUnion_eq`, `cenY_biUnion_eq`), planar Steiner symmetrization
  convexity (`convex_steinerSymmetral_plane`, `cenY_steinerSymmetral_horiz`), affine-regular
  hexagons (`IsAffineRegularHexagon`, `IsInscribedAffineRegularHexagon`, `rotHex`), star
  over-approximation $A \subseteq S(H_0)$ (`subset_starOverCanonicalHexagon`), and upper truncation
  removing $T_4, T_5, T_6$ (`upperTruncate`, `upperTruncate_spec`).
- `Papers/arxiv-2202.01815/HeptagonGeometry.lean`: planar heptagon $G(w, z)$ and pentagon $P(w)$
  (`lassakHeptagon`, `lassakPentagon`), area and vertical centroid formulas Part 1 Eq. (2)
  (`cenY_lassakHeptagon_eq`), supporting lines $L_1, L_2$ with apex $u = (0, w)$
  (`exists_supporting_apex`), containment $A \subseteq P(w)$ (`subset_lassakPentagon`), and wing
  splitting along $a_6 p_1(z)$ (`wingRight_one_subset_union`).
- `Papers/arxiv-2202.01815/CentroidBound.lean`: half-plane intersection characterization and
  convexity of $G(w, z)$ (`lassakHeptagon_eq_halfspaces`, `convex_lassakHeptagon`), and assembly
  of Parts 2–7 (`cenY_le_four_div_21_of_ge_w0`) and Part 8 (`cenY_le_four_div_21_of_le_w0`).
- `Papers/arxiv-2202.01815/MainTheorem.lean`: horizontal Steiner symmetrization invariance of
  $H_0$ and $S(H_0)$, the main theorem `centroid_mem_homothety_hexagon`, sharpness of $4 / 21$
  (`sharpnessPentagon`, `exists_sharpness_pentagon`, `four_div_21_optimal`), and geometric
  counterexamples for printed intermediate proof claims in Parts 5, 7, and 8
  (`not_part5_wing_centroid_and_eq8`, `not_part7_outerCap_cenY_le`,
  `not_part8_wing_centroid_and_le`).

Supporting general convex-body centroid theory (`Convex.IsConvexBody`, `Convex.centroid`, affine
and isometric equivariance, finite-union decomposition, difference-set centroid monotonicity, and
Steiner symmetral centroid projection) resides in `PaperLib/Geometry/Convex/Centroid.lean`.

## Scope

- Every theorem, lemma, and sharpness statement in `arXiv:2202.01815v4` is formalized and verified
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
  axioms or open conjectures.
- Six intermediate algebraic or geometric proof steps in `arXiv:2202.01815v4` (Section 2, Parts 3,
  5, 7, and 8) do not hold as printed; each is documented with a compiling counterexample and
  replaced by a verified argument (see `## Formalization Notes`).

## Formalization Notes

All main results of Marek Lassak, *Position of the centroid of a planar convex body*
(`arXiv:2202.01815v4`, `arXivCentroid.tex`) hold as stated. During
formalization, six intermediate algebraic or geometric claims in Section 2 (Parts 3, 5, 7, and 8)
were found not to hold as printed; each is witnessed by a compiling counterexample in
`Papers/arxiv-2202.01815/HeptagonAlgebra.lean` or `Papers/arxiv-2202.01815/MainTheorem.lean` and
repaired in the formal proof.

### 1. Missing factor $w$ in Eq. (4) (Section 2, Part 3)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 3, Eq. (4), line 221).
- **Note**: For $w \in [w_0, 2]$, the numerator of the partial derivative
  $\bigl(\frac{\nu}{\delta}\bigr)'_z$ is printed as
  $$2(w - 2)\bigl(4z^2(-w^2 + 3w - 2) + 4z(w^2 + 4w - 5) + w^4 - w^3 - 12w^2\bigr),$$
  omitting a factor of $w$ in the middle term $4z(w^2 + 4w - 5)$.
- **Counterexample**: `Papers.arxiv_2202_01815.not_printed_eq4_deriv` proves that at
  $w = 7/4 \in [w_0, 2]$ and $z = 1/2$, the printed expression does not equal the derivative of
  `heptagonCenY (7 / 4)` at $1/2$.
- **Formalization**: Including the factor $w$ (`4 * w * z * (w ^ 2 + 4 * w - 5)` in `heptagonQuad`)
  gives the exact derivative formula `hasDerivAt_heptagonCenY` and the exact maximizer $z_w$ in
  Eq. (5).

### 2. Wing centroid formula and direction of Eq. (8) (Section 2, Part 5)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 5, Eq. (8), lines 304–310).
- **Note**: For $w \in [w_0, 2]$, Part 5 states
  $\mathrm{cen}_y(a_1 a_6 p_1) = \bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2$, deduces
  $\mathrm{cen}_y(V) \ge \bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2$, and asserts in Eq. (8) that to
  obtain $\mathrm{cen}_y(V) \ge \mathrm{cen}_y(G)$ it suffices to prove
  $\bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2 \le \mathrm{cen}_y(G)$. Since $a_1 = (1, 1)$,
  $a_6 = (2, 0)$, and $p_1 = \bigl(z_w \frac{2}{w} + 1,\, z_w \frac{2 - 2w}{w} + 1\bigr)$, the
  vertical centroid of $a_1 a_6 p_1$ is instead $\bigl(2 + z_w \frac{2 - 2w}{w}\bigr)/3$ (as
  computed in Part 1, line 166). Moreover, Eq. (8) tests the inequality in the opposite direction
  from $\mathrm{cen}_y(V) \ge \mathrm{cen}_y(G)$: for every $w \in [w_0, 2)$,
  $\bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2 < \frac{2}{3}\bigl(z_w \frac{2 - 2w}{w} + 1\bigr) =
  \mathrm{cen}_y(G(w, z_w))$, so a lower bound of $\bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2$ on
  $\mathrm{cen}_y(V)$ cannot establish $\mathrm{cen}_y(V) \ge \mathrm{cen}_y(G)$.
- **Counterexample**: `Papers.arxiv_2202_01815.not_part5_wing_centroid_and_eq8` proves at
  $w = 7/4 \in [w_0, 2]$ that $\mathrm{cen}_y(a_1 a_6 p_1) \ne \bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2$
  and $\bigl(z_w \frac{2 - 2w}{w} + 1\bigr)/2 < \mathrm{cen}_y(G(w, z_w))$.
- **Formalization**: Ray-from-vertex monotonicity (`triangle_sdiff_secondCoord_ge` in
  `SegmentMonotonicity.lean` and `wingRight_sdiff_moment_ge` / `heptagon_sdiff_moment_ge` in
  `CentroidBound.lean`) yields the sharp lower bound
  $\int_{V_1} y \ge \frac{2}{3}\bigl(z_w \frac{2 - 2w}{w} + 1\bigr)\,\mathrm{area}(V_1)$, and
  `two_thirds_p1Y_eq_heptagonCenY` proves
  $\frac{2}{3}\bigl(z_w \frac{2 - 2w}{w} + 1\bigr) = \mathrm{cen}_y(G(w, z_w))$ for all
  $w \in (1, 2)$, giving $\mathrm{cen}_y(V) \ge \mathrm{cen}_y(G(w, z_w))$ directly.

### 3. Linear lower bound for $z_w$ in Part 5 (Section 2, Part 5)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 5, lines 327–336).
- **Note**: Part 5 asserts that the curve $z = z_w$ for $w \in [w_0, 2]$ lies above the
  line $z = -\frac{5}{7}w + \frac{15}{7}$, i.e., $-\frac{5}{7}w + \frac{15}{7} \le z_w$ on
  $[w_0, 2]$ (line 328 also prints the intersection of $w = 2$ and $z = -\frac{5}{7}w + \frac{15}{7}$
  as $(2, 13/21)$ rather than $(2, 5/7)$). As $w \to 2^-$, $z_w$ has left derivative
  $-\frac{437}{686} \approx -0.6370 > -\frac{5}{7} = -\frac{490}{686} \approx -0.7143$, so the
  curve drops below the line for $w$ close to $2$.
- **Counterexample**: `Papers.arxiv_2202_01815.not_part5_linear_lower_bound` proves that
  $w = 19/10 \in [w_0, 2]$ satisfies $-\frac{5}{7} \cdot \frac{19}{10} + \frac{15}{7} > z_{19/10}$.
- **Formalization**: `Papers.arxiv_2202_01815.two_thirds_p1Y_eq_heptagonCenY` proves
  $\frac{2}{3}\bigl(z_w \frac{2 - 2w}{w} + 1\bigr) = \mathrm{cen}_y(G(w, z_w))$ directly from
  `heptagonQuad w (lassakZw w) = 0`, bypassing the triangle enclosure completely.

### 4. Algebraic simplification to $h(w) \ge 0$ in Part 7 (Section 2, Part 7)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 7, lines 394–399).
- **Note**: For $w \in [w_0, 2]$, Part 7 asserts that substituting $z_w$ into
  $7 z_w (2 - 2w) \le 4w - 14$ simplifies to the equivalent inequality $h(w) \ge 0$, where
  $$h(w) = 49w^6 - 196w^5 + 105w^4 + 1946w^2 + 1800w - 400,$$
  and then verifies $h(w) \ge 0$ for all $w \ge 1$. For $w \in (1, 2)$, clearing $(2 - w) > 0$
  and the radical in $7 z_w (2 - 2w) \le 4w - 14$ instead yields
  $$0 \le 49w^2(2w^4 + 4w^3 - w^2 - 6w + 1) - (7w^3 + 32w^2 - 57w + 28)^2
    = (w - 2)(49w^5 - 154w^4 - 583w^3 + 1796w^2 - 1400w + 392)$$
  (`part7_cleared_radical_eq`), or equivalently across $(1, 2]$ without the extraneous factor
  $w - 2$,
  $$49w^5 - 154w^4 - 583w^3 + 1796w^2 - 1400w + 392 \le 0$$
  (`part7_ineq_iff_quintic`). The polynomial $h(w)$ neither matches the cleared-radical polynomial
  on $[w_0, 2]$ (for example at $w = 7/4$) nor agrees in truth value with
  $7 z_w(2 - 2w) \le 4w - 14$ on $(1, 2]$ (at $w = 7/5$, $h(7/5) > 0$ while
  $7 z_{7/5}(2 - 2 \cdot \frac{7}{5}) > 4 \cdot \frac{7}{5} - 14$).
- **Counterexample**: `Papers.arxiv_2202_01815.not_part7_h_equiv` witnesses both the
  cleared-radical polynomial mismatch at $w = 7/4 \in [w_0, 2]$ and the equivalence failure at
  $w = 7/5 \in (1, 2]$.
- **Formalization**: For $w \in [w_0, 2]$, `Papers.arxiv_2202_01815.triangleP1A6M1CenY_le` deduces
  $\frac{1}{3}\bigl(z_w \frac{2 - 2w}{w} + 1 + \frac{2 - w}{w}\bigr) \le \frac{4}{21}$ directly
  from `two_thirds_p1Y_eq_heptagonCenY`, `heptagonCenY_lassakZw_le`, and $w_0 > 33/20 > 14/9$.

### 5. Subset centroid inequality $\mathrm{cen}_y(A_1'') \le \mathrm{cen}_y(p_1 a_6 m_1)$ (Section 2, Part 7)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 7, lines 403–406).
- **Note**: For $w \in [w_0, 2]$ and $A_1'' = A \cap p_1 a_6 m_1$, Part 7 asserts that
  $\mathrm{cen}_y(A_1'') \le \mathrm{cen}_y(p_1 a_6 m_1)$ (and symmetrically
  $\mathrm{cen}_y(A_2'') \le \mathrm{cen}_y(p_2 a_3 m_2)$). Because $y(p_1) > y(m_1)$, a convex
  subset $A_1''$ containing $a_6$ and concentrated near the upper edge $a_6 p_1$ can have vertical
  centroid strictly exceeding $\mathrm{cen}_y(p_1 a_6 m_1) = \frac{1}{3}(y(p_1) + y(m_1))$ (up to
  $\frac{2}{3} y(p_1)$).
- **Counterexample**: `Papers.arxiv_2202_01815.not_part7_outerCap_cenY_le` constructs at
  $w = 7/4 \in [w_0, 2]$ and $z' = (z_{7/4} + 1)/2$ the symmetric heptagon $A = G(7/4, z')$,
  proves that $A$ satisfies every standing and local hypothesis of Parts 1–7 (convex body,
  $H_0$ inscribed, upper-truncated, symmetric across $x = 0$, supported by $L_1, L_2$ at apex
  $(0, 7/4)$), and shows that $A_1'' = A \cap p_1 a_6 m_1 = p_1 a_6 p_1(z')$ satisfies
  $\mathrm{cen}_y(p_1 a_6 m_1) < \mathrm{cen}_y(A_1'')$.
- **Formalization**: Rather than comparing $\mathrm{cen}_y(A_1'')$ to $\mathrm{cen}_y(p_1 a_6 m_1)$,
  `outerCapRight_moment_le` (`CentroidBound.lean`) applies `triangle_subset_secondCoord_le`
  (`SegmentMonotonicity.lean`) from vertex $a_6$ to prove
  $\int_{A_1''} y \le \frac{2}{3} y(p_1(z_w))\,\mathrm{area}(A_1'') =
  \mathrm{cen}_y(G(w, z_w))\,\mathrm{area}(A_1'') \le \frac{4}{21}\,\mathrm{area}(A_1'')$,
  which combines with Part 6 to yield $\mathrm{cen}_y(A) \le 4/21$ in
  `cenY_le_four_div_21_of_ge_w0`.

### 6. Wing centroid formula and reversed inequality in Part 8 (Section 2, Part 8)

- **Compiled location**: `arXivCentroid.tex` (`arXiv:2202.01815v4`,
  Section 2, Part 8, lines 429–431).
- **Note**: For $w \in [1, w_0]$, $P = G(w, 1)$, and right wing $W_1 = a_1 a_6 m_1$,
  Part 8 states $\mathrm{cen}_y(a_1 a_6 m_1) = \frac{4 - 2w}{3w}$ and deduces
  $\mathrm{cen}_y(V_1) \le \frac{4 - 2w}{3w}$ and $\mathrm{cen}_y(V) \le \frac{4 - 2w}{3w}$
  (whereas lines 433–435 immediately require $\mathrm{cen}_y(V) \ge \frac{4 - 2w}{3w} \ge
  \mathrm{cen}_y(P)$). Since $a_1 = (1, 1)$, $a_6 = (2, 0)$, and
  $m_1 = \bigl(\frac{2 + w}{w}, \frac{2 - w}{w}\bigr)$, the actual vertical centroid of
  $a_1 a_6 m_1$ is $\frac{2}{3w} > \frac{4 - 2w}{3w}$ for all $w \in (1, w_0]$, and removing the
  full wing gives $\mathrm{cen}_y(V_1) = \frac{2}{3w} > \frac{4 - 2w}{3w}$, violating
  $\mathrm{cen}_y(V_1) \le \frac{4 - 2w}{3w}$.
- **Counterexample**: `Papers.arxiv_2202_01815.not_part8_wing_centroid_and_le` constructs at
  $w = 3/2 \in [1, w_0]$ the symmetric body $A = G(3/2, 0)$, proves that $A$ satisfies every
  standing and local hypothesis of Part 8, and shows
  $\mathrm{cen}_y(a_1 a_6 m_1) = \mathrm{cen}_y(a_1 a_6 m_1 \setminus A) = 4/9 > 2/9 =
  \frac{4 - 2w}{3w}$.
- **Formalization**: The expression $\frac{4 - 2w}{3w} = \frac{2}{3} y(m_1)$ is a valid *lower* bound
  on $\mathrm{cen}_y(V_1)$ (`triangle_sdiff_secondCoord_ge` in `SegmentMonotonicity.lean` and
  `wingRight_sdiff_moment_ge` / `heptagon_sdiff_moment_ge` in `CentroidBound.lean`), which
  combines with `heptagonCenY_one_le_two_thirds_m1` to yield
  $\mathrm{cen}_y(V) \ge \frac{4 - 2w}{3w} \ge \mathrm{cen}_y(P)$ and hence
  $\mathrm{cen}_y(A) \le \mathrm{cen}_y(P) \le 4/21$ in `cenY_le_four_div_21_of_le_w0`.

## Source & Attribution

- **Title**: Position of the centroid of a planar convex body
- **Author**: Marek Lassak
- **Source**: `arXiv:2202.01815v4` (https://arxiv.org/abs/2202.01815, submitted 2022-02-03)
- **Copyright**: Copyright © 2022 Marek Lassak
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
  CC BY 4.0 §5).
- **Adaptation notice**: This repository contains an adapted work consisting of an AI-generated
  Lean 4 formalization and accompanying documentation translated and adapted from the original
  preprint. No endorsement by the original author is implied.
