# Collapsing Maps and Quasi-Isometries (`arXiv:2202.05915v1`)

Lean 4 formalization of *Collapsing Maps and Quasi-Isometries* (`arXiv:2202.05915v1`, `math.MG`,
2022) by Josh Thompson (listed as Joshua Thompson in `collapse.tex`) and Davin Hemmila.

## Formalization Notes

The notes below record factual statement and constant discrepancies identified in the compiled
LaTeX source (`collapse.tex`) of Josh Thompson and Davin Hemmila, *Collapsing Maps and
Quasi-Isometries* (`arXiv:2202.05915v1`, 2022), together with compiling Lean 4 counterexamples
on genuine carriers and the corresponding amended statements.

---

### 1. Lemma 1.1 (`collapse.tex`, Section 1.1, lines 81–84 & 130–158): Missing Surjectivity Hypothesis

- **Source statement**: Definition 1.1 defines a quasi-isometry $f : X \to Y$ from a $(b, c)$-metric
  space $X$ to a semi-metric space $Y$ solely by the two-sided inequality
  $$\frac{1}{K}\rho(x, y) - C \le \rho_\phi(f(x), f(y)) \le K\rho(x, y) + C$$
  (without surjectivity or coarse density). Lemma 1.1 then states that if $f : X \to Y$ is a
  quasi-isometry from a $(b, c)$-metric space $X$ to a semi-metric space $Y$, then $Y$ is a
  $(b', c')$-metric space. In the proof (lines 135–157), the relaxed triangle inequality is
  verified only for points of the form $f(x), f(y), f(z) \in f(X)$.
- **Note**: Because $Y$ is only assumed to be a semi-metric space (satisfying no triangle
  inequality outside $f(X)$), a non-surjective quasi-isometric embedding—and even a
  $1$-coarsely surjective $(1, 1)$-quasi-isometry satisfying $\forall u \in Y, \exists x \in X,
  d_Y(f(x), u) \le 1$—need not induce a $(b', c')$-metric on $Y$.
- **Lean counterexample**: `not_isBCMetric_of_isQuasiIsometry_semimetric` in
  `Papers/arxiv_2202_05915/BCMetric.lean` constructs a semimetric `spikeSemimetric` on
  $Y = \mathbb{N} \times \mathrm{Bool}$ and shows that $f(n) = (n, \mathrm{false})$ is a
  $(1, 1)$-quasi-isometry with $1$-coarse surjectivity from $(\mathbb{N}, \mathrm{dist})$ into
  $(Y, d_Y)$, yet $Y$ is not a $(b', c')$-metric space for any $b', c' \in \mathbb{R}$.
- **Formalized statement**: `isBCMetric_target_of_surjDistQuasiIsometry` in
  `Papers/arxiv_2202_05915/BCMetric.lean` adds `Function.Surjective f` (`IsSurjDistQuasiIsometry`),
  yielding $b' = b K^2$ and $c' = 2 b C K^2 + K c + C$.

---

### 2. Examples 1.3 & 1.4 (`collapse.tex`, Section 1.1, lines 110–111 & 126–128): Additive Quasi-Isometry Constant and Literal Chord-Subtraction Formula

- **Source statement**: Collapsing the closed unit ball $D = \overline{B}(0, 1) \subset \mathbb{R}^n$
  to a point, Example 1.3 defines $\sigma([x], [y]) = \rho(x, y) - u$ (where $u$ is the length of
  $[x, y] \cap D$), states that $\sigma$ is a $2$-metric on $X / \sim$, and writes: *"It is also
  the case that this map is a quasi-isometry of $\mathbb{R}^n$ with $K = 1$ and $C = 1$."*
  Example 1.4 (line 127) further asserts that Example 1.3 is a $(1, 1)$-metric space. (In line 110,
  $c = (1,1, 10)$ is a typographical formatting of $c = (1.1, 10)$ in $\mathbb{R}^2$, as confirmed
  by $\sigma([b], [c]) = 10$ and $\sigma([a], [c]) = \sqrt{2.2^2 + 10^2} \approx 10.24$.)
- **Discrepancies**:
  1. **Quasi-isometry additive constant**: The closed unit ball $\overline{B}(0, 1)$ of radius
     $1$ has diameter $2$ rather than $1$. Taking antipodal boundary points $x = -e_0$ and
     $y = e_0$ in $\overline{B}(0, 1)$ gives $\rho(x, y) = 2$ while $[x] = [y]$, violating
     $\frac{1}{1}\rho(x, y) - 1 \le 0$. Thus $C = 1$ fails for $K = 1$ (the sharp additive constant
     at $K = 1$ is $C = 2$).
  2. **Well-definedness of the literal chord-subtraction formula**: On $\mathbb{R}^2$, both
     $x = (0, 0)$ and $x' = (0, 1)$ lie in $D$, so $[x] = [x']$, yet for $y = (2, 0)$ the literal
     chord-subtraction formula $\sigma(p, q) = \rho(p, q) - \mathrm{diam}([p, q] \cap D)$ yields
     $\sigma(x, y) = 1 < \frac{3}{5}\sqrt{5} = \sigma(x', y)$.
  3. **Triangle relaxations outside $D$**: Even restricted to triples of points outside $D$ (where
     equivalence classes are singletons), $\sigma$ violates both the $2$-metric inequality of
     Example 1.3 (at $a = (1, -1/10), b = (-101/100, 0), c = (1, 1/10)$) and the $(1, 1)$-metric
     inequality of Example 1.4 (at $a = (1, -2), b = (-101/100, 0), c = (1, 2)$).
- **Lean counterexamples**:
  - `not_unitBall_quasiIsometry_C_one` in `Papers/arxiv_2202_05915/Examples.lean` proves
    `¬ IsDistQuasiIsometricEmbedding 1 1 dist ...` for `unitBallCollapsingSpace (n + 1)`.
  - `not_chordSubDist_wellDefined`, `not_chordSubDist_bMetric_two`, and
    `not_chordSubDist_bcMetric_one_one` in `Papers/arxiv_2202_05915/ChordCounterexamples.lean`
    prove each of the three discrepancies for `chordSubDist`.
- **Amended statements**: Using the Section 1.2 deformed collapsed distance $\rho_\phi$ instead of
  $\sigma$, `unitBallCollapsingSpace n` in `Papers/arxiv_2202_05915/Examples.lean` satisfies
  `isSemimetric_unitBall_collapsedDist`, `isSurjDistQuasiIsometry_unitBall_one_two` (sharp
  $(1, 2)$-quasi-isometry constants), and `exists_isBCMetric_unitBall` ($(b', c')$-metrizability).

---

### 3. Lemma 2.2 (`collapse.tex`, Section 2, lines 289–308) and Downstream Constants in Lemmas 2.3–2.5

- **Source statement**: Lemma 2.2 states that for $x, y \in S$ with fiber representatives
  $x', y' \in T$ and maximal fiber length $f$,
  $$\rho(x', y') \le b^2 \rho(x, y) + (b^2 f + b c + c).$$
- **Note**: Applying the $(b, c)$-triangle inequality twice via
  $\rho(x, y') \le b(\rho(x, y) + f) + c$ and $\rho(x', y') \le b(f + \rho(x, y')) + c$ yields
  $$\rho(x', y') \le b^2 \rho(x, y) + b(b + 1) f + (b + 1) c = b^2 \rho(x, y) + (b^2 f + b f + b c + c).$$
  In line 304 of `collapse.tex`, the $+ b f$ term was dropped when combining $b f + b^2 f$ into
  $b^2 f$ (even at $b = 1, c = 0$, the formula in line 293 evaluates to $\rho(x, y) + f$, whereas
  line 300 of the same proof derives $\rho(x', y') \le \rho(x, y) + 2f$). The missing $+ b f$
  term also propagates to the additive constants stated in Lemma 2.3 (line 319), Lemma 2.4
  (line 339), and Lemma 2.5 (line 383, which additionally omits the factor $K_L$ on the additive
  constant and applies Lemma 2.2 directly to $x', y'$ for $x, y \notin S$ without first bounding
  $\rho(x_S, y_S)$ via $r_x + r_y < \rho(x, y)$).
- **Lean counterexamples**: `not_paper_lemma_fiber_bound` in
  `Papers/arxiv_2202_05915/QuasiIsometry.lean` exhibits points on $(\mathbb{R}, \mathrm{dist})$
  ($b = 1, c = 0$) with $f = 2$, $\mathrm{dist}(x, x') \le f$, $\mathrm{dist}(y, y') \le f$, and
  $b^2 \mathrm{dist}(x, y) + (b^2 f + b c + c) = 3 < 5 = \mathrm{dist}(x', y')$; furthermore,
  `not_slantedV_paper_lemma_fiber_bound` in `Papers/arxiv_2202_05915/Counterexamples.lean`
  realizes the same strict violation on a genuine `MetricCollapsingSpace`
  (`slantedVCollapsingSpace`, a compact path-connected polygonal subspace of $\mathbb{R}^2$ with
  $f = 5/2$ where $b^2 \mathrm{dist}(q_1, q_2) + b^2 f = 7/2 < 5 = \mathrm{dist}(q_1', q_2')$).
- **Amended statements**: `CollapsingSpace.dist_retract_pair_le` (Lemma 2.2 with
  $b(b + 1) f + (b + 1) c$), `CollapsingSpace.collapsedDist_le_on_collapseSet` (Lemmas 2.3–2.4),
  and `CollapsingSpace.exists_collapsedDist_upper_bound` (Lemma 2.5) in
  `Papers/arxiv_2202_05915/QuasiIsometry.lean`.

---

### 4. Lemma 2.6 (`collapse.tex`, Section 2, lines 395–430): Proof Step Dropping $\rho(x', y')$

- **Source statement & proof**: Lemma 2.6 states that there exist constants $K, C$ such that
  $\frac{\rho(x, y)}{K} - C \le \rho_\phi([x], [y])$ for all $x, y \in X$. In the proof
  (lines 407–426), the authors write $\rho(x, y) \le b^2(\rho(x, x') + \rho(x', y') + \rho(y', y)) + b(c + 1)$,
  drop $n = \rho(x', y')$ to obtain $\frac{\rho(x, y)}{b^2} \le l + m + \frac{c+1}{b}$, and conclude
  that $\frac{\rho(x, y)}{K} - C \le r_x + r_y \le \rho_\phi([x], [y])$ (with a sign flip on the
  $c$-term between lines 421 and 425).
- **Note**: While the existential theorem statement of Lemma 2.6 is true, the intermediate
  inequality $\frac{\rho(x, y)}{K} - C \le r_x + r_y$ obtained by dropping $n = \rho(x', y')$ is
  false whenever $x, y \in S$ ($r_x = r_y = 0$) are arbitrarily far apart.
- **Lean counterexample**: `not_paper_lemma_lower_drop_n` in
  `Papers/arxiv_2202_05915/QuasiIsometry.lean` proves that for every $K \ge 1$ and $C_0 \ge 0$,
  taking $x = 0$, $y = K(C_0 + 1)$, and $r_x = r_y = 0$ violates
  $\mathrm{dist}(x, y) / K - C_0 \le r_x + r_y$.
- **Amended proof & statement**: `CollapsingSpace.exists_collapsedDist_lower_bound` in
  `Papers/arxiv_2202_05915/QuasiIsometry.lean` retains $d(x', y') \le d_T(x', y')$ in the
  $(b, c)$-triangle chain and proves Lemma 2.6 with $K = b^3$ and
  $C_0 = (b^2(b + 1)f + (b + 1)^2 c) / b^3$.

---

### 5. Section 1.2 & Example 2.1 (`collapse.tex`, lines 222–228 & 448–450): Closedness of $S$ and Closest-Fiber Uniqueness

- **Source statement**: Section 1.2 (lines 222–228) defines $r_x$ as the minimum distance from $x$
  to $S$, states that $r_x = 0$ iff $x \in S$, and defines $\rho_\phi([x], [y]) = \rho_p(x', y') + r_x + r_y$
  in the vicinity of $S$ using $x' = T \cap [x]$ (intended as $T \cap [x_S]$ for a closest point
  $x_S \in S$ with $\rho(x, x_S) = r_x$, cf. line 352). In Example 2.1 (line 449), the collapsing set
  is written with strict inequalities:
  $$S = \{(x, y) \in \mathbb{R}^2 \mid \sin(x) - 1 < y < \sin(x) + 1\}, \quad T = \{(x, \sin x)\}.$$
- **Note**:
  1. When $S$ is not closed—in particular for the open sine strip in Example 2.1—boundary points
     $y_0 \notin S$ such as $(0, 1)$ satisfy $\inf_{s \in S} \rho(y_0, s) = 0$ without belonging
     to $S$ or admitting a closest point $y_S \in S$.
  2. Even when wavy strips are closed—for instance the closed sine strip
     $\sin x - 1 \le y \le \sin x + 1$ (closing Example 2.1) or the analogous closed cosine wavy
     strip $\cos(2x) - 1 \le y \le \cos(2x) + 1$ (cf. Example 1.7's curve $y = \cos(2x)$)—exterior
     points $y_0 \notin S$ on a vertical symmetry axis can attain their exact minimum distance
     $\inf_{s \in S} \rho(y_0, s)$ at multiple closest points in $S$ lying on distinct vertical
     fibers, making $T \cap [y_S]$ dependent on the choice of closest point unless unique
     closest-fiber invariance holds.
- **Lean counterexamples**: `open_sineStrip_boundary_infDist_zero`, `symmetric_cosineStrip_equidistant`,
  `not_unique_closest_fiber_cosineWavyStrip`, and `not_unique_closest_fiber_sineStrip` in
  `Papers/arxiv_2202_05915/Counterexamples.lean` verify these phenomena in `EuclideanSpace ℝ (Fin 2)`.
- **Formalized statement**: `CollapsingSpace` and `MetricCollapsingSpace` in
  `Papers/arxiv_2202_05915/CollapsingMap.lean` require $S$ to be closed (`distToSet_eq_zero_iff`)
  and require unique closest-fiber invariance (`unique_closest_fiber`), both of which are
  verified constructively for `unitBallCollapsingSpace` and `cosineStripCollapsingSpace` in
  `Papers/arxiv_2202_05915/Examples.lean`.

## Source & Attribution

- **Title**: *Collapsing Maps and Quasi-Isometries*
- **Author(s)**: Josh Thompson, Davin Hemmila
- **Copyright**: Copyright © 2022 Josh Thompson, Davin Hemmila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05915 (`arXiv:2202.05915v1`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers/arxiv_2202_05915/` is proved under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms
  and no imported pillar axioms.
- **Mathematical scope**: All compiled definitions, lemmas, theorems, corollaries, concrete
  examples, and open conjectures from `collapse.tex` (Sections 1–3) are formalized:
  - **Section 1.1 (Quasi-isometries and $(b, c)$-metric spaces)**: General distance-function
    quasi-isometries (`IsDistQuasiIsometricEmbedding`, `IsDistQuasiIsometry`,
    `IsSurjDistQuasiIsometry`), bridged to `Metric.IsQuasiIsometricEmbedding` and
    `Metric.IsQuasiIsometry`; the floor map `Int.floor : ℝ → ℤ` as a $(1, 1)$-quasi-isometry
    (Example 1.1); $(b, c)$-metric spaces (`IsBCMetric`), bridged to `BMetric.IsBMetric` at
    $c = 0$ and `MetricSpace` at $(1, 0)$ (including Euclidean space $\mathbb{R}^n$, Example 1.4);
    preservation of $(b, c)$-metrics and $b$-metrics under surjective quasi-isometries
    (Lemma 1.1); and a counterexample showing surjectivity cannot be dropped or weakened to
    $1$-coarse surjectivity when the target is only a semimetric space.
  - **Section 1.2 (Collapsing sets, quotient relation, and Theorem 1)**: Lipschitz graph witnesses
    for $y = \sin x + 1$, $y = \cos(2x)$, and $y = \sin x$; the collapsing equivalence relation
    (Lemma 1.2); the abstract collapsing structure `CollapsingSpace X d` and its metric-space
    specialization `MetricCollapsingSpace X` built directly on `Metric.infDist` (for $r_x$) and
    `TauCeti.intrinsicEDist` (for the intrinsic path distance $\rho_p$ on $T$); the deformed
    quotient distance $\rho_\phi$ on $X^* = X / \sim$; Theorem 1 (`(X^*, \rho_\phi)` is a
    semimetric space); and sharpness counterexamples for $b > 1$ path-length degeneracy,
    closedness of $S$ (Example 2.1), and unique closest-fiber invariance on closed wavy strips.
  - **Section 2 (Collapsing maps as quasi-isometries)**: Ratio and Lipschitz bounds on $T$
    (Lemma 2.1), fiber-displacement bounds on $S$ (Lemma 2.2, plus the `MetricCollapsingSpace`
    sharpness counterexample `slantedVCollapsingSpace`), upper and lower quasi-isometry bounds on
    $S$ and $X$ (Lemmas 2.3–2.6), Theorem 2 (and the Introductory Theorem: $\phi : X \to X^*$ is
    a surjective $(K, C_0)$-quasi-isometry), Corollary 2.1 ($(b', c')$-metrizability of
    $(X^*, \rho_\phi)$ and its $c = 0, f = 0$ $b$-metric specialization), and counterexamples to
    two intermediate inequalities in the source preprint.
  - **Constructive Euclidean and $(b, c)$-metric realizations**: Full `MetricCollapsingSpace` and
    `CollapsingSpace` instances for the closed unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}^n$
    (Examples 1.2–1.4 & 1.6, including the sharp $(1, 2)$ constants and counterexamples to the
    literal chord-subtraction formula `chordSubDist`), the closed horizontal strip $\{-2 \le y \le
    2\}$ collapsing onto $y = \cos(2x)$ with intrinsic path Lipschitz constant $L = \sqrt{17}$
    (Example 1.7), unbounded vertical fibering between $y = x^2$ and $y = x$ (Example 1.6), the
    $2$-metric `sqDistCollapsingSpace`, and the non-metric $(1, 1)$-metric
    `jumpStepCollapsingSpace`, instantiating Theorem 1, Theorem 2, and Corollary 2.1 on each.
  - **Section 3 (Conclusion & generalizations)**: Formal `Prop` statement of open Conjecture 3.1
    (`ConjectureQuasiIsometryFactorization`: factorization of quasi-isometries into a collapsing
    map and a Lipschitz map), together with $\omega$-metrics (`IsOmegaMetric`), generalized
    collapsing spaces without a linear `pathLipschitz` requirement (`GeneralizedCollapsingSpace`,
    retaining `fiberBound` as justified by `dist_retract_le_of_lower_bound`, and witnessed by the
    $2$-Hölder non-Lipschitz flat strip `nonLipschitzStripCollapsingSpace`), the full
    Conjecture 3.2 predicate (`ConjectureGeneralizedCollapsing`) and its verification via finite
    modulus iteration (`generalizedCollapsing_theorem`), generalized $(a, b, c)$-metrics
    (`IsGeneralizedABCMetric`), quadratic $(Q, K, C)$-quasi-isometries
    (`IsQuadraticQuasiIsometry`), and preservation of $(a, b, c)$-metrics under surjective
    quadratic quasi-isometries (Example 3.1).
- **Modeling note on smooth manifolds**: In Section 1.2, the paper motivates collapsing sets via
  smooth bounded fibered $n$-manifolds $S$ and transverse $(n-1)$-submanifolds $T \subset S$,
  while its actual proofs in Sections 1.2 and 2 use only metric/semimetric properties: a closed
  nonempty collapsing set $S \subseteq X$, a retract $T \subseteq S$ with fiber retraction
  $\pi : S \to T$ of bounded displacement $d(s, \pi(s)) \le f$, unique closest-fiber invariance
  for $r_x = \inf_{s \in S} d(x, s)$, and an intrinsic path semimetric $d_T$ on $T$ satisfying
  $d(u, v) \le d_T(u, v) \le L \, d(u, v)$. Formalizing this metric-axiomatic interface in
  `CollapsingSpace` and `MetricCollapsingSpace` captures the exact generality of the proofs
  without restricting to finite-dimensional smooth manifolds, while `Examples.lean` instantiates
  it constructively on Euclidean and non-metric $(b, c)$-metric spaces.

## Module Map

| Module | Source Coverage (`collapse.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_05915.lean` | Umbrella export | Re-exports all seven paper modules |
| `Papers/arxiv_2202_05915/BCMetric.lean` | §1.1 (Defs 1.1–1.3, Exs 1.1 & 1.4, Lem 1.1), §3 (Ex 3.1) | `IsDistQuasiIsometricEmbedding`, `IsDistQuasiIsometry`, `IsSurjDistQuasiIsometry`, `isQuasiIsometry_floor`, `IsBCMetric`, `isBCMetric_b_zero_iff`, `isBCMetric_target_of_surjDistQuasiIsometry`, `not_isBCMetric_of_isQuasiIsometry_semimetric`, `IsGeneralizedABCMetric`, `IsQuadraticQuasiIsometry`, `isGeneralizedABCMetric_target_of_surj` |
| `Papers/arxiv_2202_05915/CollapsingMap.lean` | §1.2 (Defs 1.4–1.7, Exs 1.5 & 1.7, Lem 1.2, Thm 1), §2 (Ex 2.1) | `lipschitzWith_sineShift`, `lipschitzWith_cosineTwo`, `lipschitzWith_sineCurve`, `collapsingRel`, `equivalence_collapsingRel`, `CollapsingSpace`, `MetricCollapsingSpace`, `CollapsingSpace.CollapsedSpace`, `CollapsingSpace.collapsingMap`, `CollapsingSpace.collapsedDist`, `CollapsingSpace.isSemimetric_collapsedDist` |
| `Papers/arxiv_2202_05915/QuasiIsometry.lean` | Intro Thm, §2 (Lems 2.1–2.6, Thm 2, Cor 2.1) | `CollapsingSpace.collapsedDist_le_pathLipschitz_mul_on_retractSet`, `CollapsingSpace.dist_retract_pair_le`, `CollapsingSpace.collapsedDist_le_on_collapseSet`, `CollapsingSpace.exists_collapsedDist_upper_bound`, `CollapsingSpace.exists_collapsedDist_lower_bound`, `CollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap`, `CollapsingSpace.exists_isBCMetric_collapsedDist`, `CollapsingSpace.exists_isBMetric_collapsedDist_of_zero`, `not_paper_lemma_fiber_bound`, `not_paper_lemma_lower_drop_n` |
| `Papers/arxiv_2202_05915/GeneralizedCollapsing.lean` | §3 (Conjs 3.1–3.2, $\omega$-metrics & generalized collapsing) | `IsOmegaMetric`, `GeneralizedCollapsingSpace`, `CollapsingSpace.toGeneralizedCollapsingSpace`, `nonLipschitzStripCollapsingSpace`, `exists_nonLipschitz_generalizedCollapsingSpace`, `ConjectureQuasiIsometryFactorization`, `ConjectureGeneralizedCollapsing`, `generalizedCollapsing_theorem` |
| `Papers/arxiv_2202_05915/Examples.lean` | §1.1 (Exs 1.2–1.4), §1.2 (Exs 1.6–1.7), §2 | `unitBallCollapsingSpace`, `collapsingMap_unitBall_eq_of_mem_closedBall`, `isSurjDistQuasiIsometry_unitBall_one_two`, `not_unitBall_quasiIsometry_C_one`, `unitBall_geodesic_sub_not_triangle`, `cosineStripCollapsingSpace`, `exists_isBCMetric_cosineStrip`, `unbounded_vertical_fibers_parabola_line`, `sqDistCollapsingSpace`, `jumpStepDist`, `jumpStepCollapsingSpace` |
| `Papers/arxiv_2202_05915/Counterexamples.lean` | §1.2, §2 (Ex 2.1, Lem 2.2) | `tendsto_dyadic_sqDist_sum_zero`, `open_sineStrip_boundary_infDist_zero`, `symmetric_cosineStrip_equidistant`, `not_unique_closest_fiber_cosineWavyStrip`, `not_unique_closest_fiber_sineStrip`, `slantedVSet`, `slantedVCollapsingSpace`, `not_slantedV_paper_lemma_fiber_bound` |
| `Papers/arxiv_2202_05915/ChordCounterexamples.lean` | §1.1 (Exs 1.3–1.4 chord formula) | `chordSubDist`, `not_chordSubDist_wellDefined`, `not_chordSubDist_bMetric_two`, `not_chordSubDist_bcMetric_one_one` |
