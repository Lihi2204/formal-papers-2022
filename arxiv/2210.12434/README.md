# Box Dimension of the Graphs of Generalized Weierstrass-Type Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Haojie Ren, *Box dimension of the graphs of the generalized Weierstrass-type
functions* (`arXiv:2210.12434v1`, `main.tex`; published in
*Discrete and Continuous Dynamical Systems*, 2023, DOI `10.3934/dcds.2023068`).

## Formalization Notes

Source: Haojie Ren, *Box dimension of the graphs of the generalized Weierstrass-type functions*
(`arXiv:2210.12434v1`, `main.tex`; *Discrete Contin. Dyn. Syst.*
2023, DOI `10.3934/dcds.2023068`).

Every numbered theorem, proposition, and lemma statement in `main.tex`
(`Main Theorem`, `Lemma 2.1`, `Lemma 3.1`, `Lemma 3.2`, `Theorem 3.1`, `Lemma 4.1`, and `Lemma 4.2`)
is true as stated. In Lemma 3.2 and Theorem 3.1, the cubic threshold hypothesis
`cubicThreshold L ε < b * lam ^ 3` already implies `1 / b < lam` (formalized in
`Papers.arxiv_2210_12434.one_div_lt_of_cubicThreshold_lt`). Two formula discrepancies appear in
Section 3 displays and are amended in the formalization as documented below.

### 1. Slice Interval Endpoint in Section 3, Eq. `(3.10)` (lines 261 and 264)

- **Source location**: `main.tex` (`arXiv:2210.12434v1`), Section 3,
  proof of Theorem 3.1, Eq. `(3.10)` (line 261) and the slice covering-number display on line 264.
- **Note**: The slice intervals in the covering-number decomposition of
  $N(\Gamma W, \mathcal{L}_n^{b, 3})$ are written as $\bigl[\frac{k}{b^n}, \frac{k - 1}{b^n}\bigr)$
  rather than $\bigl[\frac{k}{b^n}, \frac{k + 1}{b^n}\bigr)$. Because $(k - 1) / b^n < k / b^n$ for
  every $b \ge 2$, $n \in \mathbb{N}$, and $k \in \{0, \dots, b^n - 1\}$, each half-open interval
  $[k / b^n, (k - 1) / b^n)$ is empty, so the literal right-hand sum vanishes while
  $N(\Gamma W, \mathcal{L}_n^{b, 3}) \ge b^n > 0$.
- **Formal Lean counterexample**: `Papers.arxiv_2210_12434.counterexample_eq_3_3_1_unitCircleMap` in
  `Papers/arxiv_2210_12434/WitnessesAndErrata.lean` evaluates the literal display on the concrete
  unit-circle curve `unitCircleMap` ($b = 30$, $\lambda = 4/5$, $n = 1$, satisfying every standing
  hypothesis of Theorem 3.1 since $c_0 < 14 < 30 \cdot (4/5)^3$), proving that the literal sum with
  $(k - 1) / b^n$ equals `0` whereas `30 ≤ Metric.adicCubeCoveringNumber 30 1 (Metric.graphOnUnitInterval W)`.
- **Formalized statement**: `Metric.adicCubeCoveringNumber_graphOnUnitInterval` in
  `PaperLib/Topology/MetricSpace/CubeBoxDimension.lean` establishes the exact slice decomposition
  with right endpoint `(k + 1) / b ^ n`, and `Papers.arxiv_2210_12434.counterexample_eq_3_3_1_unitCircleMap`
  records this equality alongside the `30` lower bound and `0` literal sum.

### 2. Missing Generation Index `n` in Section 3, Definition 3.1 (lines 246–247)

- **Source location**: `main.tex` (`arXiv:2210.12434v1`), Section 3,
  Definition 3.1 (lower and upper box-counting dimension, lines 246–247).
- **Note**: Line 247 writes
  $$\underline{\dim}_b(A) = \liminf_{n \to \infty} \frac{\log N(A, \mathcal{L}_n^{b, d})}{\log b}, \quad
  \overline{\dim}_b(A) = \limsup_{n \to \infty} \frac{\log N(A, \mathcal{L}_n^{b, d})}{\log b},$$
  omitting the generation index $n$ in the denominator (which should be $n \log b$). For any subset
  $A \subseteq \mathbb{R}^d$ whose $b$-adic covering number satisfies $N(A, \mathcal{L}_n^{b, d}) \ge b^n$
  (including every nonempty graph over $[0, 1)$ when $b \ge 2$), the ratio without $n$ grows at least
  linearly in $n$ and diverges to $+\infty$ rather than converging to the box-counting dimension.
- **Formal Lean counterexample**: `Papers.arxiv_2210_12434.counterexample_boxDim_def_missing_n` in
  `Papers/arxiv_2210_12434/WitnessesAndErrata.lean` proves on the unit-circle Weierstrass graph
  (`unitCircleMap`, $b = 30$, $\lambda = 4/5$) that
  `Real.log (Metric.adicCubeCoveringNumber 30 n (Metric.graphOnUnitInterval W) : ℝ) / Real.log 30`
  tends to `Filter.atTop` (`+∞`) as $n \to \infty$, whereas the graph's lower box-counting dimension
  is finite and equal to `ENNReal.ofReal (3 + 2 * Real.logb 30 (4 / 5))`.
- **Formalized statement**: `Metric.lowerBoxDim_eq_liminf_adicCube` and
  `Metric.upperBoxDim_eq_limsup_adicCube` in
  `PaperLib/Topology/MetricSpace/CubeBoxDimension.lean` prove the exact `liminf`/`limsup`
  identities for `Metric.lowerBoxDim` and `Metric.upperBoxDim` with denominator
  `(n : ℝ) * Real.log (b : ℝ)` (and line 245's set comprehension variable `{d ∈ L_n^{b,d} : D ∩ A ≠ ∅}`
  corresponds to `{D ∈ Metric.adicGrid b n d | (D ∩ A).Nonempty}`).

## Source & Attribution

- **Title**: *Box dimension of the graphs of the generalized Weierstrass-type functions*
- **Author(s)**: Haojie Ren
- **Copyright**: Copyright © 2023 Haojie Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12434 (`arXiv:2210.12434v1`); DOI: https://doi.org/10.3934/dcds.2023068; *Discrete and Continuous Dynamical Systems* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, and theorems across Sections 1–4 of
`main.tex` (plus the Section 1 coboundary counterexample for
$c = 1$ and explicit unit-circle witnesses). Every theorem is proved with **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero additional axioms,
and no conditional hypotheses beyond those of the source statements.

The paper's graph box-counting dimension statements are formalized on canonical Euclidean spaces:
- `EuclideanSpace ℝ (Fin 2)` for the planar range of $\phi$ and $W^{\phi}_{\lambda, b}$;
- `EuclideanSpace ℝ (Fin 3)` (`Metric.graphOnUnitInterval`) and `ℝ × EuclideanSpace ℝ (Fin 2)`
  for the graphs over $[0, 1)$ and $[0, 1]$;
- `Metric.lowerBoxDim` and `Metric.upperBoxDim`, proved equivalent to the paper's $b$-adic cube
  counting `liminf`/`limsup` definitions in
  [`PaperLib/Topology/MetricSpace/CubeBoxDimension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/CubeBoxDimension.lean).

## Main Results

- **Main Theorem (Section 1)**:
  [`Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval`](Papers/arxiv_2210_12434/MainTheorem.lean),
  [`Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval_int`](Papers/arxiv_2210_12434/MainTheorem.lean) (`b : ℤ`),
  [`Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph`](Papers/arxiv_2210_12434/MainTheorem.lean), and
  [`Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph_Icc`](Papers/arxiv_2210_12434/MainTheorem.lean) prove that if
  $\phi : \mathbb{R} \to \mathbb{R}^2$ is $1$-periodic and Lipschitz with disconnected complement
  $(\mathrm{range}\,\phi)^c$, then there exists $c > 0$ depending only on $\phi$ such that for any
  integer $b > 1$ and $0 < \lambda < 1$ with $b \lambda^2 > c$, the lower and upper box-counting
  dimensions of the graph of $W^{\phi}_{\lambda, b}$ equal $3 + 2 \log_b \lambda$.
- **Theorem 3.1 (Cubic-Regime Theorem, Section 3)**:
  [`Papers.arxiv_2210_12434.exists_cubic_threshold_boxDim_weierstrassType`](Papers/arxiv_2210_12434/CubicRegime.lean) proves the same
  box-counting dimension formula for $b \lambda^3 > c_0$ with an explicit threshold $c_0 \ge 1$.
- **Coboundary $c = 1$ Obstruction (Section 1, lines 93–94)**:
  [`Papers.arxiv_2210_12434.coboundaryCircleCurve_counterexample_c_eq_one`](Papers/arxiv_2210_12434/WitnessesAndErrata.lean) proves for
  every $b > 1$ and $0 < \lambda < 1$ with $b \lambda^2 > 1$ that the coboundary curve
  $\phi(x) = (\cos(2\pi x), \sin(2\pi x)) - \lambda (\cos(2\pi b x), \sin(2\pi b x))$ is
  $1$-periodic, Lipschitz, and has disconnected complement (proved via `Circle.degree`), yet its
  Weierstrass graph reduces to the graph of $x \mapsto (\cos(2\pi x), \sin(2\pi x))$ of exact box
  dimension $1 < 2 < 3 + 2\log_b \lambda$.
- **Concrete Intended-Domain Witnesses**:
  [`Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_cubic`](Papers/arxiv_2210_12434/WitnessesAndErrata.lean) ($b = 30$,
  $\lambda = 4/5$) and
  [`Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_quad`](Papers/arxiv_2210_12434/WitnessesAndErrata.lean) ($b = 260$,
  $\lambda = 1/3$) verify all hypotheses jointly on the unit circle curve `unitCircleMap`.

## Section-to-Module Mapping

| Source section / item | Description | Lean module & declarations |
|:--- |:--- |:--- |
| Reusable metric-space geometry | $b$-adic cubes, volume bounds, `liminf`/`limsup` box-dim equivalence, graph slice-sum, Hölder bound | [`CubeBoxDimension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/CubeBoxDimension.lean) |
| Section 1, Eq. `(1.1)`, Hölder regularity | Generalized Weierstrass series, periodicity, continuity, Hölder exponent $\log\lambda^{-1}/\log b$ | [`Preliminaries.lean`](Papers/arxiv_2210_12434/Preliminaries.lean): `weierstrassType`, `exists_holderWith_weierstrassType` |
| Section 1 (lines 93–94) | Coboundary telescoping identity and $c = 1$ counterexample | [`Preliminaries.lean`](Papers/arxiv_2210_12434/Preliminaries.lean): `weierstrassType_coboundary`; [`WitnessesAndErrata.lean`](Papers/arxiv_2210_12434/WitnessesAndErrata.lean): `coboundaryCircleCurve_counterexample_c_eq_one` |
| Section 2, Lemma 2.1, Eqs. `(2.1)`–`(2.2)` | First- and second-order finite-sum difference formulas at $z_{n,k} = k / b^n$ | [`Preliminaries.lean`](Papers/arxiv_2210_12434/Preliminaries.lean): `norm_scaled_weierstrassType_sub_le`, `norm_scaled_weierstrassType_sub_second_order_le` |
| Section 3, Lemma 3.1, Eq. `(3.1)` (lines 136–197) | Separation radius $\varepsilon$, planar diameter-trapping cover, cubic threshold $c_0$ | [`PlanarSeparation.lean`](Papers/arxiv_2210_12434/PlanarSeparation.lean): `sepRadius`, `exists_translate_separatesBallFromInfty`, `range_add_ball_subset_iUnion_smul`, `cubicThreshold` |
| Section 3, Lemma 3.2, Eq. `(3.5)` | Coherent $m$-step tower (`Nat.rec`) and cubic-regime open-set inclusion | [`CubicRegime.lean`](Papers/arxiv_2210_12434/CubicRegime.lean): `exists_cubic_tower`, `cubic_openSet_subset_image_Icc`, `ball_subset_image_Icc_of_cubic` |
| Section 3, Definition 3.1 (lines 240–248) | $b$-adic cube partitions $\mathcal{L}_n^{b,d}$ and covering numbers $N(A, \mathcal{L}_n^{b,d})$ | [`CubeBoxDimension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/CubeBoxDimension.lean): `Metric.adicCube`, `Metric.adicCubeCoveringNumber`, `Metric.lowerBoxDim_eq_liminf_adicCube`, `Metric.upperBoxDim_eq_limsup_adicCube` |
| Section 3, Theorem 3.1 | Cubic-regime graph box-counting dimension theorem ($b \lambda^3 > c_0$) | [`CubicRegime.lean`](Papers/arxiv_2210_12434/CubicRegime.lean): `boxDim_weierstrassType_of_cubicThreshold_lt`, `exists_cubic_threshold_boxDim_weierstrassType` |
| Section 4, Lemma 4.1, Eq. `(4.1)` (lines 275–304) | Perturbed curves $\ell_\beta$, planar covering lemma, quadratic threshold $c_1$ | [`PlanarSeparation.lean`](Papers/arxiv_2210_12434/PlanarSeparation.lean): `perturbedCurve`, `perturbedCurve_add_ball_subset_iUnion_smul`, `quadThreshold` |
| Section 4, Lemma 4.2, Eq. `(4.5)` | Perturbed-curve step refinement and quadratic-regime open-set / disk inclusions | [`QuadraticOpenSet.lean`](Papers/arxiv_2210_12434/QuadraticOpenSet.lean): `quadratic_step_refinement`, `quadratic_openSet_subset_image_Icc_of_lt_half`, `exists_ball_subset_image_Icc_of_quadratic` |
| Section 4 & Section 1, Main Theorem | Quadratic-regime dimension theorem ($\lambda < 1/2$) and Main Theorem | [`MainTheorem.lean`](Papers/arxiv_2210_12434/MainTheorem.lean): `boxDim_weierstrassType_of_quadThreshold_lt`, `mainTheorem_boxDim_graphOnUnitInterval`, `mainTheorem_boxDim_prod_graph`, `mainTheorem_boxDim_prod_graph_Icc` |
| Witnesses & formalization notes | Unit-circle witnesses and counterexamples for Section 3 displays | [`WitnessesAndErrata.lean`](Papers/arxiv_2210_12434/WitnessesAndErrata.lean) |

## Proof-Exposition Notes

- In Section 3 lines 233 and 236 of `main.tex`, the ball radius
  exponents in the intermediate induction displays are written as $n + 4$ (for $m = 2$) and
  $n + m + 2$, whereas one-step iteration from Eq. `(3.9)` ($\varepsilon \lambda^{n+2}$
  at step $1$) gives $\varepsilon \lambda^{n + m + 1}$. The formalization in
  `Papers.arxiv_2210_12434.exists_cubic_tower` and `Papers.arxiv_2210_12434.cubic_mStep_subset`
  uses the consistent exponent $n + m + 1$.
- In Section 4 line 335, the prose writes "Combine `(4.9)` with $\beta = k/b$ and `(2.2)`, we obtain"
  before Eq. `(4.10)`; the radius $3L/b + L\gamma^2/(1-\gamma)$ in Eq. `(4.10)` uses the
  $3L/b$ estimate from Eq. `(4.8)` together with Eq. `(2.2)`.
- In Section 4 line 352, the concluding case split writes $\lambda \in (1/2, 1)$ when referring to
  the cubic-regime reduction; the boundary value $\lambda = 1/2$ is already covered by the
  cubic-regime bound $b \lambda^3 \ge \frac{1}{2} b \lambda^2 > c_0$ (as noted on line 274) and is
  handled in `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval`.
- See `## Formalization Notes` for the two compiled formula discrepancies in Section 3 with
  formal Lean counterexamples.
