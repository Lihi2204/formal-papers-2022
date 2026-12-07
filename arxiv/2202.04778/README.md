# Quasi-Triangle Inequality for Absolute Correlation Distance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanislav Dubrovskiy, *"Quasi-triangle inequality for absolute correlation
distance"* (`arXiv:2202.04778v1`).

## Formalization Notes

### 1. Implicit Dimension Bound $n \ge 3$ in Fixed-Dimension Sharpness (Theorem 1, line 70)

- **Source location**: Stanislav Dubrovskiy, *"Quasi-triangle inequality for absolute
  correlation distance"*, `arXiv:2202.04778v1`, `main.tex`,
  Theorem 1 (`qTLemma`, lines 61–71, specifically line 70: *"The inequality fails (at least
  for some $X, Y, Z \in \mathbb{R}^n$) for $K < 2$"*; cf. proof lines 75 and 170, and the earlier
  parenthetical *"possible in dimensions $n \ge 3$"* on line 47).
- **Mathematical note**:
  For a fixed sample size $n$, the forward $K$-relaxed triangle inequality ($K \ge 2$) holds for
  every $n \in \mathbb{N}$, whereas the existence of vectors $X, Y, Z \in \mathbb{R}^n$ violating
  the inequality for $K < 2$ requires $n \ge 3$ (the same dimension condition noted on line 47 for
  the $(\pi / 2, \pi / 4, \pi / 4)$ example). Geometrically, the proof reduces to unit zero-mean
  vectors in $\mathbb{S}^{n-2} = \mathbb{S}^{n-1} \cap \Pi_0$ forming great-circle angles
  $(\alpha, \alpha, 2\alpha)$ with $\alpha \in (0, \pi / 4)$, which requires
  $\dim \Pi_0 = n - 1 \ge 2$. In dimension $n = 2$, the zero-mean hyperplane $\Pi_0 \subset
  \mathbb{R}^2$ is $1$-dimensional ($\mathbb{S}^0$ consists of two antipodal points), so any two
  nonconstant sample vectors $X, Y \in \mathbb{R}^2$ have unit absolute correlation and
  $d_{|\mathrm{corr}|}(X, Y) = 0$; consequently $d_{|\mathrm{corr}|}(X, Z) \le K \bigl(
  d_{|\mathrm{corr}|}(X, Y) + d_{|\mathrm{corr}|}(Y, Z)\bigr)$ reduces to $0 \le 0$ and holds for
  all $K \in \mathbb{R}$ across nonconstant vectors (and for all $K \ge 1$, such as $K = 3 / 2 < 2$,
  across all vectors in $\mathbb{R}^2$ including constants).
- **Lean counterexample / boundary verification** (`Papers/arxiv-2202.04778/MainTheorem.lean`):
  - `ProbabilityTheory.exists_nonconst_zeroMeanSubspace_unit_fin_two`: verifies that
    `EuclideanSpace ℝ (Fin 2)` contains nonconstant unit zero-mean vectors (satisfying all standing
    well-definedness assumptions of $d_{|\mathrm{corr}|}$ with nonzero centered norm).
  - `ProbabilityTheory.absCorrDist_eq_zero_fin_two` and
    `ProbabilityTheory.not_exists_nonconst_absCorrDist_quasi_triangle_fail_fin_two`: prove that
    every pair of nonconstant vectors in $\mathbb{R}^2$ has `absCorrDist = 0`, so no triple of
    nonconstant sample vectors in $\mathbb{R}^2$ violates the $K$-relaxed triangle inequality for
    any $K \in \mathbb{R}$.
  - `ProbabilityTheory.absCorrDist_quasi_triangle_fin_two`,
    `ProbabilityTheory.not_exists_absCorrDist_quasi_triangle_fail_fin_two_three_halves`, and
    `ProbabilityTheory.not_exists_absCorrDist_quasi_triangle_fail_of_le_two`: prove that for
    $n \le 2$ and $1 \le K < 2$, no triple $X, Y, Z \in \mathbb{R}^n$ violates the inequality even
    when constant vectors are included.
- **Repaired / sharp Lean statements** (`Papers/arxiv-2202.04778/MainTheorem.lean`):
  - Fixed dimension $n \ge 3$: `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail`,
    `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail_bare`,
    `ProbabilityTheory.forall_absCorrDist_quasi_triangle_iff`,
    `ProbabilityTheory.forall_nonconst_absCorrDist_quasi_triangle_iff`,
    `ProbabilityTheory.isLeast_absCorrDist_quasi_triangle_const`, and
    `ProbabilityTheory.isLeast_nonconst_absCorrDist_quasi_triangle_const`.
  - Existential dimension $n$ (no dimension hypothesis required):
    `ProbabilityTheory.exists_dim_absCorrDist_quasi_triangle_fail`.

## Source & Attribution

- **Title**: *Quasi-triangle inequality for absolute correlation distance*
- **Author**: Stanislav Dubrovskiy
- **Copyright**: Copyright © 2022 Stanislav Dubrovskiy (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2202.04778 (`arXiv:2202.04778v1`, 9 February 2022; `math.MG`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" and without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2202.04778.lean` and
  `Papers/arxiv-2202.04778/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2202.04778v1`, translating its definitions,
  examples, theorems, and proofs into Lean 4 and extending them with inner-product-space,
  projective-space, and low-dimensional boundary results. No endorsement by, or affiliation with,
  the original author is implied.

## Mathematical Scope

Every definition, motivating example, theorem, and proof reduction in `arXiv:2202.04778v1` is
formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero imported `megatheorem`s and zero unproven conditional hypotheses:

1. **Empirical absolute correlation distance on $\mathbb{R}^n$**:
   For finite real sample vectors $X, Y \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`, and more
   generally `EuclideanSpace ℝ ι` for `[Fintype ι]`), `ProbabilityTheory.absCorrDist` formalizes
   $$d_{|\mathrm{corr}|}(X, Y) = 1 - \left|\frac{\langle X - \bar{X},\, Y - \bar{Y} \rangle}{\lVert X - \bar{X} \rVert \cdot \lVert Y - \bar{Y} \rVert}\right|,$$
   where $\bar{X}$ (`ProbabilityTheory.meanLp X`) is the constant vector at the arithmetic sample
   mean. Under totalized real division (`0 / 0 = 0`), `absCorrDist X Y` evaluates to `1` whenever
   either vector is constant (`‖X - X̄‖ = 0`), while coinciding with `1 - |pearsonCorr X Y μ|` under
   the uniform empirical measure `μ = ProbabilityTheory.uniformFinMeasure ι`
   (`ProbabilityTheory.absCorrDist_eq_one_sub_abs_pearsonCorr`).
2. **$K$-relaxed triangle inequality for $K \ge 2$**:
   `ProbabilityTheory.absCorrDist_quasi_triangle` proves
   $$d_{|\mathrm{corr}|}(X, Z) \le K \bigl(d_{|\mathrm{corr}|}(X, Y) + d_{|\mathrm{corr}|}(Y, Z)\bigr)$$
   for every $K \ge 2$, every $n \in \mathbb{N}$, and all $X, Y, Z \in \mathbb{R}^n$. More
   generally, `InnerProductGeometry.absCosDist_quasi_triangle` establishes the same $K$-relaxed
   triangle inequality in any real inner product space `E` without finite-dimensionality or
   completeness assumptions, inducing a `ProbabilityTheory.IsPseudoQuasiMetric` on nonzero vectors
   (and on nonconstant sample vectors) and a point-separating
   `MeasureTheory.QuasiMetric.IsQuasiMetric` on real projective space $\mathbb{P}_{\mathbb{R}}(E)$
   (`InnerProductGeometry.isQuasiMetric_absCosDistProj`).
3. **Failure of the ordinary triangle inequality and sharpness of $K = 2$**:
   - For every $n \ge 3$, `ProbabilityTheory.exists_absCorrDist_triangle_example` constructs unit
     zero-mean sample vectors $X, Y, Z \in \mathbb{R}^n$ forming pairwise angles $\pi / 4$,
     $\pi / 4$, and $\pi / 2$, violating the unrelaxed ($K = 1$) triangle inequality and forcing
     $K \ge 1 / (2 - \sqrt{2})$.
   - Via the small-angle ratio limit
     $$\lim_{\alpha \to 0^+} \frac{1 - \cos(2\alpha)}{2 - 2\cos\alpha} = 2$$
     (`CorrelationDistance.tendsto_corrF_two_mul_div_corrG_one_diag`), the constant $K = 2$ is
     sharp: for every $K < 2$ and every $n \ge 3$, there exist nonconstant unit zero-mean vectors
     $X, Y, Z \in \mathbb{R}^n$ violating the $K$-relaxed triangle inequality
     (`ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail`,
     `ProbabilityTheory.forall_absCorrDist_quasi_triangle_iff`,
     `ProbabilityTheory.forall_nonconst_absCorrDist_quasi_triangle_iff`,
     `ProbabilityTheory.isLeast_absCorrDist_quasi_triangle_const`,
     `ProbabilityTheory.isLeast_nonconst_absCorrDist_quasi_triangle_const`), and without fixing
     $n$ in advance (`ProbabilityTheory.exists_dim_absCorrDist_quasi_triangle_fail`).
   - For $n \le 2$, the zero-mean hyperplane $\Pi_0 \subset \mathbb{R}^n$ has dimension at most $1$,
     so no $K < 2$ counterexample exists among nonconstant vectors (nor among arbitrary vectors when
     $1 \le K < 2$); see `## Formalization Notes`.

## Module Map

| Source section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Equation (1) & reduction to zero-mean hyperplane $\Pi_0$ (lines 41–46, 73–85) | `Papers/arxiv-2202.04778/Defs.lean` | `InnerProductGeometry.absCosDist`, `InnerProductGeometry.absCosDistProj`, `ProbabilityTheory.zeroMeanSubspace`, `ProbabilityTheory.centerLp_eq_starProjection`, `ProbabilityTheory.absCorrDist`, `ProbabilityTheory.absCorrDist_eq_one_sub_abs_pearsonCorr` |
| Scalar angle inequality on $R_1, R_2, R_3, R_4$, $(\pi/2, \pi/4, \pi/4)$ example & $\alpha \to 0^+$ limit (lines 47–59, 86–171) | `Papers/arxiv-2202.04778/AngleInequality.lean` | `CorrelationDistance.corrF`, `CorrelationDistance.corrG`, `CorrelationDistance.corrF_add_le_corrG`, `CorrelationDistance.corrF_le_corrG`, `CorrelationDistance.corrF_pi_div_two_le_corrG_pi_div_four_iff`, `CorrelationDistance.tendsto_corrF_two_mul_div_corrG_one_diag`, `CorrelationDistance.exists_small_angle_corrG_lt_corrF_two_mul` |
| Theorem 1 (`qTLemma`), spherical-triangle lift, sharpness & $n \le 2$ boundary analysis (lines 47–71, 79–85, 156–171) | `Papers/arxiv-2202.04778/MainTheorem.lean` | `InnerProductGeometry.absCosDist_quasi_triangle`, `InnerProductGeometry.isQuasiMetric_absCosDistProj`, `ProbabilityTheory.absCorrDist_quasi_triangle`, `ProbabilityTheory.isPseudoQuasiMetric_absCorrDist`, `ProbabilityTheory.exists_absCorrDist_triangle_example`, `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail`, `ProbabilityTheory.isLeast_absCorrDist_quasi_triangle_const`, `ProbabilityTheory.absCorrDist_eq_zero_fin_two` |
| Top-level re-export umbrella | `Papers/arxiv-2202.04778.lean` | Publicly re-exports `AngleInequality`, `Defs`, and `MainTheorem` |
