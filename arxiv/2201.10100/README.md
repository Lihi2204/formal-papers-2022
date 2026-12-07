# Formalization of `arxiv-2201.10100`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Qiang Du, Xin Yang Lu, and Chong Wang, *The average distance problem with
perimeter-to-area ratio penalization*, `arXiv:2201.10100` (staged source dated 2022-05-24,
`ratio.tex`)

All Lean declarations referenced below live in `namespace Papers.arxiv_2201_10100` and are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Item 1: Subsequence Extraction and Velocity Bounded Variation in Lemma 3.1

#### 1. Source Location

`arXiv:2201.10100` (`ratio.tex`), Section 3,
Lemma 3.1 (, equation `\eqref{bounded length and BV norm}`),
lines 709–724:

> Consider a sequence of constant speed parameterized curves $\gamma_n : [0,1] \longrightarrow K$,
> where $K \subseteq \mathbb{R}^d$ is some compact set. Assume moreover that
> $$\sup_n L(\gamma_n) < +\infty, \qquad \sup_n \|\gamma_n\|_{BV([0,1];\mathbb{R}^d)} < +\infty,$$
> where $\|\cdot\|_{BV([0,1];\mathbb{R}^d)}$ denotes the bounded variation norm. Then there exists a
> curve $\gamma : [0,1] \longrightarrow K$ such that:
> 1. $\gamma_n \to \gamma$ in $C^\alpha([0,1];\mathbb{R}^d)$ for all $\alpha \in [0,1)$,
> 2. $\gamma_n' \to \gamma'$ in $L^p(0,1;\mathbb{R}^d)$ for all $p < +\infty$,
> 3. $\gamma_n'' \rightharpoonup \gamma''$ weakly as measures.

#### 2. Note

In Lemma 3.1 (summarizing a curve-compactness statement from Slepčev [25] (`\cite{Slepcev}`)),
two hypotheses are stated in abbreviated form:

1. **Subsequence extraction**: Even when every $\gamma_n$ is a constant map into a two-point
   compact set $K = \{v_0, -v_0\} \subset E$ (so $L(\gamma_n) = 0$, $\|\gamma_n\|_{BV} \le \|v_0\|$,
   and $\mathrm{Var}(\gamma_n') = 0$), the alternating sequence $\gamma_n(t) = (-1)^n v_0$
   ($v_0 \ne 0$) does not converge along the full sequence without passing to a subsequence.
2. **Velocity $BV$ bound versus curve $BV$ bound**: For a curve $\gamma_n : [0,1] \to K$ into a
   compact set $K$, the curve total variation on $[0,1]$ coincides with its length $L(\gamma_n)$,
   so $\sup_n \|\gamma_n\|_{BV([0,1];\mathbb{R}^d)} < +\infty$ controls first derivatives in
   $L^\infty$ rather than second derivatives as measures. Without a uniform bound on the variation
   of the derivatives $\gamma_n'$ on $[0,1]$, the unit-speed sawtooth curves
   $\gamma_n(t) = (n+1)^{-1} \Lambda((n+1)t) e_0$ ($\Lambda(u) = \min(\{u\}, 1 - \{u\})$) map
   $[0,1]$ into $\overline{B}(0,1) \subset \mathbb{R}^d$ with constant speed $1$ and total
   variation $1$, and converge uniformly to $\gamma_0 \equiv 0$, whereas
   $\|\gamma_n'(t) - \gamma_0'(t)\| = 1$ almost everywhere on $(0,1)$ so
   $\int_0^1 \|\gamma_{n_k}' - \gamma_0'\|^p = 1 \not\to 0$ along every subsequence and for every
   $p \ge 1$.

In Lemma 3.3 (, lines 758–821), only conclusion (1)
($C^0$ uniform convergence along a subsequence) is needed, and for convex boundary curves of length
$L(\gamma_n) \le C_3$ the tangent turning variation is also bounded by $2\pi C_3$.

#### 3. Compiling Lean Counterexamples

Proved under standard Lean axioms in `Papers/arxiv_2201_10100/CurveCounterexamples.lean`:

- `Papers.arxiv_2201_10100.exists_constantSpeed_zero_deriv_variation_not_tendsto`: in any
  nontrivial normed space $E$, constructs a compact set $K$ and constant-speed curves
  $\gamma_n : \mathbb{R} \to E$ mapping $[0,1]$ into $K$ with
  `eVariationOn (γ n) (Set.Icc 0 1) = 0` and
  `eVariationOn (derivWithin (γ n) (Set.Icc 0 1)) (Set.Icc 0 1) = 0` that do not converge pointwise
  at any $t \in [0,1]$ or uniformly on $[0,1]$.
- `Papers.arxiv_2201_10100.exists_constantSpeed_bounded_variation_no_subseq_deriv_Lp`: for every
  $d \ge 1$, constructs unit-speed sawtooth curves $\gamma_n$ in
  $\overline{B}(0,1) \subset \mathbb{R}^d$ with `eVariationOn (γ n) (Set.Icc 0 1) = 1` converging
  uniformly to $0$ on $[0,1]$ such that along every subsequence $\varphi$ and for every $p \ge 1$,
  $\int_{(0,1)} \|\gamma_{\varphi(k)}' - \gamma_0'\|^p = 1 \not\to 0$.

#### 4. Sharp Amended Statements

Proved under standard Lean axioms in `Papers/arxiv_2201_10100/CurveCompactness.lean`:

- `Papers.arxiv_2201_10100.exists_subseq_constantSpeed_tendsto_holder`: without any
  derivative-variation assumption, constant-speed curves in compact $K$ with speed $l_n \le L_{\max}$
  admit a subsequence converging uniformly on $[0,1]$ and in `eHolderNorm α` for every $\alpha < 1$.
- `Papers.arxiv_2201_10100.exists_subseq_constantSpeed_bvDeriv_tendsto` and
  `Papers.arxiv_2201_10100.exists_subseq_constantSpeed_bvDerivWithin_tendsto`: adding the uniform
  derivative-variation bound `eVariationOn (derivWithin (γ n) (Set.Icc 0 1)) (Set.Icc 0 1) ≤ V` and
  extracting a subsequence $\varphi$ yields all three conclusions: (1) uniform and $C^\alpha$
  ($\alpha < 1$) convergence, (2) $L^p(0,1;E)$ derivative convergence for all $0 < p < \infty$, and
  (3) weak-$*$ convergence of the Stieltjes second-derivative vector measures against continuous
  and $C^2_c(0,1)$ test functions.

---

### Item 2: Subsequence Extraction in Translational Compactness of Minimizing Sequences, Lemma 3.3

#### 1. Source Location

`arXiv:2201.10100` (`ratio.tex`), Section 3,
Lemma 3.3, lines 748–752:

> Consider a minimizing sequence $\Omega_n \subseteq \mathcal{A}$, then there exists
> $\Omega \in \mathcal{A}$, and a sequence $x_n \subseteq \mathbb{R}^n$ such that
> $\Omega_n + x_n \to \Omega$ in the metric $d$.

#### 2. Note

Alongside the minor notation conventions ($\Omega_n \subseteq \mathcal{A}$ for a sequence in
$\mathcal{A}$ and $x_n \subseteq \mathbb{R}^n$ for translation vectors $x_n \in \mathbb{R}^2$),
Lemma 3.3 states translational convergence along the full sequence $(\Omega_n)_{n \in \mathbb{N}}$
without passing to a subsequence. Because $E_{p,\lambda}$ is invariant under the full planar
rigid-motion group $\mathrm{E}(2)$ (including rotations and reflections in addition to
translations), convergence along the full sequence up to translations alone fails whenever
$E_{p,\lambda}$ admits a non-circular minimizer $K_0$:

- At $(p, \lambda) = (10, 1)$, the axis-aligned rectangle $[0, \frac{16}{5}] \times [0, \frac{8}{5}]$
  satisfies $E_{10,1} < \frac{193}{100}$, whereas every closed disk $\overline{B}(c, r)$ ($r > 0$)
  satisfies $E_{10,1}(\overline{B}(c, r)) > \frac{196}{100}$; hence no closed disk minimizes
  $E_{10,1}$.
- Centering the centroid of any minimizer $\Omega_0$ of $E_{10,1}$ at the origin produces a
  minimizer $K_0 \in \mathcal{A}$ that is not a closed disk, so there exists an orthogonal
  transformation $Q \in \mathrm{O}(2)$ with $Q(K_0) \ne v + K_0$ for every $v \in \mathbb{R}^2$.
- Alternating $\Omega_{2k} = K_0$ and $\Omega_{2k+1} = Q(K_0)$ gives a minimizing sequence
  ($E_{10,1}(\Omega_n) = \min_{\mathcal{A}} E_{10,1}$ for all $n$) for which no
  $\Omega \in \mathcal{A}$ and no translation sequence $x_n \in \mathbb{R}^2$ satisfy
  $d(x_n + \Omega_n, \Omega) \to 0$.

#### 3. Compiling Lean Counterexample

Proved under standard Lean axioms in `Papers/arxiv_2201_10100/DiskComparison.lean`:

- `Papers.arxiv_2201_10100.not_isEnergyMinimizer_ten_one_closedBall`: no closed ball in
  $\mathbb{R}^2$ minimizes `penalizedAvgDistEnergy 10 1`.
- `Papers.arxiv_2201_10100.exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist`:
  constructs a minimizing sequence `Ωseq` for `penalizedAvgDistEnergy 10 1` in
  `planarAdmissibleSet` such that
  `¬ ∃ Ω ∈ planarAdmissibleSet, ∃ x: ℕ → EuclideanSpace ℝ (Fin 2),
  Filter.Tendsto (fun n ↦ symmDiffDist (x n +ᵥ Ωseq n) Ω) Filter.atTop (𝓝 0)`.

#### 4. Sharp Amended Statement

Passing to a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ repairs Lemma 3.3
for all $p \ge 0$ and $\lambda > 0$, and suffices directly for Lemma 3.5 and
Theorem 1.1(1):

- `Papers.arxiv_2201_10100.exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq`
  (`Papers/arxiv_2201_10100/Existence.lean`): for any $0 \le p$, $0 < \lambda$, and minimizing
  sequence `Ωseq`, there exist `StrictMono φ`, translations `x : ℕ → EuclideanSpace ℝ (Fin 2)`, and
  `Ω ∈ planarAdmissibleSet` such that `x k +ᵥ Ωseq (φ k)` converges to `Ω` both in `symmDiffDist`
  and in `Metric.hausdorffDist`.

---

### Item 3: Non-Flat Boundary Chord Condition in Lemma 4.1

#### 1. Source Location

`arXiv:2201.10100` (`ratio.tex`), Section 4,
Lemma 4.1, lines 956–967:

> Let $S$ be a compact, convex set, with Hausdorff dimension equal to $2$. Let $w_1$, $w_2 \in \partial S$
> be arbitrary distinct points, and let $\sigma$ be the segment with endpoints $w_1$ and $w_2$.
> Denoting by $S_1$ and $S_2$ the two connected components of $S \setminus \sigma$, then both $S_1$,
> $S_2$ are convex.

#### 2. Note

When $\partial S$ contains a flat line segment and $w_1, w_2$ are chosen on that flat boundary edge
so that the closed chord $\sigma = [w_1, w_2]$ lies entirely in $\partial S$, removing $\sigma$
does not disconnect $S$ into two convex components:

1. **Connectedness of $S \setminus \sigma$**: When $\sigma \subseteq \partial S$, $\sigma$ is
   disjoint from the nonempty open convex interior $\mathrm{int}(S)$, so
   $\mathrm{int}(S) \subseteq S \setminus \sigma \subseteq \overline{\mathrm{int}(S)} = S$, which
   implies $S \setminus \sigma$ has a single connected component rather than two.
2. **Non-convexity when $\sigma$ lies strictly inside an edge**: When $w_1, w_2$ lie in the
   relative interior of a flat boundary edge $[p_0, p_1] \subseteq \partial S$, the endpoints
   $p_0, p_1$ belong to $S \setminus \sigma$ while their midpoint lies in $\sigma$, so the unique
   connected component $S \setminus \sigma$ is not convex.

#### 3. Compiling Lean Counterexample

On the closed unit square $S = [0, 1] \times [0, 1] \subset \mathbb{R}^2$ (compact, convex, with
$\dim_{\mathcal{H}}(S) = 2$) and distinct boundary points $w_1 = (\tfrac{1}{4}, 0) \in \partial S$,
$w_2 = (\tfrac{3}{4}, 0) \in \partial S$, the complement $S \setminus [w_1, w_2]$ is connected and
not convex. Proved under standard Lean axioms in `Papers/arxiv_2201_10100/ChordCut.lean`:

- `Papers.arxiv_2201_10100.exists_boundary_chord_cut_counterexample`
- `Papers.arxiv_2201_10100.isConnected_sdiff_segment_of_subset_frontier`

#### 4. Sharp Amended Statements and Downstream Validity

Adding the necessary and sufficient non-flat-chord condition $\neg\,(\sigma \subseteq \partial S)$
(`¬ segment ℝ w₁ w₂ ⊆ frontier S`) repairs Lemma 4.1 (`Papers/arxiv_2201_10100/ChordCut.lean` and
`Papers/arxiv_2201_10100/HalfPlaneCut.lean`):

- `Papers.arxiv_2201_10100.not_segment_subset_frontier_iff`: for $S$ compact convex and
  $w_1, w_2 \in \partial S$, `¬ segment ℝ w₁ w₂ ⊆ frontier S ↔ openSegment ℝ w₁ w₂ ⊆ interior S`.
- `Papers.arxiv_2201_10100.not_isPreconnected_sdiff_segment_iff`: for $S$ compact convex with
  $\dim_{\mathcal{H}} S = 2$ and distinct $w_1, w_2 \in \partial S$,
  `¬ IsPreconnected (S \ segment ℝ w₁ w₂) ↔ ¬ segment ℝ w₁ w₂ ⊆ frontier S`.
- `Papers.arxiv_2201_10100.chord_cut_components_convex`,
  `Papers.arxiv_2201_10100.frontier_chordHalfPlaneCut`, and
  `Papers.arxiv_2201_10100.toReal_euclideanHausdorffMeasure_one_frontier_sub`: under
  `¬ segment ℝ w₁ w₂ ⊆ frontier S`, $S \setminus \sigma$ decomposes into two nonempty, disjoint,
  connected, convex open-half-plane slices $S_1, S_2$ forming its exact connected components, and
  the closed half-plane cut $S^+ = S \cap \{x \mid \langle x - w_1, \vec{n} \rangle \ge 0\}$
  belongs to $\mathcal{A}$ with exact perimeter, area, and boundary-distance integral formulas.
- **Downstream validity**: both Lemma 4.2 (, `C1Regularity.lean`) and Lemma 4.3
  (, `C11Regularity.lean`) hold without any extra hypothesis, since in Lemma 4.2 the
  corner-cutting slice strictly enters $\mathrm{int}(\Omega)$ and in Lemma 4.3 flat boundary chords
  $\sigma \subseteq \partial\Omega$ automatically have zero tangent-oscillation excess ($W = 0$).

## Source & Attribution

- **Title**: *The Average Distance Problem with Perimeter-to-Area Ratio Penalization*
- **Author(s)**: Qiang Du, Xin Yang Lu, Chong Wang
- **Copyright**: Copyright © 2022 Qiang Du, Xin Yang Lu, Chong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10100 (`arXiv:2201.10100v1`, staged source dated 2022-05-24 in `ratio.tex`); DOI: https://doi.org/10.1137/21m1422987; *SIAM Journal on Mathematical Analysis*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory provides a `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Du, Lu, and Wang
(`arXiv:2201.10100`), studying the minimization of the perimeter-to-area penalized boundary-distance
functional
$$E_{p,\lambda}(\Omega) := \int_{\Omega} \mathrm{dist}^p(x, \partial\Omega)\,dx + \lambda \frac{\mathcal{H}^1(\partial\Omega)}{\mathcal{H}^2(\Omega)}$$
over the admissible family $\mathcal{A}$ of compact, convex subsets of $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) with Hausdorff dimension $2$.

- **Formalized scope**: Every numbered theorem, corollary, lemma, and remark in Sections 1–4 of
  `ratio.tex` (Theorem 1.1, Corollary 2.1, Lemma 2.2, Remark 2.3, Lemma 3.1, Remark 3.2, Lemmas
  3.3–3.5, and Lemmas 4.1–4.4), together with the generalized energy functional
  `\eqref{generalized energy}` and its critical-exponent AM-GM lower bound, is proved under
  standard Lean axioms (with zero `megatheorem` axioms and zero open-conjecture hypotheses),
  generalized from $p \ge 1$ to all $p \ge 0$ and $\lambda > 0$. The informal concluding prose in
  lines 1303–1342 sketching extensions to general exponents
  $2\beta > \alpha > \frac{p}{p+1}\beta > 0$ and higher dimensions is commentary rather than a
  proved theorem of the paper.
- **Namespace**: Every declaration in `Papers/arxiv_2201_10100/` resides inside
  `namespace Papers.arxiv_2201_10100` and is exported through `Papers/arxiv_2201_10100.lean`.

---

## Module Organization

### Reusable Convex-Geometry Prerequisite (`PaperLib/`)

- `PaperLib/Geometry/Convex/HausdorffSymmDiff.lean`:
  - Equivalence between nonempty interior and `dimH K = Module.finrank ℝ E` for finite-dimensional
    convex sets (`Convex.nonempty_interior_iff_dimH_eq_finrank`,
    `Convex.isConvexBody_iff_isCompact_convex_dimH_eq_finrank`).
  - Boundary-versus-body Hausdorff distance identity
    `Metric.hausdorffDist (frontier K₁) (frontier K₂) = Metric.hausdorffDist K₁ K₂`
    (`Convex.IsConvexBody.hausdorffDist_frontier_eq`).
  - Equivalence of Hausdorff and symmetric-difference convergence for uniformly bounded compact
    convex sets approaching a full-dimensional convex body
    (`Convex.tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff`), volume continuity, boundary
    Hausdorff-measure lower semicontinuity, and boundary-distance integral continuity.
  - Monotonicity of boundary-distance integrals under closed half-space cuts
    (`Convex.setIntegral_infDist_frontier_rpow_inter_halfSpace_le`).

### Paper Formalization (`Papers/arxiv_2201_10100/`, inside `namespace Papers.arxiv_2201_10100`)

1. `Defs.lean`: admissible class `planarAdmissibleSet` ($\mathcal{A}$), `averageDistTerm` ($F_p$),
   `perimeterAreaRatio`, `penalizedAvgDistEnergy` (`\eqref{func}`), `generalizedPenalizedEnergy`
   (`\eqref{generalized energy}`), `symmDiffDist` (`\eqref{d}`), `minPenalizedAvgDistEnergy`,
   `IsEnergyMinimizer`, `IsMinimizingSeq`, and positive/negative admissibility benchmarks.
2. `Scaling.lean`: rigid-motion (`AffineIsometryEquiv` and translation) invariance, homothety
   scaling laws (`r • Ω`), and the variational scaling ratio identity (**Lemma 4.4 / Theorem
   1.1(3)**: `averageDistTerm_eq_of_isEnergyMinimizer`,
   `perimeterAreaRatio_eq_of_isEnergyMinimizer`).
3. `BoundaryRegularity.lean`: boundary regularity predicates `IsCkRegularPlanarSet` and
   `IsC11RegularPlanarSet`, `IsArcLengthParam`, `IsPeriodicArcLengthParam`, existence on
   $\mathcal{A}$, global variation and local injectivity of periodic arc-length parameterizations,
   and closed-disk and unit-square smoothness benchmarks.
4. `PreliminaryEstimates.lean`: sharp planar isoperimetric inequality, area lower bound `\eqref{a}`
   (`area_ge_four_pi_lam_sq_div_energy_sq`), closed-disk energy `\eqref{inf E}`
   (`penalizedAvgDistEnergy_closedBall_one`), and **Corollary 2.1** (, `\eqref{a1-1}`,
   `\eqref{a1-2}`: `areaLowerBoundConst`, `ratioUpperBoundConst`,
   `eventually_area_ge_and_ratio_le_of_isMinimizingSeq`).
5. `PerimeterBound.lean`: double-triangle incircle construction (`fig11.png`, `fig12.png`),
   quantitative inner-disk containment (`exists_closedBall_subset_of_mem_planarAdmissibleSet`),
   inequality `\eqref{p claim1}` (`averageDistTerm_ge_area_rpow_div_perimeter_rpow`), **Lemma 2.2**
   (, `\eqref{p-1}`: `perimeterUpperBoundConst`,
   `eventually_perimeter_le_of_isMinimizingSeq`), and the critical-exponent AM-GM lower bound
   (`generalizedPenalizedEnergy_ge_two_mul_const`).
6. `CurveCounterexamples.lean`: non-completeness of $\mathcal{A}$ under $d$
   (`tendsto_symmDiffDist_closedBall_sub_inv_ball`) and counterexamples to unmodified Lemma 3.1
   (`exists_constantSpeed_zero_deriv_variation_not_tendsto`,
   `exists_constantSpeed_bounded_variation_no_subseq_deriv_Lp`).
7. `CurveCompactness.lean`: sharp repaired **Lemma 3.1** (:
   `exists_subseq_constantSpeed_tendsto_holder`, `exists_subseq_constantSpeed_bvDeriv_tendsto`,
   `exists_subseq_constantSpeed_bvDerivWithin_tendsto`) and **Remark 3.2** (:
   `tendsto_hausdorffDist_frontier_of_uniform_param`,
   `tendsto_indicator_Lp_of_tendsto_hausdorffDist_frontier`).
8. `Existence.lean`: repaired **Lemma 3.3** (:
   `exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq`), **Lemma 3.4** (,
   `\eqref{con1}`–`\eqref{con3}`), and **Lemma 3.5 / Theorem 1.1(1)** (:
   `exists_isEnergyMinimizer`).
9. `DiskComparison.lean`: strict rectangle-versus-disk comparison at $(p, \lambda) = (10, 1)$
   (`not_isEnergyMinimizer_ten_one_closedBall`) and alternating minimizing-sequence counterexample
   to full-sequence convergence in Lemma 3.3
   (`exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist`).
10. `ChordCut.lean`: counterclockwise planar perpendicular unit normal `perpUnit`, flat-chord
    counterexample (`exists_boundary_chord_cut_counterexample`), and sharp repaired **Lemma 4.1**
    (: `not_segment_subset_frontier_iff`, `not_isPreconnected_sdiff_segment_iff`,
    `chord_cut_components_convex`).
11. `HalfPlaneCut.lean`: competitor closed half-plane cut admissibility, boundary partition,
    perimeter difference (`toReal_euclideanHausdorffMeasure_one_frontier_sub`), distance-integral
    monotonicity (`setIntegral_infDist_frontier_rpow_chordCut_le`), and area reduction
    (`volume_real_sub_chordHalfPlaneCut`).
12. `CornerCutting.lean`: corner-cutting competitor (`fig13.png`) proving outer-normal uniqueness
    of energy minimizers (`isSmooth_toPlanarConvexBody_of_isEnergyMinimizer`).
13. `C1Regularity.lean`: unit-speed $C^1$ tangent formula and **Lemma 4.2** (:
    `contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`,
    `isCkRegularPlanarSet_one_iff_isSmooth`, `isCkRegularPlanarSet_one_of_isEnergyMinimizer`).
14. `ChordOscillation.lean`: explicit curvature constant `c11CurvatureBoundConst`, periodic
    extension of arc-length parameterizations, and the chord-cap competitor (`fig14.png`) cubic
    $L^2$ tangent-oscillation bound (`chordOscillation_integral_le_of_pos_orientation`).
15. `C11Regularity.lean`: 1D Campanato estimate, **Lemma 4.3** (, `\eqref{C11}`:
    `lipschitzWith_deriv_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`,
    `limsup_secondDiffQuotient_le_of_isArcLengthParam_of_isEnergyMinimizer`,
    `isC11RegularPlanarSet_of_isEnergyMinimizer`), and **Theorem 1.1** (:
    `exists_and_c11Regular_and_perimeterAreaRatio_of_penalizedAvgDistEnergy`).
16. `CircleCurvature.lean`: exact circle second-difference evaluation
    (`exists_isPeriodicArcLengthParam_closedBall_secondDiff`), $(p, \lambda) = (1, 1)$ witness
    (`exists_c11Regular_isEnergyMinimizer_one_one`), and unit-square non-minimality
    (`not_isEnergyMinimizer_unitSquare`).

---

## Source-to-Lean Correspondence

All paper declarations below are in `namespace Papers.arxiv_2201_10100`.

| Source item (`ratio.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Admissible set $\mathcal{A}$ (l. 293), $F_p$ (l. 272), $E_{p,\lambda}$ (, l. 282), $d$ (, l. 626) | `planarAdmissibleSet`, `averageDistTerm`, `perimeterAreaRatio`, `penalizedAvgDistEnergy`, `symmDiffDist` | `Defs.lean` |
| **Theorem 1.1** (, items (1)–(3), ll. 306–314) | `exists_and_c11Regular_and_perimeterAreaRatio_of_penalizedAvgDistEnergy` | `C11Regularity.lean` |
| Isoperimetric area bound `\eqref{a}` (ll. 364–376) & disk energy `\eqref{inf E}` (ll. 390–395) | `planar_isoperimetric_of_mem_planarAdmissibleSet`, `area_ge_four_pi_lam_sq_div_energy_sq`, `penalizedAvgDistEnergy_closedBall_one`, `minPenalizedAvgDistEnergy_le_unitDisk` | `PreliminaryEstimates.lean` |
| **Corollary 2.1** (, `\eqref{a1-1}`, `\eqref{a1-2}`, ll. 380–410) | `areaLowerBoundConst`, `ratioUpperBoundConst`, `eventually_area_ge_and_ratio_le_of_isMinimizingSeq` | `PreliminaryEstimates.lean` |
| **Lemma 2.2** & **Remark 2.3** (, `\eqref{p-1}`, `\eqref{p claim1}`, , ll. 423–609) | `averageDistTerm_ge_area_rpow_div_perimeter_rpow`, `perimeterUpperBoundConst`, `eventually_perimeter_le_of_isMinimizingSeq` | `PerimeterBound.lean` |
| Non-completeness of $\mathcal{A}$ under $d$ (ll. 642–646) | `tendsto_symmDiffDist_closedBall_sub_inv_ball` | `CurveCounterexamples.lean` |
| **Lemma 3.1** (, ll. 709–724; Formalization notes 1) | `exists_subseq_constantSpeed_tendsto_holder`, `exists_subseq_constantSpeed_bvDeriv_tendsto` (+ counterexamples) | `CurveCompactness.lean`, `CurveCounterexamples.lean` |
| **Remark 3.2** (, ll. 726–744) | `tendsto_hausdorffDist_frontier_of_uniform_param`, `tendsto_indicator_Lp_of_tendsto_hausdorffDist_frontier` | `CurveCompactness.lean` |
| **Lemma 3.3** (, ll. 748–821; Formalization notes 2) | `exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq` (+ counterexample `exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist`) | `Existence.lean`, `DiskComparison.lean` |
| **Lemma 3.4** (, `\eqref{con1}`–`\eqref{con3}`, ll. 829–892) | `tendsto_area_of_tendsto_symmDiffDist`, `toReal_perimeter_le_liminf_of_tendsto_symmDiffDist`, `tendsto_averageDistTerm_of_tendsto_symmDiffDist` | `Existence.lean` |
| **Lemma 3.5** (, ll. 896–949) | `exists_isEnergyMinimizer` | `Existence.lean` |
| **Lemma 4.1** (, ll. 956–967; Formalization notes 3) | `chord_cut_components_convex`, `not_isPreconnected_sdiff_segment_iff` (+ counterexample `exists_boundary_chord_cut_counterexample`) | `ChordCut.lean` |
| **Lemma 4.2** (, ll. 971–1069) | `isSmooth_toPlanarConvexBody_of_isEnergyMinimizer`, `isCkRegularPlanarSet_one_of_isEnergyMinimizer` | `CornerCutting.lean`, `C1Regularity.lean` |
| **Lemma 4.3** (, `\eqref{C11}`, ll. 1073–1241) | `limsup_secondDiffQuotient_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`, `limsup_secondDiffQuotient_le_of_isArcLengthParam_of_isEnergyMinimizer`, `isC11RegularPlanarSet_of_isEnergyMinimizer` | `ChordOscillation.lean`, `C11Regularity.lean` |
| **Lemma 4.4** (homothety scaling for Theorem 1.1(3), ll. 1244–1278) | `averageDistTerm_eq_of_isEnergyMinimizer`, `perimeterAreaRatio_eq_of_isEnergyMinimizer` | `Scaling.lean` |
| Generalized energy `\eqref{generalized energy}` & AM-GM bound (ll. 1314–1329) | `generalizedPenalizedEnergy`, `generalizedPenalizedEnergy_ge_two_mul_const` | `Defs.lean`, `PerimeterBound.lean` |

---
