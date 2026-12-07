# Box-Counting Dimension and Differentiability of Box-Like Statistically Self-Affine Functions (`arXiv:2208.00035`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Box-counting dimension and differentiability of box-like statistically
self-affine functions* by Pieter Allaart and Taylor Jones (`arXiv:2208.00035`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Pieter Allaart and Taylor
Jones, *"Box-counting dimension and differentiability of box-like statistically self-affine
functions"*, `arXiv:2208.00035` (`random-self-affine-functions.tex`).
All main theorems of the paper (Proposition 2.1, Theorem 2.2, and Theorem 2.4) hold without
modification under standard Lean axioms; the three items below concern an algebraic slip in the
second worked example of Section 2 and two pre-asymptotic constant factors in Lemma 4.6 whose
logarithmic contribution vanishes as $n \to \infty$.

---

### 1. Section 2, Second Example (lines 404–418): Lyapunov Exponent Formula and Differentiability for $m \ge 4$

- **Source location**: `random-self-affine-functions.tex`
  (`arXiv:2208.00035`), Section 2, lines 406 and 414–416.
- **Source statement**: For the uniform partition $b_i = i / m$ ($i = 0, \dots, m$) with
  $y_1, \dots, y_{m-1}$ independent and uniformly distributed on $[0, 1]$, line 406 states that $F$
  is almost surely differentiable almost everywhere, supported on lines 415–416 by
  $$\varphi = \sum_{i=0}^{m-1} l_i (\mathbb{E}\log a_i - \log l_i) = \frac{2 \log m - 3m + 2}{2m} < 0 \quad \forall m \in \mathbb{N}.$$
- **Note**: Because $\mathbb{E}[\log a_0] = \mathbb{E}[\log a_{m-1}] = -1$ and
  $\mathbb{E}[\log a_i] = -3 / 2$ for $1 \le i \le m - 2$, one has
  $\sum_{i=0}^{m-1} l_i \mathbb{E}[\log a_i] = \frac{-3m + 2}{2m}$, while
  $-\sum_{i=0}^{m-1} l_i \log l_i = \sum_{i=0}^{m-1} \frac{1}{m}\log m = \log m = \frac{2m \log m}{2m}$.
  Placing $\log m$ over the common denominator $2m$ yields numerator term $2m \log m$ rather than
  $2 \log m$:
  $$\varphi_m = \frac{2m \log m - 3m + 2}{2m}.$$
  This quantity is strictly negative only for $m \in \{2, 3\}$ ($\varphi_2 = \log 2 - 1 < 0$,
  $\varphi_3 = \log 3 - 7/6 < 0$) and strictly positive for every $m \ge 4$ (for example,
  $\varphi_4 = \frac{16 \log 2 - 10}{8} > 0$). By Theorem 2.2(2), for every $m \ge 4$ the resulting
  statistically self-affine function is almost surely **non-differentiable** at Lebesgue-almost
  every $x \in [0, 1]$. (The closed-form box-counting dimension formula
  $1 + \frac{\log(m+1) - \log 3}{\log m}$ on lines 408–413 holds for all $m \ge 2$.)
- **Compiling Lean counterexample (on the exact `IsStatSelfAffine` i.i.d. uniform model)**:
  - `Papers.«arxiv-2208.00035».not_ae_differentiableAt_iidUniform_of_four_le`,
  - `Papers.«arxiv-2208.00035».not_forall_lyapunovExp_iidUniform_lt_zero`,
  - `Papers.«arxiv-2208.00035».not_forall_ae_differentiableAt_iidUniform`
  (in `Papers/arxiv-2208.00035/Examples.lean`).
- **Sharp repaired Lean statements**:
  - `Papers.«arxiv-2208.00035».sum_len_mul_log_iidUniform` (`Papers/arxiv-2208.00035/SampleLaws.lean`)
    and `Papers.«arxiv-2208.00035».lyapunovExp_iidUniform` (`Papers/arxiv-2208.00035/Examples.lean`),
  - `Papers.«arxiv-2208.00035».ae_hasDerivAt_zero_iidUniform_of_le_three` ($m \in \{2, 3\}$),
  - `Papers.«arxiv-2208.00035».ae_not_differentiableAt_iidUniform_of_four_le` ($m \ge 4$),
  - `Papers.«arxiv-2208.00035».ae_differentiability_dichotomy_iidUniform`
  (in `Papers/arxiv-2208.00035/Examples.lean`).

---

### 2. Section 4, Lemma 4.6 (line 1020): Lower-Bound Overlap Prefactor

- **Source location**: `random-self-affine-functions.tex`
  (`arXiv:2208.00035`), Section 4, Lemma 4.6, lines 1018–1021 and 1033–1035.
- **Source statement**: Line 1020 states the lower bound
  $$\frac{\delta^{-ns}}{\delta} X_n \le N_{\delta^n}(G),$$
  derived on lines 1033–1034 by noting that a square of width $\delta^n$ meets boundedly many
  rectangles of width $> \delta^{n+1}$ and writing
  $\frac{1}{\delta}\sum_{\omega \in Q_n} h_\omega \delta^{-n} \le N_{\delta^n}(G)$.
- **Note**: If each square of width $\delta^n$ meets at most $M$ horizontal intervals from
  $Q_n$, summing the per-interval vertical covering counts yields
  $\sum_{\omega \in Q_n} h_\omega \delta^{-n} \le M\, N_{\delta^n}(G)$, so one divides by $M$
  rather than multiplying by $\delta^{-1}$ (and accounting for the two endpoints of a closed square
  of width $\delta^n$ gives $M \le \delta^{-1} + 2$). Since $0 < \delta \le 1 / 2$, the prefactor
  $1 / \delta \ge 2$ exceeds $1$. Specifically, for the dyadic i.i.d. uniform model ($m = 2$,
  $b = (0, 1/2, 1)$, $y_1 \sim \mathrm{Uniform}[0, 1]$), one has $\delta = 1 / 2$, $s = 1$, and
  for every good realization $\theta$ and every $n \in \mathbb{N}$, $F_\theta : [0, 1] \to [0, 1]$
  is monotone with $X_n(\theta) = 1$, so the staircase grid cover satisfies
  $$N_{2^{-n}}(G_\theta) \le 2 \cdot 2^n - 1 < 2 \cdot 2^n = \frac{\delta^{-ns}}{\delta} X_n(\theta)$$
  for all $n \in \mathbb{N}$.
- **Compiling Lean counterexample (on a genuine `IsStatSelfAffine` process)**:
  - `Papers.«arxiv-2208.00035».ae_squareCoveringNumber_dyadicPartition_iidUniform_lt`,
  - `Papers.«arxiv-2208.00035».not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform`,
  - `Papers.«arxiv-2208.00035».exists_statSelfAffine_counterexample_lower_bound`
  (in `Papers/arxiv-2208.00035/BoxCountingErrata.lean`).
- **Sharp repaired Lean statement**:
  $$(\delta^{-1} + 2)^{-1} \delta^{-ns} X_n(\theta) \le N_{\delta^n}(G_\theta),$$
  proved in `Papers.«arxiv-2208.00035».UnitPartition.le_squareCoveringNumber_scaleStoppingSet`
  (`Papers/arxiv-2208.00035/BoxCovering.lean`) and
  `Papers.«arxiv-2208.00035».le_squareCoveringNumber_statAffineGraph_of_goodRealization` /
  `Papers.«arxiv-2208.00035».ae_squareCoveringNumber_statAffineGraph_sandwich`
  (`Papers/arxiv-2208.00035/BoxDimension.lean`).

---

### 3. Section 4, Lemma 4.6 (line 1020): Upper-Bound Scale Prefactor on Non-Uniform Partitions

- **Source location**: `random-self-affine-functions.tex`
  (`arXiv:2208.00035`), Section 4, Lemma 4.6, lines 1018–1021 and 1034–1035.
- **Source statement**: Line 1020 states the upper bound
  $$N_{\delta^n}(G) \le \delta^{-ns} X_n + 2 \delta^{-(n+1)},$$
  obtained on lines 1034–1035 from
  $N_{\delta^n}(G) \le 2 \delta^{-(n+1)} + \sum_{\omega \in Q_n} h_\omega \delta^{-n}$ by rewriting
  $\delta^{-n} = \delta^{-ns} \delta^{n(s-1)}$ and comparing $\delta^{n(s-1)}$ with
  $l_\omega^{s-1}$ for $\omega \in Q_n$.
- **Note**: Every $\omega \in Q_n$ satisfies $\delta^{n+1} < l_\omega \le \delta^n$, and
  $s \ge 1$. When the partition is non-uniform and $s > 1$, words in $Q_n$ with
  $l_\omega < \delta^n$ satisfy $l_\omega^{s-1} < \delta^{n(s-1)}$, so $\delta^{-ns} h_\omega
  l_\omega^{s-1} < h_\omega \delta^{-n}$; bounding $\delta^{-n}$ above via
  $l_\omega > \delta^{n+1}$ introduces the constant factor $\delta^{1 - s} \ge 1$:
  $$\sum_{\omega \in Q_n} h_\omega \delta^{-n}
    = \delta^{1 - s} \delta^{-ns} \sum_{\omega \in Q_n} h_\omega (\delta^{n+1})^{s-1}
    \le \delta^{1 - s} \delta^{-ns} X_n.$$
  On the 5-piece partition $b = (0, 13/45, 16/45, 29/45, 32/45, 1)$ ($\delta = 1/15$) with a
  genuine `IsStatSelfAffine` two-atom law having $s > 5 / 3$, at scale $n = 3$ a finite-cylinder
  event of strictly positive probability concentrates vertical oscillation on $3^5 = 243$ words
  $w \in Q_3$ with $l_w / \delta^3 = 371293 / 820125 < 0.453$ whose intervals are pairwise
  separated by more than $\delta^3$, yielding
  $$\delta^{-3s} X_3(\theta) + 2 \delta^{-4} < N_{\delta^3}(G_\theta)$$
  on a positive-probability subset of good realizations.
- **Compiling Lean counterexample (on a genuine `IsStatSelfAffine` process)**:
  - `Papers.«arxiv-2208.00035».measure_unrepaired_upper_bound_lt_pos_fivePiece`,
  - `Papers.«arxiv-2208.00035».not_ae_unrepaired_upper_bound_fivePiece`,
  - `Papers.«arxiv-2208.00035».exists_statSelfAffine_counterexample_upper_bound`
  (in `Papers/arxiv-2208.00035/BoxCountingErrata.lean`).
- **Sharp repaired Lean statements**:
  - General partitions (with tightened additive term $\delta^{-(n+1)}$):
    $$N_{\delta^n}(G_\theta) \le \delta^{1 - s} \delta^{-ns} X_n(\theta) + \delta^{-(n+1)},$$
    proved in `Papers.«arxiv-2208.00035».UnitPartition.squareCoveringNumber_scaleStoppingSet_le`
    (`Papers/arxiv-2208.00035/BoxCovering.lean`) and
    `Papers.«arxiv-2208.00035».squareCoveringNumber_statAffineGraph_le_of_goodRealization` /
    `Papers.«arxiv-2208.00035».ae_squareCoveringNumber_statAffineGraph_sandwich`
    (`Papers/arxiv-2208.00035/BoxDimension.lean`).
  - Uniform partitions ($b_i = i / m$, where $l_\omega = \delta^n$ for all $\omega \in Q_n$):
    $$N_{\delta^n}(G_\theta) \le \delta^{-ns} X_n(\theta) + \delta^{-(n+1)},$$
    proved in `Papers.«arxiv-2208.00035».squareCoveringNumber_statAffineGraph_uniformPartition_le`
    (`Papers/arxiv-2208.00035/BoxDimension.lean`).
  - Because $(\delta^{-1} + 2)^{-1}$ and $\delta^{1 - s}$ are positive constants independent of $n$,
    dividing $\log N_{\delta^n}(G_\theta)$ by $-n \log \delta$ yields the exact box-counting
    dimension limit $\dim_{\mathrm{B}} \mathrm{Graph}(F_\theta) = s$ of Theorem 2.4 without change
    (`Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_statAffineGraph`).

## Source & Attribution

- **Title**: *Box-counting dimension and differentiability of box-like statistically self-affine functions*
- **Author(s)**: Pieter Allaart, Taylor Jones
- **Copyright**: Copyright © 2023 Pieter Allaart, Taylor Jones (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00035v1 (`arXiv:2208.00035v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126909; *Journal of Mathematical Analysis and Applications* 521 (2023), no. 2, 126909
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

Every theorem, proposition, lemma, corollary, definition, remark, and worked example of the
compiled preprint `random-self-affine-functions.tex`
(`arXiv:2208.00035`) is formalized inside `namespace Papers.«arxiv-2208.00035»` (exported via
`Papers/arxiv-2208.00035.lean`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `megatheorem` axioms and zero unproved hypotheses:

- **Continuity and random graph realization (Proposition 2.1)**: Almost surely,
  the random compact attractor $\Gamma = \bigcap_{n \ge 1} \bigcup_{\omega \in \mathcal{I}_n} R_\omega$
  coincides with the graph of a continuous function $F_\theta : [0, 1] \to [0, 1]$.
- **Differentiability dichotomy (Theorem 2.2)**: Letting
  $\varphi = \sum_{i=0}^{m-1} l_i (\mathbb{E}[\log a_i] - \log l_i) \in [-\infty, 0] + \mathbb{R}$
  denote the extended-real Lyapunov exponent (including the $\mathbb{E}[\log a_i] = -\infty$ case),
  if $\varphi < 0$ then almost surely $F_\theta'(x) = 0$ at Lebesgue-almost every $x \in [0, 1]$,
  whereas if $\varphi \ge 0$ (both supercritical $\varphi > 0$ and critical $\varphi = 0$) then
  almost surely $F_\theta$ is non-differentiable at Lebesgue-almost every $x \in [0, 1]$.
- **Box-counting dimension formula (Theorem 2.4)**: Letting $s \in [1, 2)$ be
  the unique solution to $1 = \mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i l_i^{s-1}\bigr]$, almost surely
  $\dim_{\mathrm{B}} \mathrm{Graph}(F_\theta) = \dim_{\mathrm{B}} \Gamma(\theta) = s$, proved both
  for the paper's axis-parallel cube/square covering definitions and for `Metric.upperBoxDim` and
  `Metric.lowerBoxDim` on $\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.
- **Worked examples and statement discrepancies ([Formalization Notes](#formalization-notes))**: Both worked models in Section 2
  (the symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$ and the uniform partition
  $b_i = i / m$ with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ vertex heights for $m \ge 2$) are
  constructed on infinite-tree product probability spaces, together with compiling counterexamples
  and adjusted formulations for the $m \ge 4$ differentiability transition in the second example and the
  pre-asymptotic constant prefactors in Lemma 4.6; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section / item (`random-self-affine-functions.tex`) | Module | Key declarations (`namespace Papers.«arxiv-2208.00035»` unless noted) |
|:--- |:--- |:--- |
| §2 Symbolic space, intervals $[b_\omega, b_{\omega'}]$, lengths $l_\omega$, greedy coding $\omega(x)$ | `PartitionIntervals.lean`, `Symbolic.lean` | `UnitPartition`, `uniformPartition`, `wordsOfLength`, `infPrefix`, `longestCommonPrefix`, `UnitPartition.wordLen`, `UnitPartition.wordLeftPt`, `UnitPartition.wordRightPt`, `UnitPartition.digitCode`, `UnitPartition.limitPt` |
| §2 Random contractions $T_{\omega i}$, rectangles $R_\omega$, attractor $\Gamma$, standing model assumptions (Eq. (1)) | `Construction.lean` | `stepAffineMap`, `wordAffineMap`, `wordRect`, `attractorSet`, `stepRatio`, `wordRatio`, `wordHeight`, `IsStatSelfAffineProcess`, `IsStatSelfAffine`, `TreeSampleSpace`, `treeMeasure` |
| §2 Proposition 2.1: a.s. continuous graph realization | `Continuity.lean` | `exists_sum_integral_rpow_lt_one`, `GoodRealization`, `ae_goodRealization`, `statSelfAffineFun`, `ae_continuous_and_attractorSet_eq_graph`, `ae_exists_continuous_unit_graph` |
| §2 Definition 2.3: cube/square covering numbers $N_\delta(E)$ and box-counting dimensions | `BoxCovering.lean` | `cubeCoveringNumber`, `upperBoxCountingDim`, `lowerBoxCountingDim`, `HasBoxCountingDim`, `squareCoveringNumber`, `planarUpperBoxCountingDim`, `planarLowerBoxCountingDim`, `HasPlanarBoxCountingDim`, `planarBoxCountingDim_bridge_of_tendsto_pow` |
| §2 Worked Examples (lines 385–418, uniform-partition dimension formula) | `SampleLaws.lean`, `Examples.lean` | `betaExamplePartition`, `betaSymMeasure`, `map_betaSymCoord_zero`, `ae_betaSymCoord_one_eq`, `instIsStatSelfAffineBetaSym`, `ae_not_differentiableAt_betaSym`, `ae_hasPlanarBoxCountingDim_betaSym`, `iidUniformMeasure`, `iIndepFun_iidUniformCoord`, `map_iidUniformCoord`, `isUniform_Icc_iidUniformCoord`, `isStatSelfAffine_iidUniform`, `boxDimExp_iidUniform`, `ae_hasPlanarBoxCountingDim_iidUniform`, `lyapunovExp_iidUniform`, `ae_hasDerivAt_zero_iidUniform_of_le_three`, `ae_not_differentiableAt_iidUniform_of_four_le` |
| §3 Lemma 3.1: parent-distinct ratio independence and identical distribution | `Construction.lean` | `iIndepFun_wordRatio_finset`, `identDistrib_wordRatio`, `integral_wordRatio_eq` |
| §3 Proposition 3.2, Remark 3.3 (lines 474–478), and Lyapunov functional $\varphi$ | `VanishingDerivative.lean` | `ae_deriv_eq_zero_of_differentiableAt`, `ae_derivWithin_eq_zero_of_differentiableWithinAt`, `ae_derivWithin_eq_zero_of_exists_coord_ne_pts`, `expectedLogBaseRatio`, `lyapunovExp`, `lyapunovExp_eq_coe_sum` |
| §3 Lemmas 3.4–3.6 ($\vec{p}$-normal numbers and scale-depth bounds) | `NormalNumbers.lean` | `unitLebesgue`, `UnitPartition.digitCount`, `UnitPartition.IsNormal`, `UnitPartition.unitLebesgue_isNormal`, `UnitPartition.nextSameDigit`, `UnitPartition.isLittleO_nextSameDigit_sub`, `UnitPartition.commonIntervalDepth`, `UnitPartition.tendsto_wordLen_div_abs_rpow` |
| §3 Lemma 3.7: 1D centered random-walk sign oscillation | `PaperLib/Probability/RandomWalk/Oscillation.lean` | `ProbabilityTheory.frequently_walkSum_pos_and_neg_of_integral_eq_zero` |
| §3 Theorem 2.2: a.s. differentiability dichotomy | `Differentiability.lean` | `ae_hasDerivAt_zero_of_lyapunovExp_lt_zero`, `ae_deriv_eq_zero_of_lyapunovExp_lt_zero`, `ae_not_differentiableAt_of_lyapunovExp_nonneg`, `ae_differentiability_dichotomy` |
| §4 Stopping cuts, Lemma 4.1, scale stopping sets $Q_n$, overlap bounds | `StoppingSet.lean` | `IsStoppingCut`, `sum_prod_of_isStoppingCut`, `UnitPartition.scaleStoppingSet`, `UnitPartition.subStoppingSet`, `UnitPartition.ancestorSet`, `UnitPartition.lcpPairs`, `UnitPartition.card_scaleStoppingSet_le`, `UnitPartition.card_scaleStoppingSet_inter_Icc_le` |
| §4 Pressure root $s$, Corollary 4.2, Lemmas 4.3–4.5, and martingale/scale-sum sandwich | `DimensionPressure.lean`, `Martingale.lean`, `ScaleApproximation.lean`, `MartingaleLimit.lean` | `dimPressure`, `existsUnique_dimPressure_eq_one`, `boxDimExp`, `l2DecayFactor`, `scaleSum`, `condScaleSum`, `condScaleSum_ae_eq_levelSum`, `martingale_condScaleSum`, `bddAbove_range_integral_sq_condScaleSum`, `exists_pos_integral_scaleSum_sub_condScaleSum_sq_le`, `ae_pos_martingaleLimit`, `ae_exists_pos_sandwich_scaleSum` |
| §4 Lemma 4.6 and Theorem 2.4 | `BoxDimension.lean`, `BoxCountingErrata.lean` | `statAffineGraph`, `ae_squareCoveringNumber_statAffineGraph_sandwich`, `ae_hasPlanarBoxCountingDim_statAffineGraph`, `ae_hasBoxCountingDim_statAffineGraph`, `ae_hasPlanarBoxCountingDim_attractorSet`, `ae_hasPlanarBoxCountingDim_of_dimPressure_eq_one`, `not_ae_unrepaired_lower_bound_dyadicPartition_iidUniform`, `not_ae_unrepaired_upper_bound_fivePiece` |

## Notation Note

On line 200 of `random-self-affine-functions.tex`, the vertical scaling of the child contraction
$T_{\tau i}$ ($i \in \{0, \dots, m - 1\}$) is defined by the sibling difference
$y_{\tau(i+1)} - y_{\tau i}$ with boundary values $y_{\tau 0} = 0$ and $y_{\tau m} = 1$, whereas
line 223 writes $a_\omega := |y_{\omega'} - y_\omega|$ using the lexicographic successor $\omega'$.
Accordingly, `stepSignedRatio`, `stepRatio`, `wordSignedRatio`, and `wordRatio` in
`Construction.lean` use the sibling height difference $y_{\tau(i+1)} - y_{\tau i}$ matching the
affine map definition on line 200.
