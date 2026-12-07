# Covering of high-dimensional sets (`arXiv:2211.02312`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of the analytical mathematical definitions,
theorems, and constructions in Anatoly Zhigljavsky and Jack Noonan's article *Covering of
high-dimensional sets* (`arXiv:2211.02312v1`), carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies found in the compiled text of
`covering_encyclop.tex` (`arXiv:2211.02312v1`, lines 123–369) under
the article's own standing assumptions, together with the verified Lean counterexamples and repaired
theorems.

### 1. One-Dimensional Optimal Covering Design on $[0, 1]$ (`covering_encyclop.tex`, line 198)

- **Compiled statement**: Line 198 states that for $\mathbf{X} = [0, 1]$ with the Euclidean metric,
  the $\mathrm{CR}$-optimal $n$-point design $X_n^{(\mathrm{CR})} = \{x_1^*, \dots, x_n^*\}$
  consists of the points $x_j^* = (2j - 1) / (2n - 1)$ for $j = 1, \dots, n$.
- **Note**: For every $n \ge 1$, the points $(2j - 1) / (2n - 1)$ place the rightmost center
  at $x_n^* = 1$ and leave an uncovered half-interval $[0, 1 / (2n - 1)]$ at the left endpoint (as
  well as intervals of length $2 / (2n - 1)$ between consecutive points), giving covering radius
  $1 / (2n - 1)$ (`coveringRadius_paperClaimedOneDimDesign`). By contrast, the uniform midpoint
  design $x_j = (2j - 1) / (2n)$ ($j = 1, \dots, n$) achieves covering radius $1 / (2n)$
  (`coveringRadius_oneDimUniformDesign`), which is strictly smaller for all $n \ge 1$.
- **Lean counterexample (`Papers.arxiv_2211_02312`)**:
  - `not_isCROptimal_paperClaimedOneDimDesign` proves `¬ IsCROptimal (Set.Icc 0 1) n (paperClaimedOneDimDesign n)`
    for all $n \ge 1$ in [`OptimalCovering.lean`](Papers/arxiv_2211_02312/OptimalCovering.lean), with explicit small-$n$
    cases `not_isCROptimal_paperClaimedOneDimDesign_one` ($n = 1$, $\mathrm{CR} = 1 > 1/2$) and
    `not_isCROptimal_paperClaimedOneDimDesign_two` ($n = 2$, $\mathrm{CR} = 1/3 > 1/4$).
- **Amended statement (`Papers.arxiv_2211_02312`)**:
  - `oneDimUniformDesign` (defined in 0-based indexing as $(2j + 1) / (2n)$ for $j < n$) satisfies
    `coveringRadius_oneDimUniformDesign` ($\mathrm{CR} = 1 / (2n)$),
    `isCROptimal_oneDimUniformDesign`, and uniqueness `oneDimUniformDesign_eq_of_coveringRadius_le`
    for all $n \ge 1$.

### 2. Volume Normalization in Eq. (8) (`covering_encyclop.tex`, lines 281–288)

- **Compiled statement**: Lines 281–288 (Eq. (8)) state that for $X_n$ consisting of $n$ i.i.d. uniform points
  in $\mathbf{X} \subset \mathbb{R}^d$,
  $$F_{n,d}(t) = \Pr(n^{1/d} V_d^{1/d} \rho(U, X_n) \le t) \to 1 - \exp(-t^d) \quad
  \text{as } n \to \infty,$$
  under the standing assumptions of lines 146 and 150 (compact convex $\mathbf{X} \subset \mathbb{R}^d$
  with $0 < \mathrm{vol}(\mathbf{X}) < \infty$), without assuming $\mathrm{vol}(\mathbf{X}) = 1$
  or dividing $t^d$ by $\mathrm{vol}(\mathbf{X})$.
- **Note**: Rescaling $\mathbf{X}$ or taking $\mathrm{vol}(\mathbf{X}) \ne 1$ scales the
  probability of landing within Euclidean radius $r_n = t / (n^{1/d} V_d^{1/d})$ of a given point by
  $V_d r_n^d / \mathrm{vol}(\mathbf{X}) = t^d / (n \, \mathrm{vol}(\mathbf{X}))$, so the limit of
  $F_{n,d}(t)$ as $n \to \infty$ is $1 - \exp(-t^d / \mathrm{vol}(\mathbf{X}))$.
- **Lean counterexample (`Papers.arxiv_2211_02312`)**:
  - On $\mathbf{X} = [-1, 1] \subset \mathbb{R}^1$ (compact, convex, $\mathrm{vol}(\mathbf{X}) = 2$)
    at $t = 1$, `tendsto_scaledRandomCoveringCdf_symmInterval_one_at_one` proves
    $F_{n,1}(1) \to 1 - \exp(-1/2)$, while
    `randomCovering_asymptotic_unitVolume_false_on_symmInterval` and
    `exists_counterexample_randomCovering_unitVolume_limit` refute convergence to $1 - \exp(-1^1)$ in
    [`RandomCoveringAsymptotics.lean`](Papers/arxiv_2211_02312/RandomCoveringAsymptotics.lean).
- **Amended statement (`Papers.arxiv_2211_02312`)**:
  - `tendsto_scaledRandomCoveringCdf_atTop` proves
    $F_{n,d}(t) \to 1 - \exp(-t^d / \mathrm{vol}(\mathbf{X}))$ for every compact convex
    $\mathbf{X} \subset \mathbb{R}^d$ ($d \ge 1$) with $0 < \mathrm{vol}(\mathbf{X}) < \infty$ and
    $t \ge 0$, and `tendsto_scaledRandomCoveringCdf_of_volume_eq_one` (specialized to
    `unitCube d = [0, 1]^d` in `tendsto_scaledRandomCoveringCdf_unitCube`) recovers
    $1 - \exp(-t^d)$ when $\mathrm{vol}(\mathbf{X}) = 1$.

## Source & Attribution

- **Title**: *Covering of high-dimensional sets*
- **Author(s)**: Anatoly Zhigljavsky, Jack Noonan
- **Copyright**: Copyright © 2022 Anatoly Zhigljavsky, Jack Noonan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02312 (`arXiv:2211.02312v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundary

This formalization covers all analytical mathematical definitions and results from the compiled body
of `covering_encyclop.tex` (lines 123–369):

- **Axioms & completeness**: Every theorem compiles under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) only; no `sorry`, custom axioms, or external-theorem
  placeholders are used.
- **Outside analytical scope**: The four simulation/approximation plots (Figures 1–4, lines
  290–337, whose `.png` image files are not included in the source folder), the qualitative
  discussion of the empirical $\delta$-effect, the numerically computed 3-decimal value
  $r_{0.999} \approx 1.3465$ at $d = 10$, and background citations/algorithms (Sukharev adaptive
  optimization/quadrature, Ruzsa sequences, small-dimension tables, Lloyd's algorithm) are not
  analytical theorems and are omitted.
- **Amended statement discrepancies**: Two statements in the compiled text—the `[0, 1]`
  1D design formula at line 198 and the omitted volume factor in Eq. (8) at lines
  282–288—are documented with Lean counterexamples and general repairs in
  `## Formalization Notes`.

## Section-to-Module Map

| Source Section (`covering_encyclop.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| *Optimal covering* (lines 148–222) | [`OptimalCovering.lean`](Papers/arxiv_2211_02312/OptimalCovering.lean) | `designPointDist`, `designBallsUnion`, `designBallsUnionOn`, `coveringRadius` (`Metric.fillDistance`), Eq. (3), `IsCROptimal`, Hilbert-space projection reduction (`exists_subset_coveringRadius_le`), optimal design existence, `[0, 1]` midpoint optimality/uniqueness, and Note #1 disproof |
| *Quantization and approximate covering* (lines 224–277) | [`QuantizationAndWeakCovering.lean`](Papers/arxiv_2211_02312/QuantizationAndWeakCovering.lean) | `uniformDomainMeasure`, `coveringCdf` (Eq. (6)), `IsCdf`, Lipschitz/absolute continuity and strict monotonicity on `[0, CR]`, `quantizationError` (Eq. (7)), `essSup = CR`, $\theta_p^{1/p} \to \mathrm{CR}$, `weakCoveringRadius`, and $r_{1-\gamma} \to \mathrm{CR}$ as $\gamma \to 0^+$ |
| *Covering of high dimensional sets* — random asymptotics (lines 278–291) | [`RandomCoveringAsymptotics.lean`](Papers/arxiv_2211_02312/RandomCoveringAsymptotics.lean) | `unitBallVolume`, `randomCoveringMeasure`, `scaledRandomCoveringCdf`, finite-$n$ integral identity, repaired limit $1 - \exp(-t^d / \mathrm{vol}(\mathbf{X}))$, unit-volume / $[0, 1]^d$ specialization, and Note #2 `[-1, 1]` counterexample |
| *Covering of high dimensional sets* — half-cube design (lines 313–320) | [`HalfCubeDesign.lean`](Papers/arxiv_2211_02312/HalfCubeDesign.lean) | `symmUnitCube` (`[-1, 1]^d`), `halfCubeEvenDesign` ($2^{d-1}$ points), exact squared-distance formula, $\mathrm{CR} = \sqrt{d+8}/2$ for all $d \ge 1$, $d = 10$ evaluation ($n = 512$, $2.1213 < \mathrm{CR} < 2.1214$), and Theorem 3.4 of Noonan–Zhigljavsky ($r_{1-\gamma}/r_1 \to 1/\sqrt{3}$) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_02312
lake exe axioms --module Papers.arxiv_2211_02312
```
