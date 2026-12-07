# Continuity of Thickening Intersection for Convex Compacts (`arXiv:2211.03847`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of A. Kh. Galstyan, *About the continuity of one operation with convex compacts in finite-dimensional normed spaces* (`arXiv:2211.03847`).

## Source & Attribution

- **Title**: *About the continuity of one operation with convex compacts in finite-dimensional normed spaces*
- **Author(s)**: A. Kh. Galstyan
- **Copyright**: Copyright © 2022 A. Kh. Galstyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03847 (`arXiv:2211.03847v1`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $X$ be a finite-dimensional normed space over $\mathbb{R}$, and let $A, B \subset X$ be nonempty convex compact subsets (`ConvexBody X`). For every radius $r \ge |A\,B| := \min_{a \in A} \inf_{b \in B} \|a - b\|$, the intersection
$$f(r) = B_r(A) \cap B = \{x \in B \mid \operatorname{dist}(x, A) \le r\}$$
is a nonempty convex compact subset of $X$. The main theorem establishes that $f : [|A\,B|, +\infty) \to \mathcal{H}(X)$ is continuous when the hyperspace $\mathcal{H}(X)$ of nonempty compact subsets (`TopologicalSpace.NonemptyCompacts X`, as well as `ConvexBody X`) is endowed with the Hausdorff metric $d_H$.

All definitions, intermediate assertions, lemmas, counterexamples, and the main continuity theorem are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Section Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction; Figs. 1–2) | `Papers/arxiv_2211_03847/Counterexamples.lean` | `not_lipschitzWith_one_thickeningInterCompacts`, `not_continuous_thickeningInter_nonconvex` |
| Section 2 (Definitions & Assertions 2.1–2.8) | `Papers/arxiv_2211_03847/MetricProjection.lean` | `infDist_eq_sInf_dist`, `continuous_infDist_of_nonempty`, `mem_cthickening_iff_infDist_le`, `hausdorffDist_eq_sInf`, `metricProjection`, `IsCompact.metricProjection_nonempty`, `mem_metricProjection_ray` |
| Section 3 (Lemma 3.1 & Theorem 3.2) | `Papers/arxiv_2211_03847/ThickeningIntersection.lean` | `infDist_eq_of_mem_frontier_cthickening`, `compactSetDist`, `convex_cthickening`, `accessibility_thickening`, `thickeningInterCompacts`, `thickeningInterBody`, `continuousWithinAt_thickeningInterCompacts_Ici`, `continuousWithinAt_thickeningInterCompacts_Iio`, `continuous_thickeningInterCompacts`, `continuous_thickeningInterBody` |
| Root Export | `Papers/arxiv_2211_03847.lean` | Re-exports all modules in `namespace Papers.arxiv_2211_03847` |

## Formalization Notes

- **Remark 2.7 (`IsCompact.metricProjection_nonempty`)**: In Section 2 of the source paper, $X$ is a general metric space and $\mathcal{H}(X)$ is defined as the family of nonempty closed bounded subsets of $X$, for which the metric projection $P_M(x)$ can be empty in general (e.g., in non-proper metric spaces or infinite-dimensional normed spaces). The formalization states `IsCompact.metricProjection_nonempty` under the hypothesis `IsCompact M`, which guarantees nonemptiness of `metricProjection M x` in any pseudo-metric space and coincides with closed and bounded in the finite-dimensional real normed spaces of Section 3.
- **Nonnegative Radii and Boundedness Conventions (Definitions 2.3 and 2.5)**: Because Mathlib's `Metric.cthickening r A` agrees with `closure A` for `r ≤ 0`, `mem_cthickening_iff_infDist_le` explicitly records `0 ≤ r`; similarly, `hausdorffDist_eq_sInf` includes `0 ≤ r` and boundedness hypotheses on the nonempty sets `A` and `B` so that the real infimum matches `Metric.hausdorffDist`.
- **Generalizations and Edge Cases (Assertion 2.8, Lemma 3.1, Theorem 3.2)**: `mem_metricProjection_ray` is proved in arbitrary real normed spaces without needing compactness of $M$ or $x \notin M$, and `infDist_eq_of_mem_frontier_cthickening` holds in arbitrary `PseudoMetricSpace X`. In Theorem 3.2 (`continuousWithinAt_thickeningInterCompacts_Iio`), the 0-dimensional case (`Subsingleton X`, where `frontier (Metric.cthickening r A)` is empty) is handled separately.
- **Section 1 Counterexamples**: Figure 1 (`not_lipschitzWith_one_thickeningInterCompacts`) is witnessed concretely in `EuclideanSpace ℝ (Fin 2)` using `counterexampleA = {(-3, 0)}` and `counterexampleB` as the segment from `(0, 0)` to `(4, 3)`, while Figure 2 (`not_continuous_thickeningInter_nonconvex`) is witnessed in `ℝ` using `A = {0}` and `B = {0, 1}`.
