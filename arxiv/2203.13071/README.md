# Inner and Outer Approximations of Star-Convex Semialgebraic Sets (`arXiv:2203.13071v1`)

## Formalization Notes

### 1. Lemma 5 — Boundary Corners with Multiple Active Constraints

- **Source location**: `ms.tex`, Section 5, Lemma 5 (lines 494–503) and Appendix D (through line 965), `arXiv:2203.13071v1`.
- **Note**: Lemma 5 asserts that if $\mathcal{X} = \{ x \in \mathbb{R}^n \mid g_i(x) \le 1,\; i \in [m] \}$ satisfies $\nabla g_i(q) \neq 0$ for all $q \in \partial \mathcal{X}_i$ and $i \in [m]$, then $\ker(\mathcal{X}) = \mathcal{H}(g)$, where
  $$\mathcal{H}(g) := \{ p \in \mathbb{R}^n \mid \nabla g_i(q)^{\mathsf{T}}(p - q) \le 0 \;\; \forall q \in \partial \mathcal{X}_i,\; i \in [m] \}.$$
  While the inclusion $\ker(\mathcal{X}) \subseteq \mathcal{H}(g)$ holds unconditionally (`Papers.arxiv_2203_13071.starKernel_subset_tangentKernel`), the reverse inclusion $\mathcal{H}(g) \subseteq \ker(\mathcal{X})$ can fail when $m \ge 2$ and two active boundary faces meet at the exit point $q \in \partial \mathcal{X}_i \cap \partial \mathcal{X}_j$. In Appendix D, the implicit-function-theorem curve $\phi(t)$ satisfying $g_i(\phi(t)) = 1$ with $\phi(0) = q$ may immediately violate another active constraint $g_j(\phi(t)) > 1$ for $t > 0$, so $\phi(t_\star) \notin \partial \mathcal{X}_i$ and the cutting plane at $\phi(t_\star)$ is not enforced by $p \in \mathcal{H}(g)$.
- **Compiled Lean counterexample**: `Papers.arxiv_2203_13071.cornerCounterexamplePolys` and `Papers.arxiv_2203_13071.tangentKernel_not_subset_starKernel_of_corner_boundary` in `Papers/arxiv-2203.13071/KernelApproxExamples.lean` construct $g_0(x, y) = 1 + y + (x - 2)^2(x^2 - 1)$ and $g_1(x, y) = 1 - y + (x - 2)^2(x^2 - 1)$ in $\mathbb{R}^2$. This family defines a compact set $\mathcal{X} \subset [-1, 2] \times [-9, 9]$ with $0 \in \mathrm{int}(\mathcal{X})$ and non-vanishing gradient ($\partial_y g_0 = 1$, $\partial_y g_1 = -1$) everywhere, for which $0 \in \mathcal{H}(g)$ whereas $(2, 0) \in \mathcal{X}$ and $(1/4) \cdot 0 + (3/4) \cdot (2, 0) = (3/2, 0) \notin \mathcal{X}$ ($g_0(3/2, 0) = 21/16 > 1$), so $0 \notin \ker(\mathcal{X})$.
- **Amended formalization**:
  - `Papers.arxiv_2203_13071.tangentKernel_subset_starKernel_of_disjoint_faces` and `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_of_disjoint_faces` (`Papers/arxiv-2203.13071/KernelApprox.lean`) prove $\ker(\mathcal{X}) = \mathcal{H}(g)$ under the additional regularity hypothesis that active faces are pairwise disjoint ($g_j(q) < 1$ for all $j \neq i$ and $q \in \partial \mathcal{X}_i$).
  - `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_single` (`Papers/arxiv-2203.13071/KernelApprox.lean`) proves that for a single polynomial constraint ($m = 1$) with non-vanishing gradient on $\partial \mathcal{X}_0$, $\ker(\mathcal{X}) = \mathcal{H}(g)$ holds without any extra assumption.

## Source & Attribution

- **Title**: *Inner and Outer Approximations of Star-Convex Semialgebraic Sets*
- **Author(s)**: James Guthrie
- **Retained Copyright Notice**: Copyright © 2022 James Guthrie
- **Source**: [https://arxiv.org/abs/2203.13071](https://arxiv.org/abs/2203.13071) (`arXiv:2203.13071v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided "as-is" without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2203.13071.lean`, `Papers/arxiv-2203.13071/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from James Guthrie's preprint by translating and formally proving its mathematical definitions, theorems, algorithms, and analytic examples. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All formal definitions, lemmas, algorithms, and polynomial examples in `arXiv:2203.13071v1` (`ms.tex`) are formalized in Lean 4 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

- **Exact formalized version**: `arXiv:2203.13071v1`.
- **Amended Lemma 5**: As documented in `## Formalization Notes`, the sufficiency direction of Lemma 5 requires excluding boundary corners where two or more active constraints meet and the implicit-function-theorem curve of one exits another. Both the unconditional necessity direction (`starKernel_subset_tangentKernel`), the sharp counterexample (`cornerCounterexamplePolys` / `tangentKernel_not_subset_starKernel_of_corner_boundary`), and the repaired sufficiency theorems under disjoint active boundary faces (`tangentKernel_subset_starKernel_of_disjoint_faces`) and single constraints (`starKernel_eq_tangentKernel_single`) are proved.
- **Computational benchmarks**: The empirical YALMIP/MOSEK solver timings, volume-error percentages, and random 2D polytope benchmark tables in Section 6.3 and Table II are numerical experiments rather than formal mathematical theorems and are out of formal theorem scope; the mathematical properties of Examples A, B, and E (Sections 6.1, 6.2, 6.4) and the closed-form lower bound of Footnote 5 are formally proved.

## Section-to-Module Mapping

| Source Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (`eqn:setX`, Def. 1, Eq. (2)) | `PaperLib/Geometry/Convex/StarKernel.lean`, `Papers/arxiv-2203.13071/Basic.lean` | `Convex.starKernel`, `Convex.IsStarConvex`, `Papers.arxiv_2203_13071.semialgebraicSet`, `Papers.arxiv_2203_13071.BoundarySample`, `Papers.arxiv_2203_13071.polyGrad`, `Papers.arxiv_2203_13071.scalePoly`, `Papers.arxiv_2203_13071.translatePoly` |
| Section 4, Lemmas 1–4, Eqs. (4)–(11), `FindApprox`, Alg. 1, Remarks 1–3 | `Papers/arxiv-2203.13071/ScalingObjective.lean` | `exists_scale_outer_approx`, `volume_scale`, `volume_ratio_scale`, `sublevel_subset_iff_compl_gt`, `sublevel_subset_interior_of_complClosure_ge`, `subset_smul_sublevel_iff`, `scale_lowerbound_of_ray_gap`, `FindApproxFeasible`, `FindApproxFeasible.soundness`, `FindApproxFeasible.scale_invariant`, `putinar_outer_necessity`, `bisection_preserves_invariant`, `exists_bisection_width_le`, `hausdorffDist_smul_eq`, `not_translation_invariant_witness` |
| Section 5, Eqs. (12)–(15), Lemma 5, Algs. 2–3, `FindSupport` | `Papers/arxiv-2203.13071/KernelApprox.lean` | `tangentKernel`, `starKernel_subset_tangentKernel`, `tangentKernel_subset_starKernel_of_disjoint_faces`, `starKernel_eq_tangentKernel_single`, `outerKernelApprox`, `starKernel_subset_outerKernelApprox`, `not_isStarConvex_of_outerKernelApprox_empty`, `FindSupportFeasible`, `FindSupportFeasible.mem_tangentKernel`, `findSupportBounded_sSup_mono`, `innerKernelApprox_subset_starKernel` |
| Section 5.3 (Lemma 6, Eqs. (16)–(17), App. C) & Lemma 5 Counterexample | `Papers/arxiv-2203.13071/KernelApproxExamples.lean` | `kernel_inter_supset`, `kernel_union_supset`, `kernel_incomparable_union_gt_inter`, `kernel_incomparable_inter_gt_union`, `cornerCounterexamplePolys`, `tangentKernel_not_subset_starKernel_of_corner_boundary`, `unitDisk_findSupportFeasible_witness`, `unitDisk_findSupportBounded_witness` |
| Section 6 (Examples A, B, E, Footnote 5) & Witnesses | `Papers/arxiv-2203.13071/Examples.lean` | `pmiSet_eq_semialgebraicSet`, `isCompact_pmiSet`, `zero_mem_starKernel_pmiSet`, `stabilizabilitySet`, `isCompact_stabilizabilitySet`, `zero_mem_starKernel_stabilizabilitySet`, `nonStarConvexSet`, `starKernel_nonStarConvexSet_eq_empty`, `nonStarConvex_ray_gap_witness`, `nonStarConvex_scale_lowerbound`, `nonStarConvex_footnote_ratio_eq`, `unitDisk_findApproxFeasible_witness` |

## Building

From the repository root:

```bash
lake build
```
