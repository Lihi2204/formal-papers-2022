# Exponential Hilbert Series and Hierarchical Log-Linear Models (`arXiv:2211.03765v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wayne A. Johnson, *"Exponential Hilbert series and hierarchical log-linear
models"*, `arXiv:2211.03765v2` (2022).

## Source & Attribution

- **Title**: Exponential Hilbert series and hierarchical log-linear models
- **Author**: Wayne A. Johnson (Department of Statistics, Truman State University)
- **Copyright**: Copyright © 2022 Wayne A. Johnson (retained under the source license)
- **Source**: https://arxiv.org/abs/2211.03765 (`arXiv:2211.03765v2`, 2022-11-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under the disclaimer of warranties
  and limitation of liability in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2211_03765.lean` and
  `Papers/arxiv_2211_03765/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2211.03765v2`, translating its mathematical
  definitions, statements, examples, and proofs into Lean 4. No endorsement by or affiliation with
  the original author is implied.

## Mathematical Scope

All definitions, propositions, theorems, corollaries, and examples in Sections 1–5 of
`arXiv:2211.03765v2` are formalized inside `namespace Papers.arxiv_2211_03765`, building on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including the reusable
prerequisites `PaperLib.LinearAlgebra.Matrix.RealRowSpan` and
`PaperLib.RingTheory.StanleyReisner.EVector`). Section 6 of the paper consists solely of three
informal open questions (Problems 1–3) motivating future work and contains no formal definitions
or theorems.

## Formalization Notes

Four minor statement discrepancies in `arXiv:2211.03765v2` are documented below with compiling
Lean 4 counterexamples under all standing assumptions and sharp repaired statements:

1. **General discrete exponential-family cumulant (`main.tex:74`, `arXiv:2211.03765v2`, Section 1.1)**:
   In Section 1.1, the displayed cumulant function for a general discrete exponential family is
   printed as $\log\bigl(1 + \sum_{x=1}^{r-1} e^{\eta_x}\bigr)$ (the standard multinomial
   cumulant with $k = r - 1$ canonical parameters) rather than the general log-partition function
   $\phi(\eta) = \log\bigl(\sum_{x \in [r]} e^{\eta^t T(x)}\bigr)$.
   - *Counterexample*: `Papers.arxiv_2211_03765.sec1_cumulant_formula_mismatch` shows on
     `quadraticInteractionMatrix` at `η = ![1, 0]` that the two formulas disagree and that the
     multinomial expression fails to normalize the resulting weights to sum to `1`.
   - *Repaired formalization*: `Papers.arxiv_2211_03765.expFamilyCumulant` and
     `Papers.arxiv_2211_03765.expFamilyDist` formalize the general log-partition normalization
     and are bridged to `PaperLib.Statistics.ExponentialFamily.Basic`
     (`Papers.arxiv_2211_03765.expFamilyCumulant_eq_logPartition_count`,
     `Papers.arxiv_2211_03765.expFamilyDist_eq_expFamilyPDFReal_count`).

2. **Upper summation index $d = \dim(\Gamma) + 1$ in Theorem 2 (`main.tex:216`, `arXiv:2211.03765v2`, Section 4)**:
   Theorem 2 writes $E(\Gamma; \log r) = E_0 + E_1 r + \dots + E_d r^d$ with "$d = \dim(\Gamma)$",
   whereas both Section 3 (`main.tex:179`) and Corollary 1 (`main.tex:235`) define $d = \dim(\Gamma) + 1$
   (the maximum face cardinality). Because the top coefficient at $d = \dim(\Gamma) + 1$ equals the
   strictly positive count $f_{\dim(\Gamma)} > 0$ (`AbstractSimplicialComplex.eCoeff_maxFaceCard`,
   `AbstractSimplicialComplex.eCoeff_maxFaceCard_pos`), truncating the sum at $\dim(\Gamma)$ omits
   the leading term $E_{\dim(\Gamma)+1} r^{\dim(\Gamma)+1} > 0$.
   - *Counterexamples*: `Papers.arxiv_2211_03765.sum_eCoeff_range_dim_lt_rank_hierarchicalMatrix`
     (general strict inequality for every nonempty finite complex and $r \ge 1$),
     `Papers.arxiv_2211_03765.erratum_thm2_truncation_at_dim_ne_rank` (on $[12]$ with $r = 2$:
     $0 \ne 4$), and `Papers.arxiv_2211_03765.erratum_thm2_cyclicComplex_three` (on
     `cyclicComplex 3` with $r = 2$: $-5 \ne 7$).
   - *Repaired statements*: `Papers.arxiv_2211_03765.rank_hierarchicalMatrix_const_eq_sum_eCoeff`
     and `Papers.arxiv_2211_03765.rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq`
     prove $\mathrm{rank}(A_\Gamma) = \sum_{k=0}^{\dim(\Gamma)+1} E_k r^k$.

3. **Main effect model at $m = 2$ (`main.tex:291`, `arXiv:2211.03765v2`, Section 5)**:
   Section 5 remarks unconditionally of the main effect and saturated models: *"Note that neither of
   these models is a DS-hierarchical model."* On a nonempty finite vertex set of size $m \ge 1$,
   the saturated model `⊤` indeed never satisfies Dehn–Sommerville symmetry
   (`Papers.arxiv_2211_03765.not_isDSHierarchical_top`), and the main effect model `⊥` fails it
   for $m = 1$ and $m \ge 3$; however, at $m = 2$ the main effect complex $\{\emptyset, \{1\}, \{2\}\}$
   is the $0$-sphere $\partial\Delta_1$ with $d = 1$, $f = (1, 2)$, and $E = (-1, 2)$, satisfying
   $E_k = (-1)^{1-k} f_{k-1}$.
   - *Counterexamples*: `Papers.arxiv_2211_03765.isDSHierarchical_bot_fin_two` and
     `Papers.arxiv_2211_03765.isDSHierarchicalModel_bot_fin_two`.
   - *Repaired statements*: `Papers.arxiv_2211_03765.isDSHierarchical_bot_iff`,
     `Papers.arxiv_2211_03765.not_isDSHierarchical_bot_fin_of_ne_two`, and
     `Papers.arxiv_2211_03765.not_isDSHierarchicalModel_bot_fin_of_ne_two` establish the exact
     characterization `Fintype.card ι = 2`.

4. **Sign exponent $(-1)^{m-1-i}$ vs. $(-1)^{i+1}$ on the boundary of the saturated model (`main.tex:332,336`, `arXiv:2211.03765v2`, Section 5)**:
   For $\Gamma = \partial\Delta_{m-1}$ ($m \ge 2$, $\dim(\Gamma) = m - 2$, $d = m - 1$), the paper
   writes $E_k = (-1)^{k+1} f_{k-1}$ and $\mathrm{rank}(A_\Gamma) = \sum_{i=0}^{m-1} (-1)^{i+1} \binom{m}{i} r^i$.
   Applying Corollary 2 yields $(-1)^{m-1-i}$, which agrees with $(-1)^{i+1}$ when $m$ is even,
   whereas for odd $m$ and $r \ge 2$ the printed formula evaluates to $-(r^m - (r - 1)^m) < 0$.
   - *Counterexamples*: `Papers.arxiv_2211_03765.erratum_eCoeff_simplexBoundaryUniv_fin_three`
     ($m = 3, k = 0$: $E_0 = 1 \ne -1$),
     `Papers.arxiv_2211_03765.erratum_boundary_saturated_odd_sign_lt_zero` (general odd $m$,
     $r \ge 2$), and `Papers.arxiv_2211_03765.erratum_boundary_saturated_fin_three_two`
     ($m = 3, r = 2$: rank is $7$, printed sum is $-7$).
   - *Repaired statements*: `AbstractSimplicialComplex.eCoeff_simplexBoundaryUniv`,
     `Papers.arxiv_2211_03765.rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum`,
     `Papers.arxiv_2211_03765.rank_hierarchicalMatrix_simplexBoundaryUniv`, and
     `Papers.arxiv_2211_03765.rank_hierarchicalMatrix_simplexBoundaryUniv_of_even`.

## Section-to-Module Mapping

| Source section (`arXiv:2211.03765v2`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Section 1.1 & Section 2 | [`LogLinearModels.lean`](Papers/arxiv_2211_03765/LogLinearModels.lean) | Probability simplex and relative interior (`probSimplex`, `probSimplexInterior`), log-linear models (`logLinearModel`), monomial parameterization (`logLinearModel_eq_paramDist_image`), additive exponential families (`expFamilyCumulant`, `expFamilyDist`, bridged to `PaperLib.Statistics.ExponentialFamily.Basic`), and `quadraticInteractionMatrix`. |
| Section 1.1 & Section 2 | [`LogLinearGeometry.lean`](Papers/arxiv_2211_03765/LogLinearGeometry.lean) | Smooth (`C^∞`) embedded submanifold structure of dimension `A.rank - 1` (`isEmbeddedSubmanifold_logLinearModel`, `finrank_tangent_logLinearModel`), codimension / degrees of freedom `#Ω - A.rank` (`codim_tangent_logLinearModel`), and geometry of `quadraticInteractionMatrix`. |
| Section 2 | [`HierarchicalModels.lean`](Papers/arxiv_2211_03765/HierarchicalModels.lean) | Facet-factored hierarchical models (`HierarchicalParamIdx`, `hierarchicalModel`), `{0, 1}`-design matrix (`hierarchicalMatrix`), equivalence `hierarchicalModel_eq_logLinearModel`, Hoşten–Sullivant / Sullivant rank formula (`rank_hierarchicalMatrix`), submanifold dimension / degrees of freedom, and general `⊥` / `⊤` rank formulas. |
| Section 3 | [`ExponentialHilbertSeries.lean`](Papers/arxiv_2211_03765/ExponentialHilbertSeries.lean) | $\mathbb{N}^\iota$-multigraded Stanley–Reisner face ring (`stanleyReisnerGradedPiece`, `finrank_stanleyReisnerGradedPiece`), formal coarse and fine exponential Hilbert series (`coarseExpHilbertSeries`, `fineExpHilbertSeries`), and Johnson–Mogilski face-sum / $e$-polynomial expansions. |
| Section 3 | [`AnalyticExpHilbertSeries.lean`](Papers/arxiv_2211_03765/AnalyticExpHilbertSeries.lean) | Real-analytic Taylor series evaluation (`evalCoarseExpHilbertSeries`, `evalFineExpHilbertSeries`), unconditional summability, face-sum formulas, and `evalFineExpHilbertSeries_log_eq_sum_eCoeff`. |
| Section 4 | [`MainTheorems.lean`](Papers/arxiv_2211_03765/MainTheorems.lean) | Theorem 1 (`rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries`), Theorem 2 (`rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries`, `rank_hierarchicalMatrix_const_eq_sum_eCoeff`), Corollary 1 (`rank_hierarchicalMatrix_const_eq_double_sum`), `IsDSHierarchical`, `IsDSHierarchicalModel`, and Corollary 2 (`rank_hierarchicalMatrix_of_isDSHierarchical`). |
| Section 4 & Section 5 | [`SimplicialExamples.lean`](Papers/arxiv_2211_03765/SimplicialExamples.lean) | Combinatorial complexes, face vectors, $e$-vectors, exponential Hilbert series closed forms, and Dehn–Sommerville witnesses for `cyclicComplex`, `threeEdgePathComplex`, `⊥`, `⊤`, and `simplexBoundaryUniv`. |
| Section 4 | [`Examples.lean`](Papers/arxiv_2211_03765/Examples.lean) | Design-matrix ranks, submanifold dimensions, and degrees of freedom for cyclic models, `[12][14][23]`, the tetrahedron boundary, and the joint intended-domain benchmark `joint_nonvacuity_cyclicComplex_four_ternary`. |
| Section 5 | [`FurtherExamples.lean`](Papers/arxiv_2211_03765/FurtherExamples.lean) | Design-matrix ranks, submanifold dimensions, degrees of freedom, and Dehn–Sommerville classifications for the main effect, saturated, and simplex-boundary models. |
| Umbrella | [`../arxiv-2211.03765.lean`](Papers/arxiv_2211_03765/) | Re-exports all nine modules of the formalization. |
