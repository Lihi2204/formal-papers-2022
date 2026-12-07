# Computation of Centroidal Voronoi Tessellations in High Dimensional spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational optimality properties, and main
high-dimensional product Centroidal Voronoi Tessellation (CVT) theorem from Bhagyashri Telsang and
Seddik M Djouadi (`arXiv:2203.15507v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computation of Centroidal Voronoi Tessellations in High Dimensional spaces*
- **Author(s)**: Bhagyashri Telsang, Seddik M Djouadi
- **Copyright**: Copyright © 2022 Bhagyashri Telsang, Seddik M Djouadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15507 (`arXiv:2203.15507v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions and claims in Sections 2–3 and the analytical
density factorizations of Sections 3–4 of `arXiv:2203.15507v1` inside namespace
`Papers.arxiv_2203_15507`, building directly on Mathlib's `EuclideanSpace ℝ (Fin n)`, Lebesgue
measure `MeasureTheory.volume`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, and
Fubini's theorem (`MeasureTheory.integral_fintype_prod_eq_prod`).

The empirical numerical simulations, plots, and laptop timing benchmarks in Section 4 (Figs. 3–7
and Table 1) are computational demonstrations and are not formalized as theorems; instead, we
formalize the exact analytical density factorizations used in those experiments
(`diagGaussianDensity_eq_prod`, `expNegSqNorm_eq_prod`), the exact product quantization energy
formula (`energyK_productGenerator`), concrete 1D/2D/3D witnesses, 2D non-uniqueness on rectangles
(Fig. 2), and a strictly positive counterexample establishing necessity of the density independence
hypothesis (Section 5).

## Modules

- [`Papers/arxiv_2203_15507/Defs.lean`](Papers/arxiv_2203_15507/Defs.lean) — tessellations (`IsTessellation`), open,
  closed, and lexicographic Voronoi regions (`openVoronoiRegion`, `closedVoronoiRegion`,
  `lexVoronoiRegion`), bisector hyperplane nullity (`volume_bisector_eq_zero`), mass centroids
  (`massCentroid`, `IsMassCentroid`), CVT predicates (`IsCVT`, `IsClosedCVT`, `IsLexCVT`),
  energy functionals (`energyF`, `energyK`), Lloyd update (`lloydStep`), Cartesian product domains
  (`productRegion`), lexicographic index matrix $I_{n \times N}$ (`multiIndexEquiv`,
  `indexMatrix`), and product generators (`productGeneratorPi`, `productGenerator`).
- [`Papers/arxiv_2203_15507/Variational.lean`](Papers/arxiv_2203_15507/Variational.lean) — density-weighted
  Huygens–Steiner identity (`setIntegral_density_norm_sub_sq_eq_massCentroid`), Voronoi partition
  optimality (`energyF_lexVoronoiRegion_le`, `energyK_le_energyF`), Du–Faber–Gunzburger Proposition 3.1
  characterizing minimizers of $\mathcal{F}$ as CVTs and establishing equivalence with minimizers
  of $\mathcal{K}$ (`minimizer_energyF_properties`, `minimizer_energyK_implies_minimizer_energyF`,
  `minimizer_energyF_iff_minimizer_energyK`), quantitative descent
  and stationarity of Lloyd's algorithm (`energyF_lloydStep_add_sq_le`,
  `antitone_energyF_iterate_lloydStep`, `lloydStep_eq_self_iff_energyF_eq`), 1D Voronoi interval
  parameterization and SNLE equivalence (`closedVoronoiRegion_Icc_eq_snle`, `isCVT_Icc_iff_snle`),
  and exact 1D uniform CVTs (`isCVT_uniform_Icc`, `energyK_uniform_Icc`).
- [`Papers/arxiv_2203_15507/ProductCVT.lean`](Papers/arxiv_2203_15507/ProductCVT.lean) — Cartesian product factorization of
  open, closed, and lexicographic Voronoi regions (`openVoronoiRegion_productGenerator`,
  `closedVoronoiRegion_productGenerator`, `lexVoronoiRegion_productGenerator`), Fubini
  factorization of mass centroids (`isMassCentroid_productRegion`), the main high-dimensional
  product CVT theorem (`product_isCVT`, `product_isCVT_pi`, `product_isClosedCVT`,
  `product_isLexCVT`), and the product quantization energy formula (`energyK_productGenerator`,
  `energyK_productGenerator_of_probDensity`).
- [`Papers/arxiv_2203_15507/Examples.lean`](Papers/arxiv_2203_15507/Examples.lean) — diagonal-covariance Gaussian and
  isotropic exponential density factorizations (`diagGaussianDensity_eq_prod`,
  `product_isCVT_diagGaussian`, `expNegSqNorm_eq_prod`, `product_isCVT_expNegSqNorm`), concrete
  1D/2D/3D witnesses (`isCVT_uniform_zero_fifteen_three`, `product_isCVT_rect_20_10_six`,
  `product_isCVT_cube_10_eight`), non-uniqueness of 6-generator CVTs on rectangles in $\mathbb{R}^2$
  (`exists_four_distinct_six_generator_cvts_rect`), necessity of density independence
  (`not_isCVT_nonindependent_uniform_marginals`), and necessity of domain convexity for constrained
  minimizers (`nonconvex_minimizer_not_isCVT`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2, Item 1 (`main.tex:116`): Tessellation | `IsTessellation`, `isTessellation_lexVoronoiRegion` |
| Section 2, Item 2 (`main.tex:117`): Voronoi region | `openVoronoiRegion`, `closedVoronoiRegion`, `lexVoronoiRegion` |
| Section 2, Eq. (1) (`main.tex:123-128`): Mass centroid & CVT | `massCentroid`, `IsMassCentroid`, `IsCVT`, `IsClosedCVT`, `IsLexCVT` |
| Section 2.1, Eqs. (2)–(3) (`main.tex:144-156`): $\mathcal{F}$, $\mathcal{K}$, Prop. 3.1 | `energyF`, `energyK`, `energyF_eq_energyF_massCentroid_add`, `energyK_le_energyF`, `minimizer_energyF_properties`, `minimizer_energyK_implies_minimizer_energyF`, `minimizer_energyF_iff_minimizer_energyK` |
| Section 2.1, Fig. 2 (`main.tex:164-171`): Non-uniqueness in $\mathbb{R}^2$ | `exists_four_distinct_six_generator_cvts_rect` |
| Section 2.2 (`main.tex:184-196`): Lloyd's algorithm | `lloydStep`, `energyF_lloydStep_add_sq_le`, `antitone_energyF_iterate_lloydStep`, `lloydStep_eq_self_iff_energyF_eq` |
| Section 2.2, Eq. (4) (`main.tex:200-207`): 1D SNLE | `snleLeft`, `snleRight`, `closedVoronoiRegion_Icc_eq_snle`, `isCVT_Icc_iff_snle` |
| Section 3, Eq. (5) (`main.tex:226-234`): Index matrix $I_{n \times N}$ | `multiIndexEquiv`, `indexMatrix`, `multiIndexEquiv_lt_iff_lex`, `indexMatrix_two_three` |
| Section 3, Boxed construction (`main.tex:238-256`): Product tessellation | `productRegion`, `productGeneratorPi`, `productGenerator` |
| Section 3, Theorem, Eq. (7) (`main.tex:268-298`): Voronoi factorization | `openVoronoiRegion_productGenerator`, `closedVoronoiRegion_productGenerator`, `lexVoronoiRegion_productGenerator` |
| Section 3, Theorem, Eqs. (6)–(7) (`main.tex:260-318`): Product CVT Theorem | `product_isCVT`, `product_isCVT_pi`, `product_isClosedCVT`, `product_isLexCVT`, `isMassCentroid_productRegion` |
| Sections 3–4 (`main.tex:323-399`): Diagonal Gaussian & $e^{-c\|x\|^2}$ densities | `diagGaussianDensity_eq_prod`, `product_isCVT_diagGaussian`, `expNegSqNorm_eq_prod`, `product_isCVT_expNegSqNorm`, `energyK_productGenerator` |
| Section 5 (`main.tex:410`): Necessity of independence | `coupledSquareDensity`, `coupledSquareDensity_pos`, `coupledSquareDensity_marginals`, `not_isCVT_nonindependent_uniform_marginals` |

## Modeling Conventions

- **Strict, closed, and lexicographic Voronoi cells**: Section 2 Item 2 defines Voronoi regions
  with strict `<`, Section 3's proof writes non-strict `≤`, and Section 2 Item 1 requires a
  pairwise-disjoint covering tessellation. We formalize all three (`openVoronoiRegion`,
  `closedVoronoiRegion`, `lexVoronoiRegion`), prove exact Cartesian product factorization for all
  three, prove Lebesgue-a.e. agreement for injective generator families
  (`openVoronoiRegion_ae_eq_closedVoronoiRegion`, `openVoronoiRegion_ae_eq_lexVoronoiRegion`), and
  prove the main product CVT theorem for all three variants.
- **Well-posedness of Eq. (1)**: `IsMassCentroid` explicitly includes integrability of $\rho$ and
  $x \mapsto \rho(x) x$ and nonzero cell mass $\int_V \rho(x)\,dx \neq 0$ so that division in
  `massCentroid` is never vacuous; in particular, `IsCVT.injective` follows automatically because
  coinciding generators produce empty open Voronoi cells of mass zero.

## Formalization Notes

- **Convexity and a.e. positivity in Section 2.1 (Du–Faber–Gunzburger Proposition 3.1)**:
  Section 2.1 (`main.tex:142-156`) states $\mathcal{F}$ over generator points $\{z_i\} \in \Omega$
  and summarizes Du–Faber–Gunzburger Proposition 3.1 without explicitly repeating its background
  hypotheses on $\Omega$ and $\rho$. For the Voronoi cells of a minimizer of $\mathcal{F}$ to be
  determined almost everywhere and for the generators to coincide with cell mass centroids inside
  $\Omega$, we explicitly assume $\Omega \subset E$ is measurable, convex (`Convex ℝ Ω`), and of
  positive measure in a nontrivial finite-dimensional space (`n ≥ 1`), with $\rho > 0$ a.e. on
  $\Omega$. On non-convex domains, constrained minimizers over $z_i \in \Omega$ need not have
  their cell centroids in $\Omega$ (`nonconvex_minimizer_not_isCVT` exhibits a 1D counterexample on
  $[-2, -1] \cup [1, 2]$). Moreover, because `energyK` is defined via strict open Voronoi cells
  (`openVoronoiRegion`, which become empty at coinciding generators), minimization of `energyK` is
  quantified over injective generator tuples $z' : \iota \to \Omega$ (`Function.Injective z'`),
  matching the distinct-generator convention of Du–Faber–Gunzburger.

