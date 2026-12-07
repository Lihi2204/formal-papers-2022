# Couplings and Primitives on Topological Spaces (`arXiv:2204.08969v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Jürgen Voigt
* **Title**: *Couplings and primitives on topological spaces*
* **e-Print**: `arXiv:2204.08969v3` (updated 2023-05-02)
* **Publication**: *Archiv der Mathematik*, DOI `10.1007/s00013-023-01869-8` (2023)

## Source & Attribution

- **Title**: *Couplings and primitives on topological spaces*
- **Author(s)**: Jürgen Voigt
- **Copyright**: Copyright © 2022 Jürgen Voigt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08969 (`arXiv:2204.08969v3`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Generality

This directory contains a complete, unconditional Lean 4 formalization of `arXiv:2204.08969v3`
(Sections 1–5) under standard Lean axioms, with no `sorry`s, no imported megatheorems, and no
omitted sections of the source paper.

Where natural, results are stated at clean mathematical generality:
* Couplings, primitives, and local function gluing on simply connected topological spaces are
  formalized for values in an arbitrary additive commutative group `K` (`[AddCommGroup K]`),
  recovering $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ as special cases.
* Distributional gluing and the local and global distributional Poincaré lemmas on
  `EuclideanSpace ℝ (Fin n)` are formalized for distributions taking values in an arbitrary real
  Banach space `F` (`[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]`), covering both
  real-valued (`F = ℝ`) and complex-valued (`F = ℂ`) Schwartz distributions across all dimensions
  `n : ℕ`.
* The algebraic-topology nerve and simplicial cohomology interpretation in Section 5 is formalized
  over an arbitrary unital ring `K` (`[Ring K]`) using canonical `PaperLib` abstract simplicial
  complexes and ordered simplicial cohomology (`SimplicialCohomology K 1`), covering
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ as special cases.

## Module Overview

| Module | Mathematical Content |
| :--- | :--- |
| `Coupling.lean` | Intersecting pairs `Papers.arxiv_2204_08969.IntersectingPairs`, couplings `Papers.arxiv_2204_08969.Coupling`, primitives `Papers.arxiv_2204_08969.IsPrimitive`, antisymmetry and triple-overlap cocycle conditions `Papers.arxiv_2204_08969.IsCompatibleCoupling`, coboundary couplings `Papers.arxiv_2204_08969.diffCoupling`, existence of primitives on simply connected topological spaces (`Papers.arxiv_2204_08969.exists_primitive_of_simplyConnected`), monotone path subdivisions and telescoping sums (`Papers.arxiv_2204_08969.exists_monotone_subdivision_mem_cover`, `Papers.arxiv_2204_08969.subdivisionSum`), gluing local functions with constant overlap differences (`Papers.arxiv_2204_08969.exists_global_sub_const_of_simplyConnected`), circle sharpness counterexample, and a 2D Euclidean witness. |
| `DistributionalGluing.lean` | Subtype open-cover bijection `Papers.arxiv_2204_08969.subtypeCoverEquiv`, restriction of function-induced distributions `Papers.arxiv_2204_08969.restrictCLM_ofFun`, sheaf gluing over sets of bundled opens `Papers.arxiv_2204_08969.existsUnique_gluing_set`, gluing local Banach-valued distributions differing by constant functions on overlaps (`Papers.arxiv_2204_08969.exists_primitive_and_gluing_of_simplyConnected`), uniqueness up to an additive constant, and a singular 2D Dirac witness. |
| `RectanglePoincare.lean` | Bundled open coordinate rectangles `Papers.arxiv_2204_08969.openRect`, fiber integration and fiberwise primitive operators (`Papers.arxiv_2204_08969.fiberIntegralCLM`, `Papers.arxiv_2204_08969.fiberMeanZeroCLM`, `Papers.arxiv_2204_08969.fiberPrimitiveCLM`), and the local distributional Poincaré lemma on open rectangles (`Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect`). |
| `DistributionalGradient.lean` | Commutation of `Distribution.restrictCLM` with directional differentiation (`Papers.arxiv_2204_08969.lineDerivOp_restrictCLM`), the distributional gradient `Papers.arxiv_2204_08969.grad` and `Papers.arxiv_2204_08969.gradCLM`, mixed-partial symmetry (`Papers.arxiv_2204_08969.lineDerivOp_single_grad_comm`), coordinate-basis constancy on connected open sets (`Papers.arxiv_2204_08969.grad_eq_zero_iff`), classical-to-distributional differentiation on open sets (`Papers.arxiv_2204_08969.lineDerivOp_ofFun_of_contDiffOn`), and the punctured-plane counterexample showing sharpness of simple connectedness (`Papers.arxiv_2204_08969.exists_curlFree_not_exists_grad_eq_puncturedPlane`). |
| `DistributionalPoincare.lean` | Open-rectangle covers `Papers.arxiv_2204_08969.openRectCover`, compatibility-free gluing of local potentials (`Papers.arxiv_2204_08969.exists_grad_eq_of_local_potentials`), the global distributional Poincaré lemma on simply connected open subsets of $\mathbb{R}^n$ (`Papers.arxiv_2204_08969.exists_grad_eq_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_grad_eq_iff_of_simplyConnected`), uniqueness up to a constant, and a non-convex simply connected singular-distribution witness in $\mathbb{R}^2$. |
| `NerveCohomology.lean` | Nerve complexes `Papers.arxiv_2204_08969.preNerveComplex` and `Papers.arxiv_2204_08969.nerveComplex`, linear isomorphisms identifying `0`-cochains with primitives (`Papers.arxiv_2204_08969.zeroCochainEquivPrimitive`) and compatible couplings with `1`-cocycles (`Papers.arxiv_2204_08969.compatibleCouplingEquivOneCocycle`), degree `-1` augmentation vanishing (`Papers.arxiv_2204_08969.orderedCoboundary_zero_const`), equivalence between primitive existence and triviality of $H^1(N(\mathcal{U}); K)$ (`Papers.arxiv_2204_08969.exists_primitive_iff_subsingleton_simplicialCohomology_one`, `Papers.arxiv_2204_08969.subsingleton_simplicialCohomology_one_of_simplyConnected`), circle sharpness (`Papers.arxiv_2204_08969.exists_nontrivial_simplicialCohomology_one_nerve_addCircle`), and a 2D Euclidean nerve witness (`Papers.arxiv_2204_08969.exists_nonzero_oneCocycle_nerve_euclideanSpace_fin_two`). |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2204.08969v3`) | Primary Lean Declarations |
| :--- | :--- |
| Section 1 definitions & compatibility `(1.1)` | `Papers.arxiv_2204_08969.IntersectingPairs`, `Papers.arxiv_2204_08969.Coupling`, `Papers.arxiv_2204_08969.IsPrimitive`, `Papers.arxiv_2204_08969.diffCoupling`, `Papers.arxiv_2204_08969.isPrimitive_diffCoupling`, `Papers.arxiv_2204_08969.IsCompatibleCoupling`, `Papers.arxiv_2204_08969.isCompatibleCoupling_diffCoupling`, `Papers.arxiv_2204_08969.IsPrimitive.isCompatibleCoupling` |
| Theorem 1.1 | `Papers.arxiv_2204_08969.exists_primitive_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_indexed_primitive_of_isPathConnected` |
| Corollary 1.2 & Section 3 proof | `Papers.arxiv_2204_08969.exists_global_sub_const_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_global_add_primitive_of_sub_const` |
| Corollary 1.3 & Section 3 proof | `Papers.arxiv_2204_08969.exists_primitive_and_gluing_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_indexed_primitive_and_gluing_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_primitive_and_gluing_of_simplyConnected_measure` |
| Section 2 path subdivisions & sums | `Papers.arxiv_2204_08969.exists_monotone_subdivision_mem_cover`, `Papers.arxiv_2204_08969.subdivisionChain`, `Papers.arxiv_2204_08969.subdivisionSum`, `Papers.arxiv_2204_08969.IsPrimitive.subdivisionSum_eq`, `Papers.arxiv_2204_08969.subdivisionSum_eq_subdivisionSum_of_simplyConnected` |
| Section 4 local rectangle step | `Papers.arxiv_2204_08969.openRect`, `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect` |
| Section 4 compatibility-free gluing step | `Papers.arxiv_2204_08969.openRectCover`, `Papers.arxiv_2204_08969.exists_grad_eq_of_local_potentials` |
| Theorem 4.1 & `(4.1)` | `Papers.arxiv_2204_08969.grad`, `Papers.arxiv_2204_08969.exists_grad_eq_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_of_simplyConnected`, `Papers.arxiv_2204_08969.exists_grad_eq_iff_of_simplyConnected` |
| Section 5 nerve complex & algebraic-topology interpretation | `Papers.arxiv_2204_08969.preNerveComplex`, `Papers.arxiv_2204_08969.nerveComplex`, `Papers.arxiv_2204_08969.zeroCochainEquivPrimitive`, `Papers.arxiv_2204_08969.compatibleCouplingEquivOneCocycle`, `Papers.arxiv_2204_08969.isPrimitive_iff_orderedCoboundary_zero_eq`, `Papers.arxiv_2204_08969.exists_primitive_iff_range_orderedCoboundary_eq_ker`, `Papers.arxiv_2204_08969.exists_primitive_iff_subsingleton_simplicialCohomology_one`, `Papers.arxiv_2204_08969.subsingleton_simplicialCohomology_one_of_simplyConnected`, `Papers.arxiv_2204_08969.subsingleton_orderedSimplicialCochainComplex_homology_one_of_simplyConnected` |

## Sharpness and Non-Vacuity Witnesses

* `Papers.arxiv_2204_08969.exists_compatibleCoupling_not_exists_primitive_addCircle`: a compatible real-valued
  coupling on a three-arc path-connected open cover of `AddCircle (1 : ℝ)` admitting no primitive,
  showing that `SimplyConnectedSpace` cannot be weakened to path-connectedness in Theorem 1.1.
* `Papers.arxiv_2204_08969.exists_nontrivial_simplicialCohomology_one_nerve_addCircle`: cohomological
  sharpness on `AddCircle (1 : ℝ)`, producing a `1`-cocycle not in `im δ⁰` and `Nontrivial (H^1(N(𝒰); ℝ))`.
* `Papers.arxiv_2204_08969.exists_curlFree_not_exists_grad_eq_puncturedPlane`: the curl-free angle 1-form on
  the path-connected punctured plane $\mathbb{R}^2 \setminus \{0\}$ admitting no global
  distributional potential, showing that `SimplyConnectedSpace` cannot be weakened to
  path-connectedness in Theorem 4.1.
* `Papers.arxiv_2204_08969.exists_nonconstant_local_functions_euclideanSpace_fin_two`,
  `Papers.arxiv_2204_08969.exists_singular_local_distributions_euclideanSpace_fin_two`,
  `Papers.arxiv_2204_08969.exists_nonconvex_simplyConnected_singular_poincare_fin_two`, and
  `Papers.arxiv_2204_08969.exists_nonzero_oneCocycle_nerve_euclideanSpace_fin_two`: concrete
  two-dimensional witnesses (including singular Dirac distributions, a non-convex L-shaped simply
  connected domain, and a 3-set nerve complex with a `2`-cell and nonzero `1`-coboundary) jointly
  inhabiting the hypotheses of Corollaries 1.2–1.3, Theorem 4.1, and Section 5.

## Formalization Notes

None.
