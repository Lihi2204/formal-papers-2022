# Formalization of *The Banach algebras $AC(\sigma)$ and $BV(\sigma)$* (`arXiv:2206.00986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Banach algebras $AC(\sigma)$ and $BV(\sigma)$*
- **Author(s)**: Ian Doust, Michael Leinert, Alan Stoneham
- **Copyright**: Copyright © 2022 Ian Doust, Michael Leinert, Alan Stoneham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00986 (`arXiv:2206.00986`, formalized from `arXiv:2206.00986v1`); DOI: https://doi.org/10.1007/s00025-022-01788-0; Results Math., 78 (2023) Paper 20, 34pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 development formalizes the entire mathematical content of `arXiv:2206.00986v1`
(`acbv-sigma-arxiv_A.tex`) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Section 2 (Basic definitions and properties)**: crossing segments and variation factors
  (`PlanarLines.lean`, `VariationFactor.lean`), planar bounded variation $BV(\sigma)$ and
  $BV_{\mathbb{R}}(\sigma)$ as commutative Banach algebras, affine invariance, contractive
  restriction, and lattice structure of $BV_{\mathbb{R}}(\sigma)$ (`Defs.lean`,
  `BanachAlgebra.lean`), equivalence with classical 1D variation and constant-on-lines extensions
  (`ConstantOnLines.lean`), equivalence $BV(\mathbb{T}) \simeq BV_{BG}(\mathbb{T})$ and
  isometric isomorphism $BV(\sigma) \simeq BV(\mathbb{T})$ for strictly convex closed curves
  (`Circle.lean`, `ConvexCurves.lean`), and finite convex polygon isomorphisms, perimeter variation
  bounds, and non-collinear triangle variation formula (`ConvexPolygons.lean`, `FiniteSets.lean`).
- **Section 3 (Subalgebras)**: bivariate polynomial subalgebra $\mathcal{P}_2(\sigma)$, absolute
  continuity $AC(\sigma)$ as its norm closure, affine/restriction/extension properties, convex
  joining theorem and open zero-set small-variation conjecture `ZeroSetSmallVariationConjecture`
  (`Subalgebras.lean`, `ConvexJoin.lean`), the Lipschitz algebra $\mathrm{Lip}(\sigma)$ and
  Ashton's dyadic sawtooth counterexample (`Lipschitz.lean`), and the $C^2$ inclusion and density
  theorems (`Differentiable.lean`).
- **Section 4 (Absolute continuity is a local property)**: zero-extension from interior-supported
  $AC(R \cap \sigma)$ functions, the Patching Lemma, and disjoint-union product splitting
  $AC(\sigma_1 \cup \sigma_2) \simeq AC(\sigma_1) \times AC(\sigma_2)$ (`Patching.lean`).
- **Section 5 (Additional properties of $AC(\sigma)$)**: inverse closedness of $AC(\sigma)$,
  quotient and isolated-point resolvent corollaries, normality via smooth partitions of unity,
  continuity of the resolvent quotient map on $\mathbb{C} \setminus \mathrm{supp}(f)$, and
  Colojoară–Foiaş topological admissibility of $AC(\sigma)$ (`SpectralProperties.lean`).

All definitions, lemmas, propositions, theorems, corollaries, and examples from the compiled paper
are proved unconditionally under standard Lean axioms. The open zero-set small-variation conjecture
and real-valued lattice open problems at the end of Section 3.1 are formalized as named `Prop`
definitions (`ZeroSetSmallVariationConjecture`, `ZeroSetSmallVariationConjectureOn`,
`ACRealAbsClosedOpenProblem`, `ACRealLatticeOpenProblem`). Three minor statement discrepancies in
the source preprint (reparametrization order in Lemma `var-reparam` (3), infinite-line wording in
Section 3.1 convex joining, and Euclidean Lipschitz constant `L(f) = 1` in Ashton's dyadic sawtooth
example) are documented with compiling counterexamples and repaired theorems under
`## Formalization Notes` below.

## Formalization Notes

Each note below records a minor statement discrepancy in `arXiv:2206.00986v1`
(`acbv-sigma-arxiv_A.tex`) together with a compiling counterexample
and the repaired formulation proved in Lean 4:

1. **Reparametrization composition order in Section 2.6 (,
   `acbv-sigma-arxiv_A.tex:646-654`, `arXiv:2206.00986v1`)**:
   Preceding Lemma `var-reparam`, the paper sets $f_\tau = f \circ \tau$ and
   $S_\tau = \tau(S) = [\tau(\boldsymbol{z}_0), \dots, \tau(\boldsymbol{z}_n)]$, and part (3)
   states $\mathrm{var}(f, S) = \mathrm{var}(f_\tau, S_\tau)$. Evaluating $f \circ \tau$ at
   $\tau(\boldsymbol{z}_j)$ yields $f(\tau^2(\boldsymbol{z}_j))$ rather than $f(\boldsymbol{z}_j)$.
   For $f = \chi_{\{1\}}$ on $\mathbb{T}$, $S = [1, i]$, and the counterclockwise quarter-turn
   $\tau(z) = i z$ (`Papers.arxiv_2206_00986.circleRotI`, shown to satisfy `IsCircleReparam` in
   `Papers.arxiv_2206_00986.isCircleReparam_circleRotI`),
   `Papers.arxiv_2206_00986.circleRotI_cvar_div_vf_ne` proves
   $\mathrm{cvar}(f \circ \tau, \tau(S)) / \mathrm{vf}(\tau(S)) = 0 \ne 1 = \mathrm{cvar}(f, S) / \mathrm{vf}(S)$.
   Replacing $f_\tau$ with $f \circ \tau^{-1}$ (or pairing $f \circ \tau$ with $\tau^{-1}(S)$)
   restores exact equality (`Papers.arxiv_2206_00986.cvar_div_vf_comp_symm_map_circleReparam`,
   `Papers.arxiv_2206_00986.cvar_div_vf_comp_map_symm_circleReparam`), giving total-variation
   invariance (`Papers.arxiv_2206_00986.ePlanarVar_comp_circleReparam`) and Theorem `bv-T2`.

2. **Line vs. line segment in Section 3.1 convex joining (,
   `acbv-sigma-arxiv_A.tex:963`, `arXiv:2206.00986v1`)**:
   The prose definition preceding Theorem `variation-join` states that $\sigma_1, \sigma_2$ join
   convexly when for all $\boldsymbol{x} \in \sigma_1 \setminus \sigma_2$ and
   $\boldsymbol{y} \in \sigma_2 \setminus \sigma_1$ there exists $\boldsymbol{w} \in \sigma_1 \cap \sigma_2$
   on the *line* joining $\boldsymbol{x}$ and $\boldsymbol{y}$ (`JoinsConvexlyAffineLine`),
   whereas the proof inserts $\boldsymbol{w}$ *between* consecutive list points on the closed
   *segment* $\overline{\boldsymbol{x}\boldsymbol{y}}$ (`JoinsConvexly`). Under the literal
   infinite-line condition, both conclusions of `variation-join` fail:
   `Papers.arxiv_2206_00986.joinsConvexlyAffineLine_harmonic` exhibits a 1D alternating-harmonic
   counterexample (`harmonicAltFun`), and
   `Papers.arxiv_2206_00986.joinsConvexlyAffineLine_errataDom` with
   `Papers.arxiv_2206_00986.errataFun_variation_and_norm_union_gt` gives a 2D compact pair
   (`errataDom₁`, `errataDom₂`) with nonempty disjoint interiors (`errataDom_disjoint_interiors`)
   and intersection $\mathbb{T}$ satisfying `JoinsConvexlyAffineLine` for which both the variation
   and $BV$-norm union bounds fail. Using `JoinsConvexly` ($\boldsymbol{w} \in \mathrm{segment}\,\mathbb{R}\,x\,y$)
   yields all conclusions of Theorem `variation-join` (`ePlanarVar_union_ge`, `ePlanarVar_union_le`,
   `PlanarBV.variation_union_le`, `PlanarBV.norm_union_le`).

3. **Euclidean Lipschitz constant in Ashton's dyadic sawtooth example
   (`acbv-sigma-arxiv_A.tex:1146-1150`, `arXiv:2206.00986v1`)**:
   The text asserts that the dyadic sawtooth function $f : [0, 1]^2 \to \mathbb{R}$ satisfies
   $L(f) = 1$. While $f$ is $1$-Lipschitz in each coordinate separately (giving Euclidean bound
   $L(f) \le \sqrt{2}$, `Papers.arxiv_2206_00986.norm_dyadicSawtooth_sub_le`,
   `Papers.arxiv_2206_00986.memPlanarLip_dyadicSawtooth`), at
   $z_1 = \frac{1}{2} + i$ and $z_2 = \frac{3}{8} + \frac{7}{8} i$ one has
   $|f(z_1) - f(z_2)| / |z_1 - z_2| = \frac{3}{2\sqrt{2}} > 1$
   (`Papers.arxiv_2206_00986.dyadicSawtooth_lip_ratio_gt_one`,
   `Papers.arxiv_2206_00986.one_lt_lipConst_dyadicSawtoothLip`). The conclusion
   $f \in \mathrm{Lip}([0, 1]^2) \setminus AC([0, 1]^2)$ holds in full
   (`Papers.arxiv_2206_00986.dyadicSawtoothBV_not_mem_planarAC`).

## Conditional Hypotheses

- **Explicit open conjectures / problems (defined as `Prop` predicates):**
  `ZeroSetSmallVariationConjecture` (Conjecture 3.7), `ZeroSetSmallVariationConjectureOn`,
  `ACRealAbsClosedOpenProblem`, and `ACRealLatticeOpenProblem` (Section 3.1).

## Module Map

| File | Scope |
| :--- | :--- |
| `Papers/arxiv_2206_00986.lean` | Umbrella import re-exporting all formalization modules |
| `Papers/arxiv_2206_00986/PlanarLines.lean` | Planar affine lines, orthogonal projections, crossing segments, `vfLine`, `vf`, piecewise linear curves |
| `Papers/arxiv_2206_00986/Defs.lean` | `cvar`, `ePlanarVar`, `PlanarBV`, `PlanarBVReal`, Lemma `lem:bvc:5540`, Lemma `lem:bvc2` |
| `Papers/arxiv_2206_00986/Subalgebras.lean` | `CircleBVBG`, `IsCircleReparam`, `IsStrictlyConvexClosedCurve`, `IsAnticlockwiseConvexPolygon`, `polySubalgebra`, `planarAC`, `JoinsConvexly`, `ZeroSetSmallVariationConjecture`, `ACRealLatticeOpenProblem`, `PlanarLip`, `MemCkExt`, `IsPlanarRectangle`, admissibility predicates |
| `Papers/arxiv_2206_00986/VariationFactor.lean` | Section 2.1: connected components of $L(S, \ell)$, projection monotonicity, reversal, sublist, subdivision, duplicate removal |
| `Papers/arxiv_2206_00986/BanachAlgebra.lean` | Sections 2.2–2.3 & 2.8: singleton indicators, completeness of `BV(σ)` and `BV_ℝ(σ)`, affine invariance, restriction, lattice properties |
| `Papers/arxiv_2206_00986/ConstantOnLines.lean` | Sections 2.4–2.5 & Theorem `ac-ext1`: coincidence with 1D `eVariationOn`, constant-on-lines extensions, strict drop example |
| `Papers/arxiv_2206_00986/Circle.lean` | Section 2.6: `var_𝕋(f) ≤ 2 var(f, 𝕋)`, sharpness on `χ_{1}`, reparametrization invariance + counterexample, `var(f, 𝕋) ≤ var_𝕋(f)` |
| `Papers/arxiv_2206_00986/ConvexCurves.lean` | Section 2.6 (`bg-bv`, `conv-curve`) & Section 3.1 (`AC(𝕋) ≃ AC_{BG}(𝕋)`): Banach algebra isomorphisms on `𝕋` and strictly convex closed curves |
| `Papers/arxiv_2206_00986/ConvexPolygons.lean` | Section 2.7 (`finite-convex`): `PlanarBV.ofFinite` and isometric isomorphism across convex polygons |
| `Papers/arxiv_2206_00986/FiniteSets.lean` | Section 2.7 (`conv-bounds-thm`, `var-triangles`): concrete convex polygons, perimeter variation bounds, monotone equality, non-collinear triangle formula, collinear counterexample |
| `Papers/arxiv_2206_00986/ConvexJoin.lean` | Section 3.1: properties of `AC(σ)`, alternating harmonic example, `variation-join`, 1D & 2D infinite-line counterexamples |
| `Papers/arxiv_2206_00986/Lipschitz.lean` | Section 3.2: variation constant bounds & sharpness, Banach algebra `PlanarLip σ`, `ac-var-lim`, dyadic sawtooth + `L(f)` counterexample |
| `Papers/arxiv_2206_00986/Differentiable.lean` | Section 3.3: $x^2 \sin(x^{-2})$, smooth cutoffs & partitions of unity, `C^2(R) ⊆ AC(R)` on axis-aligned and general planar rectangles, `C^2(σ) ⊆ AC(σ)`, density of `C^2(σ)` in `AC(σ)` |
| `Papers/arxiv_2206_00986/Patching.lean` | Section 4: zero-extension lemma (`ext-gen`), Patching Lemma (`patching-lemma`), disjoint-union product splitting (`disjoint`) |
| `Papers/arxiv_2206_00986/SpectralProperties.lean` | Section 5: inverse closedness (`inv-closed`), quotient & isolated-point resolvent corollaries, topological admissibility of `AC(σ)` |
