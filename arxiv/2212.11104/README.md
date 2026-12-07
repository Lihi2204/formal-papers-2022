# Generalized Laurent Monomials in Nonrational Toric Geometry (`arXiv:2212.11104`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fiammetta Battaglia and Elisa Prato, *Generalized Laurent monomials in nonrational toric geometry*.

## Formalization Notes

The following three minor repairable discrepancies were identified in the compiled LaTeX source `laurent.tex` (`arXiv:2212.11104`, Fiammetta Battaglia and Elisa Prato, *Generalized Laurent monomials in nonrational toric geometry*, Contemp. Math. 794 (2024), 179–193). Each item is accompanied by a verified Lean 4 counterexample theorem under standard Lean axioms and an adjusted formulation used for all downstream results.

### 1. Orbit-Invariance of Generalized Laurent Monomials on `(ℂ*)ⁿ / Γ` (`laurent.tex:364–379`, Section 1)

- **Source statement**: For a quasilattice `Q ⊂ ℝⁿ`, `Γ = exp(Q) ⊂ (S¹)ⁿ`, an exponent vector `a = (a₁, …, aₙ) ∈ Q`, and `[z₁ : … : zₙ] ∈ (ℂ*)ⁿ / Γ`, the paper states that `[z_l^{a₁} : … : z_l^{aₙ}]` is well defined in `(ℂ*)ⁿ / Γ` (and similarly for products over `l ∈ I`), arguing that changing the logarithm branch of `z_l` by `h_l ∈ ℤ` multiplies the output by `exp(h_l a) ∈ Γ`.
- **Note**: The argument proves **branch independence** for a fixed representative `z ∈ (ℂ*)ⁿ`, which indeed holds whenever `a ∈ Q`. However, to descend to a well-defined map on the quotient `(ℂ*)ⁿ / Γ`, the class `[z_l^{a₁} : … : z_l^{aₙ}]` must also be invariant under replacing `z` by `exp(q) · z` for `q ∈ Q`, which multiplies the output by `exp(q_l a)` and therefore requires `q_l · a ∈ Q + ℤⁿ` for all `q ∈ Q` (so that `exp(q_l a) ∈ exp(Q)`). This fails for general quasilattices `Q` and `a ∈ Q`.
- **Formalized counterexample**: `Papers.arxiv_2212_11104.singleLaurentMonomial_not_descends_counterexample` (`Papers/arxiv_2212_11104/LaurentMonomial.lean`) exhibits `Q = (1/2)ℤ + √2 ℤ ⊂ ℝ` (`halfSqrtTwoQuasilattice`), `a = 1/2 ∈ Q`, and `z₁ = 1, z₂ = -1 ∈ ℂ*` with `[z₁] = [z₂]` in `ℂ* / exp(Q)` (since `exp(1/2) = -1`), yet `singleLaurentMonomial Q a 0 z₁ ≠ singleLaurentMonomial Q a 0 z₂` because `a · (1/2) = 1/4 ∉ Q + ℤ`.
- **Formalization**: `Papers.arxiv_2212_11104.singleLaurentMonomial` and `laurentMonomial` formalize the branch-independent map `(ℂ*)ⁿ → (ℂ*)ⁿ / Γ` (valid for all `a ∈ Q`), while `singleLaurentMonomial_descends_iff` and `laurentMonomial_descends_iff` establish the exact necessary and sufficient conditions `∀ q ∈ Q', (q l) • a ∈ Q + ℤⁿ` (and `∀ q ∈ Q', ∑_{l ∈ I} (q l) • a_l ∈ Q + ℤⁿ` for multi-factor monomials) for descent to `(ℂ*)ⁿ / exp(Q')`. In Theorem 2.4 and all Section 3 examples, the transition maps on `ℂⁿ / Γ_σ` satisfy the corresponding equivariance condition automatically because they arise from the global quotient by `N_ℂ`.

### 2. Printed Vertex List of the Hirzebruch Trapezoid `𝒯_a` (`laurent.tex:742–743`, Section 3.3)

- **Source statement**: Section 3.3 introduces "the trapezoid `𝒯_a` of vertices `(0, 0)`, `(1, 0)`, `(1, 1)`, and `(a + 1, 0)` (see Figure 2)."
- **Note**: Because `(1, 0)` lies on the open segment between `(0, 0)` and `(a + 1, 0)` for every `a > 0`, the convex hull of `{(0, 0), (1, 0), (1, 1), (a + 1, 0)}` is a triangle with only three facets, lacking the horizontal top facet with inward normal `X₄ = (0, -1)`. Both Figure 2 (`quasihirze.pdf`, `quasihirzefan.pdf`) and the inward normal vectors `X₁ = (1, 0), X₂ = (-1, -a), X₃ = (0, 1), X₄ = (0, -1)` show that the second vertex is `(0, 1)`, not `(1, 0)`.
- **Formalized counterexample**: `Papers.arxiv_2212_11104.hirzebruch_literal_vertices_is_triangle` and `Papers.arxiv_2212_11104.hirzebruch_literal_vertices_no_top_facet` (`Papers/arxiv_2212_11104/HirzebruchSurface.lean`) prove that for every `a > 0`, `literalHirzebruchPolytope a` equals `convexHull ℝ {(0, 0), (a + 1, 0), (1, 1)}` and has no facet with inward normal `(0, -1)`.
- **Formalization**: `Papers.arxiv_2212_11104.trapezoidVerts` and `hirzebruchTrapezoid` formalize the intended trapezoid `conv{(0, 0), (a + 1, 0), (1, 1), (0, 1)}`, whose inward normal fan has ray generators `X₁, X₂, X₃, X₄` and yields all Section 3.3 results on `ℍ_a`.

### 3. Printed Excluded Indices in the Dodecahedron Chart Domain `V_{136}` (`laurent.tex:1058`, Section 3.5)

- **Source statement**: For the third dodecahedron chart `(ℂ³, Γ_{136}, V_{136}, η_{136})` associated with the maximal cone `σ₃ = cone(X₁, X₃, X₆)` (Table 1, row 3), `laurent.tex:1058` prints `V_{136} = {[z] ∈ X_Δ | z_i ≠ 0, i ≠ 2, 4, 5}`. (Additionally, `laurent.tex:1062` prints 13 homogeneous coordinates `[w₁ : 1 : w₃ : 1 : 1 : w₆ : 1 : 1 : 1 : 1 : 1 : 1 : 1]` with one extra trailing `1` for an element of `U_Σ ⊂ ℂ¹²`.)
- **Note**: By the definition of the canonical chart domain `V_σ = U_σ / N_ℂ` (Theorem 2.4), the coordinates allowed to vanish on `V_{136}` are `i ∈ I_{σ₃} = {1, 3, 6}` (0-based `{0, 2, 5}`), not `{2, 4, 5}` (0-based `{1, 3, 4}`). In particular, the fixed point `p_{σ₃} = [0 : 1 : 0 : 1 : 1 : 0 : 1 : 1 : 1 : 1 : 1 : 1]` of `σ₃` has `z₁ = z₃ = z₆ = 0` and therefore does not belong to the literally printed set.
- **Formalized counterexample**: `Papers.arxiv_2212_11104.fixedPoint_sigma3_notMem_literalV136` and `Papers.arxiv_2212_11104.literalV136_ne_chartDomain_sigma3` (`Papers/arxiv_2212_11104/DodecahedronAtlas.lean`) prove that `dodecaTriple.fixedPoint (dodecaCone_mem_maximalCones 2)` belongs to the canonical chart domain `dodecaTriple.chartDomain (dodecaCone_mem_maximalCones 2)` (`fixedPoint_sigma3_mem_chartDomain`) but does not belong to `literalV136`, so the two sets are distinct.
- **Formalization**: `Papers.arxiv_2212_11104.dodeca_chartDomain136_eq` and `dodeca_chartMap136_apply` formalize the canonical chart domain `{[z] ∈ X_Δ | z_i ≠ 0, i ∉ {0, 2, 5}}` and 12-coordinate chart map `[w₁ : w₃ : w₆] ↦ [w₁ : 1 : w₃ : 1 : 1 : w₆ : 1 : 1 : 1 : 1 : 1 : 1]`, under which the transition formula `η_{136}⁻¹ ∘ η_{124}` (`dodeca_chartTransition_124_to_136`) holds verbatim as printed at `laurent.tex:1068–1071`.

## Source & Attribution

- **Title**: *Generalized Laurent monomials in nonrational toric geometry*
- **Author(s)**: Fiammetta Battaglia, Elisa Prato
- **Copyright**: Copyright © 2022 Fiammetta Battaglia, Elisa Prato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11104 (`arXiv:2212.11104v1`); DOI: https://doi.org/10.1090/conm/794/15927; Contemp. Math., 794 (2024), 179–193
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, constructions, lemmas, remarks, theorems, tables, and concrete examples in `laurent.tex` (`arXiv:2212.11104`):

- **Section 1 (Generalized Laurent monomials)**: quasilattices `Q ⊂ ℝⁿ`, their lattice characterization (`IsZLattice`), real and complex quasitori, local quasifold models `ℂⁿ / Γ`, branch-independent generalized Laurent monomials with real exponents in `Q`, and the sharp descent criterion on `(ℂ*)ⁿ / Γ` (see Note 1 in `## Formalization Notes`).
- **Section 2 (The canonical atlas and generalized Laurent monomials)**: simplicial quasirational fans with convex full-dimensional support, inward normal fans of simple convex polytopes, fundamental triples `(Σ, Q, {X₁, …, X_d})`, the complex quotient construction `X_Σ = U_Σ / N_ℂ`, continuous complex quasitorus action, orbit decomposition, dense open orbit, fixed points, **Lemma 2.2** (`N = Γ_σ exp(𝔫)` and `N_ℂ = Γ_σ exp(𝔫_ℂ)`), **Remark 2.3** (explicit ray-exponent bases for `𝔫` and `𝔫_ℂ`), and **Theorem 2.4** (canonical quasifold atlas `(ℂⁿ, Γ_σ, V_σ, η_σ)`, chart homeomorphisms, generalized Laurent chart transition formulas, and local holomorphic lifts).
- **Section 3 (Examples in dimensions 1, 2, and 3)**:
  - **Section 3.1**: Quasispheres `X_a` over `[0, 1]`, with local groups `Γ₁, Γ₂` and transition `[z] ↦ [z⁻ᵃ]`.
  - **Section 3.2**: Generalized weighted projective spaces `ℂℙ²_{(1, 1, a)}` over the right triangle `T_a` (rational for all `a > 0` with respect to the lattice `ℤ(1, 0) + ℤ(0, a)`), quasitorus splitting, charts `V_{23}, V_{13}`, and transition `[z₂ : z₃] ↦ [z₂⁻¹ : z₂⁻ᵃ z₃]`.
  - **Section 3.3**: Generalized Hirzebruch surfaces `ℍ_a` over the trapezoid `𝒯_a` (rational for all `a > 0` with respect to `ℤ(1, 0) + ℤ(0, a)`), charts `V_{23}, V_{13}`, transition `[z₂ : z₃] ↦ [z₂⁻¹ : z₂⁻ᵃ z₃]`, and counterexample/repair for the printed vertex list (see Note 2 in `## Formalization Notes`).
  - **Section 3.4**: The Penrose kite toric quasifold `X_Δ` over the nonrational Penrose kite associated with 5th roots of unity and `Q₅`, including angles, golden-ratio edge proportion, nonrationality, charts `V_{14}, V_{24}`, and transition `[z₁ : z₄] ↦ [z₁⁻¹/φ : z₁¹/φ z₄]`.
  - **Section 3.5**: The regular dodecahedron toric quasifold `X_Δ`, including the icosahedral quasilattice `P`, full H-representation and V-representation of the 20-vertex dodecahedron, nonrationality, all 20 rows of Table 1, the 9-dimensional Lie algebra `𝔫_ℂ`, `N_ℂ = exp(𝔫_ℂ)`, charts `V_{123}, V_{124}, V_{136}`, both explicit generalized Laurent transitions, and counterexample/repair for the printed `V_{136}` index exclusion (see Note 3 in `## Formalization Notes`).

All declarations live in `namespace Papers.arxiv_2212_11104` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or megatheorems. Three minor repairable discrepancies in the source preprint are formalized with counterexamples and adjusted formulations in `## Formalization Notes`.

## Canonical Carriers

- Real ambient space: `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Complex torus: `(Fin d → ℂ)ˣ` (`Mathlib.Topology.Algebra.Group.Units`)
- Polyhedral fans and simple polytopes: `Convex.PolyhedralFan`, `Convex.IsPolytope`, `Convex.IsSimplePolytope`, `Convex.normalCone`, `Convex.IsPolytope.normalFan` (`PaperLib.Geometry.Convex.PolyhedralFan.*`, `PaperLib.Geometry.Convex.Polytope.*`)
- Lattice bridge and golden ratio: `IsZLattice`, `Real.goldenRatio` (`Mathlib`)

## Module Map

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_11104.lean` | Umbrella | Re-exports all 15 modules below |
| `Papers/arxiv_2212_11104/Quasilattice.lean` | Section 1 | `IsQuasilattice`, `IsZLattice` characterization, `torusExp`, `RealQuasitorus`, `ComplexQuasitorus`, `LocalQuasifoldModel` |
| `Papers/arxiv_2212_11104/LaurentMonomial.lean` | Section 1 | `expRealPower`, `singleLaurentMonomial`, `laurentMonomial`, `laurentMonomial_descends_iff`, Note 1 counterexample |
| `Papers/arxiv_2212_11104/FundamentalTriple.lean` | Section 2.1 | `maximalCones`, `generatingRays`, `HasConvexFullSupport`, `IsRationalFan`, `IsQuasirationalFan`, `FundamentalTriple` |
| `Papers/arxiv_2212_11104/FanQuotient.lean` | Sections 2.2, 2.4 | `openConeSet`, `openFanSet`, `rayLinearMap`, `realLieAlg`, `complexLieAlg`, `realKernel`, `complexKernel`, `complexTorusQuotientEquiv` |
| `Papers/arxiv_2212_11104/ToricQuasifold.lean` | Section 2.2 | `ToricQuasifold`, `ComplexQuasitorus` action, `coneOrbit`, `dense_coneOrbit_bot`, `fixedPoint`, `finite_fixedPoints` |
| `Papers/arxiv_2212_11104/LocalConeGroup.lean` | Section 2.4 | `coneGroup`, `localConeGroup`, **Lemma 2.2**, **Remark 2.3** (`rayExponents`, Lie algebra bases), `complexKernel_eq_expComplexLieAlg_of_span_rays` |
| `Papers/arxiv_2212_11104/CanonicalAtlas.lean` | Section 2.4 | **Theorem 2.4**: `QuasifoldChart`, `chartHomeomorph`, `canonicalAtlas`, `chartTransition_eq_laurent`, `chartTransition_local_holomorphic` |
| `Papers/arxiv_2212_11104/PolytopeFan.lean` | Section 2.1 | `inwardNormalCone`, `inwardNormalFan`, `inwardNormalFanFaceOrderIso`, `isSimplicial_inwardNormalFan_iff_isSimplePolytope`, `IsRationalPolytope`, `IsQuasirationalPolytope` |
| `Papers/arxiv_2212_11104/HRepPolytope.lean` | Section 2.1 / 3 | H/V-representation simple-polytope fan builder `fundamentalTripleOfHRep` |
| `Papers/arxiv_2212_11104/Quasisphere.lean` | Section 3.1 | `[0, 1]`, quasisphere `X_a`, `Γ₁, Γ₂`, charts `V₁, V₂`, transition `[z⁻ᵃ]` |
| `Papers/arxiv_2212_11104/WeightedProjective.lean` | Section 3.2 | Right triangle `T_a` (rational for all `a > 0`), `ℂℙ²_{(1, 1, a)}`, quasitorus splitting, charts `V_{23}, V_{13}`, transition `[z₂⁻¹ : z₂⁻ᵃ z₃]` |
| `Papers/arxiv_2212_11104/HirzebruchSurface.lean` | Section 3.3 | Note 2 counterexample, trapezoid `𝒯_a` (rational for all `a > 0`), `ℍ_a`, charts `V_{23}, V_{13}`, transition `[z₂⁻¹ : z₂⁻ᵃ z₃]` |
| `Papers/arxiv_2212_11104/PenroseKite.lean` | Section 3.4 | 5th roots of unity, `Q₅`, Penrose kite geometry & nonrationality, `X_Δ`, charts `V_{14}, V_{24}`, transition `[z₁⁻¹/φ : z₁¹/φ z₄]` |
| `Papers/arxiv_2212_11104/DodecahedronPolytope.lean` | Section 3.5 | Icosahedral quasilattice `P`, 20-vertex dodecahedron H/V-rep, nonrationality, `dodecaTriple`, all 20 rows of Table 1 |
| `Papers/arxiv_2212_11104/DodecahedronAtlas.lean` | Section 3.5 | `DodecahedronQuasifold`, 9D `𝔫_ℂ`, `N_ℂ = exp(𝔫_ℂ)`, charts `V_{123}, V_{124}, V_{136}`, Note 3 counterexample, both Laurent transitions |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2212_11104
```
