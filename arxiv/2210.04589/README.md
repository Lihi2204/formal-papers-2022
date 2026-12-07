# Deformations of relative Rota-Baxter operators on Leibniz Triple Systems (`arXiv:2210.04589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Xueru Wu, Yao Ma, and Liangyun Chen, *Deformations of relative
Rota-Baxter operators on Leibniz Triple Systems* (`arXiv:2210.04589v1`), developed in Lean 4
(`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This section records the five statement discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2210.04589v1`, stopping at `\end{document}`),
together with their compiling Lean 4 counterexamples (proved under standard Lean axioms) and
amended statements.

### 1. Characteristic-`2` Omission in Example 3.2

- **Source location**: `main.tex`, Section 3, Example 3.2
  (lines 203–250, under the standing assumption on line 86 that `F` is a fixed but arbitrary field).
- **Note**: Example 3.2 concludes that the Rota–Baxter operators on the
  2-dimensional Leibniz triple system `{x, y, y} = {y, y, y} = x` are precisely the matrices
  `[[a₁₁, a₁₂], [0, 0]]` and `[[0, a₁₂], [0, -a₁₂]]`. However, the derivation cancels the factor
  `2` in `2 * a₁₁² * a₂₂ = 0`. When `char F = 2`, the `2`-terms vanish identically and `R = id`
  (`[[1, 0], [0, 1]]`) is also a Rota–Baxter operator that belongs to neither listed matrix family.
- **Lean counterexamples**:
  - `Papers.arxiv_2210_04589.isRotaBaxter_id_of_char_two` in
    [`Papers/arxiv_2210_04589/Operators.lean`](Papers/arxiv_2210_04589/Operators.lean) proves `IsRotaBaxter 𝒯 LinearMap.id`
    for every Leibniz triple system over a commutative ring with `(2 : R) = 0`.
  - `Papers.arxiv_2210_04589.not_twoDimLTS_classification_zmod2` in
    [`Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean`](Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean)
    verifies over `ZMod 2` that `mat2Lin (ZMod 2) 1 0 0 1` is Rota–Baxter on `twoDimLTS (ZMod 2)`
    while satisfying neither matrix family.
- **Formalized statement**: `Papers.arxiv_2210_04589.isRotaBaxter_twoDimLTS_iff_of_two_ne_zero` in
  [`Papers/arxiv_2210_04589/Operators.lean`](Papers/arxiv_2210_04589/Operators.lean) proves the exact two-family
  classification over any field `F` with `(2 : F) ≠ 0`.

### 2. Two-Element Field `𝔽₂` Counterexamples in Lemma 3.9 and Proposition 3.10

- **Source location**: `main.tex`, Section 3, Lemma 3.9
  (lines 353–386, Eq. (3.2)) and Proposition 3.10 (lines 388–429).
- **Note**:
  1. Lemma 3.9 states over an arbitrary field `F` that `T₁, T₂` are compatible (`λ T₁ + η T₂` is
     relative Rota–Baxter for all `λ, η ∈ F`) if and only if the `(2, 1)` and `(1, 2)` polarized
     compatibility equations hold. Over `F = 𝔽₂`, the only nonzero scalar pair `(λ, η)` is
     `(1, 1)`, so compatibility only constrains the sum of the two homogeneous equations and cannot
     separate them individually.
  2. Consequently, Proposition 3.10 fails over `𝔽₂`: there exist compatible relative Rota–Baxter
     operators `T₁, T₂` with `T₂` invertible such that `T₁ ∘ T₂⁻¹` is not a Nijenhuis operator.
- **Lean counterexamples** ([`Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean`](Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean)):
  - `Papers.arxiv_2210_04589.not_isCompatibilityPair_of_areCompatible_zmod2`: 3-dimensional
    nilpotent Leibniz triple system `compatCounterexampleLTS` over `ZMod 2` with trivial module
    `ZMod 2` and compatible relative Rota–Baxter operators `compatT₁`, `compatT₂` violating
    Eq. (3.2).
  - `Papers.arxiv_2210_04589.not_isNijenhuis_of_areCompatible_zmod2`: 4-dimensional nilpotent
    Leibniz triple system `nijCounterexampleLTS` over `ZMod 2` with representation
    `nijCounterexampleRep` and compatible relative Rota–Baxter operators `T₁ = nijCounterexampleOp`,
    `T₂ = LinearEquiv.refl` for which `T₁ ∘ T₂⁻¹` is not Nijenhuis.
- **Amended statements** ([`Papers/arxiv_2210_04589/Operators.lean`](Papers/arxiv_2210_04589/Operators.lean)):
  - `Papers.arxiv_2210_04589.areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one`,
    `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_of_areCompatible`, and
    `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_left_of_areCompatible` under
    `∃ c : F, c ≠ 0 ∧ c ≠ 1` (`|F| ≥ 3`).
  - `Papers.arxiv_2210_04589.areCompatible_of_isCompatibilityPair` and
    `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_of_isCompatibilityPair` hold over arbitrary
    commutative rings from `IsCompatibilityPair`.

### 3. Field-Size Conditions for Polynomial Coefficient Extraction in Section 5

- **Source location**: `main.tex`, Section 5, lines 651–679
  (Eq. (5.1)), lines 701–742 (Eq. (5.2)), and Theorem 5.4 (lines 743–745).
- **Note**:
  1. Extracting all three homogeneous coefficient equations of `T + t T₁` (cubic in `t`) from
     pointwise evaluation `∀ t : F, IsRelRotaBaxter ρ (T + t • T₁)` requires `|F| ≥ 4` (three
     pairwise distinct nonzero scalars). Over `F = 𝔽₃`, `t³ - t = 0` identically, so `T + t T₁`
     can be relative Rota–Baxter for all `t ∈ 𝔽₃` even when `T₁` is not relative Rota–Baxter and
     the degree-`1` cocycle equation (Eq. (5.1)) fails.
  2. Extracting the polynomial coefficient equations from equivalence of linear deformations
     (`(T + t T₁) ∘ φ_V = φ_L ∘ (T + t T₂)` and trilinear equivariance on `main.tex:703–740`)
     requires `|F| ≥ 3` (`∃ c : F, c ≠ 0 ∧ c ≠ 1`). Over `F = 𝔽₂`, `t² = t` for all `t ∈ 𝔽₂`, so
     equivalent linear deformations need not satisfy `T₂ - T₁ = δ(a, b)`.
- **Lean counterexamples** ([`Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean`](Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean)):
  - `Papers.arxiv_2210_04589.not_isLinearDeformationCoeffs_zmod3`: over `ZMod 3`,
    `zmod3PerturbOp` generates a linear deformation of `zmod3BaseOp` on `zmod3DeformLTS`, yet
    fails `IsRelRotaBaxter`, `IsCompatibilityEq`, and `IsLinearDeformationCoeffs`.
  - `Papers.arxiv_2210_04589.not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2`: over
    `ZMod 2`, `zmod2EquivT₁` and `zmod2EquivT₂` generate equivalent linear deformations of `0` on
    `zmod2EquivLTS`, yet `zmod2EquivT₂ - zmod2EquivT₁` is not an inner `1`-cocycle `δ(a, b)`.
- **Amended statements** ([`Papers/arxiv_2210_04589/LinearDeformations.lean`](Papers/arxiv_2210_04589/LinearDeformations.lean)):
  - `Papers.arxiv_2210_04589.isLinearDeformation_iff_coeffs_of_three_nonzero` assumes three
    pairwise distinct nonzero scalars (`|F| ≥ 4`); sufficiency (`isLinearDeformation_of_coeffs`)
    holds over any commutative ring.
  - `Papers.arxiv_2210_04589.linearDeformationEquiv_coeff_eqs`,
    `Papers.arxiv_2210_04589.sub_eq_innerCocycle_of_linearDeformationEquiv`, and
    `Papers.arxiv_2210_04589.mkReducedCohomology1_eq_of_linearDeformationEquiv` assume
    `∃ c : F, c ≠ 0 ∧ c ≠ 1` (`|F| ≥ 3`).

### 4. Unquotiented `H¹_T(V, L) = Z¹_T(V, L)` in Theorems 5.4 and 5.10

- **Source location**: `main.tex`, Section 4 (line 586:
  `H¹_T(V, L) = Z¹_T(V, L)`) and Section 5, Theorems 5.4 (lines 743–745) and 5.10 (lines 840–849).
- **Note**: Section 4 defines `H¹_T(V, L) = Z¹_T(V, L)` without quotienting by the
  submodule `span{δ(a, b) | a, b ∈ L}` of inner `1`-cocycles (`innerCocycleSubmodule`). Under
  that unquotiented definition, equivalent linear deformations (and equivalent formal
  deformations) only satisfy `T₁' - T₁ = δ(a, b)` for some `a, b ∈ L` (Eq. (5.2) and
  line 846); they need not satisfy `T₁' = T₁` in `Z¹_T(V, L)`.
- **Lean counterexamples** ([`Papers/arxiv_2210_04589/DeformationCounterexamples.lean`](Papers/arxiv_2210_04589/DeformationCounterexamples.lean)):
  On the 4-dimensional filiform Lie algebra `filiform4LTS` over `ℚ` (with nonzero brackets
  `[e₀, e₁] = e₂`, `[e₂, e₀] = e₃`, `{x, y, z} = [[x, y], z]`) with adjoint representation and
  Rota–Baxter operator `filiform4RB (u) = (0, u₃, 0, 0)`, the inner `1`-cocycle `T₂ = δ(e₀, e₁)`
  satisfies `0 ≠ T₂` in `Z¹_T`, yet the constant deformation and the deformation generated by `T₂`
  are equivalent:
  - `Papers.arxiv_2210_04589.exists_equivalent_linearDeformation_ne_infinitesimal` (Theorem 5.4).
  - `Papers.arxiv_2210_04589.exists_equivalent_formalDeformation_ne_infinitesimal` (Theorem 5.10).
- **Amended statements** ([`Papers/arxiv_2210_04589/Cohomology.lean`](Papers/arxiv_2210_04589/Cohomology.lean),
  [`LinearDeformations.lean`](Papers/arxiv_2210_04589/LinearDeformations.lean), and
  [`FormalDeformations.lean`](Papers/arxiv_2210_04589/FormalDeformations.lean)):
  - Exact difference identities:
    `Papers.arxiv_2210_04589.sub_eq_innerCocycle_of_linearDeformationEquiv` and
    `Papers.arxiv_2210_04589.sub_eq_innerCocycle_of_formalDeformationEquiv`.
  - Repaired cohomology equalities in `ReducedCohomology1 = Z¹_T(V, L) / span{δ(a, b)}`:
    `Papers.arxiv_2210_04589.mkReducedCohomology1_eq_of_linearDeformationEquiv` and
    `Papers.arxiv_2210_04589.mkReducedCohomology1_eq_of_formalDeformationEquiv`.

### 5. Non-Alternating Cochains in Section 6

- **Source location**: `main.tex`, Section 6, lines 950–956 and
  lines 993–999.
- **Note**: Line 950 defines right Leibniz `n`-cochains as
  `C^n_L(L, V) = Hom(L^{\otimes n}, V)` with the Loday–Pirashvili coboundary `d^n` (lines 955–956),
  whereas line 993 writes `C^n_T(V, L) = Hom(\wedge^n V, L)` for the relative Rota–Baxter complex
  while defining `d_T^n` by the same non-alternating right Leibniz differential formula (lines
  995–996). For a non-Lie right Leibniz algebra, `d¹ f (x, x)` need not vanish, so the
  coboundary operator does not preserve alternating cochains.
- **Lean witnesses**:
  - `Papers.arxiv_2210_04589.rightLeibnizWitness_exists_d1_diag_ne_zero` in
    [`Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean`](Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean)
    (via `RightLeibnizAlgebra.Bimodule.exists_d1_diag_ne_zero` on `RightLeibnizWitness ℚ`) exhibits
    `f` and `x` with `d¹ f x x ≠ 0`.
  - `Papers.arxiv_2210_04589.exists_inducedRLBimodule_d1_diag_ne_zero` in
    [`Papers/arxiv_2210_04589/DeformationCounterexamples.lean`](Papers/arxiv_2210_04589/DeformationCounterexamples.lean)
    exhibits `d¹ f x x ≠ 0` directly on the induced right Leibniz algebra
    `InducedLeibniz ρ hRB` and induced bimodule `inducedRLBimodule ρ hRB` over
    `RightLeibnizWitness ℚ`.
- **Repaired formalization** ([`Papers/arxiv_2210_04589/LeibnizAlgebraBridge.lean`](Papers/arxiv_2210_04589/LeibnizAlgebraBridge.lean)
  and [`PaperLib/Algebra/NonAssociative/Leibniz/RightBimodule.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/RightBimodule.lean)):
  Uses multilinear (tensor) cochains `V →ₗ[R] V →ₗ[R] L` matching line 950 and the differential
  formula on lines 995–996.

## Source & Attribution

- **Title**: *Deformations of relative Rota-Baxter operators on Leibniz Triple Systems*
- **Author(s)**: Xueru Wu, Yao Ma, Liangyun Chen
- **Copyright**: Copyright © 2022 Xueru Wu, Yao Ma, and Liangyun Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04589 (`arXiv:2210.04589v1`, 2022-08-15); arXiv math.RA
  (2022); LaTeX source in `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint, translating its
  definitions, examples, propositions, lemmas, theorems, and corollaries into Lean 4 and supplying
  field-size, cohomology-quotient, and cochain-domain refinements documented in
  [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Overview

This formalization covers **all** compiled definitions, propositions, lemmas, theorems,
corollaries, remarks, and examples in Sections 2–6 of `main.tex`
(`arXiv:2210.04589v1`, stopping at `\end{document}` and excluding commented-out draft passages).
Every theorem in `Papers/arxiv_2210_04589/` and its upstream dependencies is proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms,
megatheorems, or unproved hypotheses.

Reusable algebraic background is factored into shared canonical carriers in `PaperLib`:

- [`PaperLib/Algebra/NonAssociative/Leibniz/TripleSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/TripleSystem.lean):
  `LeibnizTriple.Algebra`, inner right derivations, morphisms, subalgebras, and Lie/right-Leibniz
  bridges (Section 2 and Remark 4.3).
- [`PaperLib/Algebra/NonAssociative/Leibniz/TripleRepresentation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/TripleRepresentation.lean):
  `LeibnizTriple.Algebra.Rep`, semidirect products, and low-degree `(1, 3)`-cohomology
  (Section 2).
- [`PaperLib/Algebra/NonAssociative/Leibniz/RightBimodule.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/RightBimodule.lean):
  `RightLeibnizAlgebra.Bimodule`, semidirect products, and low-degree Loday–Pirashvili cohomology
  (Section 6).
- `PaperLib.Algebra.Lie.Frobenius.Deformation`: `FormalSeriesModule` over `R⟦X⟧`
  (Section 5.1).

Five statement discrepancies discovered during formalization are documented in
[Formalization Notes](#formalization-notes), together with explicit counterexamples on
canonical carriers and amended theorems:

- **Example 3.2** holds over any field with `2 ≠ 0` (`isRotaBaxter_twoDimLTS_iff_of_two_ne_zero`);
  over characteristic `2`, the identity operator is an extra Rota–Baxter operator
  (`isRotaBaxter_id_of_char_two`, `not_twoDimLTS_classification_zmod2`).
- **Lemma 3.9 & Proposition 3.10** hold over any field with `|F| ≥ 3` (`∃ c : F, c ≠ 0 ∧ c ≠ 1`);
  explicit counterexamples over `ZMod 2` show necessity of `|F| ≥ 3`.
- **Linear deformation coefficient extraction (Section 5)** holds over `|F| ≥ 4` for the cubic
  deformation equation (with a `ZMod 3` counterexample `not_isLinearDeformationCoeffs_zmod3`) and
  over `|F| ≥ 3` for quadratic equivalence extraction (with a `ZMod 2` counterexample
  `not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2`).
- **Theorems 5.4 & 5.10** hold via the exact difference identity `T₁' - T₁ = δ(a, b)` and
  equality in the reduced first cohomology quotient `ReducedCohomology1 = Z¹_T / span{δ(a, b)}`,
  paired with 4-dimensional filiform Lie counterexamples (`filiform4LTS`, `filiform4RB`) to the
  unquotiented `H¹_T = Z¹_T` phrasing.
- **Section 6 cochain space `C^n_T(V, L)`** uses multilinear (tensor) cochains `V^{\otimes n} → L`
  rather than alternating cochains `\wedge^n V → L`, witnessed by nonzero diagonal values
  `d¹ f x x ≠ 0` on `RightLeibnizWitness ℚ` and its induced right Leibniz algebra.

## Section-to-Module Mapping

| Source Section | Main Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 & Remark 4.3 | Leibniz triple systems, inner right derivations, representations, semidirect product, `H¹`/`H³` | [`PaperLib/.../TripleSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/TripleSystem.lean), [`TripleRepresentation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Leibniz/TripleRepresentation.lean) |
| Section 3 | Rota–Baxter, Nijenhuis, and relative Rota–Baxter operators, Example 3.2, Propositions 3.5–3.7, Lemma 3.9, Proposition 3.10 | [`Papers/arxiv_2210_04589/Operators.lean`](Papers/arxiv_2210_04589/Operators.lean) |
| Section 4 (setup) | Full Nijenhuis deformation `{·, ·, ·}_N` (Eq. (4.2)), Lemma 4.1 (`inducedLTS`), Theorem 4.2 (`inducedRep`) | [`Papers/arxiv_2210_04589/NijenhuisDeformation.lean`](Papers/arxiv_2210_04589/NijenhuisDeformation.lean) |
| Section 4 | `∂¹`, `∂³₁`, `∂³₂`, `Z¹_T`, `Z³_T`, `H¹_T`, `H³_T`, Proposition 4.4 (`δ(a, b)`), `ReducedCohomology1`, universal Bianchi identities | [`Papers/arxiv_2210_04589/Cohomology.lean`](Papers/arxiv_2210_04589/Cohomology.lean) |
| Section 5.1 (setup) | `FormalSeriesModule` base change `formalLTS`, `formalRep`, `extendFormal`, antidiagonal reindexing lemmas | [`Papers/arxiv_2210_04589/FormalSeries.lean`](Papers/arxiv_2210_04589/FormalSeries.lean) |
| Section 5.2 (setup) | Truncated ring `TruncSeriesRing` (`R[[t]] / (t^{n+1})`) and quotient module `TruncSeriesModule` (`V[[t]] / (t^{n+1})`) via `QuotSMulTop` | [`Papers/arxiv_2210_04589/TruncatedSeries.lean`](Papers/arxiv_2210_04589/TruncatedSeries.lean) |
| Section 5 | `RelRBHom`/`RelRBEquiv` (Def. 5.2), `IsLinearDeformation` (Def. 5.1), `LinearDeformationEquiv` (Def. 5.3), Eq. (5.2), Thm. 5.4 | [`Papers/arxiv_2210_04589/LinearDeformations.lean`](Papers/arxiv_2210_04589/LinearDeformations.lean) |
| Section 5.1 | `IsFormalDeformation` (Def. 5.5), `formalDeformationInducedLTS` (Prop. 5.6), Prop. 5.7, Def. 5.9, Thm. 5.10 | [`Papers/arxiv_2210_04589/FormalDeformations.lean`](Papers/arxiv_2210_04589/FormalDeformations.lean) |
| Section 5.2 | `IsOrderNDeformation` on `TruncSeriesModule` (Def. 5.11, Rem. 5.12), `IsExtendable` (Def. 5.13), Thm. 5.14 (`Ob_T ∈ Z³_T`), Cor. 5.16 | [`Papers/arxiv_2210_04589/OrderNDeformations.lean`](Papers/arxiv_2210_04589/OrderNDeformations.lean) |
| Section 6 | Right Leibniz bimodules, `IsRelRotaBaxterRLA`, Propositions 6.4–6.5, Lemma 6.6, Theorems 6.7–6.8, Lemma 6.9, Proposition 6.10 | [`Papers/arxiv_2210_04589/LeibnizAlgebraBridge.lean`](Papers/arxiv_2210_04589/LeibnizAlgebraBridge.lean) |
| Sections 4–6 (witnesses) | Filiform `L₄` counterexamples to unquotiented `H¹_T = Z¹_T`, `RelRBEquiv` witness, joint non-Lie `RightLeibnizWitness ℚ` check | [`Papers/arxiv_2210_04589/DeformationCounterexamples.lean`](Papers/arxiv_2210_04589/DeformationCounterexamples.lean) |
| Sections 3, 5, 6 (sharpness) | `ZMod 2` and `ZMod 3` counterexamples (Ex. 3.2, Lem. 3.9, Prop. 3.10, Sec. 5), non-alternating `d¹` on `RightLeibnizWitness ℚ` | [`Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean`](Papers/arxiv_2210_04589/SmallFieldCounterexamples.lean) |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2210_04589
lake exe axioms --module Papers.arxiv_2210_04589.OrderNDeformations
```
