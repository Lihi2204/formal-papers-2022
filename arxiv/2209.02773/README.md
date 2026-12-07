# Caractérisation d'une norme Fréchet différentiable pour les Banach duaux complexes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daher Mohammad's paper *Caractérisation d'une norme Fréchet différentiable pour les Banach duaux complexes* (`arXiv:2209.02773v1`).

## Formalization Notes

No mathematical statement discrepancies were found in the compiled theorems, lemmas, corollaries, or remarks of `main.tex` (`arXiv:2209.02773v1`). All formalized statements hold under the exact hypotheses stated in the source preprint.

### Minor Typographical Notes in Intermediate Text

1. **Lemma `\label{UN}` (`main.tex`, line 458)**: The numerator in the displayed quotient is typeset as `‖x + th‖^{2^n} + ‖x + th‖^{2^n} - 2‖x‖^{2^n}` (with `+ th` in both terms instead of `+ th` and `- th`), whereas the proof (lines 463–471) bounds the one-sided difference quotient `|‖x + th‖^{2^n} - ‖x‖^{2^n}| / |t|` by `C_n (‖x‖^{2^n} + ‖h‖^{2^n})` and Lemma `\label{UUU}` applies the symmetric difference quotient with `x + th` and `x - th`. Both the literal doubled form (`exists_const_sup_abs_dyadic_add_div_le`) and the symmetric form (`exists_const_sup_abs_dyadic_symm_div_le`) hold and are formalized in `Papers/arxiv_2209_02773/GateauxDyadic.lean`.
2. **Proof of Lemma `\label{UN}` (`main.tex`, line 485)**: The displayed inequality writes `(2^{-1}+1)‖x‖^{2^n} + 2^{-1}‖h‖^{2^n}` where the inductive step uses `‖x + th‖^{2^n} + ‖x‖^{2^n} ≤ (2^{2^n} + 1)‖x‖^{2^n} + 2^{2^n}‖h‖^{2^n}`; the resulting constant `C_{n+1}` depends only on `n` and the final bound in Lemma `\label{UN}` is unaffected.

## Source & Attribution

- **Title**: *Caracterisation d'une norme Frechet differentiable pour les duaux Banach complexes*
- **Author(s)**: Daher Mohammad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.02773 (`arXiv:2209.02773v1`, 2022-09-06); arXiv `math.FA` (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, and remark in `main.tex` (`arXiv:2209.02773v1`) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **Fréchet differentiability and uniform smoothness of dual norms** (`FrechetDual.lean`): proves Šmulian's equivalence between Fréchet differentiability of the norm on `StrongDual 𝕜 X`, uniform smoothness via shrinking dual slices in the bidual, and the sequential unit-sphere convergence property on `X` over `ℝ` or `ℂ` (`[RCLike 𝕜]`), together with the dual sequential unit-sphere characterization of uniform smoothness.
- **Dyadic power criteria and separable subspace reduction for Gâteaux smoothness** (`GateauxDyadic.lean`): proves equivalence between directional Gâteaux differentiability of the norm and vanishing of symmetric `2^n`-th-power difference quotients on `S_X` and `X \ {0}`, uniform domination on `[-1, 1] \ {0}`, and reduction of Gâteaux smoothness of `StrongDual 𝕜 Z` to closed separable subspaces.
- **Weak*-measurable dual `Lᵖ` Banach spaces and Bochner `Lᵖ` duality** (`WeakStarLp.lean`, `WeakStarLpDuality.lean`): constructs the quotient Banach space `VBp 𝕜 p μ X` ($VB^p(\Omega, X^*)$) of weak*-measurable dual-valued functions with finite `Lᵖ` pointwise norm, proves Riesz–Fischer completeness, and proves the separable Dunford–Pettis / Dinculeanu linear isometric equivalence `VBp 𝕜 q μ X ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ)` for `σ`-finite measures and conjugate exponents `1 < p < ∞`, `1 / p + 1 / q = 1`.
- **Gâteaux smoothness of duals of Bochner `Lᵖ` spaces** (`BochnerDualSmoothness.lean`): establishes a symmetric `q`-th-power difference-quotient characterization and uniform `[-1, 1] \ {0}` domination for all real exponents `q > 1`, proves Gâteaux smoothness of `VBp 𝕜 q μ X` for all `1 < q < ∞` (including dyadic exponents `r = 2^n`, `n ≥ 1`), proves that every closed separable subspace of `MeasureTheory.Lp X p μ` embeds linearly isometrically into `MeasureTheory.Lp X₁ p μ` for a closed separable subspace `X₁ ⊆ X`, and deduces that `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm whenever `(Ω, μ)` is a probability (or `σ`-finite) space, `1 < p < ∞`, and `StrongDual 𝕜 X` has a Gâteaux differentiable norm.

## Module Structure

- `Papers/arxiv_2209_02773.lean`: root umbrella importing and re-exporting all formalization modules.
- `Papers/arxiv_2209_02773/FrechetDual.lean`: Definitions `\label{tz}` and `\label{UL}`, Theorem `\label{K}`, Corollary `\label{wq}`, Remark `\label{GT}`, and `L³(ℕ, ℂ)` / `ℓ¹_2(ℂ)` benchmarks.
- `Papers/arxiv_2209_02773/GateauxDyadic.lean`: Definition `\label{mmm}`, Lemma `\label{vvv}`, Remark `\label{C}`, Lemma `\label{UN}`, separable subspace reduction for dual Gâteaux smoothness, and `ℓ²(ℕ, ℂ)` / `ℓ^∞_2(ℝ)` benchmarks.
- `Papers/arxiv_2209_02773/WeakStarLp.lean`: `IsWeakStarMeasurable`, `VBp 𝕜 p μ X`, integral norm formulas, and `CompleteSpace (VBp 𝕜 p μ X)`.
- `Papers/arxiv_2209_02773/WeakStarLpDuality.lean`: Hölder pairing `vbpToDual` and separable isometric duality `vbpDualEquiv : VBp 𝕜 q μ X ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ)`.
- `Papers/arxiv_2209_02773/BochnerDualSmoothness.lean`: general `q > 1` power criterion, Lemma `\label{UUU}`, separable Bochner `Lᵖ` subspace reduction, Theorem `\label{ts}`, and joint non-vacuity and sharpness witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2209_02773` |
|:--- |:--- |
| Definition `\label{tz}` (lines 116–122) | `IsFrechetDifferentiableNorm`, `isFrechetDifferentiableNorm_iff_sphere`, `isFrechetDifferentiableNorm_iff_differentiableAt` |
| Definition `\label{UL}` (lines 124–130) | `IsUniformlySmoothDualSlice`, `isUniformlySmoothDualSlice_complex_iff`, `isUniformlySmoothDualSlice_real_iff` |
| Theorem `\label{K}` (lines 158–162) | `SatisfiesPrimalSphereSeqProp`, `isUniformlySmoothDualSlice_strongDual_iff`, `isUniformlySmoothDualSlice_strongDual_banach_iff` |
| Corollary `\label{wq}` (lines 298–311) | `frechet_strongDual_tfae`, `frechet_strongDual_complex_tfae` |
| Remark `\label{GT}` (lines 313–321) | `SatisfiesDualSphereSeqProp`, `isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp` |
| Definition `\label{mmm}` (lines 326–332) | `IsGateauxDifferentiableNorm`, `isGateauxDifferentiableNorm_iff_hasDerivAt`, `isGateauxDifferentiableNorm_iff_isSmoothNorm` |
| Space $VB^p(\Omega, X^*)$ (lines 334–342) | `IsWeakStarMeasurable`, `vbpFunSubmodule`, `VBp` |
| Lemma `\label{vvv}` & Remark `\label{C}` (lines 349–451) | `gateaux_dyadic_sphere_tfae`, `gateaux_dyadic_ne_zero_tfae` |
| Lemma `\label{UN}` (lines 453–461) | `exists_const_sup_abs_dyadic_symm_div_le`, `exists_const_abs_dyadic_symm_div_le` |
| Lemma `\label{UUU}` (lines 499–504) | `isGateauxDifferentiableNorm_vbp_pow_two_pow`, `isGateauxDifferentiableNorm_vbp` |
| Theorem `\label{ts}` (lines 568–573) | `vbpDualEquiv`, `exists_separable_subspace_linearIsometry_lp`, `isGateauxDifferentiableNorm_strongDual_lp`, `isGateauxDifferentiableNorm_strongDual_lp_complex` |
