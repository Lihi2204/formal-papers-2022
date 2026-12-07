# A Theory of Composites Perspective on Matrix Valued Stieltjes Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Graeme W. Milton and Mihai Putinar
* **Source**: `arXiv:2206.02926v2` (`RationalFunction11.tex`, CC BY 4.0)
* **Journal**: *Expositiones Mathematicae* (2023), DOI `10.1016/j.exmath.2022.12.005`
* **Namespace**: `Papers.arxiv_2206_02926`
* **Root Module**: `Papers.arxiv_2206_02926` (`Papers/arxiv-2206.02926.lean`)

## Source & Attribution

- **Title**: *A theory of composites perspective on matrix valued Stieltjes functions*
- **Author(s)**: Graeme W. Milton, Mihai Putinar
- **Copyright**: Copyright © 2023 Graeme W. Milton, Mihai Putinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02926 (`arXiv:2206.02926`); DOI: https://doi.org/10.1016/j.exmath.2022.12.005; *Expositiones Mathematicae* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Author(s)**: Google DeepMind
- **Formalization License**: Apache-2.0 (for the Lean 4 formalization code)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, algebraic identities, lemmas, propositions,
corollaries, and theorems in Sections 1–4 of `arXiv:2206.02926` (`RationalFunction11.tex`):

1. **Composite Conductivities & Laminates (`Papers/arxiv-2206.02926/Composites.lean`)**:
   - Two-phase effective conductivity axioms (`IsTwoPhaseEffectiveConductivity`), positive-imaginary
     and positive-real cone properties `(0.d)`, and reduced parameterization `(0.e)`
     (`IsTwoPhaseEffectiveConductivity.reduced_props`).
   - Coated-sphere assemblages `(0.1)`–`(0.1a)` (`coatedAssemblageConductivity`,
     `coatedRationalConductivity`), doubly-coated assemblages `(0.3)` (`doublyCoatedConductivity`),
     and multicoated continued fractions `(0.3aa)` (`multicoatedContinuedFraction`,
     `multicoatedRationalConductivity`).
   - Keller and Mendelson duality relations `(0.4)`–`(0.6)` (`SatisfiesKellerRelation`,
     `SatisfiesMendelsonRelation`, `coatedAssemblageConductivity_two_keller`).
   - Tartar laminates `(0.7)`, simple laminates, and finite-rank laminates `(0.9)`–`(0.10)`
     (`laminateParallelConductivity`, `laminatePerpConductivity`), together with the proof that
     scalar-laminate real and imaginary parts commute (`laminate_re_im_commute`).

2. **The Rational Class `𝒢` & Elementary Transforms (`Papers/arxiv-2206.02926/ClassG.lean`)**:
   - Partial-fraction class `𝒢` (`ClassGRep`, `IsInClassG`, Eq. (3.1)), Herglotz–Nevanlinna
     identity (`ClassGRep.nevanlinna`), positivity on `[0, ∞)` (`ClassGRep.posSemidef_of_nonneg`),
     convex-cone closure (`isInClassG_add`, `isInClassG_smul`), partial McMillan degree
     `δ(f) = ∑_{j=1}^d rank C_j` (`ClassGRep.partialMcMillanDegree`), and full McMillan degree
     `rank A + δ(f)` (`ClassGRep.mcMillanDegree`).
   - Invariance of `𝒢` and `δ(f)` under reflection `R f(z) = z f(1/z)` (**Lemma 3.1**,
     Eq. (3.2), `isInClassG_reflect`, `isInClassG_reflect_of_A_eq_zero`) and positive
     translation `T_S f(z) = f(z) + A₁ z + B₁` (**Lemma 3.2**, `isInClassG_translate`).

3. **Range-Compressed Matrix Inversion (`Papers/arxiv-2206.02926/MatrixInversion.lean`)**:
   - Spectral factorization of positive semidefinite Hermitian matrices (`posSemidef_factor`) and
     range-compressed Moore–Penrose partial inverse `-[R]⁻¹` (`partialInverse`,
     `partialInverse_isMoorePenroseInverse`).
   - Block-matrix / Schur-complement resolvent realization (`exists_negPartialInverse_rep`),
     proving that `-[R]⁻¹` lies in `𝒢` (**Lemma 3.3**,
     `isInClassG_neg_partialInverse`, `isInClassG_neg_moorePenroseInverse`) and strictly lowers the
     partial McMillan degree `δ(-[R]⁻¹) + rank(C_1 + … + C_d) ≤ δ(R)` (**Lemma 3.4**,
     `partialMcMillanDegree_negPartialInverse_lt`).

4. **One-Step Reduction & J-Fraction Algorithm (`Papers/arxiv-2206.02926/Reduction.lean`)**:
   - Algebraic reduction identity Eq. (3.3) (`mainStepRemainder_eq_purePole`,
     `reflectedSubtracted_eq`).
   - **Theorem 3.5 (`reductionStep_isInClassG_and_degree_lt`)**: invariance of `𝒢`
     and strict degree drop `δ(f₁) < δ(f)` under `f₁(z) = -[(f(z) - f(0) - f'(0) z) / z^2]⁻¹`.
   - Finite termination at an affine function `A_k z + B_k` in at most `δ(f)` steps with explicit
     matrix continued-fraction and reflected J-fraction expansions
     (`exists_matrix_continued_fraction`), and an explicit non-commuting `2 × 2` realization in `𝒢`
     (`exists_noncommuting_classG_witness`).

5. **Stieltjes Function Characterization & Point-Mass Extraction
   (`Papers/arxiv-2206.02926/StieltjesCharacterization.lean`)**:
   - Rational matrix-valued Stieltjes representation Eq. (4.1) (`RationalStieltjesRep`),
     upper half-plane imaginary-part negativity, `(0, ∞)` positivity, and bridge to
     `TauCeti.IsStieltjesFunction` on quadratic forms (`quadForm_isStieltjesFunction`).
   - **Proposition 4.1 (`isInClassG_iff_div_z_stieltjes`)**: `f ∈ 𝒢 ↔ f(z)/z` is a rational
     Stieltjes function with `f(0) = A₀ ≥ 0`.
   - **Corollary 4.2 (`classG_two_kernel_pos`, `isInClassG_of_rational_two_kernel_pos`)**:
     pointwise two-kernel positivity certificate `(f(z) - f(z)ᴴ)/(z - conj z) ≥ 0` and
     `(conj z · f(z) - z · f(z)ᴴ)/(z - conj z) ≤ 0` for all `z ≠ conj z`.
   - **Corollary 4.3 (`pointMass_decomposition`,
     `eval_zero_eq_pointMass_zero`)**: point-mass extraction at `t = 0` and repaired zero-value
     identity (see `## Formalization Notes` below).
   - **Section 2 Two-Step Simple-Laminate Realization (`RationalFunction11.tex`, lines 602–605,
     Figure 2)**: `exists_laminateParallelConductivity_of_scalar_classG`, realizing every
     normalized scalar function `f ∈ 𝒢` (`f(1) = 1`) as the parallel effective conductivity of a
     two-step simple laminate with nonnegative volume fractions summing to `1`.

6. **Full Rational Two-Kernel & Analytic Stieltjes Equivalence
   (`Papers/arxiv-2206.02926/TwoKernelCharacterization.lean`)**:
   - **Corollary 4.2 (Full Rational Characterization)**: removes any pre-assumed partial-fraction
     structure (`exists_classGRep_of_rational_two_kernel_pos`,
     `isInClassG_of_reduced_rational_two_kernel_pos`,
     `isInClassG_iff_two_kernel_pos_of_reduced_rational`), proving that any reduced rational
     `M_n(ℂ)`-valued function `P(z)/q(z)` belongs to `𝒢` if and only if both divided-difference
     kernels are positive semidefinite off `ℝ` and the roots of `q`.
   - **Proposition 4.1 (Full Analytic Rational Equivalence)**:
     `exists_rationalStieltjesRep_of_analytic_props` and
     `isInClassG_iff_div_z_analytic_stieltjes_of_reduced_rational`, proving directly from upper
     half-plane imaginary-part non-positivity and `(0, ∞)` positivity that a reduced rational
     matrix function `f(z) = P(z)/q(z)` lies in `𝒢` iff `f(z)/z` is a Stieltjes function.

7. **Naimark Compressed Resolvent & Scalar Continued Fractions
   (`Papers/arxiv-2206.02926/ContinuedFractions.lean`)**:
   - Naimark compressed-resolvent realization `f(z) = z [A + Kᴴ (S + z I)⁻¹ K]`
     (`exists_naimark_compressed_resolvent`).
   - **Theorem 4.4 (`scalar_classG_continued_fraction`, `scalar_classG_jFraction`)**,
     Stieltjes S-fraction positivity Eq. (4.3) (`stieltjes_s_fraction_pos_of_pos_params`),
     unconstrained three-step decomposition (`three_step_s_fraction_nonneg_of_pos`), and even-part
     S-fraction contraction (`evalPairsSFraction_eq_evalContractedJFraction`).

## Formalization Notes

- **Zero-value mass identity in Corollary 4.3 (`RationalFunction11.tex:845`, `arXiv:2206.02926`)**:
  In Section 4, Corollary 4.3 writes `f ∈ 𝒢` as
  `f(z) = z [A + ∫_0^∞ (t + z)⁻¹ dΣ(t)]` and `dΣ₁(t) = t dΣ(t)` (with no point mass at `t = 0`),
  deriving `f(z) = A z + Σ([0, ∞)) - ∫_0^∞ (t + z)⁻¹ dΣ₁(t)` (Eq. (4.2)), and then
  writes at `z = 0` the expression `f(0) = Σ({0}) = Σ([0, ∞)) - Σ₁([0, ∞))`. Evaluating
  Eq. (4.2) at `z = 0` yields `f(0) = Σ([0, ∞)) - ∫_{(0, ∞)} t⁻¹ dΣ₁(t)` (since
  `dΣ(t) = t⁻¹ dΣ₁(t)` on `(0, ∞)`), which differs from `Σ([0, ∞)) - Σ₁([0, ∞))` whenever `Σ₁` is
  not concentrated at `t = 1`. Both the explicit `1 × 1` counterexample
  (`Papers.arxiv_2206_02926.erratum_pointmass_printed_formula_false`, taking `A = B = C₁ = 1`,
  `λ₁ = 2`, where `f(0) = 1/2` while `Σ([0, ∞)) - Σ₁([0, ∞)) = 1 - 1 = 0`) and the sharp identity
  `f(0) = Σ({0}) = Σ([0, ∞)) - ∑_{j=1}^d C_j / λ_j`
  (`Papers.arxiv_2206_02926.ClassGRep.eval_zero_eq_pointMass_zero`) are proved in
  `Papers/arxiv-2206.02926/StieltjesCharacterization.lean`. All downstream results in Section 4
  use Eq. (4.2) directly and are unaffected.
