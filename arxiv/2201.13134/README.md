# Characterization of Einstein Poisson Warped Product Space (`arXiv:2201.13134v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. 1-Dimensional Base Scalar Curvature Identity in Theorems 4.6 and 4.7

- **Source Location**: `main.tex`, Section 4.1, Theorems 4.6 and 4.7 (lines 479–508 of `arXiv:2201.13134v3`).
- **Source Statement**: For an Einstein Poisson warped product `(M = B ×_f F, g^f, Π)` with `dim(B) = s_1 = 1`, `s_2 > 1`, `f` a Casimir function on `B`, and fiber Einstein constant `λ̂` (`lamTilde`), the proof of Theorem 4.6 states:
  > "As dimension of $B$ is one therefore $S_B = \lambda$, thus after taking the trace of (4.8) and using this, we have $\hat{\lambda} f^2 = \lambda$."
  From this equation, Theorems 4.6 and 4.7 conclude that `f = √(λ / λ̂)` whenever `λ` and `λ̂` have the same strict sign (`λ > 0, λ̂ > 0` or `λ < 0, λ̂ < 0`).
- **Note**: When `dim(B) = 1`, the curvature tensor `R_B` is skew-symmetric in its first two arguments (`R_B(u, v)w = -R_B(v, u)w`), so `R_B = 0`, `Ric_B = 0`, and `S_B = 0` identically (`oneDim_curvatureAt_eq_zero`, `oneDim_ricciTensor_eq_zero`, `oneDim_scalarCurvature_eq_zero`). On the other hand, Theorem 4.3 gives `Ric_B = λ g_B` on the 1-dimensional nondegenerate base `(B, g_B)`, which forces `0 = Ric_B = λ g_B` and hence `λ = 0` (and therefore `λ̂ = λ / f^2 = 0` as well). Taking the `g_B`-trace of Equation `(4.8)` with `s_1 = 1` yields
  $$0 = S_B = \frac{1}{2}\bigl(0 + s_2 f^2 \hat{\lambda} - (1 + s_2 - 2)\lambda\bigr) = \frac{s_2}{2}\bigl(f^2 \hat{\lambda} - \lambda\bigr),$$
  which is consistent with `λ = λ̂ = 0`, whereas `S_B = λ` only holds when `λ = 0`. Consequently, the positive-sign (`λ > 0, λ̂ > 0`) and negative-sign (`λ < 0, λ̂ < 0`) cases in Theorems 4.6 `(a)` and 4.7 `(b)` are vacuously satisfied because no Einstein Poisson warped product with `dim(B) = 1`, `dim(F) > 0`, and Casimir `f` exists when `λ ≠ 0`.
- **Lean Counterexample & Sharp Formalization (`Papers/arxiv_2201_13134/Einstein.lean`)**:
  - `oneDim_scalarCurvature_eq_zero` proves `S_B(x) = 0` whenever `Module.finrank ℝ EB = 1`.
  - `oneDim_einsteinPoisson_warped_lambda_eq_zero` proves that under the hypotheses of Theorems 4.6–4.7 (even for any `dim(F) > 0` and nonempty `B, F`), `λ = 0 ∧ λ̂ = 0`, contradicting `λ > 0` or `λ < 0`.
  - `einsteinPoisson_warped_oneDim_pos_nonexistence` and `einsteinPoisson_warped_oneDim_neg_nonexistence` formalize Theorems 4.6 and 4.7 soundly (proving `False` from `0 < λ̂` or `λ̂ < 0`, so the positive- and negative-sign implications in Theorems 4.6 `(a)` and 4.7 `(b)` hold vacuously), while `einsteinPoisson_warped_oneDim_sharp` records the exact necessary and sufficient condition `(λ = 0 ∧ λ̂ = 0 ∧ IsRicciFlat B ∧ IsRicciFlat F)` for any positive Casimir function `f > 0`.

### 2. Minor Typographical Slips in Section 3 Display Formulas

- **Source Location**: `main.tex`, Section 3, Proposition 3.2 `(e)` (line 212) and Proposition 3.5 proof (line 392) of `arXiv:2201.13134v3`.
- **Discrepancies**:
  1. In Proposition 3.2 `(e)` (line 212), the first term is printed as `[\mathcal{R}_B(\alpha_2, \beta_2)\gamma_2]^h` instead of `[\mathcal{R}_F(\alpha_2, \beta_2)\gamma_2]^v` for fiber 1-forms `\alpha_2, \beta_2, \gamma_2 \in \Gamma(T^*F)`. Formalized with the fiber curvature `curvatureAt hBF connF` in `warped_curvature_e` (`Papers/arxiv_2201_13134/Curvature.lean`).
  2. In the intermediate step `(3.10)` expansion for `P_1` in the proof of Proposition 3.5 (line 392), the sign before `\frac{s_2}{(f^h)^2}` is written `+` instead of `-` (`S_B - \frac{s_2}{(f^h)^2}[2\|J_1 df\|_B^2 + f \Delta^{\mathcal{D}^B}(f)]^h`), though the final statement of Proposition 3.5 (Equation `(3.10)`, line 379) has the correct `-` sign. Formalized with the exact sign of Equation `(3.10)` in `warped_scalarCurvature` (`Papers/arxiv_2201_13134/RicciScalar.lean`).

## Source & Attribution

- **Title**: *Characterization of Einstein Poisson warped product space*
- **Author(s)**: B. Pal, P. Kumar
- **Copyright**: Copyright © 2022 B. Pal, P. Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.13134v3 (`arXiv:2201.13134v3`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, and examples from Sections 2–4 of B. Pal and P. Kumar, *Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v3`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper declarations live inside `namespace Papers.arxiv_2201_13134` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LinearMap.IsPoissonBracket`, `CotangentNondegenerateMetric`, `SmoothForm`, `ContMDiffMap`, `LinearMap.BilinForm.metricTrace`). Two source-text notes are documented and resolved with Lean counterexamples and sharp statements in `## Formalization Notes`.

## Module Map

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2201_13134.*`) |
|:--- |:--- |:--- |
| Section 2: Contravariant connections, torsion, curvature, Koszul formula `(2.3)`, field endomorphism `J` | `Papers/arxiv_2201_13134/Preliminaries.lean` | `ContravariantConnection`, `covDeriv`, `torsion`, `IsTorsionFree`, `curvature`, `curvatureAt`, `fieldEndomorphism`, `fieldEndomorphismForm`, `IsMetricCompatible`, `IsLeviCivita`, `IsLeviCivita.koszul_formula`, `IsLeviCivita.unique` |
| Section 2: Ricci tensor `(2.7)`, scalar curvature `(2.8)`, pseudo-Riemannian Poisson condition `(2.4)`, Hessian, Laplacian `(2.6)`, Casimir functions | `Papers/arxiv_2201_13134/RicciLaplacian.lean` | `ricciTensor`, `ricciTensor_eq_sum_pseudoOrthonormal`, `scalarCurvature`, `scalarCurvature_eq_sum_pseudoOrthonormal`, `IsPseudoRiemannianPoisson`, `isPseudoRiemannianPoisson_iff_comm`, `contravariantHessian`, `contravariantLaplacian`, `IsCasimir`, `IsCasimir.contravariantLaplacian_eq_zero` |
| Subsection 2.1, Proposition 2.1: Product Poisson bracket `Π = Π_B + Π_F`, horizontal/vertical lifts, anchor, Lie derivative, and Koszul bracket | `Papers/arxiv_2201_13134/ProductPoisson.lean` | `liftFunB`, `liftFunF`, `liftFormB`, `liftFormF`, `liftVecB`, `liftVecF`, `prodPoissonBracket`, `isPoissonBracket_prodPoissonBracket`, `prodPoissonBracket_sharpAt`, `prodPoissonBracket_oneFormField`, `prodPoissonBracket_lieDeriv`, `prodPoissonBracket_oneFormKoszulBracket` |
| Subsection 2.1 & Section 3: Definition 2.2 (`g^f`), Theorem 2.3 (pseudo-Riemannian Poisson warped product), Proposition 3.1 (contravariant Levi-Civita connection) | `Papers/arxiv_2201_13134/WarpedProduct.lean` | `warpedCometric`, `warpedCometric_eval_liftFormB_liftFormB`, `warpedCometric_eval_liftFormB_liftFormF`, `warpedCometric_eval_liftFormF_liftFormB`, `warpedCometric_eval_liftFormF_liftFormF`, `isPseudoRiemannianPoisson_warped_iff`, `warped_covDeriv_liftFormB_liftFormB`, `warped_covDeriv_liftFormF_liftFormF`, `warped_covDeriv_liftFormB_liftFormF`, `warped_covDeriv_liftFormF_liftFormB` |
| Section 3, Proposition 3.2 `(a)`–`(e)`: Contravariant curvature tensor on `B ×_f F` | `Papers/arxiv_2201_13134/Curvature.lean` | `warped_curvature_a`, `warped_curvature_b`, `warped_curvature_c`, `warped_curvature_d`, `warped_curvature_e` |
| Section 3 & Subsection 3.1: Proposition 3.3, Corollary 3.4, Proposition 3.5, Corollary 3.6, Theorem 3.7 `(a)`–`(c)` (constant scalar curvature) | `Papers/arxiv_2201_13134/RicciScalar.lean` | `warpedCometric_metricTrace`, `warped_ricciTensor_a`, `warped_ricciTensor_b`, `warped_ricciTensor_c`, `warped_ricciTensor_casimir_a`, `warped_ricciTensor_casimir_b`, `warped_ricciTensor_casimir_c`, `warped_scalarCurvature`, `warped_scalarCurvature_casimir`, `constantScalarCurvature_warped_eq`, `constantScalarCurvature_warped_a`, `constantScalarCurvature_warped_b`, `constantScalarCurvature_warped_c` |
| Section 4, Subsections 4.1–4.2: Theorems 4.1 & 4.3, Example 4.5, Theorems 4.6–4.9 | `Papers/arxiv_2201_13134/Einstein.lean` | `IsContravariantEinstein`, `contravariantEinstein_warped_iff`, `einsteinPoisson_warped_iff`, `ricciFlat_warped_iff`, `grw_ricciFlat_iff`, `oneDim_einsteinPoisson_warped_lambda_eq_zero`, `einsteinPoisson_warped_oneDim_pos_nonexistence`, `einsteinPoisson_warped_oneDim_neg_nonexistence`, `einsteinPoisson_warped_oneDim_sharp`, `einsteinPoisson_warped_dimGe2_eq`, `einsteinPoisson_warped_dimGe2_pos`, `einsteinPoisson_warped_dimGe2_neg` |
