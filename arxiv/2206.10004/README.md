# Quantitative bounds for products of simplices in subsets of the unit cube

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2206.10004v1** (*Quantitative bounds for products of simplices in subsets of the unit cube*, submitted 2022-06-20) by Polona Durcik and Mario Stipčić.

All definitions, intermediate constructions, lemmas, and the main theorem are formalized inside `namespace Papers.arxiv_2206_10004` and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Quantitative bounds for products of simplices in subsets of the unit cube*
- **Author(s)**: Polona Durcik, Mario Stipčić
- **Copyright**: Copyright © 2022 Polona Durcik, Mario Stipčić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10004 (`arXiv:2206.10004v1`, submitted 2022-06-20); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2206_10004.*`) | Module |
|:--- |:--- |:--- |
| Theorem 1 (lines 82–92, 217–235) | `main_theorem` | `MainTheorem.lean` |
| Lemma 2, eq. (2.1) (lines 195–200, 240–300) | `structured_lemma` | `StructuredPart.lean` |
| Dyadic cube lower bound, eq. (3.1) (lines 271–300) | `lower_bound_cube_prod` | `StructuredPart.lean` |
| Lemma 3, eq. (2.2) (lines 201–206, 303–445) | `error_lemma` | `ErrorPart.lean` |
| Lemma 4, eq. (2.3) (lines 208–213, 552–609) | `uniform_lemma` | `UniformPart.lean` |
| Lemma 5, eq. (4.14) (lines 436–548) | `inductive_cancellation_bound` | `MultilinearForms.lean` |
| Spherical simplex measure & `O(d+1)` Haar equivalence (lines 141–162) | `simplexMeasure`, `simplexMeasure_eq_map_orthogonalGroupMeasure`, `simplexMeasure_map_perm` | `SimplexMeasure.lean` |
| Counting forms & zero-smoothing limit (lines 173–193, 307–311) | `countingFormZero`, `countingFormSmooth`, `errorIntegralForm`, `simplexCopy_of_countingFormZero_pos`, `tendsto_countingFormSmooth_zero` | `CountingForms.lean` |
| Heat-equation telescoping (lines 327–333, 555–559) | `countingFormSmooth_sub_eq_sum_errorIntegralForm` | `HeatTelescoping.lean` |
| Spherical Fourier decay & inverse-distance expectation (lines 588–602) | `norm_fourier_condCircleMeasure_le_inv_sqrt`, `integral_inv_dist_simplexPrefixMeasure_le` | `SphericalBounds.lean` |

## Formalization Notes

- **Compiled theorem and lemma numbering**: In the source manuscript (`main.tex`), `lemma` shares the `theorem` counter, so the main result is Theorem 1 and the four lemmas are compiled as Lemma 2 (structured part), Lemma 3 (error part), Lemma 4 (uniform part), and Lemma 5 (inductive cancellation bound).
- **Generalized hypotheses in Lemma 5 (`MultilinearForms.lean`)**: The paper states Lemma 5 for weight tuples $\alpha_i \in (1,\infty)^{l_i+1}$ and Schwartz functions $\varphi$. In the proof of Lemma 3 (eq. (4.12)), the boundary weights $\widetilde{\beta}_1^{k_1} = 1$ and $\widetilde{\beta}_i^0 = 1$ ($i \neq v$) appear, and in the reduction of Lemma 5 (eq. (4.16)), the Laplacian convolution identity (eq. (4.15)) produces rescaled weights $2^{-1/2}\alpha_v^w$ (which need not exceed $1$) together with the kernel $\varphi = |\partial_m g|$ (which is integrable rather than Schwartz, due to non-smoothness where $\partial_m g = 0$). To handle all intermediate applications uniformly, `inductive_cancellation_bound` is proved for all positive weights $\alpha_i^r > 0$ and all `Integrable` functions $\varphi$ (with an explicit $L^1$ factor $\int \|\varphi\|$).
- **Laplacian convolution scale in positivity (`MultilinearConvolution.lean`)**: When $l_z = 1$, applying the Laplacian convolution identity (eq. (4.15)) to express $\Theta^{(z)}_{L,a,b,\alpha}$ as a nonnegative integral uses the rescaled Gaussian derivative $(\partial_m g)_{2^{-1/2} s \alpha_z^1}$ (and does not depend on $\alpha_z^0$).
- **Multiscale error reduction indices (`ErrorPart.lean`)**: In eq. (4.7) of the source manuscript, the simplex index and conditional measure product correspond to $v = 1$ and the remaining $k_1 - 1$ coordinates (after integrating out $p_1^{k_1}$ via the convolution), and the scale integral $\int_\varepsilon^1 \frac{dt}{t} = \log(1/\varepsilon) \le \varepsilon^{-1}$ provides the extra $\varepsilon^{-1}$ factor in Lemma 3. All indices and bounds are formalized explicitly in `ErrorPart.lean` and its supporting modules.

## Module Structure

- `Papers/arxiv_2206_10004.lean` — Root module re-exporting all components under `Papers/arxiv_2206_10004/`.
- `Defs.lean` — Gaussian kernels, rescaling, partial derivatives, Laplacian, Fourier identities, Gaussian superposition bounds, hypergraph index spaces, and unit cube products (`EuclideanSpace.unitCube`).
- `SimplexMeasure.lean` — Gram–Schmidt simplex geometry, conditional spherical measures, iterated simplex measure, `O(d+1)` Haar pushforward equivalence, and permutation symmetry.
- `SphericalBounds.lean` — Van der Corput `S¹` oscillatory decay and Kovač's inverse-distance expectation bound.
- `CountingForms.lean` — Sharp and smoothed counting forms (`countingFormZero`, `countingFormSmooth`), `errorIntegralForm`, simplex detection, and zero-smoothing convergence.
- `HeatTelescoping.lean` — Compact-interval Gaussian/Laplacian domination and heat-equation telescoping identity.
- `StructuredPart.lean` — Dyadic cube partition and inductive Fubini/Jensen bound proving `structured_lemma`.
- `UniformKernelBounds.lean` — Conditional circle-averaged Laplacian kernel and `L²` Plancherel decay estimate.
- `UniformSingleSimplex.lean` — Single-simplex Cauchy–Schwarz and vertex-symmetry uniform smoothing bound.
- `UniformPart.lean` — Multilinear slicing and heat integration proving `uniform_lemma`.
- `MultilinearConfig.lean` — Configuration splitting, `thetaForm`, `thetaTildeForm`, `xiForm`, and heat telescoping.
- `MultilinearConvolution.lean` — Weight integrability, slice indicators, Laplacian convolution identity, and positivity when `l z = 1`.
- `MultilinearForms.lean` — Cauchy–Schwarz reduction and downward induction proving `inductive_cancellation_bound`.
- `ErrorSuperposition.lean` — Unconditional conditional-sphere support bounds and iterated superposition estimates.
- `ErrorReduction.lean` — Superposition parameter measures (`betaMeasure`), `betaTilde`, and spatial integrand slices.
- `ErrorSpatialOsc.lean` — Spatial inner integral Laplacian-to-oscillatory identity.
- `ErrorSpatialSplit.lean` — Config-split decomposition of `errorSpatialForm`.
- `ErrorSpatialBound.lean` — Pointwise and `betaMeasure` superposition bound on `errorSpatialForm`.
- `ErrorPart.lean` — Multiscale dyadic-scale summation proving `error_lemma`.
- `MainTheorem.lean` — Synthesis of `structured_lemma`, `error_lemma`, and `uniform_lemma` proving `main_theorem`, plus joint hypothesis non-vacuity (`main_theorem_hypotheses_nonvacuous`).

## Verification

- Build all modules: `lake build`
- Lint and module-system checks: `lake exe runLinter --no-build` and `lake exe module-system Papers.arxiv_2206_10004`
- Axiom audit (standard Lean axioms only): `lake exe axioms --module Papers.arxiv_2206_10004`
