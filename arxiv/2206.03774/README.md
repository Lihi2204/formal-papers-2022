# Formalization of `arXiv:2206.03774`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Birtea and Gavra's paper constructing a parametric family of quotient Lie group structures, real vector space structures, and bi-invariant metrics on the open probability simplex, together with generalized Compositional Data principles and descriptive statistics.

## Source & Attribution

- **Title**: *Parametric Lie group structures on the probabilistic simplex and generalized Compositional Data*
- **Author(s)**: Petre Birtea, Ioana Gavra
- **Copyright**: Copyright © 2024 Petre Birtea, Ioana Gavra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03774 (`arXiv:2206.03774v2`); DOI: https://doi.org/10.1016/j.geomphys.2023.105061; *Journal of Geometry and Physics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, lemmas, propositions, theorems, and proofs in the compiled source `BG_QuotientMetrics.tex` (Sections 1–6, including the Appendix proof) are formalized inside `namespace Papers.arxiv_2206_03774` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Mathematical notes on scope and conventions:
- Finite index types `ι` are handled uniformly with `[Fintype ι] [Nonempty ι]` (corresponding to $\mathbb{R}^{N+1}_{>0}$ and $\Delta_N^0$ for $N \ge 0$), with explicit `2 ≤ Fintype.card ι` hypotheses where non-degeneracy of the simplex is used (Lemma 2 and its converse) and `a ≠ 0` for the cross-ratio characterization in Section 4.
- Section 3.1 links the `a = 1` specialization directly to the canonical shared carriers `Convexity.openSimplex`, `Convexity.zeroSumHyperplane`, `Convexity.centeredLogRatio`, and `Finset.univ.softmax` from `PaperLib.Analysis.Convex.CenteredLogRatio`, and `Optimization.positiveOrthant` from `PaperLib.Optimization.GeometricProgramming.Basic`.
- Three compiled statement discrepancies (missing exponents in Section 3.2, `L^1` vs `L^2` moment sufficiency for the Fréchet mean in Section 5, and an inverted normalizing factor in the Section 5 Gaussian density) are repaired in the main theorems and accompanied by compiling counterexamples on `Fin 2` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean); see [Formalization Notes](#formalization-notes).
- Figure 1 (`Normala1.png`, `Normal112.png`, Monte Carlo simulation plots) and Table 1 (summary of Section 3.1 correspondences proved as individual theorems) are non-theorem visualizations/summaries; all mathematical statements referenced in them are formalized in `ParticularCases.lean` and `DescriptiveStats.lean`.

## Module Map

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2206_03774.lean`](Papers/arxiv_2206_03774/) | Root export | Imports and exports all ten modules below |
| [`AmbientCone.lean`](Papers/arxiv_2206_03774/AmbientCone.lean) | Section 1 | `PositiveOrthant`, Lie group structure, `orthantExp`/`orthantLog` diffeomorphism, `orthantSmul`, `OpenSimplexCarrier`, `simplexPerturb` |
| [`QuotientGroup.lean`](Papers/arxiv_2206_03774/QuotientGroup.lean) | Section 2 (Part Ia) | One-parameter subgroups `subgroupH`, 1-dim subspace characterization, quotient Lie group `AmbientQuotient`, `quotientExp`/`quotientLog`, `TangentQuotient` |
| [`SimplexClosure.lean`](Papers/arxiv_2206_03774/SimplexClosure.lean) | Section 2 (Part Ib) | `HasSameSign`, Lemma 1 (`lemma1_unique_coset_intersection_iff`), `implicitTime`, `closureMap`, `neutralElem`, `SimplexQuotient`, `quotientSection` |
| [`SimplexSmoothIFT.lean`](Papers/arxiv_2206_03774/SimplexSmoothIFT.lean) | Section 2 (Part Ic) | Open-submanifold charts, IFT $C^\infty$ smoothness of `closureMap`, differential `closureDerivAtOne`, `instLieGroupSimplexQuotient`, `closureContMDiffMorphism` |
| [`LieExponential.lean`](Papers/arxiv_2206_03774/LieExponential.lean) | Section 2 (Part II) & Appendix | Left-invariant vector field pushforward, `simplexExp`/`simplexLog` (Theorem 1), `simplexSmul` (Definition 1, Proposition 1), 3-level commutative diagram |
| [`MetricIsometry.lean`](Papers/arxiv_2206_03774/MetricIsometry.lean) | Section 2 (Part III) | `zeroSumEuclidean`, bi-invariant metric & linear isometry (Theorem 2), projective parametrization on `ℙ ℝ (ι → ℝ)`, Lemma 2 & converse |
| [`ParticularCases.lean`](Papers/arxiv_2206_03774/ParticularCases.lean) | Section 3 | Case `a = 1` (`centeredLogRatio`, `softmax`, Aitchison distance) and case `a = (1, ..., 1, 2)` (quadratic root, `Log_{C_a}`, repaired `d_{C_a}^2`) |
| [`GeneralizedCoDa.lean`](Papers/arxiv_2206_03774/GeneralizedCoDa.lean) | Section 4 | Scale invariance (power, cross-ratio, logarithmic ODE `X⁻¹ X' = a`), permutation invariance, subcompositional coherence & arithmetic mean |
| [`DescriptiveStats.lean`](Papers/arxiv_2206_03774/DescriptiveStats.lean) | Section 5 | Borel σ-algebra, Fréchet mean uniqueness under `MemLp ... 2 P`, variational PCA, `IsSimplexGaussian` (Definition 2), basis decomposition, repaired Gaussian density |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean) | Errata witnesses | Compiling counterexamples on `Fin 2` for the three source discrepancies |

## Build & Verification

Verify the entire formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2206_03774'
lake exe axioms --module 'Papers.arxiv_2206_03774'
```

## Formalization Notes

Read against `BG_QuotientMetrics.tex` (`arXiv:2206.03774`; published version DOI `10.1016/j.geomphys.2023.105061`, *Journal of Geometry and Physics*, 2024).

Three mathematical statement discrepancies in the compiled source are formally documented here, repaired in the main development, and refuted by compiling counterexamples on `Fin 2` (`N = 1`) in [`Papers/arxiv_2206_03774/ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing exponents in the explicit distance formula for $\mathbf{a} = (1, \dots, 1, 2)$

- **Compiled source**: `BG_QuotientMetrics.tex`, Section 3.2, lines 443–446.
- **Printed claim**:
  $$\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\lambda}, \boldsymbol{\mu}) = \sum_{i=1}^N \left(\frac{-N+\sqrt{N^2+4}}{2}\right)^2\left(\ln\frac{\lambda_i}{\mu_i} - \frac{M_N}{\sqrt{N^2+4}}\right) + \left(\frac{-N+\sqrt{N^2+4}}{2}\right)^4\left(\ln\frac{\lambda_{N+1}}{\mu_{N+1}} - \frac{2M_N}{\sqrt{N^2+4}}\right).$$
- **Discrepancy**: Comparing with Theorem 2 (, line 313), the printed specialization omits the exponent $2$ on $\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}(\boldsymbol{\lambda}, \boldsymbol{\mu})$ on the left-hand side and on each parenthesized residual factor $(\ln(\lambda_i/\mu_i) - M_N/\sqrt{N^2+4})$ and $(\ln(\lambda_{N+1}/\mu_{N+1}) - 2M_N/\sqrt{N^2+4})$ on the right-hand side. Without those squares, the printed right-hand side is antisymmetric under exchanging $\boldsymbol{\lambda}$ and $\boldsymbol{\mu}$ and can take strictly negative values.
- **Counterexample (`Fin 2`, $N = 1$)**: `counterexample_weight112_dist_formula_neg` in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean) instantiates $\boldsymbol{\pi}_1 = (1/4, 3/4)$ (`errataSimplexQuarter`) and $\boldsymbol{\pi}_2 = (3/4, 1/4)$ (`errataSimplexThreeQuarter`) inside `SimplexQuotient (hasSameSign_weight112 1)` and proves that the printed expression `paperWeight112DistRHS 1 π₁ π₂` equals $(r_{112}(1))^2 (\ln 3) \cdot \frac{3(2 - \sqrt{5})}{\sqrt{5}} < 0$, whereas `0 < simplexDist (hasSameSign_weight112 1) π₁ π₂`, refuting equality with both $\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}$ and $\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}^2$.
- **Repaired theorem**: `simplexDist_weight112_sq` in [`ParticularCases.lean`](Papers/arxiv_2206_03774/ParticularCases.lean) restores the square on the left-hand side and inside both summands on the right-hand side uniformly for all `N : ℕ`.

---

### 2. Second-moment (`L^2`) integrability required for Fréchet mean existence and uniqueness

- **Compiled source**: `BG_QuotientMetrics.tex`, Section 5, lines 497 and 508.
- **Printed claim**: Lines 497 and 508 state that as soon as $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(X)$ is integrable ($L^1$), $m_{\mathbf{a}}(X) = \mathrm{Exp}_{\mathcal{C}_{\mathbf{a}}}(\mathbb{E}[\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(X)])$ is the unique minimizer of $\boldsymbol{\lambda} \mapsto \mathbb{E}[\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}^2(\boldsymbol{\lambda}, X)]$.
- **Discrepancy**: Integrability of $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(X)$ guarantees that the Bochner expectation $\mathbb{E}_{\mathbf{a}}[X] = \mathrm{Exp}_{\mathcal{C}_{\mathbf{a}}}(\mathbb{E}[\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(X)])$ is well-defined, and when $\mathrm{Log}_{\mathcal{C}_{\mathbf{a}}}(X) \in L^2$ the variance identity yields a unique minimizer at $\mathbb{E}_{\mathbf{a}}[X]$. Under $L^1$ integrability without a finite second moment, however, $\mathbb{E}[\mathrm{d}_{\mathcal{C}_{\mathbf{a}}}^2(\boldsymbol{\lambda}, X)] = +\infty$ identically for every $\boldsymbol{\lambda} \in \Delta_N^0$, so the squared-distance Fréchet functional has no finite minimizer and `TauCeti.IsFrechetBarycenter 2 (P.map X)` is empty.
- **Counterexample (`Fin 2`, $\Omega = \mathbb{N}$)**: `counterexample_l1_not_l2_frechetPower_top` (and `counterexample_l1_not_l2_frechetPower_top_constOne`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean) constructs the discrete probability measure `l1NotL2PMF.toMeasure` with weights proportional to $(n + 1)^{-3}$ and the measurable random variable `X n = Exp_{C_a}((n + 1) b_0)` of Euclidean log-norm $n + 1$. It proves `Integrable (fun n ↦ zeroSumToEuclidean (simplexLog ha (X n))) P` and `Integrable (fun n ↦ simplexLog ha (X n)) P`, yet `TauCeti.frechetPower 2 (P.map X) μ = ⊤` for every `μ : SimplexQuotient ha`, so `¬ ∃ μ, TauCeti.IsFrechetBarycenter 2 (P.map X) μ`.
- **Repaired theorems**: `integral_simplexDist_sq_eq` and `simplexExpectation_isUnique_frechetBarycenter` in [`DescriptiveStats.lean`](Papers/arxiv_2206_03774/DescriptiveStats.lean) establish the variance identity and existence/uniqueness of the `2`-Fréchet barycenter under `MemLp (fun ω ↦ zeroSumToEuclidean (simplexLog ha (X ω))) 2 P`.

---

### 3. Inverted normalizing constant in the simplex normal density

- **Compiled source**: `BG_QuotientMetrics.tex`, Section 5, line 611.
- **Printed claim**:
  $$f_X(\boldsymbol{\lambda}) = \sqrt{(2\pi)^N \det(\Sigma_B)} \exp\!\left(-\frac{1}{2}(T(\boldsymbol{\lambda}) - \mu_B)' \Sigma_B^{-1} (T(\boldsymbol{\lambda}) - \mu_B)\right).$$
- **Discrepancy**: For a non-degenerate multivariate Gaussian vector $Z \sim \mathcal{N}(\mu_B, \Sigma_B)$ in $\mathbb{R}^N$, the density $f_Z(z) = f_X(T^{-1}(z))$ with respect to Lebesgue measure requires the reciprocal normalizing factor $((2\pi)^N \det(\Sigma_B))^{-1/2}$. With $\sqrt{(2\pi)^N \det(\Sigma_B)}$ in the numerator, the integral over $\Delta_N^0$ against the pushforward Lebesgue measure $\nu_T$ equals $(2\pi)^N \det(\Sigma_B)$, which differs from $1$ whenever $(2\pi)^N \det(\Sigma_B) \neq 1$.
- **Counterexample (`Fin 2`, $N = 1$, $\Sigma_B = 1$)**: `counterexample_gaussian_density_not_prob_measure` (and `counterexample_gaussian_density_not_prob_measure_canonical`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_03774/ErrataCounterexamples.lean) shows that for every valid parameter `a : Fin 2 → ℝ` and orthonormal basis `B`, integrating the printed density `paperGaussianDensityReal ha B 0 1` over `SimplexQuotient ha` with respect to `pushforwardVolume ha B` yields `ENNReal.ofReal (2 * Real.pi) ≠ 1`, so the weighted measure is not a probability measure.
- **Repaired theorems**: `simplexGaussian_eq_withDensity`, `simplexGaussian_hasPDF`, and `simplexGaussian_pdfReal_formula` in [`DescriptiveStats.lean`](Papers/arxiv_2206_03774/DescriptiveStats.lean) prove the pushforward density formula using `TauCeti.Probability.multivariateGaussianPDFReal` with the corrected normalizing factor `((2 * Real.pi) ^ Fintype.card κ * S.det) ^ (-(1 : ℝ) / 2)`.
