# On the Mean Projection Theorem for Determinantal Point Processes (`arXiv:2203.04628`)

## Formalization Notes

### 1. $\lambda^{\otimes n}$-Almost-Everywhere Non-Degeneracy Hypothesis in Theorem 2.2 (Equation (6))

- **Source location**: `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628v2`), Section 2, Theorem 2.2 (Equation (6), lines 175–181) and proof step line 263:
  $$\mathbb{E}\big[\lvert\det A^I\rvert^2\big] = \frac{1}{n!} \int_{S^n} \lvert\det A^I\rvert^2 \, \lvert\det M\rvert^2 \, d\lambda^{\otimes n} = \frac{1}{n!} \int_{S^n} \lvert\det M_{[I \leftarrow F]}\rvert^2 \, d\lambda^{\otimes n}.$$
- **Note**: Under the standing hypotheses of Section 2 ($S$ a Polish space, $\lambda$ a positive Radon measure on $S$, $H \subseteq L^2(S, \lambda) \cap \mathcal{C}(S)$ of finite dimension $n$ with orthonormal basis $(\varphi_j)_{1 \le j \le n}$), the first-moment cancellation $\det A^I \cdot \lvert\det M\rvert^2 = \det M_{[I \leftarrow F]} \, \overline{\det M}$ (line 246) holds unconditionally at every point $x \in S^n$, because both sides vanish whenever $\det M = 0$. By contrast, in the second-moment calculation (line 263), the identity $\lvert\det A^I\rvert^2 \, \lvert\det M\rvert^2 = \lvert\det M_{[I \leftarrow F]}\rvert^2$ holds only at points where $\det M = \det(\varphi_j(x_i)) \neq 0$: when $\det M = 0$, the left-hand side vanishes whereas $\lvert\det M_{[I \leftarrow F]}\rvert^2$ can be strictly positive. Consequently, equality of the integrals with respect to $\lambda^{\otimes n}$ requires $\det(\varphi_j(x_i)) \neq 0$ for $\lambda^{\otimes n}$-almost every $(x_1, \dots, x_n) \in S^n$.
- **Counterexample (`twoPoint_variance_counterexample` in `Papers/arxiv_2203_04628/MeanProjectionVariance.lean`)**: Let $S = \{0, 1\}$ with counting measure $\lambda = \delta_0 + \delta_1$, $n = 1$, $H = \mathrm{span}\{\varphi_0\}$ with $\varphi_0 = \mathbf{1}_{\{0\}}$, $m = 1$, and $f_0 = \mathbf{1}_{\{1\}}$. All standing hypotheses hold ($S$ is Polish, $\lambda$ is a finite Radon measure, $\|\varphi_0\|_{L^2(S,\lambda)} = 1$, $f_0 \in L^2(S,\lambda) \cap \mathcal{C}(S)$), while $\{\varphi_0 = 0\} = \{1\}$ has $\lambda(\{1\}) = 1 > 0$. The determinantal measure $\mu$ is concentrated at the singleton configuration $X = \{0\}$, where $\mathsf{P}_{\{0\}} f_0 = f_0(0)\varphi_0 = 0 = \Pi^H f_0$, so
  $$\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f_0) = 0 \neq 1 = n \|\Pi^{H^\perp} f_0\|_{L^2(S,\lambda)}^2.$$
- **Amended statement (`variance_exterior_projection` in `Papers/arxiv_2203_04628/MeanProjectionVariance.lean`)**: Adding the $\lambda^{\otimes n}$-almost-everywhere non-degeneracy hypothesis `hdet_ae : ∀ᵐ x ∂(piMeas n lam), slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0` restores the equality in line 263 and yields the variance formula (6) for all $m \ge 1$.

## Source & Attribution

- **Title**: *On the mean projection theorem for determinantal point processes*
- **Author(s)**: Adrien Kassel, Thierry Lévy
- **Copyright**: Copyright © 2022 Adrien Kassel, Thierry Lévy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04628v2 (`arXiv:2203.04628v2`, updated 2023-02-21); DOI: https://doi.org/10.30757/ALEA.v20-17; ALEA, Lat. Am. J. Probab. Math. Stat. 20, 497-504 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization proves all mathematical definitions, propositions, lemmas, theorems, and corollaries of Kassel–Lévy (`arXiv:2203.04628v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Discrete mean projection theorem (Theorem 1.1)**: for a finite-dimensional Euclidean or Hermitian inner product space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) with orthonormal basis $(e_0, \dots, e_{d-1})$ and $n$-dimensional subspace $H \subseteq E$, the discrete determinantal point process $\mathsf{X}$ with kernel $K_{ij} = \langle e_i, \Pi^H e_j \rangle$ satisfies $E = H \oplus E_{\mathsf{X}}^\perp$ almost surely, $\mathbb{E}[\det((\mathsf{P}_{\mathsf{X}})_{I,J})] = \det((\Pi^H)_{I,J})$ for all minors, and $\mathbb{E}[\bigwedge \mathsf{P}_{\mathsf{X}}] = \bigwedge \Pi^H$ on the exterior algebra $\bigwedge E$.
- **Determinantal configuration measure and direct-sum decomposition (Equation (1), Lemma 2.1)**: on a Polish space $S$ with $\sigma$-finite Borel measure $\lambda$ and an $n$-dimensional subspace $H \subseteq L^2(S, \lambda) \cap \mathcal{C}(S)$, the determinantal probability measure $\mu$ on $\mathsf{Conf}_n(S)$ is independent of the choice of orthonormal basis of $H$, satisfies $\mathcal{C}(S) = H \oplus \mathcal{C}(S; X)$ for $\mu$-almost every $X$, defines the oblique projection $\mathsf{P}_X$ onto $H$ parallel to $\mathcal{C}(S; X)$ independently of the Hilbert space structure of $L^2(S, \lambda)$, and specializes to Lagrange polynomial interpolation on $\mathbb{R}$.
- **Slater wedge product, Andréief–Heine identity, and $L^2$ orthogonal decomposition (Equations (2), (3), (4))**: complex Slater determinants, the Andréief–Heine inner-product identity on $L^2(S^m, \frac{1}{m!}\lambda^{\otimes m})$, orthonormality of wedge products of an orthonormal family, and the orthogonal decomposition induced by $\mathsf{D}_t = \Pi^H + t \Pi^{H^\perp}$.
- **Cramer's identity for minors and Gram Schur-complement block determinants (Proposition 2.3)**: $\det(A^I) = (\det M)^{-1} \det(M_{[I \leftarrow F]})$ whenever $MA = F$ and $\det M \neq 0$, together with the column-replaced Gram matrix Schur-complement determinant formula.
- **Continuous mean projection theorem, variance, covariance, and Ermakov–Zolotukhin specialization (Theorem 2.2)**:
  - Unconditional first moment (Equation (5)): $\mathbb{E}[\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}] = \Pi^H f_0 \wedge \dots \wedge \Pi^H f_{m-1}$ for all $m \ge 1$.
  - Second moment / variance identity (Equation (6)): $\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}) = \sum_{k=1}^m \binom{n - m + k}{k} \|\mathsf{\Pi}_k(f_0 \wedge \dots \wedge f_{m-1})\|^2$ under the $\lambda^{\otimes n}$-almost-everywhere non-degeneracy hypothesis $\det(\varphi_j(x_i)) \neq 0$ (see `## Formalization Notes` for the discrete two-point counterexample when this hypothesis is omitted).
  - Hermitian covariance polarization in a single wedge slot and the $m = 1$ Ermakov–Zolotukhin formulas $\mathbb{E}[\mathsf{P}_{\mathsf{X}} f] = \Pi^H f$ and $\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f) = n \|\Pi^{H^\perp} f\|^2$, together with a concrete two-dimensional Legendre polynomial witness on $[0, 1]$.

## Section-to-Module Map

| Source section / statement (`mean-projection-fevrier-2023.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `Papers/arxiv_2203_04628/DiscreteMeanProjection.lean` | `discreteDppProb`, `sum_discreteDppProb_eq_one`, `discrete_isCompl_of_pos`, `discreteObliqueProj`, `discrete_mean_projection_minor`, `discrete_mean_exterior_projection` |
| Section 2, Equations (2), (3), (4) | `Papers/arxiv_2203_04628/SlaterWedge.lean` | `slaterWedge`, `andreief_heine_integral`, `orthonormal_slaterWedge_emb`, `piKOfOrthonormal`, `slaterWedge_dilation_eq_sum_piK`, `norm_sq_slaterWedge_eq_sum_piK` |
| Section 2, Equation (1), Lemma 2.1 | `Papers/arxiv_2203_04628/DeterminantalConfig.lean` | `ConfigSpace`, `configDppMeasure`, `isProbabilityMeasure_configDppMeasure`, `dppDensity_indep_orthonormalBasis`, `isCompl_vanishingSubmodule_iff`, `ae_isCompl_vanishingSubmodule`, `obliqueProjCont`, `obliqueProjCont_eq_of_span_eq`, `obliqueProjCont_polySubmodule_eq_lagrange` |
| Section 2, Proposition 2.3 & Gram Schur complement | `Papers/arxiv_2203_04628/CramerMinor.lean` | `rowSubmatrix`, `replaceCols`, `det_mul_rowSubmatrix_eq_det_replaceCols`, `cramer_minor_det`, `finset_cramer_minor_det`, `det_gram_replaceCols_one`, `det_inner_gramReplace_eq_det_schurComplement` |
| Section 2, Theorem 2.2 (Equations (5), (11)) | `Papers/arxiv_2203_04628/MeanProjection.lean` | `integral_det_coeffMat_mul_normSq`, `integral_normSq_det_coeffMat_mul_normSq`, `mean_exterior_projection`, `sum_emb_inner_slaterWedge_eq_sum_piK` |
| Section 2, Theorem 2.2 (Equation (6)), $m = 1$ Ermakov–Zolotukhin, Legendre witness & formalization note counterexample | `Papers/arxiv_2203_04628/MeanProjectionVariance.lean` | `variance_centered_wedge_spec`, `variance_exterior_projection`, `ermakov_zolotukhin_first_moment`, `ermakov_zolotukhin_variance`, `ermakov_zolotukhin_variance_legendreUnit`, `twoPoint_variance_counterexample` |
| Section 2, covariance polarization of Equation (6) | `Papers/arxiv_2203_04628/MeanProjectionCovariance.lean` | `covariance_re_exterior_projection`, `covariance_exterior_projection` |
| Root umbrella export | `Papers/arxiv_2203_04628.lean` | Re-exports all modules above |
