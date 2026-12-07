# Formalization of `arXiv:2209.11921`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled source `main.tex` of Zhiming Huang, Weijun Lu, and Fuhong Su, *"The extended quasi-Einstein manifolds with generalised Ricci solitons"* (`arXiv:2209.11921v1`). Compiling Lean 4 counterexamples on genuine Riemannian manifolds are provided in `Papers/arxiv_2209_11921/Counterexamples.lean` and `Papers/arxiv_2209_11921/Examples.lean`.

### 1. Theorem 2.2 (Section 2.1, equation (2.4))

- **Source statement**: If a non-flat Riemannian manifold with non-vanishing Ricci tensor satisfies
  $$\mathrm{Ric}(X, W) g(Y, Z) + \mathrm{Ric}(Y, Z) g(X, W) = a_1 [g(X, W) g(Y, Z) + g(Y, W) g(X, Z)] + a_2 [\mathrm{Ric}(X, Z) \mathrm{Ric}^2(Y, W) + \mathrm{Ric}(Y, W) \mathrm{Ric}^2(X, Z)]$$
  for nonzero scalars $a_1, a_2$, then the manifold is an extended quasi-Einstein manifold ($E^n_{\mathrm{EQ}}$).
- **Note**: Choosing a non-null vector field $U$ and defining $\omega(Y) = g(Y, U)$, $\omega_1(Y) = \mathrm{Ric}(Y, U)$, and $\omega_2(Y) = \mathrm{Ric}^2(Y, U)$ produces the decomposition $\mathrm{Ric} = a g + b \omega \otimes \omega + c (\omega_1 \otimes \omega_2 + \omega_2 \otimes \omega_1)$, but the dual vector fields of $\omega, \omega_1, \omega_2$ need not have unit norm or be mutually orthogonal as required by Definition 2.1 (equations (2.2)–(2.3)). In particular, on any Einstein manifold $\mathrm{Ric} = \lambda g$, an extended quasi-Einstein structure cannot exist because $\mathrm{Ric}(T, V) = \lambda g(T, V) = 0$, forcing $c = 0$.
- **Counterexample**: Hyperbolic $3$-space $H^3 = \mathrm{UpperHalfSpace}(\mathbb{R}^2)$ is a connected, non-flat $3$-dimensional Riemannian manifold with $\mathrm{Ric} = -2 g \ne 0$. With nonzero constants $a_1 = -4$ and $a_2 = -1/4$, it satisfies the four-point relation identically everywhere (`upperHalfSpace_three_satisfies_four_point_relation`), yet admits no `ExtendedQuasiEinstein` structure (`upperHalfSpace_three_not_isExtendedQuasiEinstein`, generalizing to all nonempty Einstein manifolds in `not_isExtendedQuasiEinstein_of_isEinsteinManifold`).
- **Amended formalization**: `ricci_eq_of_four_point_curvature_relation` (`Papers/arxiv_2209_11921/Properties.lean`) proves the rank-$3$ decomposition for any non-null vector field $U$ without claiming orthonormality of the induced $1$-forms.

### 2. Theorem 2.5 (Section 2.4, Parallel Generators)

- **Source statement**: If the generators $U, V, T$ of an $E^n_{\mathrm{EQ}}$ are parallel vector fields and $B \ne D$, then the manifold is Ricci-recurrent ($\mathrm{Ric} \not\equiv 0$ and $(\nabla_X \mathrm{Ric})(Y, Z) = \alpha(X) \mathrm{Ric}(Y, Z)$ for a non-zero $1$-form $\alpha$).
- **Note**: Parallelism of $U, V, T$ implies $\mathrm{Ric}(X, U) = \mathrm{Ric}(X, V) = \mathrm{Ric}(X, T) = 0$. From $\mathrm{Ric}(X, V) = a B(X) + c D(X) = 0$ and $\mathrm{Ric}(X, T) = a D(X) + c B(X) = 0$, subtracting yields $(a - c)(B - D) = 0$ ($a = c$ since $B \ne D$), while adding yields $(a + c)(B + D) = 0$. Because $B$ and $D$ are dual to orthonormal unit vector fields $V$ and $T$ ($B(V) = 1, B(T) = 0, D(V) = 0, D(T) = 1$), $B + D \ne 0$, forcing $a + c = 0$ and hence $a = c = 0$, and $(a + b) A = 0$ forces $b = 0$. Thus $\mathrm{Ric} \equiv 0$, which simultaneously violates $c \ne 0$ in Definition 2.1 and $\mathrm{Ric} \not\equiv 0$ in the definition of Ricci-recurrence (equation (2.25)).
- **Counterexample**: On Euclidean $3$-space $\mathbb{R}^3$, the standard coordinate basis fields $U = e_0, V = e_1, T = e_2$ are smooth, parallel, orthonormal unit fields with $B \ne D$ and satisfy `ExtendedQuasiEinsteinForm` with $a = b = c = 0$, yet $\mathrm{Ric} \equiv 0$, so $\mathbb{R}^3$ is neither `IsRicciRecurrent` nor `IsExtendedQuasiEinstein` (`euclideanThreeParallelForm`, `euclideanThree_parallel_generators_not_ricciRecurrent`).
- **Amended formalization**: `ExtendedQuasiEinstein.not_isParallelField_V`, `ExtendedQuasiEinstein.not_isParallelField_T`, `ExtendedQuasiEinsteinForm.ricciTensor_eq_zero_of_isParallelField`, and `isRicciRecurrent_of_smul_parallel_form` (`Papers/arxiv_2209_11921/Properties.lean`).

### 3. Theorem 2.6 (Section 2.5, Concurrent Generators, equation (2.36))

- **Source statement**: If the associated vector fields $U, V, T$ of an $E^n_{\mathrm{EQ}}$ are concurrent ($\nabla_X \xi = \alpha X$, $\alpha \ne 0$) and $a, b$ are constants, then $\mathrm{Ric}$ reduces to a mixed generalized quasi-Einstein form with $a_2 = \frac{(c\gamma)^2}{(b\alpha)^2}$, $a_3 = \frac{(c\beta)^2}{(b\alpha)^2}$, and $a_4 = c + \frac{c^2\beta\gamma}{(b\alpha)^2}$.
- **Note**: Two issues arise:
  1. Differentiating $g(\xi, \xi) = 1$ along $\xi$ gives $0 = 2 g(\nabla_\xi \xi, \xi) = 2\alpha g(\xi, \xi) = 2\alpha$, forcing $\alpha = 0$. Hence no unit vector field on a nonempty Riemannian manifold can be concurrent (`not_isConcurrentField_of_norm_eq_one`).
  2. Even when the unit-norm assumption on $U, V, T$ is omitted, substituting $A(X) = -\frac{c\beta}{b\alpha} D(X) - \frac{c\gamma}{b\alpha} B(X)$ into $b A(X) A(Y)$ cancels one factor of $b$, yielding denominator $b \alpha^2$ rather than $(b \alpha)^2$:
     $$a_2 = \frac{(c\gamma)^2}{b \alpha^2}, \qquad a_3 = \frac{(c\beta)^2}{b \alpha^2}, \qquad a_4 = c + \frac{c^2 \beta \gamma}{b \alpha^2}.$$
- **Counterexample**: `euclideanThree_not_isConcurrentField_of_norm_eq_one` shows no unit vector field on $\mathbb{R}^3$ is concurrent, and `concurrent_coeff_denominator_counterexample` verifies that for $b = 2, \alpha = 1, c = 1, \beta = 1, \gamma = 1$, $b (-(c\gamma)/(b\alpha))^2 = 1/2 \ne 1/4 = (c\gamma)^2 / (b\alpha)^2$.
- **Amended formalization**: `ricci_eq_mixedGeneralized_of_concurrent_decomposition` (`Papers/arxiv_2209_11921/Properties.lean`).

### 4. Proposition 2.7 (Section 2.6, Codazzi Type of Ricci Tensor)

- **Source statement**: If an $E^n_{\mathrm{EQ}}$ satisfies the Codazzi type of Ricci tensor and $U$ is concurrent, then $A$ is closed ($dA = 0$).
- **Note**: As in Theorem 2.6, unit length $g(U, U) = 1$ prevents $U$ from being concurrent on any nonempty manifold (`ExtendedQuasiEinstein.not_isConcurrentField_U`). Conversely, for any concurrent vector field $\xi$ ($\nabla_X \xi = \alpha X$), the covariant derivative of its metric dual $1$-form $\Xi(Y) = g(Y, \xi)$ satisfies $(\nabla_X \Xi)(Y) = \alpha g(X, Y) = (\nabla_Y \Xi)(X)$, so $d\Xi = 0$ holds unconditionally without Codazzi Ricci or constant-scalar hypotheses.
- **Amended formalization**: `covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField` (`Papers/arxiv_2209_11921/Properties.lean`).

### 5. Proposition 3.3 (Section 3.1, Divergence of $V$, equation (3.13))

- **Source statement**: If an $E^n_{\mathrm{EQ}}$ admits a generalised Ricci soliton $(g, V)$, then $\mathrm{div}\,V = n(2r - a) c_2$.
- **Note**: Contracting $(\mathcal{L}_V g)(Y, Z) + 2 c_1 B(Y) B(Z) = 2 c_2 \mathrm{Ric}(Y, Z) + 2 \lambda g(Y, Z)$ over an orthonormal frame gives $2\,\mathrm{div}\,V + 2 c_1 = 2 c_2 r + 2 n \lambda$, i.e., $\lambda = \frac{1}{n}\mathrm{div}\,V + \frac{c_1}{n} - \frac{r}{n} c_2$ (equation (3.13) omits the $1/n$ factor on $c_1$ and replaces $r/n$ by $2$). Combining this with $\lambda = c_1 - a c_2$ and $r = n a + b$ gives
  $$\mathrm{div}\,V = (n - 1) c_1 + b c_2 = (n - 1) c_1 + (r - n a) c_2.$$
- **Counterexample**: On hyperbolic $3$-space $H^3$ ($n = 3, r = -6$) with $a = -2, b = c = 0$, the unit vertical dilation field $V(x, t) = (0, t)$ satisfies $\mathcal{L}_V g = -2 g + 2 B \otimes B$ ($\mathrm{div}\,V = -2$) and forms a generalised Ricci soliton $(g, V)$ with $(c_1, c_2, \lambda) = (-1, 1, 1)$ (`upperHalfSpace_three_dilation_isGeneralisedRicciSoliton`), where $(n - 1) c_1 + (r - n a) c_2 = -2 \ne -30 = n(2r - a) c_2$ (`upperHalfSpace_three_divergence_counterexample`).
- **Amended formalization**: `ExtendedQuasiEinsteinForm.divergence_V_eq_of_isGeneralisedRicciSoliton` and `ExtendedQuasiEinsteinForm.divergence_V_eq_scalarCurvature_of_isGeneralisedRicciSoliton` (`Papers/arxiv_2209_11921/Solitons.lean`).

### 6. Theorem 3.4 and Proposition 3.7 (Section 3.1 Theorem and Section 3.2 Proposition 3, equation (3.27))

- **Source statements**:
  - **Theorem 3.4** (Section 3.1, Theorem): If an $E^n_{\mathrm{EQ}}$ admits a generalised Ricci soliton $(g, V)$ and $V$ is a $V(\mathrm{Ric})$-vector field, then either $M$ is quasi-Einstein ($c = 0$) or the soliton reduces to a steady Ricci soliton ($c_1 = \lambda = 0$, $\mu = c_2$).
  - **Proposition 3.7** (Section 3.2, Proposition 3): If an $E^n_{\mathrm{EQ}}$ admits a Riemann soliton $(g, V)$ and $V$ is a $V(\mathrm{Ric})$-vector field, then $V$ is proper and $\mu = -\frac{1}{1 - 2n}$.
- **Note**: Two issues arise:
  1. In equation (3.27), the coefficient $\frac{2}{n - 2}$ from equation (3.20) was miscopied as $\frac{2}{2n - 1}$, yielding $\mu = -\frac{1}{2n - 1}$ (written $-\frac{1}{1 - 2n}$) instead of $\mu = -\frac{1}{n - 2}$.
  2. On any nonempty $E^n_{\mathrm{EQ}}$ ($c \ne 0$), differentiating $g(V, V) = 1$ along $T$ yields $0 = g(\nabla_T V, V) = \mu\,\mathrm{Ric}(T, V) = \mu c$, forcing $\mu = 0$ (hence $\nabla V = 0$ and $\mathrm{Ric}(T, V) = 0$, contradicting $c \ne 0$). Thus the unit generator $V$ of an $E^n_{\mathrm{EQ}}$ can never be a $V(\mathrm{Ric})$-vector field (`ExtendedQuasiEinstein.not_isPhiRicciField_V`, `ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V`). Dropping the incompatible unit-norm requirement on $V$ yields non-vacuous dichotomies for both Theorem 3.4 and Proposition 3.7.
- **Counterexample & witnesses**: `riemannSoliton_mu_constant_counterexample` verifies $-1 / (n - 2) = -1 \ne 1/5 = -1 / (1 - 2n)$ at $n = 3$. Joint non-vacuity and branch separation are witnessed by `euclideanThree_parallelForm_generalisedRicciSoliton_and_isPhiRicciField`, `euclideanThree_parallelForm_isRiemannSoliton_and_isPhiRicciField`, `h3EinsteinForm`, and `upperHalfSpace_three_zero_isRiemannSoliton_and_isPhiRicciField` (`Papers/arxiv_2209_11921/Counterexamples.lean`), and `nilProdReal_contractedRiemannSoliton_witness` (`Papers/arxiv_2209_11921/Examples.lean`).
- **Amended formalization**: `quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci` (unit-norm-free Section 3.1 dichotomy in dimension $n \ge 2$), `mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci` (unit-norm-free $\mu = -1 / (n - 2) \lor \mathrm{IsEinsteinAt}\,x$ dichotomy), `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci` (unit-norm-free $\mu = -1 / (n - 2) \lor c(x) = 0$ dichotomy), `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton` (pointwise contracted-soliton calculation with $c(x) \ne 0$), `ExtendedQuasiEinstein.not_isPhiRicciField_V`, and `ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V` (`Papers/arxiv_2209_11921/Solitons.lean`).

### 7. Section 4 Example (equations (4.1)–(4.3))

- **Source statement**: The $4$-dimensional Riemannian manifold with metric $ds^2 = x^2 (dx^1)^2 + x^1 (dx^2)^2 + (dx^3)^2 + (dx^4)^2$ has $R_{1212} = \frac{1}{4 x^1} - \frac{1}{4 x^2}$, $\mathrm{Ric}_{11} = \frac{1}{4 x^1 x^2} - \frac{1}{4(x^1)^2}$, $\mathrm{Ric}_{22} = \frac{1}{4(x^2)^2} - \frac{1}{4 x^1 x^2}$, $r = \frac{1}{2 x^1 (x^2)^2} - \frac{1}{2 x^2 (x^1)^2}$, and is an extended quasi-Einstein manifold with the listed scalars $a, b, c$ and $1$-forms $A, B, D$.
- **Note**:
  1. Direct evaluation from the Christoffel symbols yields a $+$ sign in the second term: $R_{1212} = \frac{1}{4 x^1} + \frac{1}{4 x^2}$, $\mathrm{Ric}_{11} = \frac{1}{4(x^1)^2} + \frac{1}{4 x^1 x^2}$, $\mathrm{Ric}_{22} = \frac{1}{4(x^2)^2} + \frac{1}{4 x^1 x^2}$, and $r = \frac{1}{2 x^1 (x^2)^2} + \frac{1}{2 x^2 (x^1)^2}$.
  2. With the authors' chosen $(a, b, c, A, B, D)$, the $(1,1)$ and $(2,2)$ expressions evaluate to $\frac{x^2}{4(x^1 - x^2)}$ and $+\frac{x^1}{4(x^1 - x^2)}$ (matching equations (4.2)–(4.3) only when $(x^1 - x^2)^2 = (x^1 x^2)^2$), and equation (2.1) fails on $(3,3)$, $(4,4)$, and $(3,4)$ because $a = \frac{1}{x^1 x^2} \ne 0$ while $\mathrm{Ric}_{33} = \mathrm{Ric}_{44} = 0$. Furthermore, no choice of orthonormal $(U, V, T)$ and scalars $(a, b, c)$ with $c \ne 0$ can represent a $4$-dimensional Ricci tensor of spectrum $(\lambda_1, \lambda_1, 0, 0)$ ($\lambda_1 \ne 0$), since any $4$-dimensional $E^4_{\mathrm{EQ}}$ has Ricci eigenvalues $\{a + b, a + c, a - c, a\}$ with $a + c \ne a - c$.
- **Formalization & genuine witness**: `Papers/arxiv_2209_11921/Examples.lean` verifies the exact coordinate jet curvature (`section4_christoffelOfJet`, `section4_R0101`, `section4_ricci_00`, `section4_ricci_11`, `section4_scalarCurvatureOfJet`), the orthonormality and $(1,1)/(2,2)$ identities (`section4_ricci_decomp_00`, `section4_ricci_decomp_11`), the $(3,3)$ failure (`section4_ricci_decomp_22_ne`), the spectral obstruction (`not_extendedQuasiEinstein_spectrum_double_nonzero_double_zero`), and constructs a genuine $4$-dimensional non-flat, non-Einstein extended quasi-Einstein manifold on `TauCeti.Nil × ℝ` (`nilProdRealExtendedQuasiEinstein`).

## Source & Attribution

- **Title**: *The extended quasi-Einstein manifolds with generalised Ricci solitons*
- **Author(s)**: Zhiming Huang, Weijun Lu, Fuhong Su
- **Copyright**: Copyright © 2022 Zhiming Huang, Weijun Lu, Fuhong Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11921 (`arXiv:2209.11921v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, and examples of `arXiv:2209.11921v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**: Einstein manifolds (`IsEinsteinManifold`), nearly quasi-Einstein manifolds $E^n_{\mathrm{NQ}}$ (`IsNearlyQuasiEinstein`), mixed quasi-Einstein manifolds $E^n_{\mathrm{MQ}}$ (`IsMixedQuasiEinstein`), pseudo quasi-Einstein manifolds $E^n_{\mathrm{PQ}}$ (`IsPseudoQuasiEinstein`), Theorem 1.1 (F. Schur's theorem, `schur_theorem`), and Corollary 1.2 (constant sectional curvature of connected $3$-dimensional Einstein manifolds, `einstein_finrank_eq_three_hasConstantSectionalCurvature`).
- **Section 2 (Extended quasi-Einstein manifolds and basic geometric properties)**:
  - Definition 2.1 (`ExtendedQuasiEinsteinForm`, `ExtendedQuasiEinstein`, `IsExtendedQuasiEinstein`), contraction identities (equations (2.9)–(2.16)), scalar curvature $r = n a + b$ (`scalarCurvature_eq`), dimension bound $n \ge 3$ (`three_le_finrank_of_nonempty`), non-flatness (`curvatureTensor_ne_zero`), and smoothness of the associated scalars $a, b, c$ (`contMDiff_a`, `contMDiff_b`, `contMDiff_c`).
  - Theorem 2.2 (Section 2.1): repaired four-point Ricci decomposition (`ricci_eq_of_four_point_curvature_relation`) and counterexample on hyperbolic $3$-space $H^3$ showing that the four-point relation does not force orthonormality of the induced $1$-forms (`upperHalfSpace_three_not_isExtendedQuasiEinstein`).
  - Proposition 2.3 (Section 2.2): squared Hilbert–Schmidt norm $l^2 = (n - 1)a^2 + (a + b)^2 + 2 c^2$ (`ricciLengthSq_eq`) and strict bound $|c| < l / \sqrt{2}$ when $a \ne 0$ (`abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two`).
  - Theorem 2.4 (Section 2.3): cyclic parallel Ricci tensor when the generators $U, V, T$ are Killing vector fields and the associated scalars $a, b, c$ are constant (`hasCyclicParallelRicci_of_isKillingField`).
  - Theorem 2.5, Theorem 2.6, and Proposition 2.7 (Sections 2.4–2.6): vacuity proofs for parallel or concurrent unit generators (`not_isParallelField_V`, `not_isConcurrentField_of_norm_eq_one`), repaired Ricci-recurrence and mixed generalized quasi-Einstein reductions (`isRicciRecurrent_of_smul_parallel_form`, `ricci_eq_mixedGeneralized_of_concurrent_decomposition`), and unconditional closedness of concurrent dual $1$-forms (`covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField`).
  - Proposition 2.8 (Section 2.7): $\mathrm{Rm}(X, Y, V, T) = 0$ on Ricci-semisymmetric extended quasi-Einstein manifolds (`riemannCurvatureTensor_V_T_eq_zero_of_isRicciSemiSymmetric`).
- **Section 3 (Generalised Ricci solitons and Riemann solitons)**:
  - Section 3.1: Proposition 3.1 (geodesic integral curves of $U$, `hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton`), Proposition 3.2 (geodesic characterization of $V$ iff $c \equiv 0$, `hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton`), Proposition 3.3 (repaired divergence formula $\mathrm{div}\,V = (n - 1)c_1 + b c_2 = (n - 1)c_1 + (r - n a)c_2$, `divergence_V_eq_of_isGeneralisedRicciSoliton`), and Theorem 3.4 (repaired unit-norm-free $V(\mathrm{Ric})$-field dichotomy, `quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci`) together with unit-field incompatibility (`not_isPhiRicciField_V`).
  - Section 3.2: contracted Riemann soliton equation (`trace_isRiemannSoliton_eq`), Proposition 3.5 and Proposition 3.6 (geodesic characterizations for $V$ and $U$, `hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton`, `hasGeodesicIntegralCurves_U_of_isRiemannSoliton`), and Proposition 3.7 (repaired non-vacuous unit-norm-free characterizations for $\mu = -1 / (n - 2)$, `mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci`, `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci`, `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`, and joint inconsistency with unit $V(\mathrm{Ric})$-field $h.V$ when $c \ne 0$, `not_isRiemannSoliton_and_isPhiRicciField_V`).
- **Section 4 (Example)**: coordinate jet analysis of $ds^2 = x^2 (dx^1)^2 + x^1 (dx^2)^2 + (dx^3)^2 + (dx^4)^2$ (`section4_christoffelOfJet`, `section4_R0101`, `section4_ricci_decomp_00`, `section4_ricci_decomp_11`, `not_extendedQuasiEinstein_spectrum_double_nonzero_double_zero`) and a genuine $4$-dimensional non-flat, non-Einstein extended quasi-Einstein manifold on `TauCeti.Nil × ℝ` (`nilProdRealExtendedQuasiEinstein`).

See `## Formalization Notes` for full details and compiling counterexamples for the source statement discrepancies repaired in this formalization.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2209_11921/Defs.lean` | Hierarchy of quasi-Einstein definitions, Ricci operator, geometric/soliton predicates, contractions, and smoothness |
| `Papers/arxiv_2209_11921/Properties.lean` | Section 1 Schur/3D Einstein results and Section 2 geometric properties and repairs |
| `Papers/arxiv_2209_11921/Solitons.lean` | Section 3 generalised Ricci soliton and Riemann soliton theorems and repairs |
| `Papers/arxiv_2209_11921/Examples.lean` | Section 4 coordinate metric analysis and `TauCeti.Nil × ℝ` extended quasi-Einstein witness |
| `Papers/arxiv_2209_11921/Counterexamples.lean` | Compiling counterexamples on `TauCeti.UpperHalfSpace` and `EuclideanSpace ℝ (Fin 3)` for formalization notes |
