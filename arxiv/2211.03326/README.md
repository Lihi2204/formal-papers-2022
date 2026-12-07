# Perturbation of Discriminant for One-Dimensional Discrete Schrödinger Operator with Sparse Periodic Potential (`arXiv:2211.03326v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masahiro Kaminaga, *Perturbation of discriminant for one-dimensional
discrete Schr\"odinger operator with sparse periodic potential* (`arXiv:2211.03326v1`), verified on
the compiled source `SparsePeriodicPotentialArXiv.tex` (lines 1–917)
inside `namespace Papers.arxiv_2211_03326`.

All declarations and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero additional axioms. All five minor statement discrepancies
identified in the source (`prop:orthogonality`, `rem:osc`, `lem:Taylor`, `cor:bandlocation`,
and `thm:localstructure2`) are documented in [Formalization Notes](#formalization-notes) together with formal
counterexamples and sharp repaired theorems covering the entire downstream reasoning of the paper.

## Source & Attribution

- **Title**: *Perturbation of discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic potential*
- **Author(s)**: Masahiro Kaminaga
- **Copyright**: Copyright © 2022 Masahiro Kaminaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03326 (`arXiv:2211.03326v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv-2211.03326.lean`](Papers/arxiv_2211_03326/): umbrella module re-exporting all seven
  submodules.
- [`Defs.lean`](Papers/arxiv_2211_03326/Defs.lean):
  - Bounded discrete Schrödinger operators `complexDiscreteSchrodinger` and `sparseSchrodinger` on
    $\ell^2(\mathbb{Z}; \mathbb{C})$ using `lp.diagonalCLM` and `JacobiOperator.bilateralShift`.
  - $L$-periodic potentials `IsComplexPeriodicPotential`, two-sided transfer matrices `stepTransfer`
    and `transferMat`, difference-equation correspondence `formalSol_iff_transferMat` /
    `existsUnique_formalSol`, Hill discriminant `hillDiscriminant`, polynomial lift
    `discriminantPoly`, Floquet spectrum `floquetSpectrum` / `sparseFloquetSpectrum`, and bridges to
    `JacobiOperator.discreteSchrodinger` and `JacobiOperator.floquetDiscriminant`.
- [`SpectralCharacterization.lean`](Papers/arxiv_2211_03326/SpectralCharacterization.lean):
  - 1D unitary Bloch–Floquet transform `blochTransform1D` and boundary-twisted Bloch matrix
    `complexBlochMatrix` establishing $\sigma(H) = \{E \in \mathbb{C} : \Delta_L(E) \in [-2, 2]\}$
    (`mem_spectrum_complexDiscreteSchrodinger_iff`, `mem_spectrum_sparseSchrodinger_iff`).
  - Free-Laplacian spectrum `spectrum_complex_sparseSchrodinger_zero`, Floquet decomposition
    (`spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum`, `disjoint_sparseFloquetSpectrum`),
    monodromy eigenvalue equivalences, and continuous eigenvalue branches
    (`exists_continuousOn_floquetEigenvalues`, `exists_continuousOn_sparseFloquetEigenvalues`).
  - Cauchy–Riemann orthogonality (`cauchyRiemann_grad_orthogonal`, `discriminant_grad_orthogonal`),
    explicit spectral curve equations for Example `ex:L3` ($L = 3, v = 2i$, `L3a2explain.png`), and
    imaginary-axis symmetry when $\Re(v) = 0$ (`neg_conj_mem_spectrum_iff_of_re_eq_zero`).
- [`ChebyshevDiscriminant.lean`](Papers/arxiv_2211_03326/ChebyshevDiscriminant.lean):
  - Section 3 Chebyshev identities, parity, hyperbolic $\cosh/\sinh$ formulas, and root simplicity
    (Section 6, line 724).
  - Orthogonality (`prop:orthogonality`) with $n = m = 0$ counterexample
    (`chebyshev_T_orthogonality_literal_false`) and repair (`chebyshev_T_orthogonality_repaired`).
  - Free transfer matrix powers (`freeStepMat_pow_distinct`, `freeStepMat_pow_double`,
    `trace_freeStepMat_pow`) and the main representation `discriminant_eq_chebyshev`
    ($\Delta_L(E) = 2T_L(E/2) - v U_{L-1}(E/2)$).
  - Interior roots `betaRoot` ($\beta_k \in \sigma(H)$) and band-edge $\pm 2 \in \sigma(H)$
    characterizations (`cor:zeros`), oscillation integral counterexamples/repair (`rem:osc`), and
    Parseval weighted $L^2$ identities (`thm:Parseval`).
- [`TaylorDiscriminant.lean`](Papers/arxiv_2211_03326/TaylorDiscriminant.lean):
  - Derivative identities (`deriv_discriminant_eq_div`, `deriv_discriminant_two_cos`) and Section 4
    remarks (`sq_sub_four_dvd_chebyshev_combo`, `chebyshev_combo_three`, `discriminant_alphaRoot`).
  - Exact derivatives and first-order Taylor expansions at $\alpha_j$, $\beta_k$, $2$, and $-2$
    together with counterexamples to the literal formulas of `lem:Taylor`.
- [`KatoPerturbation.lean`](Papers/arxiv_2211_03326/KatoPerturbation.lean):
  - Kato's spectral perturbation theorem (`thm:Kato`) for arbitrary (possibly unbounded) self-adjoint
    operators `T : H →ₗ.[ℂ] H` and bounded symmetric/self-adjoint perturbations `A : H →L[ℂ] H`
    (`kato_spectrum_eq_empty_iff`, `kato_spectrum_dist_le`, `kato_spectrum_dist_le_of_isSymmetric`,
    `kato_spectrum_sSup_dist_le`, `kato_realSpectrum_dist_le`, and the bounded specialization
    `kato_bounded_spectrum_dist_le`).
  - Coarse perturbation estimate (`sparse_spectrum_real_infDist_le`,
    `sparse_spectrum_real_sSup_infDist_le`, `sparse_spectrum_real_subset_Icc`,
    `sparse_spectrum_complex_subset_Icc`) showing $\sigma(H) \subseteq [-2 - |v|, 2 + |v|]$.
- [`RealSpectrum.lean`](Papers/arxiv_2211_03326/RealSpectrum.lean):
  - Real discriminant `discriminantReal`, $L$-band decomposition (`sparse_spectrum_real_eq_iUnion_bands`)
    and uniqueness (`spectral_bands_unique`), repaired band-location characterization
    (`band_location_L1`, `band_location_repaired`, `band_location_outside_of_abs_gt`) with
    counterexamples to literal `cor:bandlocation`, and uniform convergence of the outer band
    `outerBand` to $\mathrm{sgn}(v)\sqrt{4 + v^2}$ (`outerBand_uniform_tendsto`,
    `tendsto_sSup_dist_outerBand`).
- [`FloquetPerturbation.lean`](Papers/arxiv_2211_03326/FloquetPerturbation.lean):
  - Analytic Lagrange inversion (`lagrange_inversion`) and two-parameter simple-root perturbation
    (`simple_root_perturb`).
  - Small-`|v|` Floquet perturbation near $\alpha_j$ (`floquet_small_v_analytic`, `floquet_small_v`).
  - Explicit $L = 5$ spectral curve equations for `ex:L5a05` ($v = i/2$, `L5a05.png`) and
    `ex:L5a5` ($v = 5i$, `L5a5.png`).
  - Disproofs (`thm_localstructure2_literal_false`, `thm_localstructure2_literal_pi_div_two_false`)
    and repaired large-`|v|` Floquet expansion near $\beta_k$ (`floquet_large_v_analytic`,
    `floquet_large_v_repaired`).

## Verification

Built and checked against Lean `v4.36.0`:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2211_03326'`
- `lake exe axioms --module 'Papers.arxiv_2211_03326'`

## Formalization Notes

All items below refer to the compiled LaTeX source
`SparsePeriodicPotentialArXiv.tex` (`arXiv:2211.03326v1`, lines
1–917). All formal counterexamples and sharp repairs are proved in Lean 4 inside
`namespace Papers.arxiv_2211_03326` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Chebyshev $T_n$ Orthogonality Normalization at $n = m = 0$

- **Location**: Section 3, `prop:orthogonality` (`SparsePeriodicPotentialArXiv.tex:342`).
- **Source statement**:
  $$\frac{2}{\pi}\int_{-1}^{1} T_n(x) T_m(x) \frac{dx}{\sqrt{1 - x^2}} = \delta_{nm}$$
  for all $n, m \ge 0$.
- **Discrepancy**: Because $T_0(x) = 1$ and $\int_{-1}^1 (1 - x^2)^{-1/2}\,dx = \pi$, the normalized
  integral evaluates to $2 \ne 1$ when $n = m = 0$. The normalization factor $2/\pi$ holds for
  $n = m \ge 1$ and must be $1/\pi$ when $n = m = 0$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2211_03326.chebyshev_T_orthogonality_literal_false` (proving the
    normalized integral is $\ne 1$, in fact $2$, at $n = m = 0$).
  - Repaired theorem: `Papers.arxiv_2211_03326.chebyshev_T_orthogonality_repaired` (evaluating to
    `0` for $n \ne m$, `2` for $n = m = 0$, and `1` for $n = m \ge 1$).

### 2. Missing Jacobian Factor of $2$ in the Oscillation Integral

- **Location**: Section 3, `rem:osc`, Equation `eq: integral`
  (`SparsePeriodicPotentialArXiv.tex:497-509`).
- **Source statement**:
  $$\int_{-2}^{2} \Delta_L(E)\,dE = \begin{cases} -\dfrac{4}{L^2 - 1} & (L \text{ even}), \\[1ex] -\dfrac{2v}{L} & (L \text{ odd}). \end{cases}$$
- **Discrepancy**: Substituting $E = 2\cos\theta$ gives $dE = -2\sin\theta\,d\theta$, but the proof
  on line 509 omits the Jacobian factor of $2$, producing half the true integral. The exact value
  for $L \ge 1$ is $-8/(L^2 - 1)$ when $L$ is even and $-4v/L$ when $L$ is odd.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2211_03326.discriminant_integral_literal_odd_false` (at $L = 1,
    v = 1$, where the integral equals $-4 \ne -2$) and
    `Papers.arxiv_2211_03326.discriminant_integral_literal_even_false` (at $L = 2, v = 0$, where
    the integral equals $-8/3 \ne -4/3$).
  - Repaired theorem & downstream limit: `Papers.arxiv_2211_03326.integral_discriminant_Icc`
    and `Papers.arxiv_2211_03326.tendsto_integral_discriminant`.

### 3. First-Order Taylor Coefficients and Derivatives in `lem:Taylor`

- **Location**: Section 4, `lem:Taylor`, Equations `eq:alpha` (L561), `eq:beta` (L562), `eq:2`
  (L563), `eq:-2` (L564–565), `eq:der2` (L588), and `eq:der-2` (L602).
- **Discrepancies**:
  1. **`eq:alpha` (L561)**: omits the alternating sign factor $(-1)^{j-1}$ in the first-order
     coefficient at $\alpha_j = 2\cos\frac{(2j-1)\pi}{2L}$ (since $\frac{\sin(L\theta_j)}{\sin\theta_j}
     = \frac{(-1)^{j-1}}{\sin\theta_j}$ and $\cos(L\theta_j) = 0$). The exact derivative is
     $$\Delta_L'(\alpha_j) = (-1)^{j-1}\frac{2L\sin^2\theta_j - v\cos\theta_j}{2\sin^3\theta_j}.$$
     Disproved at $L = 2, j = 2, v = 0$ (both pointwise derivative inequality and failure of
     $O((E - \alpha_2)^2)$) in `Papers.arxiv_2211_03326.lem_taylor_alpha_literal_false`; repaired
     in `deriv_discriminant_alphaRoot` and `discriminant_taylor_alphaRoot`.
  2. **`eq:beta` (L562)**: writes $\frac{v(-1)^k}{2\sin^3\phi_k}$ instead of
     $\frac{v L (-1)^k}{2\sin^2\phi_k}$ at $\beta_k = 2\cos\frac{k\pi}{L}$ (losing the factor $L$
     and keeping $\sin^3\phi_k$ instead of $\sin^2\phi_k$ when simplifying `eq:limit2`). Disproved at
     $L = 2, k = 1, v = 1$ in `Papers.arxiv_2211_03326.lem_taylor_beta_literal_false`; repaired in
     `deriv_discriminant_betaRoot` and `discriminant_taylor_betaRoot`.
  3. **`eq:2` and `eq:der2` (L563, L588)**: writes $v/4$ instead of $v/6$ in
     $\Delta_L'(2) = L^2 - \frac{v}{6} L(L^2 - 1)$ (equivalently via $U_{L-1}'(1) = L(L^2 - 1)/3$,
     giving $\frac{v}{2}U_{L-1}'(1) = \frac{v}{6}L(L^2 - 1)$). Disproved at $L = 2, v = 1$ in
     `Papers.arxiv_2211_03326.lem_taylor_two_literal_false`; repaired in `deriv_discriminant_two`
     and `discriminant_taylor_two`.
  4. **`eq:-2` and `eq:der-2` (L564–565, L602)**: omits the chain-rule minus sign from
     $\frac{d}{dE}\Delta_L(-E) = -\Delta_L'(-E)$ on the leading term (writing $(-1)^L$ instead of
     $(-1)^{L-1}$) and again writes $v/4$ instead of $v/6$. The exact derivative is
     $\Delta_L'(-2) = (-1)^{L-1}\bigl(L^2 + \frac{v}{6}L(L^2 - 1)\bigr)$. Disproved at $L = 2,
     v = 0$ and $L = 2, v = 1$ in `Papers.arxiv_2211_03326.lem_taylor_neg_two_literal_false` and
     `Papers.arxiv_2211_03326.lem_taylor_der_neg_two_literal_false`; repaired in
     `deriv_discriminant_neg_two` and `discriminant_taylor_neg_two`.

### 4. Band-Location Equivalences in `cor:bandlocation`

- **Location**: Section 5, `cor:bandlocation` (`SparsePeriodicPotentialArXiv.tex:688`).
- **Source statement**: Suppose $\sigma(H) = \bigcup_{k=0}^{L-1} I_k$ with $I_k = [\gamma_k,
  \beta_k]$ ordered $\gamma_{L-1} < \beta_{L-1} < \dots < \gamma_0 < \beta_0$. Then
  $$[-2, 2] \cap [\gamma_0, \beta_0] \ne \emptyset \iff 0 \le v \le \frac{4}{L}, \qquad
    [-2, 2] \cap [\gamma_{L-1}, \beta_{L-1}] \ne \emptyset \iff -\frac{4}{L} \le v \le 0.$$
- **Discrepancy**:
  1. When $L = 1$, $\sigma(H) = [v - 2, v + 2]$, so $[-2, 2] \cap I_0 \ne \emptyset \iff -4 \le v
     \le 4$.
  2. When $L \ge 2$ and $v < 0$, the interior points $\beta_k$ are the *left* endpoints of the bands
     $I_{k-1}$ rather than the right endpoints of $I_k$, and the rightmost band $I_0$ lies strictly
     inside $(-2, 2)$, so $[-2, 2] \cap I_0 \ne \emptyset$ holds for all $v \le 4/L$ (not only
     $0 \le v \le 4/L$). Symmetrically, when $v > 0$, $I_{L-1} \subseteq (-2, 2)$, so
     $[-2, 2] \cap I_{L-1} \ne \emptyset$ holds for all $v \ge -4/L$. What characterizes
     $0 < v \le 4/L$ and $-4/L \le v < 0$ for $L \ge 2, v \ne 0$ is containment of the endpoints
     $2 \in I_0$ and $-2 \in I_{L-1}$, respectively.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2211_03326.cor_bandlocation_literal_L1_false` ($L = 1, v = -1$),
    `Papers.arxiv_2211_03326.cor_bandlocation_literal_L2_false` ($L = 2, v = -5$), and
    `Papers.arxiv_2211_03326.cor_bandlocation_literal_left_L2_false` ($L = 2, v = 5$).
  - Repaired theorems: `Papers.arxiv_2211_03326.band_location_L1`,
    `Papers.arxiv_2211_03326.band_location_repaired`, and
    `Papers.arxiv_2211_03326.band_location_outside_of_abs_gt`.

### 5. Large-`|v|` Floquet Perturbation Expansion in `thm:localstructure2`

- **Location**: Section 6, `thm:localstructure2` (`SparsePeriodicPotentialArXiv.tex:833-854`).
- **Source statement**:
  $$\beta_k(v, \kappa) = \beta_k - \frac{2\sin^2\frac{k\pi}{L}}{L}\frac{1}{v} -
    (-1)^k\frac{2\sin^2\frac{k\pi}{L}}{L}\frac{\cos\kappa}{v} +
    O\bigl((|1/v| + |\cos\kappa/v|)^2\bigr).$$
- **Discrepancy**: In differentiating $U_{L-1}(E/2)$ with respect to $E$, the proof omits the
  chain-rule factor $1/2$ in $\frac{d}{dE} U_{L-1}(E/2) = \frac{1}{2} U_{L-1}'(E/2)$ (and misprints
  $U_{L-1}'$ as $U_{L-1}$ on line 847), replacing the factor $4$ by $2$ in both linear terms; it
  also reverses the sign of the $\cos\kappa / v$ term (since $t = -\frac{2\cos\kappa}{v}$ contributes
  $t / f'(\beta_k) = +(-1)^k\frac{4\sin^2(k\pi/L)}{L}\frac{\cos\kappa}{v}$). At $L = 2, k = 1,
  \kappa = 0$, the literal formula cancels to $0$ identically, whereas the true nearest Floquet
  eigenvalue is $-4 / (v + \sqrt{v^2 + 16}) = -4/v + O(v^{-3})$.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2211_03326.thm_localstructure2_literal_false` ($L = 2, k = 1,
    \kappa = 0$) and `Papers.arxiv_2211_03326.thm_localstructure2_literal_pi_div_two_false`
    ($L = 2, k = 1, \kappa = \pi/2$).
  - Repaired theorems: `Papers.arxiv_2211_03326.floquet_large_v_analytic` and
    `Papers.arxiv_2211_03326.floquet_large_v_repaired`.

### Minor Formalization Notes

- **`thm:Lagrange` (`SparsePeriodicPotentialArXiv.tex:734`)**: $\lim_{z \to a}$ in the display for
  $g_n$ is a minor typographical slip for $\lim_{z \to z_0}$, formalized cleanly as
  $\lim_{z \to z_0}$ in `Papers.arxiv_2211_03326.lagrange_inversion`.
- **`lem:Taylorapprox` (`SparsePeriodicPotentialArXiv.tex:738-744`)**: The statement names the
  perturbation root $\alpha(v, t)$ in place of $\alpha(s, t)$, and assumes $g(\alpha) \ne 0$, which is
  unnecessary for existence and the first-order expansion of the simple-root branch
  (`Papers.arxiv_2211_03326.simple_root_perturb`).
- **`thm:Kato` (`SparsePeriodicPotentialArXiv.tex:628`)**: Formalized for an arbitrary (possibly
  unbounded) self-adjoint operator `T : H →ₗ.[ℂ] H` and bounded perturbation `A : H →L[ℂ] H`
  (`kato_spectrum_dist_le`, `kato_spectrum_dist_le_of_isSymmetric`, `kato_spectrum_sSup_dist_le`,
  and `LinearPMap.realSpectrum` forms in `KatoPerturbation.lean`), together with the bounded
  specialization `kato_bounded_spectrum_dist_le` (noting that bounded symmetry
  `(A : H →ₗ[ℂ] H).IsSymmetric` is equivalent to `IsSelfAdjoint A` via
  `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`).
- **Proof sketches (`lem:Taylorapprox`, `thm:realstructure`)**: The paper proves `thm:realstructure`
  for $v > 2$ and odd $L$; the formalization establishes the theorem in full generality for all
  $L \ge 1$ and all $v \in \mathbb{R} \setminus \{0\}$.
