# Smoothness of Integrated Density of States of the Anderson Model on Bethe Lattice (`arXiv:2204.08660v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dhriti Ranjan Dolai and M. Krishna, *"Smoothness of integrated density of states of the Anderson model on Bethe lattice in high disorder"* (`arXiv:2204.08660v2`, 2022-04-19), placed strictly inside `namespace Papers.arxiv_2204_08660` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Smoothness of integrated density of states of the Anderson model on Bethe lattice in high disorder*
- **Author(s)**: Dhriti Ranjan Dolai, M. krishna
- **Copyright**: Copyright © 2022 Dhriti Ranjan Dolai, M. krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08660 (`arXiv:2204.08660`); arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `main.tex` (`arXiv:2204.08660v2`, 2022-04-19), Sections 1 and 2.
- **High-disorder remark and main theorem**: Both the conditional smoothness theorem under Hypothesis 1.1 (`contDiffOn_ids`) and the high-disorder specialization on every Bethe lattice (`andersonLocalizationHypothesis_of_high_disorder` and `contDiffOn_ids_of_high_disorder`) are proved in full, together with non-vacuous joint inhabitation and strict non-constancy of the integrated density of states on the canonical $(K + 1)$-regular tree `SimpleGraph.regularTree (K + 1)` rooted at `SimpleGraph.reducedTreeRoot (K + 1)` (`exists_regularTree_ids_contDiffOn`).
- **Statement discrepancies (Proposition 2.6)**: As documented in [Formalization Notes](#formalization-notes), the literal statement of Proposition 2.6 (Eq. (2.15)) omits the lower bound $L \ge 1$ and encounters an insufficient-regularity case at $\ell = m$ when all derivatives act at the origin site $0$. The formalization gives an explicit counterexample at $L = 0, m = 1, \ell = 1$ (`not_exists_bound_deriv_expectedFiniteGreen_diff_zero`, `not_prop26_literal_at_zero`), proves Proposition 2.6 for $L \ge 1, \ell < m$ under Hypothesis 1.1 alone (`norm_iteratedDeriv_expectedFiniteGreen_diff_le_of_lt`) and for $L \ge 1, \ell \le m$ under $g \in C^{m+1}_c(\mathbb{R})$ (`norm_iteratedDeriv_expectedFiniteGreen_diff_le`), and proves Theorem 1.3 (`contDiffOn_ids`) unconditionally under Hypothesis 1.1 as stated by separating out the single-site origin term `constOriginExpectedGreenTerm` (`im_constOriginExpectedGreenTerm_le`) and telescoping only the non-origin remainder `nonConstExpectedGreenTerm` (`norm_nonConstExpectedGreenTerm_diff_le`).

## Module Map

- `Papers/arxiv_2204_08660.lean` — Top-level umbrella importing all 13 leaf modules.
- `Papers/arxiv_2204_08660/BetheLattice.lean` — Bethe lattice predicate (`IsBetheLattice`), canonical regular-tree instantiation (`isBetheLattice_regularTree` on `SimpleGraph.regularTree`), finite balls $\Lambda_L$, shells $\Lambda_{L+1} \setminus \Lambda_L$, boundary edges $\partial\Lambda_L$, volume bounds, $\ell^2$ projections, and graph Laplacians $\Delta$, $\Delta_L$.
- `Papers/arxiv_2204_08660/RankOneFractionalBound.lean` — Smooth cutoff `smoothBump`, Cauchy transform bounds on the lower half-plane, and the rank-one fractional-moment comparison inequality.
- `Papers/arxiv_2204_08660/StieltjesRegularity.lean` — Regularity of distribution functions and Lebesgue densities from upper-half-plane bounds on derivatives of the Stieltjes (resolvent) transform.
- `Papers/arxiv_2204_08660/AndersonOperators.lean` — Infinite-product probability space `andersonMeasure`, bounded self-adjoint Anderson operators $H^\omega$ and $H^\omega_L$, Green's functions $G^\omega$ and $G^\omega_L$, spectral transform via `ContinuousLinearMap.realSpectralPVM`, density-of-states measure $\nu$, and integrated density of states $\mathcal{N}(E)$.
- `Papers/arxiv_2204_08660/AndersonConvergence.lean` — Absolutely continuous single-site measures, Hypothesis 1.1 (`AndersonLocalizationHypothesis`), boundary resolvent difference fractional-moment bound, and convergence of finite-volume Green's functions and all complex derivatives.
- `Papers/arxiv_2204_08660/FiniteVolumeDerivatives.lean` — Strict imaginary-part positivity of diagonal Green's functions, Krein's rank-one identity, site-level Proposition 2.4, and energy-shift derivative expansion.
- `Papers/arxiv_2204_08660/FiniteVolumeImaginaryBound.lean` — Uniform imaginary-part bound on finite boxes (Proposition 2.3) and volume-independent bound on `constOriginExpectedGreenTerm`.
- `Papers/arxiv_2204_08660/FiniteVolumeDerivativeLift.lean` — Coordinate lifting from $\Lambda_L$ to $\Lambda_{L+1}$ and decomposition into `constOriginExpectedGreenTerm` and `nonConstExpectedGreenTerm`.
- `Papers/arxiv_2204_08660/AlphaTermDecayBounds.lean` — Exponential $L$-decay for individual derivative index tuples `α`.
- `Papers/arxiv_2204_08660/DerivativeDecayBounds.lean` — Exponential decay for Proposition 2.6 ($L \ge 1, \ell < m$ and $L \ge 1, \ell \le m$ with $g \in C^{m+1}$) and unconditional decay of `nonConstExpectedGreenTerm` ($L \ge 1, \ell \le m$).
- `Papers/arxiv_2204_08660/TreeLocalization.lean` — Tree bridge resolvent factorization, high-disorder proof of `AndersonLocalizationHypothesis` on Bethe lattices, and non-vacuity on `SimpleGraph.regularTree (K + 1)` (`exists_regularTree_nonvacuous`).
- `Papers/arxiv_2204_08660/Prop26Counterexample.lean` — Explicit $C^1_c(\mathbb{R})$ probability density refuting the literal `L = 0, m = 1, ℓ = 1` case of Proposition 2.6.
- `Papers/arxiv_2204_08660/MainTheorem.lean` — Unconditional proof of Theorem 1.3 (`contDiffOn_ids`), $C^{p-1}$ density corollary, high-disorder Bethe lattice theorem, and canonical regular-tree instantiation (`exists_regularTree_ids_contDiffOn`).

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2204_08660`) | Notes |
| :--- | :--- | :--- |
| Sec. 1: Bethe lattice $\mathbb{B}$, $\Lambda_L$, $\partial\Lambda_L$, $\chi_L$, $P_n$, $\Delta$, $\Delta_L$ | `IsBetheLattice`, `ballVertices`, `ballShell`, `ballBoundary`, `ballProj`, `siteProj`, `graphLaplacian`, `finiteLaplacian`, `isBetheLattice_regularTree` | Instantiated on `SimpleGraph.regularTree` and `SimpleGraph.reducedTreeRoot`; includes volume bounds and strong convergence |
| Sec. 1, Eq. (1.1): $H^\omega$, $H^\omega_L$, $G^\omega_L$, $G^\omega$ | `andersonSpace`, `andersonMeasure`, `andersonOp`, `finiteAndersonOp`, `greenOp`, `finiteGreen`, `greensFull` | Self-adjointness and measurability proved |
| Sec. 1, Eq. (1.2): $\nu$, $\mathcal{N}(E)$ | `dosMeasure`, `ids`, `resolventTransform_dosMeasure_eq` | $\nu$ linked to Stieltjes transform via `ContinuousLinearMap.realSpectralPVM` |
| Sec. 1, Hypothesis 1.1 (Eq. (1.3)) | `densityMeasure`, `IsAdmissibleReplacementMeasure`, `AndersonLocalizationHypothesis` | Explicitly tracks finite-site derivative/bump replacements |
| Sec. 1, Remark 1.2 (high-disorder localization) | `andersonLocalizationHypothesis_of_high_disorder` | Fractional-moment tree bound for $\lambda \ge \lambda_0$ |
| Sec. 1, Theorem 1.3 (Eq. (1.4)) | `contDiffOn_ids`, `contDiffOn_derivWithin_ids_and_dosMeasure_eq`, `contDiffOn_ids_of_high_disorder`, `exists_regularTree_ids_contDiffOn` | Proved unconditionally under Hypothesis 1.1 |
| Sec. 2, Lemma 2.1 (Eq. (2.1)) | `finiteGreen_succ_sub_finiteGreen`, `expected_finiteGreen_diff_rpow_le_of_interval` | Fractional-moment boundary decay |
| Sec. 2, Lemma 2.2 (Eq. (2.6)) | `bounded_density_of_im_resolventTransform_bounded`, `cdf_contDiffOn_of_im_iteratedDeriv_bounded`, `density_contDiff_and_cdf_contDiff_of_im_iteratedDeriv_bounded` | Arzelà–Ascoli and Stieltjes inversion proof |
| Sec. 2, Proposition 2.3 (Eq. (2.7)) | `im_iteratedDeriv_expectedFiniteGreen_bounded` | Uniform imaginary-part bound on finite balls |
| Sec. 2, Proposition 2.4 (Eq. (2.14)), Remark 2.5 | `smoothBump`, `norm_integral_resolventDiff_mul_le`, `norm_integral_finiteGreen_diff_mul_le` | Rank-one Cauchy–Hilbert comparison bound |
| Sec. 2, Proposition 2.6 (Eq. (2.15)) | `norm_iteratedDeriv_expectedFiniteGreen_diff_le_of_lt`, `norm_iteratedDeriv_expectedFiniteGreen_diff_le`, `norm_nonConstExpectedGreenTerm_diff_le` | Repaired for $L \ge 1$; $L = 0$ refuted in `Prop26Counterexample` |
| Sec. 2, Proposition 2.7 (Eqs. (2.23)–(2.24)) | `tendsto_expectedFiniteGreen`, `tendsto_iteratedDeriv_expectedFiniteGreen` | Volume convergence via Cauchy estimates |
| Sec. 2, Proof of Theorem 1.3 (Eqs. (2.26)–(2.28)) | `im_constOriginExpectedGreenTerm_le`, `im_iteratedDeriv_expectedGreens_bounded`, `contDiffOn_ids` | Origin split avoids Proposition 2.6 at $\ell = m$ |

## Formalization Notes

This section records mathematical discrepancies encountered when formalizing `main.tex` (`arXiv:2204.08660v2`, 2022-04-19), together with compiling counterexamples on the paper's canonical objects and the sharp repaired statements used in the proof of the main theorem.

### 1. Proposition 2.6 (Section 2, Eq. (2.15)): missing $L \ge 1$ lower bound and regularity gap at $\ell = m$

#### Source statement

In Section 2 of `main.tex` (Proposition 2.6, Eq. (2.15)), the paper states that under Hypothesis 1.1, for $1 \le \ell \le m$,
$$\sup_{\Re(z) \in J,\, \Im(z) > 0} \left| \frac{d^\ell}{dz^\ell} \mathbb{E}\big(G^\omega_{L+1}(z; 0, 0) - G^\omega_L(z; 0, 0)\big) \right| \le \tilde{C}_s e^{-(L+1)\big[\frac{\xi_s}{2} - \frac{\ln(K+1)}{L+1}((2L+3) + (L+2)(\ell+1))\big]},$$
without specifying $L \ge 1$ and assuming only $g \in C^m_c(\mathbb{R})$.

#### Discrepancy 1: boundary failure at $L = 0, m = 1, \ell = 1$

When $L = 0$, the finite ball $\Lambda_0 = \{0\}$ consists solely of the origin, so
$$\frac{d}{dz}\mathbb{E}\big(G^\omega_0(z; 0, 0)\big) = \frac{1}{\lambda} \int_{\mathbb{R}} \frac{g'(t)}{\lambda t - z}\,dt$$
has a single term in which the derivative $g'$ sits at the origin site $0$. If $g \in C^1_c(\mathbb{R})$ has $g'$ only continuous (and not in $C^1$ or Dini-continuous at $0$), the Hilbert-transform-type real part $\Re \frac{d}{dz}\mathbb{E}\big(G^\omega_0(i\varepsilon; 0, 0)\big)$ can diverge logarithmically as $\varepsilon \to 0^+$, whereas the $L = 1$ derivative $\frac{d}{dz}\mathbb{E}\big(G^\omega_1(i\varepsilon; 0, 0)\big)$ remains uniformly bounded on $0 < \varepsilon \le 1$ (since $|\Lambda_1| = K + 2$ allows integrating $g'$ against the non-singular off-origin Green's function or isolating the origin singularity away from $0$ when $g'(0) = 0$). Consequently, the full complex norm of the difference at $L = 0$ need not be bounded on $\{ \Re(z) \in J, \Im(z) > 0 \}$.

- **Formalized counterexample**: `Papers/arxiv_2204_08660/Prop26Counterexample.lean` constructs an explicit probability density `counterexampleDensity` in $C^1_c(\mathbb{R})$ supported in $[0, 1/4]$ with derivative proportional to $(-\ln t)^{-1}$ on $(0, 1/8]$. For every canonical $(K + 1)$-regular tree `SimpleGraph.regularTree (K + 1)` rooted at `SimpleGraph.reducedTreeRoot (K + 1)` ($K \ge 1$), Remark 1.2 (`andersonLocalizationHypothesis_of_high_disorder`) produces a disorder $\lambda > 0$ such that `AndersonLocalizationHypothesis` holds on $J = [-1, 1]$ with $m = p = 1$, $s = 1/2$, $C_s = 1$, and $\xi_s = 8\ln(K + 1) + 1$.
  - `not_exists_bound_deriv_expectedFiniteGreen_diff_zero`: proves that no uniform bound $M$ holds on $\{\Re(z) \in [-1, 1], \Im(z) > 0\}$ for $\big\|\frac{d}{dz}\mathbb{E}[G^\omega_1(z; 0, 0)] - \frac{d}{dz}\mathbb{E}[G^\omega_0(z; 0, 0)]\big\|$.
  - `not_prop26_literal_at_zero`: deduces that no $\tilde{C}_s > 0$ satisfies the literal inequality of Proposition 2.6 at $L = 0, m = 1, \ell = 1$.

#### Discrepancy 2: origin-concentrated term at $\ell = m$ for $L \ge 1$

In the proof of Proposition 2.6 (Eqs. (2.19)–(2.20)), Proposition 2.4 is applied at the origin site $0$ to estimate the integral against $g^{(k_0)}$. Proposition 2.4 (`norm_integral_resolventDiff_mul_le`, `norm_integral_finiteGreen_diff_mul_le`) requires the single-site weight at $0$ to lie in $C^1_c(\mathbb{R})$ so that its Cauchy integral is bounded and Hölder continuous on the open lower half-plane.

When $\ell = m$ and $k_0 = m$ (all $\ell$ derivatives fall on the origin variable $\omega_0$), the weight $g^{(m)}$ only belongs to $C^0_c(\mathbb{R})$ under Hypothesis 1.1(a), so Proposition 2.4 cannot be applied directly at site $0$. In Eq. (2.19), the text remarks *"For $\ell \ll L$ ... w.l.o.g. we can always assume $g^{(k_0)} = g$"* to replace site $0$ by another site $n \neq 0$, but Proposition 2.4 as stated and proved in Section 2 is rank-one in the origin variable $\omega_0$ (`F = |\delta_0\rangle\langle\delta_0|`), not an arbitrary off-origin site $\omega_n$.

#### Sharp repairs and preservation of Theorem 1.3

1. **Strict-order Proposition 2.6 under Hypothesis 1.1 (`L ≥ 1`, `ℓ < m`)**: In `Papers/arxiv_2204_08660/DerivativeDecayBounds.lean`, `norm_iteratedDeriv_expectedFiniteGreen_diff_le_of_lt` proves the full exponential decay bound of Proposition 2.6 for all $L \ge 1$ and $0 \le \ell < m$ under `AndersonLocalizationHypothesis` alone.
2. **Full-order Proposition 2.6 with extra regularity (`L ≥ 1`, `ℓ ≤ m`, `g ∈ C^{m+1}`)**: `norm_iteratedDeriv_expectedFiniteGreen_diff_le` proves Proposition 2.6 for all $L \ge 1$ and $0 \le \ell \le m$ when `ContDiff ℝ (m + 1 : ℕ) g`.
3. **Theorem 1.3 holds unconditionally under Hypothesis 1.1**: Without adding $g \in C^{m+1}_c(\mathbb{R})$, `FiniteVolumeDerivativeLift.lean` splits the derivative expansion into the all-origin term `constOriginExpectedGreenTerm` ($k_0 = \ell$, $k_n = 0$ for $n \neq 0$) and the remaining sum `nonConstExpectedGreenTerm`. In `FiniteVolumeImaginaryBound.lean`, `im_constOriginExpectedGreenTerm_le` bounds the imaginary part of `constOriginExpectedGreenTerm` uniformly in $L$ by the Herglotz/Poisson bound $\pi \lambda^{-(\ell+1)} \|g^{(\ell)}\|_\infty$, while `norm_nonConstExpectedGreenTerm_diff_le` proves exponential decay for `nonConstExpectedGreenTerm` for all $L \ge 1$ and $0 \le \ell \le m$ (since every term there has $k_0 \le \ell - 1 < m$). Telescoping only `nonConstExpectedGreenTerm` from $L = 1$ to $\infty$ yields `im_iteratedDeriv_expectedGreens_bounded` and `contDiffOn_ids` in `Papers/arxiv_2204_08660/MainTheorem.lean` under the exact hypotheses of Theorem 1.3.
