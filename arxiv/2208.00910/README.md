# Spherical Functions and Spectrum of the Laplacian on Semi-Homogeneous Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the full paper *"Spherical functions and spectrum of the Laplacian on
semi-homogeneous trees"* (`arXiv:2208.00910v2`, Enrico Casadio Tarabusi & Massimo A. Picardello).
All definitions, lemmas, propositions, theorems, and corollaries are formalized with zero `sorry`s
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside
`namespace Papers.arxiv_2208_00910`, built over canonical `Mathlib`, `TauCeti`, and shared
`PaperLib` carriers.

## Formalization Notes

This document records typographical and mathematical discrepancies found during the formalization of
Enrico Casadio Tarabusi and Massimo A. Picardello, *"Spherical functions and spectrum of the
Laplacian on semi-homogeneous trees"* (`arXiv:2208.00910v2`, DOI `10.1007/s11118-025-10244-x`),
reference source `ArxiV-Semihomogeneous_spectra_2022-12-18.tex`.
Every discrepancy below admits a sharp mathematical repair under which all downstream theorems of
the paper hold and are formalized in `Papers/arxiv_2208_00910/`. Concrete counterexamples on
infinite semi-homogeneous trees (`semiHomogeneousTree 2 5`, `semiHomogeneousTree 5 2`,
`semiHomogeneousTree 2 3`) are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2208_00910/Errata.lean`.

### 1. Non-commutativity of `μ_1` and `μ_n` (`L454–457`, `eq:recurrence_for_M1`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:454–457`)**: Writes
  `\mu_1 \mu_n f(v) = \mu_n \mu_1 f(v) = \frac{1}{q_v+1} \mu_{n-1} f(v) + \frac{q_v}{q_v+1} \mu_{n+1} f(v)`
  for all `n ≥ 1`.
- **Issue**: When `n` is even and `q_+ ≠ q_-`, `\mu_1` and `\mu_n` do not commute on non-radial
  functions, and `\mu_1 (\mu_n f)(v)` uses the opposite-parity step `q̃_v = oppDegAt v`, whereas
  `\mu_n (\mu_1 f)(v)` uses `q_v = degAt v`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_recurrence_for_M1`)**: On
  `semiHomogeneousTree 2 5` with `f(w) = 1_{dist(o, w) = 1}`, `\mu_1 (\mu_2 f)(o) = 1/6 ≠ 1/3 = \mu_2 (\mu_1 f)(o)`
  and `\mu_1 (\mu_2 f)(o)` differs from the source RHS `1/3`.
- **Formalization**: Formalized in `laplacianAvg_sphereAvg` (using `oppDegAt v` when `n` is even) and
  `sphereAvg_laplacianAvg` (using `degAt v`) in `RadialWalk.lean`.

---

### 2. Eigenfunction characterization for `K^z` (`L700–704`, `prop:semihomogeneous_K^z_is_not_eigenfunction`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:700–704`)**: Claims that for
  `q_+ ≠ q_-`, `v ↦ K(v, o, ω)^z` is an eigenfunction of `\mu_1` if and only if
  `z ∈ {i k π / ln 𝔮, 1 - i k π / ln 𝔮 : k ∈ ℤ}`.
- **Issue**: Both implications fail when `q_+ ≠ q_-`. At `z = 1/2`, the even and odd multipliers
  coincide at `bandOuter qPlus qMinus` (producing a genuine eigenfunction outside the listed set);
  conversely, at `z = i π / ln 𝔮` (`k = 1`), the dissymmetrization factor produces a sign flip on
  odd vertices, so the even and odd multipliers have opposite signs and `K^z` is not an
  eigenfunction.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_poissonKernelPow_isEigenfunction_iff`)**: On
  `semiHomogeneousTree 2 5`, `K^{1/2}` is a `bandOuter 2 5`-eigenfunction of `\mu_1`, whereas
  `K^{i π / ln 𝔮}` has no eigenvalue.
- **Formalization**: Exact equivalence `poissonKernelPowEvenMult qPlus qMinus z = poissonKernelPowOddMult qPlus qMinus z`
  in `poissonKernelPow_isEigenfunction_iff` and `exists_isEigenfunction_poissonKernelPow_iff` in
  `PoissonKernel.lean` (plus `poissonKernelPow_half_isEigenfunction` and
  `poissonKernelPow_imag_pi_not_isEigenfunction`).

---

### 3. Reversibility weight inversion (`L888–901`, `eq:the_reversibility_weight`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:888–901`)**: Defines
  `m_src(v) = √((q̃_v + 1) / (q_v + 1))` and asserts the odd-distance quotient identity
  `m_src(o) (deg(o)^{-1} / deg(v)^{-1}) = m_src(v)`.
- **Issue**: The ratio inside the square root is inverted. With `m_src`, detailed balance
  `m(o)/deg(o) = m(v)/deg(v)` and `ℓ²(V, m)`-self-adjointness of `\mu_1` both fail, and the
  odd-distance quotient evaluates to `√((q_o + 1)/(q̃_o + 1))^{-1}` instead of `m_src(v)`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_reversibility_weight_source`)**: On
  `semiHomogeneousTree 2 5` with neighbor `v₁` of `o`, `m_src(o)/3 = √2/3 ≠ √(1/2)/6 = m_src(v₁)/6`,
  `⟨\mu_1 δ_o, δ_{v₁}⟩_{m_src} ≠ ⟨δ_o, \mu_1 δ_{v₁}⟩_{m_src}`, and `m_src(o) (6/3) ≠ m_src(v₁)`.
- **Formalization**: `reversibilityWeight h v = √((h.degAt v + 1) / (h.oppDegAt v + 1))`, with detailed
  balance (`reversibilityWeight_detailed_balance`) and `ℓ²` symmetry (`tsum_laplacianCLM_mul_reversibilityWeight`)
  in `RadialWalk.lean`.

---

### 4. Generalized Poisson kernel `γ → 0` even-parity limit (`L1689`, `coro:generalized_semi-homogeneous_Poisson_kernel`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:1689`)**: At even vertices `v`
  with `h(v, o, ω) = 2k`, writes `lim_{γ → 0} K(v, o, ω | γ) = (-1 / min{q_+, q_-})^{-k}` (while
  lines `L1692–1694` use `max`).
- **Issue**: The exponent sign / extremum swaps `min` for `max`: because
  `F^+(γ) F^-(γ) → -1 / max{q_+, q_-}` as `γ → 0` (when `q_+ ≠ q_-`), the limit at even vertices is
  `(-max{q_+, q_-})^k = (-1 / max{q_+, q_-})^{-h(v,o,ω)/2}`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_genPoissonKernel_zero_even_source`)**: On
  `semiHomogeneousTree 2 5` at `v₂ = rayFrom G o ω 2` (`h = 2`), `genPoissonKernel 2 5 G o γ v₂ ω → -5`
  as `γ → 0`, whereas the `min`-formula gives `-2`.
- **Formalization**: `tendsto_genPoissonKernel_zero_even` in `GeneralizedPoissonKernel.lean`.

---

### 5. Reciprocal identity between `K` and `K̃` (`L1710–1720`, `eq:generalized_Poisson_kernel,non-extremal`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:1710–1720`)**: Relates
  `K̃(v, o, ω | γ)` to `𝔮^{h(v, o, ω)} K(v, o, ω | γ)` (with an extra factor for odd `|v|`),
  rather than `K(v, o, ω | γ)^{-1}` (with reciprocal factor on odd `|v|`).
- **Issue**: At `γ = 1`, `K(v, o, ω | 1) = K̃(v, o, ω | 1) = 1` at `v₂` (`h = 2`), whereas
  `𝔮^h K` equals `𝔮^2 = q_+ q_- ≠ 1`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_altGenPoissonKernel_non_extremal_source`)**:
  On `semiHomogeneousTree 2 5` at `γ = 1`, `K̃ = 1` at both `v₂` and `v₁`, whereas the source
  expressions evaluate to `100` and `10`.
- **Formalization**: `altGenPoissonKernel_eq_genPoissonKernel_inv` in `GeneralizedPoissonKernel.lean`.

---

### 6. Signs of `F^±(±a)` at inner band endpoints (`L1902–1904`, `theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:1902–1904`)**: Prints
  `F^-(±a) = F̃^-(±a) = ∓ √((q_+ + 1)/(q_+ (q_- + 1))) sign(q_+ - q_-)` and
  `F^+(±a) = F̃^+(±a) = ∓ √((q_- + 1)/(q_- (q_+ + 1))) sign(q_+ - q_-)` with the same sign on
  both `F^+` and `F^-`.
- **Issue**: Since `𝔮 F^+(±a) F^-(±a) = hitProdB(±a) = -1` (and `F^-(±a)` is negative when
  `q_+ < q_-` and positive when `q_+ > q_-`), `F^+` and `F^-` carry opposite signs:
  `genHitMinus qPlus qMinus (±a) = ± sign(qPlus - qMinus) √((qPlus + 1)/(qPlus (qMinus + 1)))`,
  while `genHitPlus` carries the opposite sign so their product with `𝔮` equals `-1`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_bandInner_genHit_sign_source`)**: On `(2, 5)`
  at `γ = a = bandInner 2 5`, `genHitMinus 2 5 a = -1/2`, whereas the source formula yields `+1/2`
  and gives `𝔮 F^+ F^- = +1 ≠ -1 = hitProdB 2 5 a`.
- **Formalization**: `genHitMinus_bandInner`, `genHitPlus_bandInner`, and `hitProdB_eq_neg_one_iff` in
  `GeneralizedHittingAsymptotics.lean`, and `radialCoeff_eq_of_hitProdB_eq_neg_one` in
  `SphericalFunctions.lean`.

---

### 7. Zero-eigenvalue limit on `V_-` (`L2115`) and `ℓ²` direction (`L2228`, `theo:the_Lp_behavior_of_the_zero-spherical_function`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2115`, `2228`)**: States in
  `theo:the_Lp_behavior_of_the_zero-spherical_function` (`L2115`) that for `q_+ < q_-`, the limit
  `lim_{γ → 0} φ(v, v_0 | γ)` exists only for `v ∈ V_+`, and writes in the proof of
  `theo:boundedness_of_F+(gamma)F-(gamma)` (`L2228`) that `ψ(·, v_0 | 0) ∈ ℓ²(V)` if and only if
  `q_+ > q_-`.
- **Issue**: For each fixed `v`, `γ ↦ φ(v, v_0 | γ)` is a polynomial in `γ` determined by the
  radial recurrence, so `lim_{γ → 0} φ(v, v_0 | γ) = φ(v, v_0 | 0) = 0` exists for all `v ∈ V_-`
  even when `q_+ < q_-` (the `O(1/γ)` poles of the individual `κ` and `κ̃` summands cancel). Along
  `V_+`, `φ(v | 0) = (-1 / q_-)^m` on spheres of size `≈ (q_+ q_-)^m`, so the squared
  `ℓ²`-contribution scales as `(q_+ / q_-)^m` and is summable if and only if `q_+ < q_-`.
- **Counterexamples (`Papers.arxiv_2208_00910.erratum_zero_spherical_limit_odd_vertex`, `Papers.arxiv_2208_00910.erratum_memℓp_two_zero_spherical_direction`)**:
  On `semiHomogeneousTree 2 5` (`2 < 5`), at an odd neighbor `v₁ ∈ V_-`, `φ(v₁, o | γ) → 0` as
  `γ → 0`, and `sphericalFunc h₂₅ 0 ∈ ℓ²`; whereas `sphericalFunc h₅₂ 0 ∉ ℓ²` for
  `semiHomogeneousTree 5 2` (`5 > 2`).
- **Formalization**: `memℓp_two_sphericalFunc_zero_iff` in `RadialWalk.lean` and `tendsto_sphericalFunc_zero`
  in `SphericalLpBehavior.lean`.

---

### 8. Unmodulused spectral inequality (`L2259`, proof of `prop:spectra`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2259`)**: Omits absolute
  values in the spectral ellipse criterion, writing `𝔮^{1 - 2/p} ≤ δ ± √(δ^2 - 1)` when `δ < 0`.
- **Issue**: Since `δ ± √(δ^2 - 1)` can be negative (e.g., `-1` at `γ = bandInner qPlus qMinus`),
  the condition requires the modulus `|δ ± √(δ^2 - 1)| = ‖hitProdB(γ)‖`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_prop_spectra_no_modulus`)**: At `p = 2` and
  `γ = bandInner 2 5`, `δ = -1`, `hitProdB 2 5 a = -1`, and `‖hitProdB 2 5 a‖ = 1 ≥ 1`, whereas
  `1 ≤ -1` is false.
- **Formalization**: `sq_mem_sigmaEllipse_iff_norm_hitProdB` in `GeneralizedHittingAsymptotics.lean`.

---

### 9. Inverted affine map in `eq:sum_of_spectra` (`L2478–2480`) and equal step-2 spectra (`L2776`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2478–2480`, `2776`)**:
  Writes `spec(μ_1^2; ℓ^p(V_±)) = ((q_∓ + 1)/q_∓) spec(μ_2^±; ℓ^p(V_±)) - 1/q_∓` (inverted affine
  map), and later asserts `spec(μ_1^2; ℓ^p(V_+)) = spec(μ_1^2; ℓ^p(V_-))` inside the proof of
  `theo:the_spectrum_of_M1`.
- **Issue**: Since `\mu_1^2|_{V_±} = (1/(q_∓ + 1)) I + (q_∓/(q_∓ + 1)) \mu_2^±`, the forward
  spectral map sends `μ_2^±` spectra `w` to `(1 + q_∓ w)/(q_∓ + 1)` (equivalently `w = ((q_∓ + 1) z - 1)/q_∓`).
  Moreover, `0` lies in `spec(μ_1^2|_{V_+})` when `q_+ < q_-` and `p > p_c` (or `p < p_c'`), where
  it does not lie in `spec(μ_1^2|_{V_-})`.
- **Counterexamples (`erratum_sum_of_spectra_source`, `erratum_spectrum_sq_plus_eq_minus_source`)**:
  On `semiHomogeneousTree 2 5` at `p = 2`, the source affine expression maps spectral points of
  `\mu_2^±` to negative numbers outside `spec(μ_1^2|_{V_±})`, and `0 ∈ spec(μ_1^2|_{V_+}) \ spec(μ_1^2|_{V_-})`.
- **Formalization**: `spectrum_laplacianSqPlusCLM_eq_halved_image`, `spectrum_halvedLaplacianPlusCLM_eq`,
  `spectrum_halvedLaplacianMinusCLM_eq`, `spectrum_laplacianSqPlusCLM_eq`, and
  `spectrum_laplacianSqMinusCLM_eq` in `Spectra.lean`.

---

### 10. Spurious `-1 / q_-` resolvent claim for `D_p` (`L2579–2612`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2579–2612`)**: Claims in
  connection with the `D_p` resolvent representation that `-1 / q_-` does not belong to the
  `ℓ^p`-spectrum of `\mu_2^+`.
- **Issue**: Under the affine equivalence `(1 + q_- (-1/q_-))/(q_- + 1) = 0`, `-1 / q_-`
  corresponds to `0 ∈ spec(μ_1^2|_{V_+})`, so `-1 / q_- ∈ spec(μ_2^+; ℓ^p(V_+))` whenever
  `q_+ < q_-` and `p > pCrit qPlus qMinus` (including `p = 2` for `(2, 5)` and `(2, 3)`).
- **Counterexample (`Papers.arxiv_2208_00910.erratum_D_p_resolvent_source`)**: On both
  `semiHomogeneousTree 2 5` and `semiHomogeneousTree 2 3`, `-1 / q_- ∈ spectrum ℂ (halvedLaplacianPlusCLM h 2)`.
- **Formalization**: `neg_inv_qMinus_mem_spectrum_halvedLaplacianPlusCLM` and `spectrum_halvedLaplacianPlusCLM_eq`
  in `Spectra.lean`.

---

### 11. Spurious `q_-` denominator, semi-axis sign, and axis-label swap for `μ_1^2` (`L2657–2660`, `prop:spectrum_of_M1^2`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2657–2660`)**: Prints a
  spurious factor `q_-` in the denominator of the center and semi-axes of `Σ_p`, swaps the signs
  in the vertical semi-axis `β_p` (making it negative for `p > 2`), swaps horizontal/vertical
  descriptions, and omits the isolated point `{0}` when `q_+ < q_-` and `p` lies outside `[p_*, p^*]`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_spectrum_M1_sq_source`)**: On
  `semiHomogeneousTree 2 5`, at `p = 2` both `7/18` and `0` lie in `spec(μ_1^2|_{V_+})` while the
  source interval lies strictly in `(0, 7/18)`, and at `p = 4` the source semi-axis `β_src < 0`.
- **Formalization**: `sigmaCenter`, `sigmaSemiMajor`, `sigmaSemiMinor`, `sigmaEllipse`, and
  `mem_sigmaEllipse_iff_cartesian` in `GeneralizedHittingAsymptotics.lean`, and
  `spectrum_laplacianSqPlusCLM_eq` / `spectrum_laplacianSqMinusCLM_eq` in `Spectra.lean`.

---

### 12. Dual exponent `ℓ^{p'}` typo, omitted `{0}`, and truncated proposition (`L2759–2761`, `L2872–2873`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2759–2761`, `2872–2873`)**:
  States in `theo:the_spectrum_of_M1` that the spectrum of `\mu_1` on `ℓ^p(V)` is the set of `γ`
  whose spherical function lies in `ℓ^{p'}(V)` (rather than `ℓ^p(V)`), omits `{0}` when
  `q_+ ≠ q_-` and `p ∈ [p_*, p^*]` (for instance `p = 2` on `T_{5, 2}`), and leaves
  `prop:ellipses_and_their_squares` (`L2872–2873`) truncated mid-sentence in the source TeX.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_spectrum_M1_ell_p_prime_source`)**: On
  `semiHomogeneousTree 2 5` at `p = 4` (`p' = 4/3`), `bandOuter 2 5 ∈ spec(μ_1; ℓ^4)` whereas
  `sphericalFunc h₂₅ (bandOuter 2 5) ∉ ℓ^{4/3}`; on `semiHomogeneousTree 5 2` at `p = 2`,
  `0 ∈ spec(μ_1; ℓ^2)` even though `0 ∉ [-b, -a] ∪ [a, b]` and `sphericalFunc h₅₂ 0 ∉ ℓ^q` for
  all `q ≤ 2`.
- **Formalization**: `spectrum_laplacianCLM_eq` in `Spectra.lean` (`S_p = {γ : γ^2 ∈ Σ_p} ∪ {0}` for all
  `1 ≤ p ≤ ∞` when `1 < q_+`, `1 < q_-`, characterized via `ℓ^p` boundedness of `sphericalFunc`
  with `{0}` included).

---

### 13. Ellipse squaring constant and eccentricity computation (`L2878`, `L2887`, proof of `prop:ellipses_and_their_squares`)

- **Source statement (`ArxiV-Semihomogeneous_spectra_2022-12-18.tex:2878`, `2887`)**: Omits the
  factor `/ 2` in `(a^2 - b^2)/2` when expanding `(a cos θ + i b sin θ)^2`, and evaluates
  `α_p^2 - η^2 - β_p^2` as `(q_+ - q_-)^2` instead of `-((q_+ - q_-)^2) / (4 (q_+ + 1)^2 (q_- + 1)^2)`.
- **Counterexample (`Papers.arxiv_2208_00910.erratum_centeredEllipse_sq_and_eccentricity_source`)**:
  At `a = 2, b = 1, θ = 0`, `(2 cos 0 + i sin 0)^2 = 4 ≠ 11/2`; on `(2, 5)` at `p = 2`,
  `α_2^2 - η^2 - β_2^2 = -1/36 ≠ 9 = (2 - 5)^2`.
- **Formalization**: `centeredEllipse_sq_param`, `sigmaSemiMajor_sq_sub_center_sq_sub_minor_sq`,
  `not_exists_centered_ellipse_spectrum_laplacianCLM`, and
  `not_exists_centered_ellipse_punctured_spectrum_laplacianCLM` in `SpectralGeometry.lean`.

## Source & Attribution

- **Title**: *Spherical functions and spectrum of the Laplacian on semi-homogeneous trees*
- **Author(s)**: Enrico Casadio Tarabusi, Massimo A. Picardello
- **Copyright**: Copyright © 2025 Enrico Casadio Tarabusi, Massimo A. Picardello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00910 (`arXiv:2208.00910v2`); DOI: https://doi.org/10.1007/s11118-025-10244-x; Potential Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All compiled definitions, lemmas, propositions, theorems, and corollaries of
  `arXiv:2208.00910v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Formalization notes**: Several typographical and mathematical inaccuracies in `arXiv:2208.00910v2`
  are concretely refuted on genuine infinite semi-homogeneous tree models (`semiHomogeneousTree 2 5`,
  `5 2`, and `2 3`) in [`Papers/arxiv_2208_00910/Errata.lean`](Papers/arxiv_2208_00910/Errata.lean) and documented with
  exact line references and adjusted formulations in [Formalization Notes](#formalization-notes).
  Under the sharp amended formulations, all downstream theorems of the paper are proved cleanly.

## Shared `PaperLib` Carriers

The formalization reuses `Mathlib` (`SimpleGraph`, `lp`, `MeasureTheory`) together with four
paper-independent `PaperLib` carrier modules:

- `PaperLib/Combinatorics/SimpleGraph/SemiHomogeneousTree.lean`: predicate
  `SimpleGraph.IsSemiHomogeneousTree o qPlus qMinus`, parity-alternating degree formulas (`degAt`,
  `oppDegAt`), sphere cardinalities, and concrete infinite models `semiHomogeneousTree qPlus qMinus`.
- `PaperLib/Probability/TreeHeatKernel/SemiHomogeneousBoundary.lean`: geodesic boundary
  `TreeBoundary`, Busemann function `treeBusemann`, cylinder arc sets `treePathArc`, and canonical
  semi-homogeneous harmonic/Markov boundary measure `semiHomogeneousMeasure`.
- `PaperLib/Analysis/Normed/Lp/TreeHaagerup.lean` and
  `PaperLib/Analysis/Normed/Lp/TreeSphereHaagerup.lean`: tree path decomposition and Haagerup
  convolution/operator-norm inequalities on homogeneous spheres.

## Module Map (`Papers/arxiv_2208_00910/`)

- [`Papers/arxiv_2208_00910.lean`](Papers/arxiv_2208_00910/): public root module re-exporting all
  18 submodules.
- [`RadialWalk.lean`](Papers/arxiv_2208_00910/RadialWalk.lean): isotropic Laplacian `laplacianAvg` (`μ_1`), sphere averages
  `sphereAvg` (`μ_n`), `ℓ^p`-bounded continuous linear operators `laplacianCLM` and `sphereAvgCLM`,
  repaired parity-dependent `n`-step recurrences, radial spherical functions `sphericalFunc`,
  critical exponent `pCrit`, repaired reversibility weight `reversibilityWeight`, and bipartite
  block-swap operators `laplacianSqPlusCLM`, `laplacianSqMinusCLM`, `halvedLaplacianPlusCLM`, and
  `halvedLaplacianMinusCLM`.
- [`CombinatorialHitting.lean`](Papers/arxiv_2208_00910/CombinatorialHitting.lean): nearest-neighbor random walk weights,
  first-visit probabilities `hittingProb`, coupled quadratic equations, and transience inequalities.
- [`GeneralizedHitting.lean`](Papers/arxiv_2208_00910/GeneralizedHitting.lean) &
  [`GeneralizedHittingAsymptotics.lean`](Papers/arxiv_2208_00910/GeneralizedHittingAsymptotics.lean): generalized hitting
  functions `genHitPlus` (`F^+`), `genHitMinus` (`F^-`), dual kernels `F̃^±`, product `hitProdB`
  (`𝔅`), cut root `cutRoot`, continuity and asymptotics at `0` and `∞`, Cayley bounds, band
  endpoints `bandInner` (`a`) and `bandOuter` (`b`), parameter `deltaParam`, and spectral ellipse
  `sigmaEllipse` (`Σ_p`).
- [`PoissonKernel.lean`](Papers/arxiv_2208_00910/PoissonKernel.lean) &
  [`GeneralizedPoissonKernel.lean`](Papers/arxiv_2208_00910/GeneralizedPoissonKernel.lean): dissymmetrization factor,
  Poisson transform `poissonTransform`, complex powers `poissonKernelPow` (`K^z`) and exact
  eigenfunction characterization, generalized Poisson kernels `genPoissonKernel` (`K`) and
  `altGenPoissonKernel` (`K̃`), parity/reciprocal formulas, `γ → 0` limits, eigenfunction
  theorems, and boundary integral representation `φ = ∫ K dν_o = ∫ K̃ dν_o`.
- [`EigenvalueMap.lean`](Papers/arxiv_2208_00910/EigenvalueMap.lean) &
  [`SphericalFunctions.lean`](Papers/arxiv_2208_00910/SphericalFunctions.lean): semi-homogeneous eigenvalue map, step-2
  order-4 recurrence, uniqueness, non-degenerate and degenerate closed-form expansions of
  `sphericalFunc` (repaired endpoint signs), and homogeneous reduction.
- [`SphericalLpBehavior.lean`](Papers/arxiv_2208_00910/SphericalLpBehavior.lean): exact `ℓ^p` criteria for
  `sphericalFunc` across `1 ≤ p ≤ ∞` and repaired zero-eigenvalue `ℓ²` characterization.
- [`HaagerupBounds.lean`](Papers/arxiv_2208_00910/HaagerupBounds.lean),
  [`ResolventSeries.lean`](Papers/arxiv_2208_00910/ResolventSeries.lean),
  [`BandSpectrum.lean`](Papers/arxiv_2208_00910/BandSpectrum.lean),
  [`GreenKernelAndSubdivision.lean`](Papers/arxiv_2208_00910/GreenKernelAndSubdivision.lean), &
  [`SpectrumDuality.lean`](Papers/arxiv_2208_00910/SpectrumDuality.lean): semi-homogeneous even-sphere Haagerup bounds,
  explicit geometric resolvent series off `Σ_p ∪ {0}`, `ℓ²` band Weyl sequences, Green kernel
  resolvent and nonvanishing, barycentric subdivision `halvedGraph`, and weighted Hölder duality.
- [`Spectra.lean`](Papers/arxiv_2208_00910/Spectra.lean),
  [`SpectralGeometry.lean`](Papers/arxiv_2208_00910/SpectralGeometry.lean), &
  [`SpectralRadius.lean`](Papers/arxiv_2208_00910/SpectralRadius.lean): exact `ℓ^p`-spectra for `μ_1`, `μ_1^2|_{V_±}`, and
  `μ_2^±` across `1 ≤ p ≤ ∞`, connectedness phase transition at `p_*` and `p^*`, non-ellipticity
  of `spec(μ_1; ℓ^p)`, exact `ℓ^p`-spectral radius formula `spectralRadiusVal` with monotonicity and
  `p → ∞` limit `1`, and joint non-vacuity witnesses on `semiHomogeneousTree 2 5`, `5 2`, `3 3`.
- [`Errata.lean`](Papers/arxiv_2208_00910/Errata.lean) & [Formalization Notes](#formalization-notes): machine-checked counterexamples on
  genuine semi-homogeneous tree models and collegial formalization notes.
