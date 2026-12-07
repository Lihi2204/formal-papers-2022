# Spatially Quasi-Periodic Bifurcations from Periodic Traveling Water Waves (`arXiv:2208.05954v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spatially quasi-periodic bifurcations from periodic traveling water waves and a method for detecting bifurcations using signed singular values*
- **Author(s)**: Jon Wilkening, Xinyu Zhao
- **Copyright**: Copyright © 2022 Jon Wilkening, Xinyu Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05954 (`arXiv:2208.05954v2`); DOI: https://doi.org/10.1016/j.jcp.2023.111954; arXiv physics.flu-dyn (2022, revised 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework, theorems, proofs, and analytical remarks from
Jon Wilkening and Xinyu Zhao, *"Spatially quasi-periodic bifurcations from periodic traveling water
waves and a method for detecting bifurcations using signed singular values"* (`arXiv:2208.05954v2`,
compiled from `bifurcation.tex`) inside
`namespace Papers.arxiv_2208_05954`. Every formalized result is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2208_05954.lean`](Papers/arxiv_2208_05954/):
  top-level module re-exporting all 15 formalization leaves.
- [`TorusFourier.lean`](Papers/arxiv_2208_05954/TorusFourier.lean):
  2D torus `AddCircle (2 * π) × AddCircle (2 * π)` geometry, normalized Haar measure, smooth
  Fourier multiplier calculus, directional derivative `∂_α`, quasi-periodic Hilbert transform `H`,
  characteristic-line extraction, and zero-mean projections (Section 2.1).
- [`WaterWaveEquations.lean`](Papers/arxiv_2208_05954/WaterWaveEquations.lean):
  conformal-mapping surface arclength `J`, curvature `κ`, Bernoulli residual `ℛ`, least-squares
  functional `ℱ`, reality/evenness Fourier characterizations, reflection and shift symmetries, and
  physical zero-mean post-processing (Sections 2.1–2.2).
- [`DiscreteFourierAndModes.lean`](Papers/arxiv_2208_05954/DiscreteFourierAndModes.lean):
  2D DFT, Poisson summation aliasing, independent Fourier mode counts, periodic wave-height formulas,
  capillary-gravity dispersion relation, pure-gravity wavenumber uniqueness, critical surface
  tensions, Chebyshev evaluation at zero for bivariate interpolants, irrational resonant-line
  uniqueness, torus-recurrence record minima for `e₁(Q)` and `e₂(Q)` on `1 ≤ Q ≤ 50`, and wrapped
  plotting coordinates modulo `17 * π / 9` (Sections 1, 2.2, 4).
- [`VariationalDerivatives.lean`](Papers/arxiv_2208_05954/VariationalDerivatives.lean):
  Fréchet/variational derivatives of `J`, `κ`, and `ℛ` via `HasDerivAt`, constant-mode kernel
  property, zero-amplitude linearization, and an explicit smooth non-vacuity wave profile
  (Sections 2.2 and 3.1).
- [`AnalyticTorusSpace.lean`](Papers/arxiv_2208_05954/AnalyticTorusSpace.lean):
  strip-analytic Hilbert space `𝒱_σ` (`AnalyticTorusFn σ`) backed by `lp (ℤ × ℤ) 2`, strip
  holomorphic extension, orthogonal slice subspaces, trigonometric basis `(φ_l, ψ_l)`, bounded
  multiplier operators, and the repaired Appendix B derivative-symbol norm bound with its
  explicit counterexample (`erratum_appendixB_derivative_bound_counterexample`) (Section 3,
  Appendix B).
- [`BoundedLinearization.lean`](Papers/arxiv_2208_05954/BoundedLinearization.lean):
  Young's inequality for slice multiplication (`mulPeriodicCLM`), strip holomorphicity and
  exponential decay of periodic linearization coefficients, boundedness of `D_q ℛ[q^per]`
  (`thm_bdd_linResidual`), and an explicit non-vacuity witness (`thm_bdd_nonvacuity_witness`)
  (Section 3.1, Appendix B).
- [`BlochBifurcation.lean`](Papers/arxiv_2208_05954/BlochBifurcation.lean):
  reflection/conjugation involutions on `𝒱_σ`, Bloch-Fourier plane-wave factorization, shifted
  integral formula, real/even symmetries of Bloch coefficients, and frequency rescaling `k ↦ k l₀`
  (Section 3.1).
- [`TrigonometricSubspaces.lean`](Papers/arxiv_2208_05954/TrigonometricSubspaces.lean):
  orthogonal subspace decompositions `𝒱_σ = 𝒳_σ^const ⊕ 𝒳_σ ⊕ 𝒴_σ`, Hilbert-space action on
  `φ_l` and `ψ_l`, block-diagonal invariance, and periodic/quasi-periodic kernel splitting on `𝒳_σ`
  (Section 3.1).
- [`SignedSvdMethod.lean`](Papers/arxiv_2208_05954/SignedSvdMethod.lean):
  signed smallest singular value test function `χ(A) = sgn(det A) σ_min(A)`, full-SVD determinant
  and null-vector identities on canonical `Matrix.IsUnitaryFullSVD`, smooth sign transfer across
  simple zero crossings, the unit-determinant `badDetBidiag` counterexample, Householder
  bidiagonalization and Givens bulge-chasing determinant-sign identities, and Weyl singular-value
  perturbation bounds for floating-point stability (Sections 3.2–3.3, Appendix A).
- [`QuasiPeriodicBifurcation.lean`](Papers/arxiv_2208_05954/QuasiPeriodicBifurcation.lean):
  `(2N + 1) × (2N + 1)` Galerkin matrix `𝒥^qua` in zigzag mode order, null-vector Fourier
  reconstruction and continuation mode table, optimal `L²(𝕋²)` branch-direction scaling,
  zero-amplitude diagonalization, cutoff sign stabilization, and exact classification of the four
  critical surface tensions at `k = 1 / √2` (Sections 3.2 and 4).
- [`SimpleBifurcationKernel.lean`](Papers/arxiv_2208_05954/SimpleBifurcationKernel.lean):
  orthogonal slice projections, Hilbert-space infinite direct-sum convergence, block commutation and
  slice-by-slice kernel equivalence, simple bifurcation kernel reduction to a unique active slice
  `l₀ ≥ 1`, compression `l₀ ↦ 1`, and vanishing of the periodic mixing coefficient `C = 0` under
  half-period `α₂ + π` branch symmetry (Sections 3.1 and 4).
- [`SmoothTorusBridge.lean`](Papers/arxiv_2208_05954/SmoothTorusBridge.lean):
  pointwise and Fourier-coefficient bridge identifying the bounded strip-analytic operator
  `linResidualCLM` on `AnalyticTorusFn` with the smooth variational residual `linResidualOp` on
  `Torus2` (Sections 2.1–2.2, 3.1).
- [`GraphFormulation.lean`](Papers/arxiv_2208_05954/GraphFormulation.lean):
  conformal-to-graph transformation `Φ(α) = α + k⃗ ξ(α)` and exact inverse `Ψ(x) = x + k⃗ 𝒜(x)`,
  unique solvability of `𝒜(x) + ξ(x + k⃗ 𝒜(x)) = 0` under `∂_α ξ > -1`, graph wave profile
  `η^phys`, 1D identity `η̃(α) = η̃^phys(ξ̃(α))`, physical-space curvature identity
  `κ^phys(x, kx) = (η̃^phys)''(x) / [1 + ((η̃^phys)'(x))²]^{3/2}`, and an explicit smooth
  non-vacuity witness (Section 4.1, `arXiv:2208.05954v2`).
- [`NonFredholmCodim.lean`](Papers/arxiv_2208_05954/NonFredholmCodim.lean):
  `σ = 0` Hilbert norm and exponential Fourier decay characterization (`def:V:sig`), infinite
  algebraic codimension of the strip-restriction embedding `𝒱_{ρ'} ↪ 𝒱_ρ` (`ρ < ρ'`), factorization
  of `D_q ℛ[q^per]` through `𝒱_{ρ'}`, and infinite algebraic codimension / non-Fredholmness of
  `D_q ℛ[q^per] : (𝒱_{σ₁}, ℂ, ℂ) → 𝒱_ρ` (`rmk:crandall`, Section 3.1, `arXiv:2208.05954v2`).
- [`RescaledGalerkinMatrix.lean`](Papers/arxiv_2208_05954/RescaledGalerkinMatrix.lean):
  orthonormal basis `{2^{-1/2} e^{-σ(|l₁|+1)} φ_{l₁,1}}` on `𝒳_σ^(1)`, exact orthonormal-basis
  inner-product representation of `D_q ℛ[q^per]`, diagonal rescaling of `𝒥^qua`, null-vector
  correspondence `v_j ↦ C e^{σ₁ |j|} v_j`, determinant-sign invariance, high-frequency compression,
  and `(σ₁, ρ) → (0, 0)` limit (`rmk:J:unweighted`, Section 3.2, `arXiv:2208.05954v2`).

## Formalization Notes

- **Unsquared constant $B^2$ in the Appendix B symbol norm estimate (`bifurcation.tex:3768-3777`, `arXiv:2208.05954v2`)**:
  In Appendix B (`\label{sec:proof}`, `bifurcation.tex` lines 3768–3777), while bounding
  $H\partial_\alpha : \mathcal{V}_{\sigma_1} \to \mathcal{V}_\rho$ for $\sigma_1 > \rho > 0$, the
  printed proof writes
  $\|H\partial_\alpha \dot{\eta}\|_{\mathcal{V}_\rho}^2 \le B^2 \|\dot{\eta}\|_{\mathcal{V}_{\sigma_1}}^2$
  with $B^2 = \max(1, k) \max_{x \ge 0} x e^{-(\sigma_1 - \rho)x} = \max(1, k) / [e(\sigma_1 - \rho)]$
  on lines 3776–3777. Because each summand squares the factor
  $|l_1 + k l_2| e^{-(\sigma_1 - \rho)(|l_1| + |l_2|)}$, the unsquared expression bounds the
  operator norm $B$, whereas the squared-norm inequality requires
  $B^2 = \max(1, |k|)^2 / [e^2(\sigma_1 - \rho)^2]$. The qualitative boundedness conclusion (Theorem
  3.2 and the restated Appendix B theorem) is unaffected. In Lean,
  `Papers.arxiv_2208_05954.erratum_appendixB_derivative_bound_counterexample` refutes the
  unsquared expression at $k = 1/\sqrt{2}$, $\sigma_1 = 1/10$, $\rho = 1/20$, and
  $\dot{\eta} = \varphi_{20, 0} \in \mathcal{V}_{\sigma_1}^{\mathrm{per}}$ (yielding
  $800 e^2 > 40 e^3$), while `Papers.arxiv_2208_05954.norm_sq_hilbertDirDerivCLM_le` proves the
  repaired squared-norm bound used by `Papers.arxiv_2208_05954.appendixB_linResidual_bounded` and
  `Papers.arxiv_2208_05954.thm_bdd_linResidual`.
- **Best rational approximation record minima for $e_2(Q) = e_1(Q)/Q$ (`bifurcation.tex:2941-2943`, `arXiv:2208.05954v2`)**:
  In Section 4 (`bifurcation.tex` lines 2941–2943, where `v2` renamed `v1`'s $(e(Q), e_1(Q))$ to
  $(e_1(Q), e_2(Q))$), minimizing $e_2(Q) = |P/Q - k|$ over $1 \le Q \le 50$ for $k = 1/\sqrt{2}$
  adds $1/2$ and $7/10$ to $\{1/1, 2/3, 5/7, 12/17, 29/41\}$. As reduced fractions, this corresponds
  to strict record improvements $e_2(Q) < e_2(q)$ for $1 \le q < Q$
  ($Q \in \{1, 2, 3, 7, 10, 17, 41\}$, formalized in
  `Papers.arxiv_2208_05954.torusApproxErr_div_inv_sqrt_two_record_minima_iff`); non-strict
  $e_2(Q) \le e_2(q)$ for $1 \le q \le Q$ additionally admits the unreduced multiples $Q = 6$
  ($4/6 = 2/3$) and $Q = 34$ ($24/34 = 12/17$), formalized in
  `Papers.arxiv_2208_05954.torusApproxErr_div_inv_sqrt_two_weak_minima_iff`.
- **Boundary case $\sigma = 0$ in Definition 3.1 (`def:V:sig`, `bifurcation.tex:1203-1212`, `arXiv:2208.05954v2`)**:
  In `v2`, Definition 3.1 widens the parameter range from $\sigma > 0$ to $\sigma \ge 0$ while
  describing $\mathcal{V}_\sigma$ as the Hilbert space of real-analytic torus functions of finite
  norm. At $\sigma = 0$, the complete Hilbert space `AnalyticTorusFn 0` (isomorphic to
  $\ell^2(\mathbb{Z}^2) \cong L^2(\mathbb{T}^2)$) contains elements whose Fourier coefficients do
  not decay exponentially (`Papers.arxiv_2208_05954.exists_not_expDecay_mem_analyticTorusFn_zero`).
- **Uniform scalar factor $e^{\rho - \sigma}$ in orthonormal-basis rescaling (`rmk:J:unweighted`, `bifurcation.tex:2096-2104`, `arXiv:2208.05954v2`)**:
  In Remark `rmk:J:unweighted`, computing the matrix entries of $D_q\mathcal{R}[q^{\mathrm{per}}]$
  in the stated orthonormal bases $\{2^{-1/2} e^{-\sigma(|l_1|+1)}\varphi_{l_1,1}\}$ and
  $\{2^{-1/2} e^{-\rho(|j_1|+1)}\varphi_{j_1,1}\}$ multiplies entry $\hat{u}^{(l_1,1)}_{j_1}$ by
  $e^{\rho - \sigma} e^{-\sigma|l_1|} e^{\rho|j_1|}$ rather than $e^{-\sigma|l_1|} e^{\rho|j_1|}$
  (`Papers.arxiv_2208_05954.inner_orthonormalVarphiSlice_linResidualCLM`,
  `Papers.arxiv_2208_05954.onb_matrix_entry_eq_exp_sub_mul_rescaled`). Because $e^{\rho - \sigma} > 0$
  is a uniform positive scalar prefactor across the entire matrix, kernels, bifurcation points,
  null-vector rescalings, and determinant signs are identical
  (`Papers.arxiv_2208_05954.rescaledQuasiBifMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2208_05954.sign_det_exp_smul_rescaledQuasiBifMatrix`).

## Verification & Scope Notes

- All theorems, lemmas, definitions, and algebraic/analytic remarks in
  `bifurcation.tex` (`arXiv:2208.05954v2`) are formalized and
  verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation runs, timings, convergence plots, and floating-point IEEE-754 hardware
  experiments in Sections 2.2 and 4 (`quasiSVDbif`, `gravMainBranch`, `gravBifSoln`,
  `fourierBig3`, `bifur_overturn`, `torusKappa`, `type1and2ai`, timing/step-size data) are
  computational experiments outside the scope of theorem proving; their underlying analytical
  operators, Galerkin Jacobian formulas, signed-SVD detection criteria, continuation mode formulas,
  torus-recurrence estimates, conformal-to-graph transformation, and Weyl perturbation bounds are
  formalized.
