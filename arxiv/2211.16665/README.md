# Formalization of *3D fictitious wave domain CSEM inversion by adjoint source estimation*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pengliang Yang, *"3D fictitious wave domain CSEM inversion by adjoint source estimation"* (`arXiv:2211.16665`, published in *Computers & Geosciences* **180**, 2023, 105441).

## Formalization Notes

The following eight mathematical discrepancies were identified in `CSEM_inversion.tex` (`arXiv:2211.16665`) during formalization. Each entry records the exact location in the source TeX, a disproving counterexample formalized in Lean 4, and the amended statement proved in `namespace Papers.arxiv_2211_16665`.

1. **Entrywise reciprocal vs. matrix inverse for anisotropic resistivity (Section 2, line 87)**
   - **Source statement**: After introducing the general $3 \times 3$ conductivity tensor $\sigma = (\sigma_{ij})$ and resistivity tensor $\rho = (\rho_{ij}) = \sigma^{-1}$, line 87 writes $\rho_{ij} = 1/\sigma_{ij}$.
   - **Mathematical issue**: For non-diagonal invertible $3 \times 3$ matrices, the matrix inverse $\sigma^{-1}$ does not equal the entrywise reciprocal $(1/\sigma_{ij})$ (and entrywise reciprocals are undefined when off-diagonal entries vanish).
   - **Formalized counterexample & repair**: Disproved on an explicit symmetric positive-definite $3 \times 3$ matrix in `erratum_entrywise_resistivity_ne_inv` ([`MaxwellFictitiousWave.lean`](Papers/arxiv_2211_16665/MaxwellFictitiousWave.lean)); the exact matrix inverse relation $\rho \sigma = I_3$ is formalized in `resistivityTensor_mul_self`.

2. **Swapped vertical and horizontal VTI resistivity subscripts (Section 4.2, line 499)**
   - **Source statement**: For a vertical transverse isotropic (VTI) medium with $\sigma = \mathrm{diag}(\sigma_h, \sigma_h, \sigma_v)$, line 499 writes $\rho_v = 1/\sigma_h$ and $\rho_h = 1/\sigma_v$.
   - **Mathematical issue**: Inverting $\mathrm{diag}(\sigma_h, \sigma_h, \sigma_v)$ gives $\rho = \mathrm{diag}(1/\sigma_h, 1/\sigma_h, 1/\sigma_v)$, so $\rho_h = 1/\sigma_h$ and $\rho_v = 1/\sigma_v$; the source swaps the $h$ and $v$ subscripts.
   - **Formalized counterexample & repair**: Disproved for distinct positive $(\sigma_h, \sigma_v)$ in `erratum_vti_resistivity_subscript_swap` ([`MaxwellFictitiousWave.lean`](Papers/arxiv_2211_16665/MaxwellFictitiousWave.lean)); the exact inverse identity $\rho = \mathrm{diag}(1/\sigma_h, 1/\sigma_h, 1/\sigma_v)$ is proved in `vti_resistivityTensor`.

3. **Real transpose instead of conjugate transpose in complex frequency-domain adjoint source (Section 3.1, Eq. (11), line 189)**
   - **Source statement**: For the real-valued misfit $\phi = \frac{1}{2}\|W(d_{\mathrm{obs}} - R u)\|_2^2$ with complex receiver restriction $R$ and complex weighting $W$, Eq. (11) writes the adjoint source as $R^{\mathrm{T}} W^{\mathrm{T}} W (d_{\mathrm{obs}} - R u)$ using the real transpose $(\cdot)^{\mathrm{T}}$ rather than the Hermitian conjugate transpose $(\cdot)^\dagger$.
   - **Mathematical issue**: Differentiating $\frac{1}{2}\langle W(d_{\mathrm{obs}} - R u), W(d_{\mathrm{obs}} - R u)\rangle_{\mathbb{C}}$ with respect to $u$ yields $-R^\dagger W^\dagger W(d_{\mathrm{obs}} - R u)$; using $R^{\mathrm{T}} W^{\mathrm{T}}$ fails whenever $R$ or $W$ has non-real entries.
   - **Formalized counterexample & repair**: Disproved on complex matrices in `erratum_adj0_complex_transpose_ne_conjTranspose` ([`AdjointSensitivity.lean`](Papers/arxiv_2211_16665/AdjointSensitivity.lean)); the repaired complex adjoint sensitivity formula is proved in `hasFDerivAt_dataMisfit_adjointState`.

4. **Swapped field indices in anisotropic conductivity gradient (Section 3.1, Eq. (13), line 206)**
   - **Source statement**: For a perturbation $\delta\sigma_{ij}$ in entry $(i, j)$ of the conductivity tensor, Eq. (13) writes $\frac{\partial \phi}{\partial \sigma_{ij}} = -\Re \sum_{s, \omega} \bar{\underline{E}}_j E_i$.
   - **Mathematical issue**: Because $(\delta\sigma \cdot E)_i = \delta\sigma_{ij} E_j$, pairing $\underline{E}$ against $\delta\sigma \cdot E$ produces $\bar{\underline{E}}_i E_j$, not $\bar{\underline{E}}_j E_i$.
   - **Formalized counterexample & repair**: Disproved for asymmetric field components in `erratum_gradsigmaij_index_swap` ([`AdjointSensitivity.lean`](Papers/arxiv_2211_16665/AdjointSensitivity.lean)); the repaired gradient formula $-\Re \sum_{s, \omega} \bar{\underline{E}}_i E_j$ is proved in `hasDerivAt_dataMisfit_sigmaEntry`.

5. **Swapped electric and magnetic data residuals in adjoint Maxwell system (Section 3.2, Eq. (17), lines 231–236)**
   - **Source statement**: In the adjoint Maxwell equations (Eq. (17)), the electric data residual $\overline{\delta d_E}$ is placed on the right-hand side of Faraday's law ($\nabla \times \overline{\underline{E}}' + \mu\sqrt{-\mathrm{i}2\omega\omega_0}\,\overline{\underline{H}}'$, corresponding to $\nabla \times \overline{\underline{E}} - \mathrm{i}\omega\mu\overline{\underline{H}}$) and the scaled magnetic data residual $\sqrt{-\mathrm{i}\omega/(2\omega_0)}\,\overline{\delta d_H}$ is placed on the right-hand side of Ampère's law ($\nabla \times \overline{\underline{H}}' - \sqrt{-\mathrm{i}2\omega\omega_0}\,\varepsilon\overline{\underline{E}}$, corresponding to $\nabla \times \overline{\underline{H}} - \sigma\overline{\underline{E}}$).
   - **Mathematical issue**: Since $\mathbf{A}^{\mathrm{T}}(m) = \mathbf{A}(m)$ has Ampère's law ($\nabla \times \overline{\underline{H}} - \sigma\overline{\underline{E}}$) in the first block row and Faraday's law ($\nabla \times \overline{\underline{E}} - \mathrm{i}\omega\mu\overline{\underline{H}}$) in the second block row, the conjugated adjoint system $\mathbf{A}(m)\bar{\mathbf{v}} = (\overline{\delta d_E}, \overline{\delta d_H})^{\mathrm{T}}$ pairs $\overline{\delta d_E}$ (scaled by $\sqrt{-\mathrm{i}\omega/(2\omega_0)}$ in the fictitious wave domain) with Ampère's law and $\overline{\delta d_H}$ with Faraday's law.
   - **Formalized counterexample & repair**: Disproved in `erratum_adj2_residual_swap` ([`AdjointSensitivity.lean`](Papers/arxiv_2211_16665/AdjointSensitivity.lean)); the repaired adjoint Maxwell system is formalized in `SatisfiesAdjointMaxwellConj` and `satisfiesAdjointMaxwellConj_iff_satisfiesAdjointMittet`.

6. **Tikhonov-regularized normal inverse labeled as Moore–Penrose pseudoinverse (Section 3.3, Eq. (22), lines 289–290)**
   - **Source statement**: Eq. (22) (line 290) defines $B^+ := (B^{\mathrm{T}} B + \gamma I)^{-1} B^{\mathrm{T}}$ with damping parameter $\gamma > 0$ as the Moore–Penrose pseudoinverse of $B$.
   - **Mathematical issue**: For $\gamma > 0$ and $B \ne 0$, $(B^{\mathrm{T}} B + \gamma I)^{-1} B^{\mathrm{T}}$ is the Tikhonov-regularized normal inverse and differs strictly from the true Moore–Penrose pseudoinverse $B^+ = \lim_{\gamma \to 0^+} (B^{\mathrm{T}} B + \gamma I)^{-1} B^{\mathrm{T}}$.
   - **Formalized counterexample & repair**: Disproved for $\gamma > 0$ in `erratum_mpinv_damped_ne_pinv` ([`AdjointSourceInversion.lean`](Papers/arxiv_2211_16665/AdjointSourceInversion.lean)); convergence to the true pseudoinverse as $\gamma \to 0^+$ is proved in `tendsto_dampedNormalInverse_mulVec_pinv`.

7. **Omitted regularization weight $\beta$ in total objective gradient (Section 3.5, line 382)**
   - **Source statement**: After defining the total regularized objective $\phi(m) = \phi_d(m) + \beta \phi_m(m)$ on line 378, line 382 writes the gradient as $\frac{\partial \phi}{\partial m} = \frac{\partial \phi_d}{\partial m} + \frac{\partial \phi_m}{\partial m}$, omitting the scalar factor $\beta$.
   - **Mathematical issue**: By linearity of differentiation, $\nabla \phi(m) = \nabla \phi_d(m) + \beta \nabla \phi_m(m)$.
   - **Formalized counterexample & repair**: Disproved when $\beta \ne 1$ and $\nabla \phi_m(m) \ne 0$ in `erratum_total_gradient_missing_beta` ([`RegularizedInversionAlgorithm.lean`](Papers/arxiv_2211_16665/RegularizedInversionAlgorithm.lean)); the repaired gradient formula is proved in `hasFDerivAt_totalObjective`.

8. **Swapped field indices in Appendix A time-domain conductivity chain rule (Appendix A, Eq. (A.11), line 678)**
   - **Source statement**: Using $\epsilon = \sigma / (2\omega_0)$ and $\frac{\partial \mathcal{L}}{\partial \epsilon} = -\sum_s \int_0^{T_{\max}} \mathrm{d}t'\, \underline{E}' \cdot \partial_t E'$, Eq. (A.11) (line 678) writes $\frac{\partial \mathcal{L}}{\partial \sigma_{ij}} = -\sum_s \frac{1}{2\omega_0}\int_0^{T_{\max}} \mathrm{d}t'\, \underline{E}'_j \cdot \partial_t E'_i$.
   - **Mathematical issue**: As in Note 4, perturbing $\sigma_{ij}$ multiplies $\partial_t E'_j$ by $\underline{E}'_i$, giving $-\frac{1}{2\omega_0}\sum_s \int_0^{T_{\max}} \mathrm{d}t'\, \underline{E}'_i \partial_t E'_j$ rather than $\underline{E}'_j \partial_t E'_i$.
   - **Formalized counterexample & repair**: Disproved on a 3D space-time configuration in `erratum_chainrule_index_swap` ([`TimeDomainChainRule.lean`](Papers/arxiv_2211_16665/TimeDomainChainRule.lean)); the repaired chain-rule sensitivity is proved on the Lagrangian in `hasDerivAt_timeDomainLagrangian_sigmaEntry` and on the data misfit along forward state curves in `hasDerivAt_timeDomainDataMisfit_sigmaEntry` ([`TimeDomainEnvelope.lean`](Papers/arxiv_2211_16665/TimeDomainEnvelope.lean)).

## Source & Attribution

- **Title**: *3D fictitious wave domain CSEM inversion by adjoint source estimation*
- **Author(s)**: Pengliang Yang
- **Copyright**: Copyright © 2022 Pengliang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16665 (`arXiv:2211.16665v4`); DOI: https://doi.org/10.1016/j.cageo.2023.105441; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and corollaries are formalized in Lean 4 inside `namespace Papers.arxiv_2211_16665` on canonical `Mathlib` and `PaperLib.Analysis.Electromagnetism` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or `sorry` placeholders.

The formalization covers all analytical derivations, variational equations, linear/nonlinear optimization algorithms, and Appendix A proofs in `CSEM_inversion.tex` (Sections 1–4 and Appendix A). Synthetic numerical inversion illustrations (Figures 1–18, including the numerical examples in Section 4) are simulation plots rather than mathematical claims and are outside the formal theorem scope.

## Module Map

- [`Papers/arxiv_2211_16665.lean`](Papers/arxiv_2211_16665/): Root umbrella re-exporting all modules below.
- [`MaxwellFictitiousWave.lean`](Papers/arxiv_2211_16665/MaxwellFictitiousWave.lean): Diffusive 3D Maxwell equations, anisotropic/VTI/isotropic conductivity and resistivity tensors, Mittet's fictitious wave transformation ($\epsilon = \sigma / (2\omega_0)$, $\omega' = \sqrt{\omega \omega_0}(1+\mathrm{i})$), fictitious-wave DTFT equivalence, and exponential damping at $t \to \infty$ (Section 2; and VTI resistivity from Section 4.2).
- [`AdjointSensitivity.lean`](Papers/arxiv_2211_16665/AdjointSensitivity.lean): Frequency-domain data misfit, Fréchet sensitivity via implicit differentiation, Maxwell differential block symmetry/Hermitian adjointness, Dirac point-receiver evaluation, Mittet-rescaled adjoint Maxwell equations, and repaired anisotropic/VTI/isotropic conductivity gradients (Sections 3.1–3.2).
- [`AdjointSourceInversion.lean`](Papers/arxiv_2211_16665/AdjointSourceInversion.lean): Adjoint source estimation via damped DTFT matrix inversion, Tikhonov quadratic normal equations, unique minimizer via strong convexity, CGNR augmented least squares, damped Moore–Penrose pseudoinverse convergence, Green's-function adjoint superposition, DFT vs. damped mode non-orthogonality, and non-integrability of undamped inverse DTFT (Sections 3.2–3.4).
- [`RegularizedInversionAlgorithm.lean`](Papers/arxiv_2211_16665/RegularizedInversionAlgorithm.lean): Anisotropic 3D model smoothness regularization, total objective gradient with regularization weight $\beta$, Armijo line search descent, two-loop L-BFGS direction and gradient-restart descent, logarithmic resistivity parameterization, and projected box constraints (Section 3.5 & Section 4).
- [`TimeDomainLagrangian.lean`](Papers/arxiv_2211_16665/TimeDomainLagrangian.lean): Square-root Mittet reciprocal identity, mollified box spatial sensor operator and exact $L^2$-adjoint, 3D box and space-time fundamental lemmas of the calculus of variations, and the space-frequency-time Lagrangian functional (Appendix A setup).
- [`TimeDomainAdjoint.lean`](Papers/arxiv_2211_16665/TimeDomainAdjoint.lean): First variations of the space-frequency-time Lagrangian with respect to frequency-domain multipliers $(\lambda_1, \lambda_2)$, time-domain multipliers $(\underline{H}', \underline{E}')$, and frequency-domain fields $(E, H)$ (Appendix A).
- [`TimeDomainSensitivity.lean`](Papers/arxiv_2211_16665/TimeDomainSensitivity.lean): Space-time DTFT kernel representation, space-time integration by parts for 3D curl and symmetric temporal operators, and first variations of the Lagrangian with respect to time-domain fields $(E', H')$ recovering the time-domain adjoint Maxwell equations (Appendix A).
- [`TimeDomainChainRule.lean`](Papers/arxiv_2211_16665/TimeDomainChainRule.lean): Square-root form of the second time-domain adjoint Maxwell equation, directional permittivity sensitivity, repaired $(i, j)$ conductivity chain-rule sensitivity on the Lagrangian, and non-vacuous 3D saddle-point witness (Appendix A).
- [`TimeDomainEnvelope.lean`](Papers/arxiv_2211_16665/TimeDomainEnvelope.lean): Pure multi-source multi-frequency data misfit functional, equality with the constrained Lagrangian along forward state solutions, and saddle-point envelope theorem along differentiable forward state curves for permittivity and conductivity perturbations (Appendix A).
- [`TimeDomainEnvelopeWitness.lean`](Papers/arxiv_2211_16665/TimeDomainEnvelopeWitness.lean): Non-vacuous 3D space-frequency-time curve of perturbed Maxwell forward states verifying positive $(1, 0)$ conductivity sensitivity in the Appendix A envelope theorem (Appendix A).
