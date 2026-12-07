# Generalised Solutions to Linear and Non-Linear Schrödinger-Type Equations with Point Defect: Colombeau and Non-Colombeau Regimes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2209.07207v2` (published in *Expositiones Mathematicae*, 2024,
DOI `10.1016/j.exmath.2023.125533`) by N. Dugandžija, A. Michelangeli, and I. Vojnović. All
definitions, propositions, theorems, remarks, and appendices of the paper are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records minor typographical and sign/phase normalization discrepancies encountered while
formalizing `arXiv:2209.07207v2` in Lean 4, together with the corresponding public witness theorems
in `Papers/arxiv_2209_07207/ResonanceWitness.lean`. None of these items affect the main theorems of
the paper.

### 1. Bound-State Normalization Prefactor in Appendix B (`main.tex`, line 1380)

In Appendix B (`main.tex`, line 1380), the unique negative-energy
eigenfunction of `-\Delta_\alpha` for `\alpha < 0` with eigenvalue `E_\alpha = -(4\pi\alpha)^2` is
printed with prefactor `\sqrt{-2|\alpha|}`:

```tex
\Psi_\alpha(x) := \sqrt{-2|\alpha|} \, \frac{e^{-4\pi|\alpha||x|}}{|x|}
```

For `\alpha < 0`, one has `-2|\alpha| < 0` whereas `-2\alpha = 2|\alpha| > 0`, and
`\int_{\mathbb{R}^3} |e^{-4\pi|\alpha||x|} / |x||^2 \, \mathrm{d}x = (2|\alpha|)^{-1}`. Thus the
unit-norm `L^2(\mathbb{R}^3)` prefactor is `\sqrt{-2\alpha} = \sqrt{2|\alpha|}`.

- **Formalized eigenfunction and eigenvalue theorem**:
  `Papers.arxiv_2209_07207.pointInteractionBoundState` and
  `Papers.arxiv_2209_07207.pointInteractionOp_pointInteractionBoundState` (`PointInteraction.lean`).
- **Discrepancy witness**:
  `Papers.arxiv_2209_07207.errata_appB_boundState_radicand_neg` (`ResonanceWitness.lean`).

### 2. Sign in Equation (2.14) (`main.tex`, lines 301–303)

In Section 2 (`main.tex`, lines 293–295 and 301–303), `\psi` is defined for a zero-energy resonance
eigenfunction `u(-\Delta)^{-1}v \phi = -\phi` by

```tex
\psi := (-\Delta)^{-1} v \phi.
```

Since `V = u v`, multiplying `(u(-\Delta)^{-1}v)\phi = -\phi` by `v` gives
`V \psi = v (u(-\Delta)^{-1}v \phi) = -v \phi` almost everywhere, so
`\int_{\mathbb{R}^3} V(x)\psi(x)\,\mathrm{d}x = -\int_{\mathbb{R}^3} v(x)\phi(x)\,\mathrm{d}x`,
rather than the equality without minus sign printed in Equation (2.14)
(`\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x = \int_{\mathbb{R}^3} V\psi\,\mathrm{d}x \neq 0`). All
downstream formulas in the paper (including `\alpha = -\eta'(0) / |\int V\psi|^2` in
Eq. (2.18) and Eq. (3.2) and the non-vanishing characterization
`\psi \notin L^2 \Leftrightarrow \int V\psi \neq 0`) depend only on `|\int_{\mathbb{R}^3} V\psi\,\mathrm{d}x|^2`
or `\int_{\mathbb{R}^3} V\psi\,\mathrm{d}x \neq 0` and are unaffected.

- **Formalized identity and witness**:
  `Papers.arxiv_2209_07207.integral_potMul_resonancePsi` (`BirmanSchwinger.lean`) and
  `Papers.arxiv_2209_07207.errata_eq_psiL2locnotL2_sign` (`ResonanceWitness.lean`).

### 3. Complex Phase Convention in Proposition 3.5(ii) (`main.tex`, line 611)

In Proposition 3.5(ii) (Eq. (3.10), `main.tex`, line 611), the
rank-one limit of `F_\varepsilon^{(\lambda)}` in the `\sigma = 2` zero-energy resonant regime is
written as

```tex
\bigg(\eta'(0)-\frac{\sqrt{\lambda}}{4\pi}\Big(\int_{\mathbb{R}^3}v\phi\,\mathrm{d}x\Big)^2\bigg)^{-1}\,|\phi\rangle\langle \mathrm{sign}(V)\phi|
```

with the un-conjugated square `(\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x)^2` in the denominator
(and likewise in the proof of Theorem 3.1(ii) at `main.tex`, lines 831–835, where the numerator and
denominator are divided by `(\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x)^2 = (\int_{\mathbb{R}^3} V\psi\,\mathrm{d}x)^2`).
Since `u(-\Delta)^{-1}v` has a real kernel, `\phi` can always be chosen real-valued (`main.tex`,
line 292, in which case `(\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x)^2 = |\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x|^2`),
whereas if `\phi \in L^2(\mathbb{R}^3; \mathbb{C})` carries a non-real unit phase `e^{i\theta}`,
the scale- and phase-invariant spectral projection onto `\ker(1 + B_0)` with respect to the
indefinite inner product `\langle \cdot, \mathrm{sign}(V)\cdot \rangle` has denominator
`|\int_{\mathbb{R}^3} v\phi\,\mathrm{d}x|^2 = |\int_{\mathbb{R}^3} V\psi\,\mathrm{d}x|^2 = |\langle v, \phi \rangle|^2`
(matching the modulus-squared formula `\alpha = -\eta'(0)/|\int_{\mathbb{R}^3} V\psi\,\mathrm{d}x|^2`
in Theorem 3.1(ii), Eq. (3.2), at `main.tex`, lines 435–437, as well as in Theorem 2.3(ii),
Eq. (2.18), at `main.tex`, lines 337–339).

- **Formalized limit and phase witness**:
  `Papers.arxiv_2209_07207.tendsto_opFeps_resonance` (`BirmanSchwingerLimit.lean`) and
  `Papers.arxiv_2209_07207.errata_prop3_5_ii_complex_phase_sq` (`ResonanceWitness.lean`).

## Source & Attribution

- **Title**: *Generalised solutions to linear and non-linear Schrödinger-type equations with point defect: Colombeau and non-Colombeau regimes*
- **Author(s)**: N. Dugandžija, A. Michelangeli, I. Vojnović
- **Copyright**: Copyright © 2024 N. Dugandžija, A. Michelangeli, I. Vojnović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07207 (`arXiv:2209.07207v2`); DOI: https://doi.org/10.1016/j.exmath.2023.125533; Expositiones Mathematicae
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical content of `arXiv:2209.07207v2` across Sections 1–4 and
Appendices A–B on the unbounded self-adjoint operator carriers `L2R3 →ₗ.[ℂ] L2R3`, Sobolev spaces
`H¹(ℝ³)` and `H²(ℝ³)`, Schwartz space `𝓢(ℝ³, ℝ)`, and test functions `𝓓(ℝ³, ℂ)`:

1. **KLMN Form-Sum Hamiltonians & Point Interactions (Sections 1–2, Appendix B)**:
   - Rollnik class `ℛ` (`MemRollnik`, `MemRealRollnik`), `L^{3/2}(ℝ³) + L^∞(ℝ³) ⊆ ℛ + L^∞(ℝ³)`
     (`MemLpPlusLInfty.memRollnikPlusLInfty`), KLMN form-sum self-adjointness of
     `H_V = -Δ + V` (`schrodingerFormOp`, `isSelfAdjoint_schrodingerFormOp`), and shrinking
     potentials `V_ε(x) = (η(ε) / ε^σ) V(x / ε)` (`scaledPotential`, `scaledSchrodingerOp`).
   - Three-dimensional point-interaction Hamiltonian `-Δ_α` at the origin (`pointInteractionOp`,
     `isSelfAdjoint_pointInteractionOp`) constructed from its exact Kreĭn resolvent family, with
     complete domain decomposition, action formula, essential-spectrum lower bound, non-negativity
     for `α ≥ 0`, and explicit unit-norm `L²(ℝ³)` negative eigenvalue `-16π²α²` for `α < 0`
     (`Appendix B`).
2. **Global Hartree Well-Posedness & Domain Persistence (Section 2, Section 4)**:
   - Global `L²(ℝ³)` mild Duhamel existence, uniqueness, and `L²`-norm conservation for
     `i ∂_t u = H u + (w * |u|²) u` for every self-adjoint `H` on `L²(ℝ³)` and `w ∈ L^∞(ℝ³, ℝ)`
     (`existsUnique_mildHartreeSolution`), instantiated for `H_ε`, `-Δ`, and `-Δ_α` in Theorem 2.1
     (`thm_well_posedness`), plus `D(H)` persistence and strong `C¹(ℝ, L²(ℝ³))` differentiability
     (`IsMildHartreeSolution.domain_persistence`, Remark 2.2).
3. **Konno–Kuroda Resolvent Formula & Birman–Schwinger Asymptotics (Section 3)**:
   - Explicit Hilbert–Schmidt and rank-one operators `A_ε^(λ)`, `C_ε^(λ)`, `A^(λ)`, `C^(λ)`, and
     `F_ε^(λ)` (`Proposition 3.2`, `Proposition 3.3`, `Remark 3.4`).
   - Zero-energy resonance characterization `ψ = (4π |·|)⁻¹ * (v φ) ∉ L²(ℝ³) ⇔ ∫ V ψ dx ≠ 0` under
     `(1 + ‖x‖) V(x) ∈ L¹(ℝ³)` (`not_memLp_resonancePsi_iff_integral_ne_zero`).
   - Operator-norm and strong limits of `F_ε^(λ)` (`Proposition 3.5`), upgraded from `V > 0` a.e.
     to all `V ≥ 0` a.e. (including compactly supported `C_c^∞` mollifiers, `Remark 2.5`) at the
     resolvent level via Kato form-order monotonicity (`re_inner_neg_resolvent_schrodingerFormOp_mono`),
     yielding Theorem 3.1 (`tendsto_norm_resolvent_scaledSchrodingerOp_of_le_two`,
     `tendsto_resolvent_scaledSchrodingerOp_of_le_three_pos`,
     `tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg`,
     `tendsto_norm_resolvent_scaledSchrodingerOp_resonance`) and the `σ > 3` divergence witness
     (`exists_opFeps_norm_tendsto_atTop_of_gt_three`, `Remark 3.6`).
   - Note on `V > 0` a.e. vs. `V ≥ 0` a.e.: at the auxiliary operator level `F_ε^(λ)`, if `V`
     vanishes on a set of positive measure and `2 < σ < 3`, `B_0` has a non-trivial kernel on
     `(supp V)ᶜ` where `F_ε^(λ) f = ε^{3 - σ} η(ε) f → 0`, whereas for `σ = 3` one has
     `F_ε^(λ) f = η(ε) f → f ≠ 0` on `(supp V)ᶜ`, while `A_ε^(λ) F_ε^(λ) C_ε^(λ) → 0` still holds
     because `C_ε^(λ)` projects onto `supp V`. Proposition 3.5(iii) is therefore proved for
     `0 <ᵐ V` (`tendsto_opFeps_zero_of_le_three_pos`), while strong resolvent convergence in
     Theorem 3.1(i), Theorem 2.3(i), and Remark 2.5 holds for all `0 ≤ᵐ V`.
   - Note on Theorem 2.3(ii): the statement of Theorem 2.3(ii) includes the standard first-moment
     integrability `(1 + ‖x‖) V(x) ∈ L¹(ℝ³)` required by Theorem 3.1(ii) and Proposition 3.5(ii)
     upon which its proof in Section 4 directly relies.
4. **Uniform-in-Time Propagator & Non-Linear Hartree Convergence (Section 4)**:
   - Uniform-on-compact-time strong unitary group convergence from strong resolvent convergence via
     the Stone–Weierstrass spectral functional calculus (`PaperLib.Analysis.UnboundedOperator.UniformTrotter`),
     Duhamel–Gronwall stability (`tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent`),
     Theorem 2.3 (`thm_main1_part_i`, `thm_main1_part_ii`, `thm_main1`), and the concrete
     operator-norm non-uniformity counterexample (`rem_no_unif_operator_norm`, `Remark 4.1`).
5. **Colombeau Algebra, Compatibility & Triviality of the Hartree–`δ` Problem (Section 4, Appendix A)**:
   - Static and spacetime `H²`-based Colombeau spaces `\mathcal{G}_{H^2}(ℝ³)` and
     `\mathcal{G}_{C^1, H^2}([0, T) × ℝ³)`, direct `O(ε⁻³)` existence
     (`exists_colombeauHartreeDeltaSolution`), direct energy-Gronwall Colombeau uniqueness
     (`colombeauHartreeDeltaSolution_unique`), classical `H²(ℝ³)` free Hartree well-posedness
     (`existsUnique_classicalH2FreeHartree`), compatibility and distributional association
     (`IsColombeauCompatible.forall_rep`, `IsColombeauCompatible.isColombeauAssociated`),
     Remark 2.5 (`rem_Colombeau_nonneg_mollifier`), and Theorem 2.4 (`thm_Colombeau_case`,
     `thm_Colombeau_case_H2`).

Minor typographical and sign/phase normalization notes in the source text are documented in
`## Formalization Notes`.

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2209.07207v2`) | Lean Declaration (`namespace Papers.arxiv_2209_07207`) | Module |
|:--- |:--- |:--- |
| Scaling distortion Eq. (2.4) (`main.tex`, line 228) | `IsScalingDistortion`, `distortionSlope0` | `Potentials.lean` |
| Shrinking potential Eq. (2.4) | `scaledPotential` | `Potentials.lean` |
| Hartree potential hypotheses Eq. (2.6) | `IsAdmissibleHartreePotential` | `Potentials.lean` |
| Rollnik class `\mathcal{R}` (Eqs. (2.8)–(2.9)) | `MemRollnik`, `MemRealRollnik`, `rollnikNorm` | `Potentials.lean` |
| KLMN Schrödinger operator `H_V`, `H_\varepsilon` | `schrodingerFormOp`, `scaledSchrodingerOp`, `isSelfAdjoint_schrodingerFormOp` | `SchrodingerForm.lean` |
| Kato form-order resolvent monotonicity | `re_inner_neg_resolvent_schrodingerFormOp_mono` | `SchrodingerForm.lean` |
| Appendix B: `-\Delta_\alpha` | `pointInteractionOp`, `isSelfAdjoint_pointInteractionOp`, `resolvent_pointInteractionOp_neg`, `mem_pointInteractionOp_domain_iff`, `pointInteractionOp_apply_of_decomp`, `pointInteractionOp_pointInteractionBoundState` | `PointInteraction.lean` |
| Birman–Schwinger operator & zero-energy resonance (`(2.11)`–`(2.14)`) | `birmanSchwingerOp`, `resonancePsi`, `HasSimpleZeroEnergyResonance`, `not_memLp_resonancePsi_iff_integral_ne_zero`, `eq_zero_of_schrodingerFormOp_zero_of_resonance` | `BirmanSchwinger.lean` |
| Theorem 2.1 & Remark 2.2 | `thm_well_posedness`, `existsUnique_mildHartreeSolution`, `IsMildHartreeSolution.domain_persistence` | `HartreeEvolution.lean` |
| Proposition 3.2 | `konnoKuroda_iff_and_resolvent_eq`, `prop_AFC` | `KonnoKuroda.lean` |
| Proposition 3.3 | `tendsto_hilbertSchmidtNorm_opAeps`, `tendsto_hilbertSchmidtNorm_opCeps`, `tendsto_opAeps`, `tendsto_opCeps` | `KonnoKuroda.lean` |
| Remark 3.4 | `adjoint_opAeps_and_opAlim_of_ae_nonneg` | `KonnoKuroda.lean` |
| Proposition 3.5 | `tendsto_opFeps_zero_of_le_two`, `tendsto_opFeps_zero_of_le_three_pos`, `tendsto_opFeps_resonance` | `BirmanSchwingerLimit.lean` |
| Theorem 3.1 | `tendsto_norm_resolvent_scaledSchrodingerOp_of_le_two`, `tendsto_resolvent_scaledSchrodingerOp_of_le_three_pos`, `tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg`, `tendsto_norm_resolvent_scaledSchrodingerOp_resonance` | `ResolventConvergence.lean` |
| Remark 3.6 | `exists_opFeps_norm_tendsto_atTop_of_gt_three` | `ResolventConvergence.lean` |
| Theorem 2.3 & linear propagator limits | `thm_main1_part_i`, `thm_main1_part_ii`, `thm_main1`, `tendsto_sSup_linearPropagator_part_i`, `tendsto_sSup_linearPropagator_part_ii` | `MainConvergence.lean` |
| Remark 4.1 (`main.tex`, line 872) | `rem_no_unif_operator_norm` | `MainConvergence.lean` |
| Appendix A: Colombeau spaces & embeddings | `ColombeauH2Space`, `ColombeauSpacetimeSpace`, `embedL2InColombeauH2`, `embedDeltaInColombeauH2` | `ColombeauAlgebra.lean` |
| Appendix A: Colombeau solutions, uniqueness & compatibility | `IsColombeauHartreeDeltaSolution`, `exists_colombeauHartreeDeltaSolution`, `colombeauHartreeDeltaSolution_unique`, `existsUnique_classicalH2FreeHartree`, `IsColombeauCompatible`, `IsColombeauCompatible.forall_rep`, `IsColombeauCompatible.isColombeauAssociated` | `ColombeauCompatibility.lean` |
| Remark 2.5 & Section 4 | `rem_Colombeau_nonneg_mollifier` | `ColombeauCompatibility.lean` |
| Theorem 2.4 | `thm_Colombeau_case`, `thm_Colombeau_case_H2` | `ColombeauCompatibility.lean` |
| Non-vacuity & resonance witnesses | `exists_admissibleHartreePotential_pos`, `exists_isScalingDistortion_slope_pos`, `exists_zeroEnergyResonance_potential`, `exists_thm_main1_part_ii_witness` | `ResonanceWitness.lean` |

## Module Overview

- `Potentials.lean`: scaling distortions `\eta`, shrinking potentials `V_\varepsilon`, `L^{3/2} + L^\infty` splitting, and Rollnik norms on `\mathbb{R}^3`.
- `FreeLaplacian.lean`: Fourier-multiplier construction of `-\Delta` on `L^2(\mathbb{R}^3)`, Sobolev `H^1`/`H^2` embeddings, and exact `3\mathrm{D}` Yukawa Green kernel identities.
- `SchrodingerForm.lean`: KLMN sesquilinear form `q_0 + q_V`, self-adjointness of `H_V = -\Delta + V`, and Kato form-order resolvent monotonicity.
- `PointInteraction.lean`: Kreĭn resolvent construction of `-\Delta_\alpha` (`\alpha \in \mathbb{R}`) and Appendix B spectral/domain properties.
- `BirmanSchwinger.lean`: signed Birman–Schwinger operator `u(-\Delta + \mu)^{-1}v`, Hilbert–Schmidt asymptotics as `\mu \downarrow 0`, and zero-energy resonance characterization.
- `KonnoKuroda.lean`: operators `A_\varepsilon^{(\lambda)}`, `C_\varepsilon^{(\lambda)}`, `F_\varepsilon^{(\lambda)}`, Konno–Kuroda resolvent formula (Proposition 3.2), and Hilbert–Schmidt limits (Proposition 3.3, Remark 3.4).
- `BirmanSchwingerLimit.lean`: operator-norm and strong limits of `F_\varepsilon^{(\lambda)}` across sub-Colombeau, resonant, and Colombeau regimes (Proposition 3.5).
- `ResolventConvergence.lean`: norm and strong resolvent convergence of `H_\varepsilon` (Theorem 3.1) and super-Colombeau divergence for `\sigma > 3` (Remark 3.6).
- `HartreeNonlinearity.lean`: cubic Hartree nonlinearity `(w * |u|^2) u`, skew-symmetry, and local Lipschitz bounds on `L^2(\mathbb{R}^3)`.
- `HartreeEvolution.lean`: Banach–Picard Duhamel solver, global `L^2` well-posedness and mass conservation (Theorem 2.1), `D(H)` persistence (Remark 2.2), and Duhamel–Gronwall stability.
- `MainConvergence.lean`: uniform-on-`[0, T]` propagator and Hartree solution convergence (Theorem 2.3) and operator-norm non-uniformity witness (Remark 4.1).
- `ResonanceWitness.lean`: elementary Jentzsch–Perron–Frobenius witness of a simple zero-energy resonance potential and public witness theorems for `## Formalization Notes`.
- `ColombeauAlgebra.lean`: Schwartz `\delta`-mollifiers, `H^2` convolution embeddings, and Appendix A Colombeau quotient spaces `\mathcal{G}_{H^2}(\mathbb{R}^3)` and `\mathcal{G}_{C^1, H^2}([0, T) \times \mathbb{R}^3)`.
- `ColombeauCompatibility.lean`: generalised Colombeau existence, energy-Gronwall uniqueness, classical `H^2` well-posedness, compatibility, Remark 2.5, and Theorem 2.4.
