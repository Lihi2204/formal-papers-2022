# Formalization of *Gevrey regularity for the Euler-Bernoulli beam equation with localized structural damping* (`arXiv:2212.07110v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, intermediate estimates, and main theorems of Matteo Caggio and Filippo Dell'Oro,
*Gevrey regularity for the Euler-Bernoulli beam equation with localized structural damping*
(`arXiv:2212.07110v1`, 2022-12-14), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Gevrey regularity for the Euler-Bernoulli beam equation with localized structural damping*
- **Author(s)**: Matteo Caggio, Filippo Dell'Oro
- **Copyright**: Copyright © 2022 Matteo Caggio, Filippo Dell'Oro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07110 (`arXiv:2212.07110`, pinned to `arXiv:2212.07110v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization notes**: None.

## Module Map

- `Papers/arxiv_2212_07110.lean` (`Papers.arxiv_2212_07110`): top-level re-export module.
- `Papers/arxiv_2212_07110/Defs.lean`: localized damping profile `dampingCoeff`, clamped complex Sobolev spaces `H2Left` ($H^2_l(0, \ell_0)$) and `H2Right` ($H^2_r(\ell_0, \ell)$), coupled transmission Hilbert space `BeamState` ($\mathcal{H}$), and weighted Young inequality (`young_rpow_sq`).
- `Papers/arxiv_2212_07110/Generator.lean`: beam generator `beamOperator` ($\mathbb{A}$), exact dissipativity identity `re_inner_beamOperator_self`, explicit $4 \times 4$ interface matrix `beamInterfaceMatrix` and compact inverse `beamOperatorInv`, Lumer–Phillips contraction $C_0$-semigroup `beamContractionSemigroup`/`beamSemigroup`, and complex generator identification `complexGenerator_beamSemigroup`.
- `Papers/arxiv_2212_07110/Spectrum.lean`: compact-resolvent point-spectrum reduction, open left half-plane containment `spectrum_beamOperator_subset_leftHalfPlane`, and imaginary-axis resolvent membership `imag_mem_resolventSet_beamOperator`.
- `Papers/arxiv_2212_07110/ResolventSystem.lean`: §2.3 Sobolev tools (`interpolation_hkOpen1D`, `gagliardo_nirenberg_hkOpen1D`), componentwise resolvent system (5.3)–(5.6) (`beamResolventSol_R1s`–`beamResolventSol_R4s`), and dissipation inequality (5.2) (`norm_sq_wVel_deriv_beamResolventSol_le`).
- `Papers/arxiv_2212_07110/ResolventDamped.lean`: Lemma 5.2 (`damped_energy_resolvent_bound`) and Lemma 5.3 (`interface_damped_trace_bounds`).
- `Papers/arxiv_2212_07110/ResolventMultiplier.lean`: Lemma 5.5 (`left_d3_zero_sq_resolvent_bound`) and the spatial-multiplier energy reduction for Lemma 5.6 (`undamped_multiplier_energy_identity`, `undamped_energy_le_d2_zero_add_resolvent`).
- `Papers/arxiv_2212_07110/ResolventLeftBdry.lean`: Lemma 5.4 (`left_d2_zero_resolvent_bound`) via variation of parameters and exponential integration by parts.
- `Papers/arxiv_2212_07110/ResolventEstimate.lean`: Lemma 5.6 (`undamped_energy_resolvent_bound`), high-frequency resolvent decay `beamOperator_resolvent_imag_decay`, and (5.1) with $\mu = 1 / 24$ (`beamOperator_resolvent_limsup_lt_top`).
- `Papers/arxiv_2212_07110/MainResults.lean`: main regularity and stability results, together with the non-degenerate intended-domain witness `unitHalfBeam_nondegenerate_witness` for $(\ell_0, \ell) = (1, 2)$:
  - §4 Definition 4.1 (Gevrey class characterization),
  - §4 Remark 4.2 (continuity of $\|S^{(n)}(t)\|$),
  - §4 Theorem 4.4 (Gevrey class $\delta > 24$ regularity),
  - §4 Corollary 4.5 (immediate differentiability, spectrum-determined growth, and exponential stability),
  - §5 Lemma 5.1 (Taylor's imaginary-axis resolvent criterion).

### Supporting `PaperLib` Modules

- `PaperLib.Analysis.Sobolev.OneDimComplex.{Basic,Interval,AntiderivPoincare,Interpolation}`: complex 1D Hilbert Sobolev spaces $H^k(\Omega; \mathbb{C})$, continuous boundary-trace representatives, integration by parts, Poincaré inequalities, iterated antiderivatives, Gagliardo–Nirenberg $L^\infty$ interpolation, and Adams–Fournier higher-order Sobolev interpolation.
- `PaperLib.Analysis.Semigroups.{GevreyClass,GevreyContour,GevreyTaylor}`: differentiable and Gevrey class $C_0$-semigroups, Pazy's four-way characterization of immediate differentiability, spectrum-determined growth and exponential stability on complex Hilbert spaces, regularized Bromwich contour deformation, and S. W. Taylor's imaginary-axis resolvent decay criterion.

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2212.07110v1`) | Lean Declaration(s) (`Papers.arxiv_2212_07110`) |
|---|---|
| §1 (1.1) damping profile $a(x)$ | `dampingCoeff`, `dampingCoeff_of_mem_left`, `dampingCoeff_of_mem_right` |
| §2.2 $H^2_l(0, \ell_0)$, $H^2_r(\ell_0, \ell)$, $\mathcal{H}$ | `H2Left`, `h2LeftD2Equiv`, `H2Right`, `h2RightD2Equiv`, `BeamState`, `norm_sq_beamState`, `inner_beamState` |
| §2.3 Lemma 2.1 (Interpolation) | `interpolation_hkOpen1D`, `interpolation_hkOpen1D_interval`, `Sobolev.exists_norm_hkLowerOrderLeL_le_interpolation` |
| §2.3 Lemma 2.2 (Gagliardo–Nirenberg) | `gagliardo_nirenberg_hkOpen1D`, `gagliardo_nirenberg_hkRepL`, `Sobolev.exists_eLpNorm_top_le_gagliardo`, `Sobolev.norm_hkRepL_le_gagliardo` |
| §2.4 (2.5) (Young inequality) | `young_rpow_sq` |
| §3 (3.1) (Dissipativity identity) | `re_inner_beamOperator_self`, `re_inner_beamOperator_self_nonpos` |
| §3 Lemma 3.1 | `beamInterfaceMatrix`, `det_beamInterfaceMatrix`, `beamOperator_bijective`, `isCompactOperator_beamOperatorInv`, `hasCompactResolvent_beamOperator`, `beamSemigroup` |
| §3 Lemma 3.2 | `not_eigenstate_imag_beamOperator`, `spectrum_beamOperator_subset_leftHalfPlane`, `disjoint_spectrum_imagAxis_beamOperator` |
| §4 Definition 4.1 | `isGevreyAfter_beamSemigroup_iff`, `isGevrey_beamSemigroup_iff` |
| §4 Remark 4.2 | `continuousOn_norm_iteratedDeriv_of_contDiffOn`, `continuousOn_norm_iteratedDeriv_beamSemigroup` |
| §4 Theorem 4.4 | `beamSemigroup_isGevrey`, `beamSemigroup_isGevreyAfter`, `beamSemigroup_isGevrey_complex` |
| §4 Corollary 4.5 | `beamSemigroup_isImmediatelyDifferentiable`, `beamSemigroup_growthBound_eq_complexSpectralBound`, `beamSemigroup_isUniformlyExponentiallyStable`, `beamSemigroup_exponential_decay_exists`, `beamSemigroup_regularity_and_stability` |
| §5 Lemma 5.1 (Taylor) | `beamSemigroup_isGevrey_of_limsup` |
| §5 (5.2), (5.3)–(5.6) | `beamResolventSol`, `norm_sq_wVel_deriv_beamResolventSol_eq_re_inner`, `norm_sq_wVel_deriv_beamResolventSol_le`, `beamResolventSol_R1s`, `beamResolventSol_R2s`, `beamResolventSol_R3s`, `beamResolventSol_R4s` |
| §5 Lemma 5.2 | `damped_energy_resolvent_bound`, `damped_w_d3_sq_resolvent_bound` |
| §5 Lemma 5.3 | `interface_wVel_sq_bound`, `interface_wVel_deriv_sq_bound`, `interface_w_d2_sq_bound`, `interface_w_d3_sq_bound`, `interface_damped_trace_bounds` |
| §5 Lemma 5.4 | `left_d2_zero_resolvent_bound` |
| §5 Lemma 5.5 | `left_d3_zero_sq_identity`, `left_d3_zero_sq_resolvent_bound` |
| §5 Lemma 5.6 | `undamped_energy_resolvent_bound`, `undamped_v_d2_add_vVel_resolvent_bound` |
| §5 (5.1) ($\mu = 1 / 24$) | `beamOperator_resolvent_imag_decay`, `beamOperator_resolvent_isBoundedUnder`, `beamOperator_resolvent_limsup_lt_top` |
