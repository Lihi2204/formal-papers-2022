# Periodic Orbits in the Ott–Antonsen Manifold (`arXiv:2206.01481v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were found in the compiled statements of Oleh Omel'chenko's *Periodic orbits in the Ott-Antonsen manifold* (`arXiv:2206.01481v1`, `Omelchenko.tex`). The notes below document minor implicit non-degeneracy hypotheses made explicit in the formal Lean 4 statements:

1. **Non-zero wave speed ($s \neq 0$) in travelling-wave coordinates (Section 5.1, Eqs. (17)–(18))**:
   - In `Omelchenko.tex`, the travelling-wave ansatz $z(x, t) = a(x - s t) e^{i \Omega t}$ is substituted into the nonlocal Ott–Antonsen equation $\partial_t z = \dots$ to obtain the spatial profile equation $i \Omega a(x) - s a'(x) = \dots$ (Eq. (16), `Eq:a:old`), which is then divided by $(-s) \neq 0$ to cast it as a periodic complex Riccati equation (Eqs. (17)–(18), `Eq:a` and `Def:zeta:w`).
   - For a general $2\pi$-periodic profile $a$ and wave speed $s \neq 0$, the PDE $\partial_t z(x, t) = \dots$ at all $(x, t) \in \mathbb{R}^2$ is equivalent to the profile equation $i \Omega a(x) - s a'(x) = \dots$ at all $x \in \mathbb{R}$ (`isNonlocalOASol_travellingWaveAnsatz_iff`). When $s = 0$ (standing waves), $z(x, t) = a(x) e^{i \Omega t}$ satisfies the PDE without requiring $a$ to be differentiable in $x$, whereas Eq. (16) involves $a'(x)$; hence the equivalence theorem explicitly includes the non-degeneracy hypothesis `hs : s ≠ 0` matching the standing assumption of Section 5.1.

2. **Non-vanishing amplitude ($r \neq 0$) in the splay-state dispersion relation (Section 5.3, Eq. (30))**:
   - In `Omelchenko.tex` (`Eq:Splay`), a splay state $a(x) = r e^{-i x}$ has non-zero amplitude $r \in (0, 1)$, allowing division by $a(x)$ in $i(\Omega + s) a(x) = \dots$ to obtain the exact algebraic dispersion relations for $\gamma$ and $\Omega + s$.
   - The trivial zero profile $r = 0$ ($a \equiv 0$) solves the homogeneous profile equation for arbitrary $(\gamma, \Omega, s)$, so the equivalence `splayState_isTravellingWaveProfileEq_iff` explicitly states `hr : r ≠ 0`.

3. **Backward-orbit boundary condition at $z = -1$ for theta-neuron Poincaré maps (Section 3, prose preceding Proposition 3.6 & Proposition 3.6)**:
   - For the theta-neuron Ott–Antonsen equation (Eq. (6), `Eq:OA:Neurons`) with $\gamma > 0$, as noted in the Section 3 prose preceding Proposition 3.6, the boundary radial flux $\mathrm{Re}(\overline{c_0(t)} z + c_1(t) + c_2(t) z) = -\gamma\,\mathrm{Re}(z + 1) = -\frac{\gamma}{2} \lvert z + 1 \rvert^2$ is strictly negative on $\partial\mathbb{D} \setminus \{-1\}$ and vanishes at $z = -1$, where `thetaNeuronOARHS` evaluates to $-2i \neq 0$ (tangent to $\partial\mathbb{D}$) for every input current $J(t)$.
   - Because strict inwardness fails at $z_* = -1$, Proposition 3.3 does not apply directly; following Proposition 3.6, `thetaNeuron_poincare_periodic_sol` explicitly includes the hypothesis that the backward orbit from $z(0) = -1$ exists on $[-2\pi, 0]$ and satisfies `‖z(-2π)‖ ≠ 1`, ensuring that the Poincaré map sends $\partial\mathbb{D}$ into $\mathbb{D}$.

## Source & Attribution

- **Title**: *Periodic orbits in the Ott-Antonsen manifold*
- **Author(s)**: Oleh Omel'chenko
- **Copyright**: Copyright © 2022 Oleh Omel'chenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01481 (`arXiv:2206.01481v1`); DOI: https://doi.org/10.1088/1361-6544/aca94c; *Nonlinearity* 36, 845 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the analytical results of Oleh Omel'chenko's *Periodic orbits in the Ott-Antonsen manifold* (`arXiv:2206.01481v1`). Every formalizable definition, equation, lemma, proposition, and remark in Sections 1–5 of `Omelchenko.tex` is proved completely without `sorry` and exclusively **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Section 5.3 also contains numerical continuation curves and branch snapshots (Figs. 2–5) illustrating travelling chimera branches at $\gamma \in \{0.01, 0.02, 0.005\}$; those figures are empirical numerical continuation plots rather than formal mathematical theorems, while the analytical equations and exact splay-state endpoint formula (`Eq:Splay`) in Section 5.3 are formalized in `StabilityAndSplay.lean`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2206_01481` and are re-exported by `Papers/arxiv_2206_01481.lean`:

1. **`Papers/arxiv_2206_01481/OttAntonsenModels.lean`** (Sections 1–3)
   - Kuramoto phase dynamics (`kuramotoPhaseRHS`), global order parameter (`globalOrderParam`), unit-disc bound (`norm_globalOrderParam_le_one`), and order-parameter reformulation (`kuramotoPhaseRHS_eq_im`).
   - Externally driven phase oscillators (`drivenOscillatorRHS`, `oscillatorOARHS`) and theta neurons (`thetaNeuronRHS`, `thetaNeuronOARHS`).
   - General periodic complex Riccati equation (`riccatiRHS`, `IsComplexRiccatiSolOn`), specializations (`oscillatorRiccatiCoeffs`, `thetaNeuronRiccatiCoeffs`), modulus-squared derivative (`hasDerivAt_normSq_of_isComplexRiccatiSolOn`), Proposition 3.1 (`norm_le_one_on_Icc_of_isComplexRiccatiSolOn`, `norm_le_one_of_isComplexRiccatiSolOn`), and Remark 3.2 (`norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn`).
2. **`Papers/arxiv_2206_01481/MoebiusClassification.lean`** (Section 3)
   - `GL (Fin 2) ℂ` Möbius action on `OnePoint ℂ` (`gl2MoebiusEval`, `gl2_smul_coe_eq_of_den_ne_zero`, `gl2_inv_smul_coe_eq`).
   - Four-way trace-squared classification (`IsParabolicMoebius`, `IsEllipticMoebius`, `IsHyperbolicMoebius`, `IsLoxodromicMoebius`, `moebius_four_way_classification`), fixed-point uniqueness/existence, multiplier criteria, and disc-contraction classification (`hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc`).
3. **`Papers/arxiv_2206_01481/MoebiusInterpolation.lean`** (Section 4)
   - Three-point Möbius determinant interpolation formulas (`moebiusInterpMatrix`, `moebiusInterpGL`), proportionality and non-degeneracy (`moebiusInterpMatrix_eq_smul`, `moebiusInterpMatrix_det_ne_zero`, `moebiusInterpGL_smul_eq`), quadratic and affine fixed-point formulas (`moebiusFixedPtPlus`, `moebiusFixedPtMinus`, `moebiusFixedPt_iff_quadratic`, `moebiusFixedPt_affine`), and the three-point mean approximation estimate (`norm_mean_three_sub_le`, `norm_mean_three_sub_le_of_contraction`).
4. **`Papers/arxiv_2206_01481/RiccatiPoincare.lean`** (Section 3)
   - Linear $2 \times 2$ complex propagator via Dyson series (`riccatiCoeffMatrix`, `riccatiPropagatorMatrix`, `riccatiPropagatorGL`) and Poincaré return map (`riccatiPoincareMap`).
   - Proposition 3.3 (`proposition_sln_of_mapsClosedDiscIntoOpenDisc`, `proposition_sln`), Remark 3.5 (`remark_minus`), Proposition 3.6 (`proposition_sln_compl_point`), and applications to driven oscillators (`oscillator_poincare_periodic_sol`) and theta neurons (`thetaNeuron_poincare_periodic_sol`).
5. **`Papers/arxiv_2206_01481/TravellingChimera.lean`** (Sections 5.1–5.2)
   - Nonlocal Ott–Antonsen integro-differential equation (`spatialConvolution`, `IsNonlocalOASol`), travelling-wave ansatz (`travellingWaveAnsatz`, `isNonlocalOASol_travellingWaveAnsatz_iff`), and Riccati reduction (`isTravellingWaveProfileEq_iff_riccati`, `existsUnique_periodic_disc_riccati_sol`).
   - Solution operator (`riccatiSolutionOperator`, `riccatiSolutionOperator_spec`), self-consistency equation (`SelfConsistentTravellingWave`, `selfConsistentTravellingWave_travellingWave`, `travellingWave_selfConsistent`), and translation/rotation invariance (`riccatiSolutionOperator_translate_rotate`, `selfConsistentTravellingWave_translate_rotate`).
   - Pinning conditions (`SatisfiesPinningOne`, `SatisfiesPinningTwo`), trigonometric coupling (`trigCouplingKernel`, `spatialConvolution_trigCouplingKernel`), three-mode symmetry reduction (`selfConsistentTravellingWave_exists_threeMode`, `selfConsistentTravellingWave_exists_pinned_representative`), and the reduced three-equation system (`selfConsistentTravellingWave_threeMode_iff_system`).
6. **`Papers/arxiv_2206_01481/StabilityAndSplay.lean`** (Section 5.3 & Witnesses)
   - Linearized stability eigenvalue problem around travelling waves (`linearizedDampingCoeff`, `IsLinearizedEigenpair`), conjugation symmetry (`isLinearizedEigenpair_conj_swap`), and rotational Goldstone zero-mode (`isLinearizedEigenpair_phase_zeroMode`).
   - Exact splay-state profile and dispersion relation (`splayStateProfile`, `travellingWaveAnsatz_splayStateProfile`, `splayState_isTravellingWaveProfileEq_iff`, `splayState_selfConsistentTravellingWave`).
   - Non-degenerate intended-domain witnesses (`witness_oscillator_poincare`, `witness_thetaNeuron_poincare`, `witness_moebius_interpolation`, `witness_travelling_chimera_splay`).

## Source Correspondence

| Source Reference (`Omelchenko.tex`) | Lean Declaration(s) (`Papers.arxiv_2206_01481`) |
|:--- |:--- |
| Section 1, Eqs. (1)–(2) | `kuramotoPhaseRHS`, `globalOrderParam`, `norm_globalOrderParam_le_one`, `kuramotoPhaseRHS_eq_im` |
| Section 2, Eqs. (3)–(6) | `drivenOscillatorRHS`, `oscillatorOARHS`, `thetaNeuronRHS`, `thetaNeuronOARHS` |
| Section 3, Eqs. (7)–(10) | `riccatiRHS`, `IsComplexRiccatiSolOn`, `oscillatorRiccatiCoeffs`, `thetaNeuronRiccatiCoeffs`, `hasDerivAt_normSq_of_isComplexRiccatiSolOn` |
| Section 3, Proposition 3.1 (`Proposition:D`) | `norm_le_one_on_Icc_of_isComplexRiccatiSolOn`, `norm_le_one_of_isComplexRiccatiSolOn` |
| Section 3, Remark 3.2 | `norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn`, `isStrictRiccatiDiscInward_oscillator`, `isStrictRiccatiDiscInward_thetaNeuron_compl_neg_one` |
| Section 3, Eqs. (11)–(12) & Möbius classification | `gl2MoebiusEval`, `moebius_four_way_classification`, `isEllipticMoebius_iff_norm_multiplier_eq_one`, `isHyperbolicMoebius_iff_multiplier_pos_real`, `isLoxodromicMoebius_iff_multiplier`, `hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc` |
| Section 3, Proposition 3.3 (`Proposition:Sln`) | `proposition_sln_of_mapsClosedDiscIntoOpenDisc`, `proposition_sln`, `oscillator_poincare_periodic_sol` |
| Section 3, Remark 3.5 (`Remark:Minus`) | `remark_minus` |
| Section 3, Proposition 3.6 (`Proposition:Sln_`) | `proposition_sln_compl_point`, `thetaNeuron_poincare_periodic_sol` |
| Section 4, Eq. (13) & Remark 4.1 | `moebiusInterpMatrix`, `moebiusInterpGL`, `moebiusInterpGL_smul_eq`, `moebiusFixedPt_iff_quadratic`, `moebiusFixedPt_affine`, `norm_mean_three_sub_le`, `norm_mean_three_sub_le_of_contraction` |
| Section 5.1, Eqs. (14)–(21) & Remark 5.1 (`Remark:Invariance`) | `spatialConvolution`, `IsNonlocalOASol`, `isNonlocalOASol_travellingWaveAnsatz_iff`, `isTravellingWaveProfileEq_iff_riccati`, `riccatiSolutionOperator`, `SelfConsistentTravellingWave`, `selfConsistentTravellingWave_travellingWave`, `travellingWave_selfConsistent`, `selfConsistentTravellingWave_translate_rotate` |
| Section 5.2, Eqs. (22)–(27) | `SatisfiesPinningOne`, `SatisfiesPinningTwo`, `trigCouplingKernel`, `spatialConvolution_trigCouplingKernel`, `selfConsistentTravellingWave_exists_threeMode`, `selfConsistentTravellingWave_exists_pinned_representative`, `selfConsistentTravellingWave_threeMode_iff_system` |
| Section 5.3, Eqs. (28)–(30) (`Eq:Splay`) | `linearizedDampingCoeff`, `IsLinearizedEigenpair`, `isLinearizedEigenpair_conj_swap`, `isLinearizedEigenpair_phase_zeroMode`, `splayStateProfile`, `splayState_isTravellingWaveProfileEq_iff`, `splayState_selfConsistentTravellingWave` |
