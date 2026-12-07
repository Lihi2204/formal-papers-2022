# Eigenstate Thermalization Hypothesis and Free Probability (`arXiv:2204.11679v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Silvia Pappalardi, Laura Foini, and Jorge Kurchan, *Eigenstate Thermalization Hypothesis and Free Probability*, `arXiv:2204.11679v2` (Phys. Rev. Lett. 129, 170603 (2022)).

## Source & Attribution

- **Title**: *Eigenstate Thermalization Hypothesis and Free Probability*
- **Author(s)**: Silvia Pappalardi, Laura Foini, Jorge Kurchan
- **Copyright**: Copyright © 2022 Silvia Pappalardi, Laura Foini, Jorge Kurchan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11679 (`arXiv:2204.11679v2`); DOI: https://doi.org/10.1103/PhysRevLett.129.170603; Phys. Rev. Lett. 129, 170603 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axiom profile**: Every definition, lemma, and theorem across all ten Lean 4 files lives inside `namespace Papers.arxiv_2204_11679` and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- **Mathematical coverage**: Formalizes the discrete eigenbasis setup, local unitary phase and Haar averaging (Fig. 1), exact equivalence between ETH cactus diagrams and non-crossing partitions with Kreweras duality (Fig. 2, SM Sec. 1), multiplicative consistency under products (Fig. S2, SM Sec. 2), thermal free cumulants (`Eq. (7)`–`Eq. (12)`), Voiculescu's Stieltjes and $R$-transform generating series (`Eq. (13)`), continuum on-shell free cumulants, complex-time ladder shifts, Fourier inversion, and $q = 2$ KMS relation (`Eq. (14)`–`Eq. (17)`), cyclic frequency decay bounds ("Free cumulants on-shell", `Eq. (18)`–`Eq. (19)`, SM Sec. 4), rigorous concave Laplace saddle-point asymptotics (`Eq. (5)`–`Eq. (6)`), and full continuum thermodynamic limits (SM Sec. 3 & 5).
- **Frequency-decay discrepancies**: Two statements in "Free cumulants on-shell" (`main_arxiv.tex`, `Eq. (18)`–`Eq. (19)`) and SM Sec. 4 are formally disproved via smooth cyclic-symmetric counterexamples (`not_inverted_decay_scale_bound`, `not_uniform_three_fourths_decay_of_cyclic_wellBehaviour`) and replaced by sharp repaired theorems in `FrequencyDecayBounds.lean`; see [Formalization Notes](#formalization-notes).
- **Joint non-vacuity**: All discrete matrix, Haar/block-unitary averaging, Stieltjes/$R$-transform, probabilistic ETH ensemble, KMS, saddle-point, Fourier-inversion, exponential-decay, and continuum thermodynamic-limit hypotheses are shown to be jointly inhabited by explicit non-degenerate witnesses (`ContinuumFreeCumulants.lean`, `ExamplesAndNonVacuity.lean`).

## Module Map

Submodules under [`Papers/arxiv_2204_11679/`](Papers/arxiv_2204_11679/) (10 modules):

1. [`ThermalCorrelators.lean`](Papers/arxiv_2204_11679/ThermalCorrelators.lean) — Energy eigenbasis frequencies `omega`, `avgEnergy`, `partitionFunction`, `heisenbergEvolve`, `hamiltonianMatrix`, multi-time correlators `thermalCorrelator` / `multiThermalCorrelator` bridged to `Matrix.gibbsState` (`thermalCorrelator_eq_gibbsState`), ladder shift `ladderShift` and `energy_zero_eq_avg_add_ladderShift`, regularized correlator `regularizedCorrelator_eq_complex_shift` (`Eq. (16)`), ETH loop cumulants `ethLoopCumulant` (`Eq. (9)`) and `regLoopCumulant` (`Eq. (17)`), `Finpartition` decomposition (`thermalCorrelator_fin4_eq_sum_surviving_partitions`), and Fig. 1 local diagonal-phase unitary averaging (`prod_phaseDiagonal_conj_cycle_eq`, `integral_prod_phaseDiagonal_conj_eq_zero_of_unbalanced`).
2. [`LocalUnitaryAveraging.lean`](Papers/arxiv_2204_11679/LocalUnitaryAveraging.lean) — Full Haar unitary and energy-shell block-diagonal unitary averaging (Fig. 1): `blockUnitaryGroup`, `blockProjector`, closed energy-shell loop trace invariance (`trace_prod_blockUnitaryGroup_conj_blockProjector_eq`), and general Haar-measure cancellation of unbalanced matrix-element products (`integral_closedSubgroup_unitary_conj_eq_zero_of_unbalanced`, `integral_blockUnitaryGroup_conj_eq_zero_of_unbalanced`, `integral_haar_unitaryGroup_conj_eq_zero_of_unbalanced`).
3. [`DiagramsAndNoncrossing.lean`](Papers/arxiv_2204_11679/DiagramsAndNoncrossing.lean) — Quotient-vertex contraction graph (`DiagramVertex`, `IsDirectedWalk`, `IsCactusDiagram`), exact equivalence `isCactusDiagram_iff_isNoncrossing` (Fig. 2), Kreweras dual partition `ethDualPartition` and Euler identity `card_vertices_add_card_dual_parts`, `NC(q)` cardinalities ($q \le 4$), `crossingPartitionFin4`, moment–cumulant expansions `moment_pow_{one,two,three,four}_eq_freeCumulant` (`Eq. (7)`), and Fig. S2 sublattice consistency `freeCumulant_pairProd_two`, `freeCumulant_pairProd_one_one`, `card_nc4_sublattice_split` ($4 + 10 = 14$).
4. [`ThermalFreeCumulants.lean`](Papers/arxiv_2204_11679/ThermalFreeCumulants.lean) — Simple directed-cycle structure of `ethDualPartition` blocks (SM Sec. 1), explicit 14-element `NC(4)` Kreweras duality, `gibbsStateOfEnergy`, `multiThermalFreeCumulant`, `thermalFreeCumulant` (`Eq. (7)`–`Eq. (8)`), `diagonalGibbsVariance` and `thermalFreeCumulant_fin2_eq_ethLoop_of_diag_const` (`Eq. (10)`–`Eq. (11)`), time-translation invariance (`multiThermalCorrelator_add_const`), centered $q = 4$ formula `thermalCorrelator_fin4_centered_eq` (`Eq. (12)`), freeness / Gaussian higher-cumulant identities (`gibbs_k2_eq_zero_of_isFreelyIndependent`, `moment_pow_four_of_centered_vanishing_higher_cumulants`), and Voiculescu's Stieltjes and $R$-transform generating series (`thermalMomentSeries`, `thermalRSeries`, `coeff_thermalRSeries`, `thermalRSeries_functional_eq`, `thermalFreeCumulantSeries_eq_substInv`, `thermalStieltjesTransform_eq_tsum`, `Eq. (13)`).
5. [`GeneralizedKMS.lean`](Papers/arxiv_2204_11679/GeneralizedKMS.lean) — Continuum `thermalSpectrum`, `onShellThermalCumulant` (`Eq. (14)`), `onShellRegCumulant` (`Eq. (17)`), `complexOnShellCumulant`, complex-time continuation `onShellRegCumulant_eq_complex_shift`, `EuclideanSpace` / `WithLp` Fourier inversion `onShellRegCumulant_fourier_inversion` and `onShellThermalCumulant_fourier_inversion` (`Eq. (15)`), and $q = 2$ KMS detailed balance `onShellThermalCumulant_two_kms`.
6. [`FrequencyDecayBounds.lean`](Papers/arxiv_2204_11679/FrequencyDecayBounds.lean) — Cyclic shift `freqCyclicShift`, `IsCyclicSymmetric` (SM Sec. 4), `cyclicExponent`, `maxCyclicExponent`, sharp cyclic $L^1$ decay `integrable_mul_exp_maxCyclicExponent`, single-axis formulas `maxCyclicExponent_single_coord`, repaired scale upper bounds `exp_decay_scale_lt_sharp_bound` / `_euclidean`, and smooth counterexamples `not_inverted_decay_scale_bound` and `not_uniform_three_fourths_decay_of_cyclic_wellBehaviour`.
7. [`ETHAndSaddlePoint.lean`](Papers/arxiv_2204_11679/ETHAndSaddlePoint.lean) — Probabilistic ETH ensemble (`ensembleAvg`, `SatisfiesETH2`, `SatisfiesETH2Cross`, `SatisfiesETHq`, `SatisfiesETHFactorization`), Möbius inversion `freeCumulant_thermal_eq_ethLoopCumulant` (`Eq. (9)`), finite-$N$ ensemble 4-point decomposition (`ensembleAvg_finPartitionTerm_*`), multiplicative consistency under operator products (`ensembleAvg_mul_diag_eq`, `multiThermalCorrelator_{pairProd,mul_pair}_consistency`, SM Sec. 2), volume-preserving linear change of variables `energyToAvgFreq` (`abs_det_energyToAvgFreq_eq_one`, `measurePreserving_energyToAvgFreq_symm`), and entropy Taylor cancellation (`abs_sum_entropy_sub_mul_le`, `sum_entropy_sub_mul_nonpos`, `abs_pair_entropy_diff_le`, `pair_entropy_diff_nonpos`).
8. [`LaplaceSaddlePoint.lean`](Papers/arxiv_2204_11679/LaplaceSaddlePoint.lean) — Continuum partition function `laplacePartitionFunction` and `laplaceIntegral`, uniform concave $C^2$ Laplace saddle-point asymptotics (`tendsto_laplace_param_rescaled`, `tendsto_laplacePartitionFunction_rescaled`), fourth-power saddle limit `tendsto_laplace_fourth_power_eq` (`Eq. (5)`), diagonal variance vanishing `tendsto_laplace_diag_variance_zero` (`Eq. (10)`), exponential $\mathcal{O}(e^{-c N})$ suppression of `continuumCross0213` (`tendsto_continuumNonCactusCross`, `Eq. (6)`), and relative time coordinates `tDiff` (`sum_omega_mul_eq_sum_tDiff`).
9. [`ContinuumFreeCumulants.lean`](Papers/arxiv_2204_11679/ContinuumFreeCumulants.lean) — Continuum loop cumulants `continuumEthLoopCumulant` and `continuumRegLoopCumulant`, change-of-variables and thermodynamic-limit convergence `tendsto_continuumRegLoopCumulant_eq_onShellRegCumulant` (`Eq. (17)`) and `tendsto_continuumEthLoopCumulant_eq_onShellThermalCumulant` (SM Sec. 3 → `Eq. (14)`), $q = 4$ cactus factorization limits `tendsto_continuumFin4Pair02` and `tendsto_continuumFin4Pair13` (SM Sec. 5), full 4-point correlator convergence `tendsto_continuumFin4Correlator_eq_mom4` (`Eq. (12)`), and concrete continuum non-vacuity witness `continuumFreeCumulants_nonvacuous`.
10. [`ExamplesAndNonVacuity.lean`](Papers/arxiv_2204_11679/ExamplesAndNonVacuity.lean) — Canonical `TauCeti.CStarAction.IsKMSState` bridge (`gibbsStateOfEnergy_isKMSState`, `gibbsStateOfEnergy_isKMSState_iff`), non-degenerate 3-level matrix and Fig. 1 phase/Haar/block-unitary averaging witnesses (`sample_eth_matrix_gibbs_kms`, `sample_phase_averaging_fig1`, `sample_haar_unitary_averaging_fig1`), Stieltjes and $R$-transform witness (`sample_rSeries_and_stieltjes`), probabilistic $\mathbb{Z}_2$-gauge ETH ensemble witness on owned `ETHSpinSpace` (`sample_eth_ensemble_nonvacuity`), and continuum saddle-point, Gaussian Fourier-inversion/KMS, and exponential frequency-decay witnesses (`sample_continuum_saddle_and_noncactus`, `sample_gaussian_fourier_and_kms`, `sample_exp_frequency_decay_bounds`).

## Canonical Upstream Foundations

- Non-crossing partitions and Kreweras complement: `TauCeti.Combinatorics.NoncrossingPartition.{Basic,Kreweras,Catalan,Interval}`.
- Free probability moment–cumulant formulas, freeness, cumulants with product entries, and formal $R$-series: `TauCeti.Probability.FreeProbability.Cumulant.{Basic,Free,Product,Series}`.
- Finite-dimensional Gibbs states, KMS characterization, and compact unitary groups: `TauCeti.Analysis.CStarAlgebra.Action.{Gibbs,Inner,KMS.Basic}`, `TauCeti.Topology.Algebra.UnitaryGroup`.
- Exponential decay integrability and Lagrange/Taylor remainder bounds: `TauCeti.MeasureTheory.Integral.Exp.Decay`, `TauCeti.Analysis.Calculus.Taylor.Basic`.
- Multivariate Lebesgue integration, Haar measure, product measures, and Fourier inversion: `Mathlib.Analysis.Fourier.{FourierTransform,Inversion}`, `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.MeasureTheory.Measure.Haar.Basic`, `Mathlib.MeasureTheory.Integral.Prod`.

## Formalization Notes

This section documents mathematical statement discrepancies and analytic regularity conditions
recorded while formalizing Silvia Pappalardi, Laura Foini, and Jorge Kurchan,
*Eigenstate Thermalization Hypothesis and Free Probability*, `arXiv:2204.11679v2`
(`main_arxiv.tex`). All counterexamples and repaired theorems below live in
`Papers/arxiv_2204_11679/FrequencyDecayBounds.lean` inside namespace `Papers.arxiv_2204_11679`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

Two statements in the "Free cumulants on-shell" section of the main text (`Eq. (18)`–`Eq. (19)`)
and Section 4 ("Large $\omega$ dependence of on-shell correlations") of the Supplemental Material in
`main_arxiv.tex` admit explicit smooth (`ContDiff ℝ ⊤`), strictly positive, cyclic-symmetric
counterexamples under all stated assumptions. Both are formalized as disproof theorems and replaced
by their sharp repaired forms:

1. **Inverted exponential decay-scale bound** ("Free cumulants on-shell" `Eq. (18)`
   and SM Sec. 4 in `main_arxiv.tex`):
   - **Preprint statement**: Assuming $F^{(q)}_{E_\beta}(\vec{\omega}) \sim e^{-|\omega| / \omega_{\max}^{(q)}}$
     and finiteness of the equal-time free cumulant
     $$k_q^\beta(0) = \int d\vec{\omega}\, F^{(q)}_{E_\beta}(\vec{\omega}) e^{-\beta \vec{\omega} \cdot \vec{\ell}_q},$$
     the main text writes $\omega^{(q-1)}_{\max} \leq \frac{q-1}{q\beta}$ and SM Sec. 4 writes
     $\omega_{\max}^{(q)} \leq \frac{q-1}{q}\frac{1}{\beta}$.
   - **Discrepancy**: Because the ladder component $\ell_{q,0} = (q - 1)/q$ multiplies $\omega_0$ in
     $e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}$, convergence of the integral at large negative
     $\omega_0$ requires the decay *rate* $1 / \omega_{\max}$ to exceed $\frac{q-1}{q}\beta$, which
     gives the **reciprocal** upper bound on the frequency scale $\omega_{\max}$:
     $$\omega_{\max}^{(q)} < \frac{q}{(q - 1)\beta}$$
     (in addition to the index typo $(q - 1)$ vs. $(q)$ on the left-hand side in the main text).
     At $q = 2$, this gives $\omega_{\max}^{(2)} < 2 / \beta$ rather than $\le 1 / (2\beta)$.
   - **Formal counterexample**: `Papers.arxiv_2204_11679.not_inverted_decay_scale_bound`
     (`FrequencyDecayBounds.lean:724`). For every $\beta > 0$,
     `counterexampleQ2Fn β ω = Real.exp (-β * Real.sqrt (1 + (ω 0) ^ 2))` is $C^\infty$ smooth
     (`ContDiff ℝ ⊤`), strictly positive, cyclic-symmetric (`IsCyclicSymmetric 2`), integrable
     against $e^{-\beta \omega_0 / 2}$, and satisfies two-sided exponential bounds
     $e^{-\beta} e^{-\|\omega\| / \omega_{\max}} \le F(\omega) \le e^{-\|\omega\| / \omega_{\max}}$
     with $\omega_{\max} = 1/\beta > (2 - 1)/(2\beta)$.
   - **Sharp repair**: `Papers.arxiv_2204_11679.exp_decay_scale_lt_sharp_bound` (and its
     non-strict / Euclidean-norm corollaries `exp_decay_scale_le_sharp_bound`,
     `exp_decay_scale_lt_sharp_bound_euclidean` in `FrequencyDecayBounds.lean:601–635`) prove
     $\omega_{\max} < \frac{q}{(q - 1)\beta}$ for all $q \ge 2$, $\beta > 0$, whenever $F \ge 0$ is
     cyclic-symmetric, $F(\vec{\omega}) e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}$ is integrable,
     and $c e^{-\|\vec{\omega}\| / \omega_{\max}} \le F(\vec{\omega})$ with $c > 0$.

2. **Uniform $\exp(-\beta \frac{q-1}{q}|\omega_i|)$ coordinate-axis decay for $q \ge 4$**
   ("Free cumulants on-shell" `Eq. (19)` and SM Sec. 4 in `main_arxiv.tex`):
   - **Preprint statement**: Using finiteness/integrability of $k_q^\beta(0)$
     together with the $(q - 1)$ cyclic symmetries, the preprint concludes that for every
     coordinate $i = 1, \dots, q - 1$, $F^{(q)}_{E_\beta}(\vec{\omega})$ decays at least as
     $\exp(-\beta \frac{q-1}{q}|\omega_i|)$ at large frequencies in all directions.
   - **Discrepancy**: Under cyclic symmetry alone, the sharp exponent function governed by
     the equal-time integral is `maxCyclicExponent q ω = max_{k ∈ Fin q} (-l_q ⋅ σ^k(ω))`
     (`FrequencyDecayBounds.lean:276`). On single-coordinate rays $\omega_j = c \delta_{ji}$,
     `maxCyclicExponent` equals $\max\!\big(-\frac{q-(i+1)}{q}c,\, \frac{i+1}{q}c\big)$
     (`maxCyclicExponent_single_coord`, `FrequencyDecayBounds.lean:375`), which gives
     $\frac{q-1}{q}|c|$ only on the outer boundary rays ($\omega_0 \le 0$ and $\omega_{q-2} \ge 0$),
     and drops to $\min(i+1, q-(i+1)) / q \cdot |c|$ on interior coordinates ($0 < i < q - 2$,
     beginning at $q = 4$, $i = 1$, where the maximum cyclic exponent along $(0, R, 0)$ is
     $R / 2 < 3R / 4$).
   - **Formal counterexample**: `Papers.arxiv_2204_11679.not_uniform_three_fourths_decay_of_cyclic_wellBehaviour`
     (`FrequencyDecayBounds.lean:944`). For every $\beta > 0$, `counterexampleQ4Fn β` is $C^\infty$
     smooth (`ContDiff ℝ ⊤`), strictly positive, invariant under both cyclic shifts
     (`IsCyclicSymmetric 4`) and loop reversal
     $F(\omega_0, \omega_1, \omega_2) = F(-\omega_2, -\omega_1, -\omega_0)$, and integrable against
     $e^{-\beta \vec{\ell}_4 \cdot \vec{\omega}}$, yet along $(0, R, 0)$ decays only as
     $\exp(-\frac{5}{8}\beta R)$, proving `∀ C R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ C * exp(-3/4 * β * R) < F(0, R, 0)`.
   - **Sharp repair**: `Papers.arxiv_2204_11679.integrable_mul_exp_maxCyclicExponent`
     (`FrequencyDecayBounds.lean:464`) establishes the exact global $L^1$ integrability bound
     $\int F(\vec{\omega}) e^{\beta M_q(\vec{\omega})}\,d\vec{\omega} \le q \int F(\vec{\omega})
     e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}\,d\vec{\omega}$, while
     `maxCyclicExponent_single_coord`, `maxCyclicExponent_single_coord_ge`,
     `maxCyclicExponent_zero_coord_neg`, and `maxCyclicExponent_last_coord_pos` characterize the
     exact rate along every coordinate ray.

### Analytic Regularity and Local Unitary Modeling Notes

- **Continuum saddle-point regularity**: The continuum thermodynamic-limit theorems
  (`LaplaceSaddlePoint.lean`, `ContinuumFreeCumulants.lean`) formalize the physics saddle-point
  derivations (`Eq. (5)`–`Eq. (6)`, SM Sec. 3 & 5) under explicit global $C^2$ thermodynamic
  concavity ($s'' \le 0$) and positive heat capacity at the saddle density ($s'(e_\beta) = \beta$,
  $s''(e_\beta) < 0$), integrable dominating frequency envelopes for dominated convergence over
  $\mathbb{R}^{q-1}$, and a compact energy-density band $[e_{\min}, e_{\max}]$ with
  $s(e_{\min}), s(e_{\max}) \ge 0$ for $F_2$ in the $q = 4$ cactus and non-cactus limits. All of
  these conditions are proved jointly non-vacuous in `continuumFreeCumulants_nonvacuous` and
  `ExamplesAndNonVacuity.lean`.
- **Local unitary rotational invariance (Fig. 1)**: `ThermalCorrelators.lean` provides explicit
  diagonal phase cancellation (`phaseDiagonal`), while `LocalUnitaryAveraging.lean` lifts this
  both to Haar averaging over the full unitary group `Matrix.unitaryGroup ι ℂ` and to Haar
  averaging and energy-shell loop invariance over any block-diagonal local unitary subgroup
  `blockUnitaryGroup block`.

### Notation and Typographical Notes

Minor typographical slips in `main_arxiv.tex` resolved directly in the
formalized definitions and statements (without altering mathematical content):

- SM Sec. 5: prints $k^\beta(t_1) k^\beta(t_2 - t_3)$ without subscript `2`; formalized with
  the second-order thermal free cumulant $k_2^\beta$ (`thermalCorrelator_fin4_centered_eq`,
  `tendsto_continuumFin4Correlator_eq_mom4`).
- SM Sec. 3: omits factors of $i$ in the $t_2, \dots, t_{q-1}$ phase terms; formalized with
  $e^{i \sum_r \omega_{i_r i_{r+1}} t_r}$.
- SM Sec. 5: prints $\frac{1}{4}\omega_{14}$ instead of $\frac{1}{4}\omega_{34}$; formalized
  using the exact ladder identity `energy_zero_eq_avg_add_ladderShift`.
- SM Sec. 5: prints $S(E_{jk})$ in place of $S(E_{ik})$; formalized with the paired energy
  midpoint $(E_i + E_k)/2$ (`continuumFin4Pair02`).
