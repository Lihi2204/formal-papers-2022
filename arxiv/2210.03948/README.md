# Optimizing the Placement and Beamforming of RIS in Cellular Networks: A System-Level Modeling Perspective

## Formalization Notes

The notes below record two minor typographical formula discrepancies observed in the compiled LaTeX
source `main_let.tex` of `arXiv:2210.03948v1`, together with their
compiling Lean 4 counterexamples and amended statements in
`Papers.arxiv_2210_03948.Beamforming`.

### 1. Co-Phasing Angle Formula in Remark 1 (Equation (9), `main_let.tex:336`)

- **Source location**: `main_let.tex`, line 336, Equation (9), in the proof of Remark 1
  (lines 323–347) in `arXiv:2210.03948v1`.
- **Observation**: Equation (9) prints the optimal phase-shift expression as
  $$\mathbf{\Theta}_{\mathrm{opt}} = \exp\left(j\left(\angle \mathbf{H}_k^H - \angle(\mathbf{F}_k^H + \mathbf{G})\right)\right),$$
  writing the phase of the sum $\angle(\mathbf{F}_k^H + \mathbf{G})$ rather than the sum of the
  phases $\angle \mathbf{F}_k^H + \angle \mathbf{G} = \angle(F_{k,n}^* G_n)$ of each cascaded
  reflected product $F_{k,n}^* G_n$. In the immediately following step (`main_let.tex:341–343`),
  the proof substitutes $\mathbf{\Theta}_{\mathrm{opt}}$ into
  $\mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta}_{\mathrm{opt}} \mathbf{G}$ to obtain
  $|\mathbf{H}_k^H|\angle \mathbf{H}_k^H + |\mathbf{F}_k^H| |\mathbf{G}| \angle \mathbf{H}_k^H$,
  which corresponds to the product co-phasing angle
  $\theta_{n,\mathrm{opt}} = \arg(H_k) - \arg(F_k(n)\, G(n))$.
- **Lean 4 counterexample and amended statement**:
  - `Papers.arxiv_2210_03948.cophasing_angle_of_sum_suboptimal_counterexample` proves that for
    $N = 1$, $H_k = 1$, $F_k(0) = i$, and $G(0) = i$, using $\arg(H_k) - \arg(F_k(0) + G(0))$ gives
    effective channel power $\|h_k\|^2 = 2$, which is strictly smaller than the maximum channel
    power $(\|H_k\| + \|F_k(0)\| \|G(0)\|)^2 = 4$.
  - `Papers.arxiv_2210_03948.optimalPhaseShift`,
    `Papers.arxiv_2210_03948.norm_scalarEquivChannel_optimalPhaseShift`,
    `Papers.arxiv_2210_03948.achievableDataRate_optimalPhaseShift`, and
    `Papers.arxiv_2210_03948.achievableDataRate_le_idealAchievableDataRate` formalize the
    product co-phasing angle $\theta_{n,\mathrm{opt}} = \arg(H_k) - \arg(F_k(n)\, G(n))$ and prove
    that it attains the global maximum channel gain and maximum achievable data rate (Equation (8)).

### 2. Array-Size Factor $N$ in Lemma 2 (Equation (10), `main_let.tex:350` vs. Equation (12), `main_let.tex:375`)

- **Source location**: `main_let.tex`, line 350, Equation (10) in the statement of Lemma 2,
  compared with line 375, Equation (12) in the proof of Lemma 2 in `arXiv:2210.03948v1`.
- **Observation**: In the proof of Lemma 2 (`main_let.tex:365–375`), the sum over the $N$ RIS
  elements is derived as
  $$\mathbf{F}_k^H \mathbf{\Theta}_{\mathrm{opt}}^D \mathbf{G} = \sum_{n=1}^N e^{j\theta_n^e} r_n = N \mathrm{sinc}\left(\frac{\pi}{D}\right) \mathbb{E}[r_i],$$
  leading to Equation (12) (`main_let.tex:375`):
  $$\|\mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta}_{\mathrm{opt}}^D \mathbf{G}\|^2 = \left| |\mathbf{H}_k^H| + N \mathrm{sinc}\left(\frac{\pi}{D}\right) \mathbb{E}[r_i] \right|^2.$$
  In the displayed rate formula Equation (10) in the statement of Lemma 2 (`main_let.tex:350`),
  the factor $N$ multiplying $\mathbb{E}[r_i]\mathrm{sinc}(\frac{\pi}{D})$ is omitted:
  $$\log_2\left(1 + P_t \frac{\big| |\mathbf{H}_k^H| + \mathbb{E}[r_i]\mathrm{sinc}(\frac{\pi}{D}) \big|^2}{\mathbf{\Xi}_k}\right).$$
- **Lean 4 counterexample and amended statement**:
  - `Papers.arxiv_2210_03948.discretePhase_unscaled_ne_sum_counterexample` proves that for
    $N = 2$ RIS elements, $D = 2$ discrete phase levels, $P_t = 1$, $\Xi_k = 1$, $H_k = 1$, and
    unit mean reflected amplitude $\mathbb{E}[|r_i|] = 1$, the $N$-scaled rate from Equation (12)
    and the unscaled expression in Equation (10) are strictly unequal.
  - `Papers.arxiv_2210_03948.norm_sq_direct_add_discreteExpectedReflected`,
    `Papers.arxiv_2210_03948.discreteAchievableDataRate`, and
    `Papers.arxiv_2210_03948.discreteAchievableDataRate_eq_from_expectedChannel` formalize the
    $N$-element expected channel power and achievable data rate matching Equation (12),
    alongside the almost-sure Strong Law of Large Numbers limit
    `Papers.arxiv_2210_03948.ae_tendsto_discreteReflectedAvg_sinc_mul_mean` and the unscaled
    specialization `Papers.arxiv_2210_03948.discreteAchievableDataRateUnscaled`.

## Source & Attribution

- **Title**: *Optimizing the Placement and Beamforming of RIS in Cellular Networks: A System-Level Modeling Perspective*
- **Author(s)**: Pavan Reddy M., SaiDhiraj Amuru, Kiran Kuchi
- **Copyright**: Copyright © 2022 Pavan Reddy M., SaiDhiraj Amuru, Kiran Kuchi. Retained original notice from `main_let.tex`: *"© This work has been submitted to the IEEE for possible publication. Copyright may be transferred without notice, after which this version may no longer be accessible."*
- **Source**: https://arxiv.org/abs/2210.03948 (`arXiv:2210.03948v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, geometric
placement analysis, beamforming designs, and asymptotic achievable rate theorems of
`arXiv:2210.03948v1`. All declarations are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Section-to-Module Mapping

| Paper Section / Result (`main_let.tex`) | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A: System Model, Equivalent MIMO Channel (Eq. 4), Discrete Phase Codebook (Eq. 5), and Downlink Received Signal (Eq. 6) | `Papers.arxiv_2210_03948.SystemModel` | `phaseShiftFactor`, `phaseShiftSet`, `passiveReflectionSet`, `discretePhaseFinset`, `discretePhaseSet`, `exists_discretePhase_quantization_error`, `phaseShiftMatrix`, `phaseShiftMatrix_hadamardProd`, `equivChannel`, `transmittedSignal`, `receivedSignal`, `noiseCovariance` |
| Section II-B & Table I: 3D Far-Field Channel Model (Eqs. 1–3), Spherical Unit Wavevector (Eq. 7), and UMa Simulation Parameters | `Papers.arxiv_2210_03948.SystemModel` | `sphericalUnitVec`, `norm_sphericalUnitVec`, `spatialPhaseFactor`, `dopplerPhaseFactor`, `directChannel3D`, `bsToRisChannel3D`, `risToUserChannel3D`, `norm_bsToRisChannel3D_le_of_passive`, `SimulationParams`, `table1SimulationParams` |
| Section III-A: Proposed Three-Sector RIS Organization and Lemma 1 (Figs. 2–3) | `Papers.arxiv_2210_03948.Placement` | `proposedSectorBoresight`, `conventionalSectorBoresight`, `proposedBsRisDist`, `conventionalBsRisDist`, `proposedBsRisDist_lt_conventionalBsRisDist`, `risReflectionAmplitude`, `risReflectionAmplitude_eq_one_iff_of_mem_Icc`, `circlePoint`, `circularSector`, `sectorArcAB`, `dist_sectorMidpointD_le_of_mem_circularSector`, `radius_lt_dist_sectorVertexB_of_pos_angle`, `radius_lt_dist_sectorVertexA_of_neg_angle`, `forall_mem_circularSector_dist_le_radius_iff`, `worstCaseSectorDist_sectorMidpointD`, `unique_optimal_ris_placement_on_sectorArcAB` |
| Section III-B: Predefined Beam Codebook and Remark 1 (Ideal Phase Shifters, Eqs. 8–9) | `Papers.arxiv_2210_03948.Beamforming` | `scalarEquivChannel`, `equivChannel_one_one_eq_scalarEquivChannel`, `bestBeamChannelGain`, `exists_bestBeam_achieving_max`, `optimalPhaseShift`, `optimalReflectedTerm`, `norm_scalarEquivChannel_le_idealChannelAmplitude`, `norm_scalarEquivChannel_optimalPhaseShift`, `idealAchievableDataRate`, `achievableDataRate_optimalPhaseShift`, `achievableDataRate_le_idealAchievableDataRate` |
| Section III-B: Lemma 2 ($D$-Level Discrete Phase Shifters, Eqs. 10–12) | `Papers.arxiv_2210_03948.Beamforming` | `discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm`, `integral_sin_quantizationInterval_eq_zero`, `uniformPhaseError_expectation_cos_eq_sinc`, `uniformPhaseError_expectation_phaseShiftFactor_eq_sinc`, `ae_tendsto_discreteReflectedAvg_sinc_mul_mean`, `norm_sq_direct_add_discreteExpectedReflected`, `discreteAchievableDataRate`, `discreteAchievableDataRate_eq_from_expectedChannel` |
| Section III-B: Lemma 3 (Random Phase Shifters, Eq. 13) | `Papers.arxiv_2210_03948.Beamforming` | `sinc_pi_div_one`, `randomPhase_expectation_phaseShiftFactor_eq_zero`, `randomPhase_channelGain_eq_noRis`, `discreteAchievableDataRate_one_eq_noRisDataRate`, `discreteAchievableDataRate_one_independent_of_N` |
| Section IV: Coupling Loss, Multi-Cell SINR (Eq. 14), and Asymptotic Convergence in $D$ and $N$ | `Papers.arxiv_2210_03948.Beamforming` | `couplingLossDb`, `couplingLossLinear`, `couplingLossLinear_optimalPhaseShift_le`, `multicellSINR`, `multicellSpectralEfficiency`, `multicellSINR_zero_interference`, `multicellSINR_lt_achievableSNR_of_pos_interference`, `tendsto_sinc_pi_div_atTop`, `tendsto_discreteAchievableDataRate_atTop_ideal`, `strictMono_discreteAchievableDataRate_elements` |
