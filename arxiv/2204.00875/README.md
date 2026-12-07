# Lower bound for entropy production rate in stochastic systems far from equilibrium (`arXiv:2204.00875v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Domingos S. P. Salazar, *Lower bound for entropy production rate in stochastic systems far from equilibrium*, `arXiv:2204.00875v2` (`10.1103/PhysRevE.106.L032101`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled source `paper.tex` (`arXiv:2204.00875v2`, Domingos S. P. Salazar, *Lower bound for entropy production rate in stochastic systems far from equilibrium*) during formalization.

### 1. Eq. (23) (`paper.tex`, line 231): Omitted $1/z$ normalization factor in the near-equilibrium expansion

- **Compiled statement**: Immediately after deriving Eq. (21), $\overline{\pi} / z \ge 2 w \tanh^{-1}(w)$ (where $\overline{\pi}$ is the Schnakenberg entropy production rate, $z = \sum_{i < j} (W_{ij} p_j + W_{ji} p_i)$ is the dynamical activity, and $w = \frac{1}{z} \sum_{i < j} |W_{ij} p_j - W_{ji} p_i|$), Eq. (23) writes
  $$\overline{\pi} \ge B(w) \approx 2w^2 + \frac{2}{3}w^4 + \mathcal{O}(w^6),$$
  omitting the $1/z$ rescaling of $\overline{\pi}$ whenever $z \ne 1$.
- **Counterexample**: Formalized in `Papers.arxiv_2204_00875.exists_counterexample_eq23_unscaled` (`Papers/arxiv_2204_00875/MasterEquation.lean`). Consider a two-state continuous-time Markov chain on `Fin 2` with symmetric transition rates $W_{01} = W_{10} = 1/2$ ($W_{00} = W_{11} = 0$) and state distribution $p = (3/4, 1/4)$. Then $z = 1/2$, $w = 1/2$, $\overline{\pi} = \frac{1}{4} \ln 3 \approx 0.27465$, whereas $B(w) = \frac{1}{2} \ln 3 \approx 0.54931 > \overline{\pi}$ (and $2w^2 = 1/2 > \overline{\pi}$).
- **Formalization**: Dividing $\overline{\pi}$ by the dynamical activity $z > 0$ restores validity for all continuous-time Markov jump processes:
  $$\frac{\overline{\pi}}{z} \ge B(w) \ge 2w^2 + \frac{2}{3}w^4,$$
  formalized in `Papers.arxiv_2204_00875.schnakenbergEntropyRate_div_ge_involutionKLBound` and `Papers.arxiv_2204_00875.schnakenbergEntropyRate_div_ge_quartic` (`Papers/arxiv_2204_00875/MasterEquation.lean`).

### 2. Eq. (31) (`paper.tex`, line 283): Dummy summation index typo $w_i$ inside $\tanh^{-1}$

- **Compiled statement**: Eq. (31) prints
  $$\sum_i q_i D(P_i \mid P_i') \ge 2 \sum_i q_i w_i \tanh^{-1}\!\left(\sum_j (q_j / \tau) w_i\right),$$
  using the outer index $w_i$ instead of the dummy summation variable $w_j$ inside $\sum_j (q_j / \tau) w_j$.
- **Formalization**: Replacing $w_i$ inside the inner sum over $j$ by $w_j$ gives the exact Jensen-convexity inequality for $\bar{w} = \sum_j (q_j / \tau) w_j$ with $\sum_j q_j = \tau > 0$:
  $$\sum_i q_i D(P_i \mid P_i') \ge \tau B(\bar{w}) = 2 \left(\sum_i q_i w_i\right) \tanh^{-1}\!\left(\sum_j (q_j / \tau) w_j\right),$$
  formalized in `Papers.arxiv_2204_00875.weighted_involution_speed_limit_bound` (`Papers/arxiv_2204_00875/TimeRotationAndSpeedLimit.lean`).

## Source & Attribution

- **Title**: *Lower bound for entropy production rate in stochastic systems far from equilibrium*
- **Author(s)**: Domingos S. P. Salazar
- **Copyright**: Copyright © 2022 Domingos S. P. Salazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00875 (`arXiv:2204.00875v2`); DOI: https://doi.org/10.1103/PhysRevE.106.L032101; arXiv cond-mat.stat-mech (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries in `paper.tex` (`arXiv:2204.00875v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproven stubs. Figure 1 in `paper.tex` illustrates numerical ODE trajectories for 2-, 3-, and 4-level systems alongside a comparison plot of $B(w)$ against Pinsker's and Bretagnolle–Huber's bounds; the plotted curves themselves are numerical visualizations, while the exact analytical master-equation dynamics, saturation properties, and bound comparisons for those systems are formalized in `MasterEquation.lean` and `BoundFunction.lean`.

## Module Map

| Module | Contents | Source (`paper.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_00875/BoundFunction.lean` | Properties of $B(w) = 2 w \tanh^{-1}(w)$, derivatives, strict convexity, Pinsker ($2 w^2$) & Bretagnolle–Huber ($-\ln(1 - w^2)$) comparisons, $2 w^2 + \frac{2}{3} w^4 \le B(w)$, and inverse $B^{-1}$ | Eqs. (2), (9)–(11), (23) |
| `Papers/arxiv_2204_00875/DiscreteTotalVariation.lean` | Normalized total variation $\Delta(P, Q) = \frac{1}{2} \sum_s |P(s) - Q(s)|$ on `PMF`s and Radon–Nikodym characterization | Eq. (3) |
| `Papers/arxiv_2204_00875/InvolutionTheorem.lean` | Discrete involution KL–TV inequality $D(P \mid P') \ge B(\Delta(P, P'))$ via involution orbit decomposition and Jensen's inequality | Eqs. (1)–(8) |
| `Papers/arxiv_2204_00875/InvolutionProperties.lean` | Two-level saturation, optimality, dominance over Pinsker & Bretagnolle–Huber, conjugate involution symmetry, and strict three-state gap witness | Eqs. (9)–(12) |
| `Papers/arxiv_2204_00875/MasterEquation.lean` | Application I: Markov master equation, Schnakenberg entropy production rate $\overline{\pi}$, dynamical activity $z$, normalized current $w$, $\overline{\pi}/z \ge B(w)$, two-level saturation, Eq. (23) counterexample, and Fig. 1 analytical dynamics | Eqs. (13)–(23), Fig. 1 |
| `Papers/arxiv_2204_00875/HeatExchange.lean` | Application II: two-point thermal bath heat exchange, exchange fluctuation theorem (XFT) bound, and reverse-flow probability bounds | Eqs. (17)–(19) |
| `Papers/arxiv_2204_00875/StochasticThermodynamics.lean` | Application III: discrete-time trajectory time-reversal, forward/backward entropy production, and irreversible work lower bound | Eqs. (24)–(28) |
| `Papers/arxiv_2204_00875/TimeRotationAndSpeedLimit.lean` | Application IV: demon-rotated distributions, equilibrium mimicry at $p = 1/2$, multi-distribution Jensen inequality, and thermodynamic speed limit on $\tau$ | Eqs. (29)–(31) |
| `Papers/arxiv_2204_00875/MeasurableInvolution.lean` | Appendix: general measurable-space entropy-production pushforward law, strong detailed fluctuation theorem, TV preservation, two-point DFT kernel, and general involution KL–TV bound | Eqs. (32)–(38) |
| `Papers/arxiv_2204_00875/ContinuousAppendix.lean` | Appendix: real-line ($S = \mathbb{R}$) density specialization $p'(s) = p(m(s)) |dm(s)/ds|$ and smooth hyperbolic-secant witness | Lines 294–328 |
| `Papers/arxiv_2204_00875.lean` | Umbrella module re-exporting all 10 modules | All |

## Paper-to-Lean Correspondence

| Paper Claim / Equation (`arXiv:2204.00875v2`) | Lean 4 Declaration (`Papers.arxiv_2204_00875.*`) | Module |
|:--- |:--- |:--- |
| KL divergence $D(P \mid P')$ & bound $B(w) = 2 w \tanh^{-1}(w)$ (Eqs. (1)–(2)) | `involutionKLBound`, `eInvolutionKLBound`, `involutionKLBound_eq_mul_log_div` | `BoundFunction.lean` |
| Normalized total variation $\Delta(P, P') = \frac{1}{2}\sum_s |P(s) - P'(s)|$ (Eq. (3)) | `tvDistHalf`, `tvDistHalf_pmf_eq_half_tsum` | `DiscreteTotalVariation.lean` |
| Detailed fluctuation symmetry & involution orbit reduction (Eqs. (4)–(8)) | `detailed_fluctuation_theorem`, `InvolutionOrbit`, `pairEntropyProd_eq_involutionKLBound_pairTotalVar` | `InvolutionTheorem.lean` |
| Main discrete involution theorem $D(P \mid P') \ge B(\Delta(P, P'))$ (Eq. (2)) | `involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf`, `eInvolutionKLBound_tvDistHalf_le_klDiv_pmf` | `InvolutionTheorem.lean` |
| Two-level saturation & optimality of $B(w)$ (Eq. (9)) | `exists_saturating_involution_of_mem_Ico`, `involutionKLBound_optimal` | `InvolutionProperties.lean` |
| Dominance over Pinsker ($2 w^2$) & Bretagnolle–Huber ($-\ln(1 - w^2)$) (Eqs. (10)–(11)) | `two_mul_sq_le_involutionKLBound`, `neg_log_one_sub_sq_le_involutionKLBound`, `involution_pinsker_dominance`, `involution_bretagnolleHuber_dominance` | `BoundFunction.lean`, `InvolutionProperties.lean` |
| Conjugate involution symmetry $D(P' \mid P) \ge B(\Delta(P', P))$ (Eq. (12)) | `conjInvolution`, `involutionKLBound_conjInvolution_le_klDiv` | `InvolutionProperties.lean` |
| Master equation, Schnakenberg entropy rate $\overline{\pi}$, activity $z$, current $w$ (Eqs. (13)–(16), (20)–(22)) | `masterEqRHS`, `schnakenbergEntropyRate`, `jumpActivity`, `currentGraphWeight`, `toReal_klDiv_edgeJumpPMF_eq_schnakenberg_div` | `MasterEquation.lean` |
| Master-equation entropy production rate bound $\overline{\pi}/z \ge B(w)$ (Eq. (21)) | `schnakenbergEntropyRate_div_ge_involutionKLBound`, `twoLevel_infTemp_saturation` | `MasterEquation.lean` |
| Near-equilibrium expansion $\overline{\pi}/z \ge 2 w^2 + \frac{2}{3} w^4$ (Eq. (23), repaired) | `schnakenbergEntropyRate_div_ge_quartic`, `exists_counterexample_eq23_unscaled` | `MasterEquation.lean` |
| Fig. 1 analytical dynamics & saturation for $N$-level infinite-temperature baths | `fig1Rate`, `fig1Prob`, `hasDerivAt_fig1Prob`, `fig1_bound_holds`, `fig1_twoLevel_saturation` | `MasterEquation.lean` |
| Two-point heat exchange & XFT entropy-production bound (Eqs. (17)–(19)) | `heat_exchange_involutionKLBound_le_toReal_klDiv`, `heat_exchange_xft_bound`, `probNegEntropyXFT_bounds_of_xft` | `HeatExchange.lean` |
| Trajectory time-reversal, $2 D(P \mid P') = \langle \Sigma \rangle_F + \langle \Sigma \rangle_B$, and irreversible work bound (Eqs. (24)–(28)) | `two_mul_klDiv_jointTrajectoryPMF_eq`, `tvDistHalf_jointTrajectoryPMF`, `stochastic_thermo_entropy_bound`, `irreversible_work_sum_bound` | `StochasticThermodynamics.lean` |
| Demon time rotation $Q = p P + (1 - p) P'$, equilibrium at $p = 1/2$, and inverse bound (Eqs. (29)–(30)) | `tvDistHalf_timeRotatedPMF`, `time_rotation_klDiv_chain`, `timeRotatedPMF_half_equilibrium`, `time_rotation_tvDistHalf_le_involutionKLBoundInv` | `TimeRotationAndSpeedLimit.lean` |
| Multi-distribution Jensen inequality & thermodynamic speed limit on $\tau$ (Eq. (31)) | `weighted_involution_speed_limit_bound`, `speed_limit_tau_ge_div_involutionKLBoundInv`, `speed_limit_tau_lower_bound` | `TimeRotationAndSpeedLimit.lean` |
| General measurable pushforward DFT, TV preservation, two-point DFT saturation, and general KL–TV bound (Eqs. (32)–(38)) | `entropyProdLaw_eq_withDensity_exp`, `tvDistHalf_entropyProdLaw_neg_eq`, `integral_id_twoPointDFTMeasure_eq_bound`, `involutionKLBound_tvDistHalf_le_toReal_klDiv_of_involutive` | `MeasurableInvolution.lean` |
| Continuous real-line ($S = \mathbb{R}$) density specialization & smooth witness (lines 294–328) | `withDensity_ofReal_map_involutive`, `involutionKLBound_half_integral_le_toReal_klDiv_real`, `sechTiltedDensity_witness_bound` | `ContinuousAppendix.lean` |
