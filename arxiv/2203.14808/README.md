# On Anomalous Diffusion of Devices in Molecular Communication Network

Lean 4 formalization of the analytical definitions and results of *On Anomalous Diffusion of Devices in Molecular Communication Network* (`arXiv:2203.14808v1`).

## Formalization Notes

1. **Closed-form prefactors and exponent in Section II, Eq. (4)**:
   - **Compiled source statement**: In Section II, the folded-normal distance density in Eq. (2) uses standard deviation $\sigma_k = \sqrt{2 k T_s^\alpha D_{t,r}}$, so $\sigma_k^2 = 2 b$ where $b = k D_{t,r} T_s^\alpha$ and $a = D_{m,r} t_h^\alpha$. Evaluating the integral in Eq. (3) on $(0, \infty)$ is stated in Eq. (4) as:
     $$\overline{f_{T_h}(t_h; k)} = \frac{a b e^{-r_0^2 / (2b)}}{t_h \pi (a + b)} + \frac{r_0}{t_h} \sqrt{\frac{1}{4 \pi (a + b)^3}} \exp\!\left(\frac{-r_0^2}{4 (a + b)}\right) \mathrm{erf}\!\left(\frac{r_0}{2}\sqrt{\frac{a}{b(a + b)}}\right).$$
   - **Note**: Substituting $\sigma_k^2 = 2b$ (so $2\sigma_k^2 = 4b$ and $1/\sqrt{2\pi\sigma_k^2} = 1/\sqrt{4\pi b}$) into the exact Gaussian-moment integral in Eq. (3) yields:
     $$\int_{0}^{\infty} f_{T_h}(t_h \mid r_k) f_{R_k}(r_k)\, dr_k = \frac{\sqrt{a b}\, e^{-r_0^2 / (4b)}}{t_h \pi (a + b)} + \frac{r_0 a}{t_h} \sqrt{\frac{1}{4 \pi (a + b)^3}} \exp\!\left(\frac{-r_0^2}{4 (a + b)}\right) \mathrm{erf}\!\left(\frac{r_0}{2}\sqrt{\frac{a}{b(a + b)}}\right).$$
     Specifically, in the printed formula Eq. (4):
     - the first term has $a b$ instead of $\sqrt{a b}$ in the numerator and $-r_0^2 / (2b)$ instead of $-r_0^2 / (4b)$ in the exponential; and
     - the second term omits the factor $a$ in the numerator $r_0 a / t_h$ (which is also required for dimensional consistency in $\mathrm{s}^{-1}$ and for recovering the static density Eq. (1) in the limit $b \to 0^+$ stated immediately after Eq. (4)).
   - **Formalization**:
     - `Papers.arxiv_2203_14808.printedAvgFHTDEq18A` records the verbatim expression printed in Eq. (4).
     - `Papers.arxiv_2203_14808.printedAvgFHTDEq18A_ne_avgFHTDIntegral` (`FirstHittingTime.lean`) proves that at $(D_{m,r}, D_{t,r}, T_s, \alpha, r_0, t_h, k) = (4, 1, 1, 1, 0, 1, 1)$, `printedAvgFHTDEq18A` evaluates to $4 / (5\pi)$ whereas the integral `avgFHTDIntegral` equals $2 / (5\pi)$.
     - `Papers.arxiv_2203_14808.avgFHTDClosedForm` and `Papers.arxiv_2203_14808.avgFHTDIntegral_eq_closedForm` state and prove the exact closed-form identity, and `Papers.arxiv_2203_14808.tendsto_avgFHTDClosedForm_static` proves that it converges to `staticFHTD` (Eq. (1)) as $D_{tx}, D_{rx} \to 0^+$.

2. **Sub-diffusive normalization of the static first hitting time density (Section II, Eq. (1)) and cumulative hitting probability $F_h(\infty) = 1$ (Section III, Eq. (6))**:
   - **Compiled source statement**: Section II, Eq. (1) writes the static first hitting time density for time-scaled Brownian motion with anomalous exponent $\alpha \in (0, 2]$ as
     $$f_{T_h}(t_h \mid r_k) = \frac{r_k}{\sqrt{4 \pi D_{m,r} t_h^{\alpha + 2}}} \exp\!\left(\frac{-r_k^2}{4 D_{m,r} t_h^\alpha}\right),$$
     and Section III, Eq. (6) uses $F_h(\infty) = 1$ in defining the erasure probabilities $\epsilon_0 = F_h(\infty) - F_h(T_u)$ and $\epsilon_1 = F_h(\infty - T_1) - F_h(T_u - T_1)$.
   - **Note**: Substituting $u = r_k / \sqrt{4 D_{m,r} t_h^\alpha}$ gives $du = -\frac{\alpha}{2} r_k (4 D_{m,r})^{-1/2} t_h^{-\alpha/2 - 1}\, dt_h$, so on $(0, \infty)$ the unnormalized expression in Eq. (1) integrates to
     $$\int_{0}^{\infty} f_{T_h}(t_h \mid r_k)\, dt_h = \frac{1}{\alpha}$$
     rather than $1$ whenever $\alpha \ne 1$ (carrying a missing prefactor $\alpha$ in Eq. (1)). Consequently, for sub-diffusion ($0 < \alpha < 1$), $1/\alpha > 1$ and the unnormalized cumulative hitting probability $F_h(t) = \int_0^t \overline{f_{T_h}(t_h; k)}\, dt_h$ approaches $1/\alpha > 1$ as $t \to \infty$, exceeding $1$ at finite times.
   - **Formalization**:
     - `Papers.arxiv_2203_14808.integral_Ioi_staticFHTD` (`ChannelModel.lean`) proves $\int_0^\infty f_{T_h}(t_h \mid r_k)\, dt_h = 1 / \alpha$ for all $D_{m,r} > 0$, $\alpha > 0$, and $r_k > 0$ (specializing to $1$ for normal diffusion $\alpha = 1$ in `integral_Ioi_staticFHTD_normal`).
     - `Papers.arxiv_2203_14808.hittingProb_le_inv_alpha` (`HittingProbability.lean`) proves $F_h(t) \le 1 / \alpha$ for all $\alpha > 0$ and $t \ge 0$, and `Papers.arxiv_2203_14808.hittingProb_le_one_of_one_le` proves $F_h(t) \le 1$ unconditionally for normal diffusion and super-diffusion ($\alpha \ge 1$).
     - `Papers.arxiv_2203_14808.one_lt_hittingProb_subdiffusion_witness` (`HittingProbability.lean`) proves that at $\alpha = 1/2$ and $(D_{m,r}, D_{t,r}, T_s, r_0, k, t) = (1, 1, 1, 0, 1, 16)$, $F_h(16) = \frac{4}{\pi}\arctan 2 > 1$.
     - `Papers.arxiv_2203_14808.hittingProb_timingProbs_valid` and `Papers.arxiv_2203_14808.scaledHittingProb_timingProbs_valid` (`AchievableRate.lean`) prove the Section III simplex bounds directly for $\alpha \ge 1$ and for $\alpha$-normalized $t \mapsto \alpha F_h(t)$ across all $\alpha > 0$.

## Source & Attribution

- **Title**: *On Anomalous Diffusion of Devices in Molecular Communication Network*
- **Author(s)**: Lokendra Chouhan, Prabhat Kumar Upadhyay, Prabhat Kumar Sharma, Anas M. Salhab
- **Copyright**: Copyright © 2022 Lokendra Chouhan, Prabhat Kumar Upadhyay, Prabhat Kumar Sharma, Anas M. Salhab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14808 (`arXiv:2203.14808v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All analytical results in Sections II and III of `arXiv:2203.14808v1` (Eqs. (1)–(11)) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2203_14808`, built on Gaussian measure (`ProbabilityTheory.gaussianReal`), error-function (`TauCeti.Real.erf`), and discrete-channel capacity (`InformationTheory.DiscreteChannel`, `InformationTheory.infoCapacity`) definitions.
- Numerical simulation plots and Monte Carlo particle-based simulation (SPBS) trajectories reported in Figures 1–4 are outside the scope of theorem formalization; the exact underlying analytical densities, cumulative hitting probability, and mutual-information expressions plotted in those figures are proved directly.
- See `## Formalization Notes` for two algebraic discrepancies identified in `arXiv:2203.14808v1` (in the closed-form prefactors and exponent of Section II, Eq. (4), and in the unnormalized sub-diffusive total mass $1/\alpha > 1$ of Section II, Eq. (1) for $0 < \alpha < 1$), together with verified counterexamples and exact repairs.

## Module Map

- [Papers/arxiv_2203_14808.lean](Papers/arxiv_2203_14808/): Root umbrella module re-exporting all submodules.
- [ChannelModel.lean](Papers/arxiv_2203_14808/ChannelModel.lean): Time-scaled Brownian motion mean square displacement $\mathrm{MSD}_\phi(t) = 2 D_\phi t^\alpha$, instantaneous diffusion coefficient $D_\phi(t) = \alpha t^{\alpha - 1} D_\phi$ (`hasDerivAt_half_msd`), static first hitting time density (`staticFHTD`, Eq. (1), including total mass `integral_Ioi_staticFHTD` $= 1/\alpha$ and normal-diffusion normalization `integral_Ioi_staticFHTD_normal`), $k$-step Gaussian displacement sums (`hasLaw_sum_increments`, `hasLaw_relDisp`), and the folded-normal inter-device distance density $f_{R_k}(r_k)$ (`distancePDF`, Eq. (2), `integral_Ioi_distancePDF_eq_one`, `gaussianReal_abs_mem_eq_integral`).
- [FirstHittingTime.lean](Papers/arxiv_2203_14808/FirstHittingTime.lean): Effective relative diffusion coefficients $D_{t,r}$ and $D_{m,r}$, averaged mobile first hitting time density integral $\overline{f_{T_h}(t_h; k)}$ (`avgFHTDIntegral`, Eq. (3)), exact closed-form evaluation (`avgFHTDClosedForm`, `avgFHTDIntegral_eq_closedForm`) in terms of `TauCeti.Real.erf`, concrete discrepancy witness for verbatim Eq. (4) (`printedAvgFHTDEq18A_ne_avgFHTDIntegral`), and static transceiver limit recovering Eq. (1) (`tendsto_avgFHTDClosedForm_static`).
- [HittingProbability.lean](Papers/arxiv_2203_14808/HittingProbability.lean): Cumulative hitting probability $F_h(t)$ (`hittingProb`), monotonicity on $[0, \infty)$ (`monotoneOn_hittingProb`), total mass bound $F_h(t) \le 1/\alpha$ (`hittingProb_le_inv_alpha`), unit bound $F_h(t) \le 1$ for normal diffusion and super-diffusion $\alpha \ge 1$ (`hittingProb_le_one_of_one_le`), and sub-diffusive witness $1 < F_h(16)$ at $\alpha = 1/2$ (`one_lt_hittingProb_subdiffusion_witness`).
- [AchievableRate.lean](Papers/arxiv_2203_14808/AchievableRate.lean): Timing-modulation transition and erasure probabilities $p_0, p_1, \epsilon_0, \epsilon_1$ (Eqs. (5)–(6), `timingProbs_valid`), output symbol probabilities (Eqs. (9)–(11), `outputProb_sum_eq_one`, `outputProb_nonneg`), discrete memoryless timing channel on `InformationTheory.DiscreteChannel Bool (Option Bool)` (`timingChannel`), base-$2$ mutual information (Eq. (8), `channelMutualInfo_timingChannel_eq`), achievable information rate (Eq. (7), `achievableInfoRate`, `exists_optimal_bernoulliInput`, `achievableInfoRate_pureBEC`), end-to-end bridges from `hittingProb` (`hittingProb_timingProbs_valid` for $\alpha \ge 1$ and `scaledHittingProb_timingProbs_valid` for all $\alpha > 0$), and an explicit positive-rate channel example (`exists_intended_timingChannel_witness`).
