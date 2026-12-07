# Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of:

> Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor,  
> *Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions*,  
> `arXiv:2208.07155v1` (`cs.IT`, `math.IT`, 2022).

## Mathematical Scope

Every analytical definition, construction, remark, theorem, corollary, and appendix derivation in `SGF_NOMA_RS_v4.2_-_Arxiv.tex` (Sections II–III and Appendices A–B) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section II (System Model & CR-RSMA-SGF Protocol)**:
  - Ordered grant-free user (GFU) channel gains $|h_1|^2 \le \cdots \le |h_K|^2$ (`TauCeti.orderStatistic`), baseband superposition signal (`eq:y`), SINRs and achievable rates under SIC decoding order $x_{\ell,1} \to x_0 \to x_{\ell,2}$, uplink MAC sum-capacity boundary identity, and Remark 1 decoding-order reductions.
  - Broadcast interference threshold $\tau = \max\{0, \hat\tau\}$ (`eq:tau`), grant-based user (GBU) QoS constraint equivalence (`eq:constraint4`), optimal power and target-rate allocations $(\alpha^*, \beta^*)$ across Cases I–III, global constrained optimality of admitting $U_K$, Remark 1 equal admission probability $1/K$ under i.i.d. Rayleigh fading, Remark 2 strict achievable-rate dominance over CR-NOMA-SGF in Case II (`eq:R_NOMA_II`), and Remark 3 exact preservation of GBU OMA outage performance.
- **Section III & Appendices A–B (Non-Outage Zone, Exact Outage Probability & High-SNR Asymptotics)**:
  - Two-user MAC vertices $A, B, C$, non-outage and outage zones (`eq:non_outage_zone`), strict Triangle $ABC$ extension over CR-NOMA-SGF (Fig. 1), and unrestricted target-rate feasibility across both $\epsilon_0 \epsilon_s < 1$ and $\epsilon_0 \epsilon_s \ge 1$ (Remark 4, Fig. 2).
  - Exact stochastic modeling of independent circularly symmetric complex Gaussian channels (`TauCeti.Probability.properComplexGaussianMeasure 0 1`), finite-sample order-statistic interval probabilities, outage partition $P_{\rm out} = P_{\rm out}^{(\rm I)} + P_{\rm out}^{(\rm II)} + P_{\rm out}^{(\rm III)}$, and 1D Fubini integral reductions.
  - **Theorem 1 (`eq:Pout_GFU`)** and **Corollary 2 (exact formula, `eq:Pout_single`)**: closed-form outage probabilities for $K \ge 2$ and $K = 1$, proving Appendix A unconditionally for all $P_0, P_s, \hat R_0, \hat R_s > 0$.
  - **Theorem 2 (Eq. (31), `eq:Pout_app`)**, **Corollary 1**, **Corollary 2 (asymptotic part)**, and **Remark 7**: Appendix B high-SNR polynomial integral evaluations (`P_0 = P_s → ∞`), uniform remainder bounds, leading asymptotic $P_{\rm out}(P_s, P_s) \sim \epsilon_s^K / P_s^K$, and full multiuser diversity gain $K$ with zero outage floor (incorporating two algebraic repairs documented in `## Formalization Notes`).

Section IV presents Monte Carlo simulation plots corroborating the analytical theorems, and Section V is a narrative summary.

## Module Map

- [`Papers/arxiv-2208.07155.lean`](Papers/arxiv_2208_07155/): top-level umbrella importing all modules below.
- [`SystemModel.lean`](Papers/arxiv_2208_07155/SystemModel.lean): ordered channel gains, received signal, SINRs/rates, MAC capacity boundary, Remark 1 decoding-order reductions, and interference threshold $\tau$.
- [`ProtocolOptimality.lean`](Papers/arxiv_2208_07155/ProtocolOptimality.lean): optimal allocations $(\alpha^*, \beta^*)$, Case I–III rates, global constrained optimality, Remark 2 CR-NOMA-SGF comparison, and Remark 3 GBU OMA equivalence.
- [`NonOutageZone.lean`](Papers/arxiv_2208_07155/NonOutageZone.lean): MAC corners $A, B, C$, non-outage/outage zones, Triangle $ABC$ extension, unrestricted $\epsilon_0 \epsilon_s$ feasibility, and numerical rate-region witnesses.
- [`ChannelOrderStatistics.lean`](Papers/arxiv_2208_07155/ChannelOrderStatistics.lean): unit-rate exponential channel power gains from `properComplexGaussianMeasure 0 1` and exact i.i.d. order-statistic probabilities.
- [`OutageDecomposition.lean`](Papers/arxiv_2208_07155/OutageDecomposition.lean): outage event partition $P_{\rm out} = P_{\rm out}^{(\rm I)} + P_{\rm out}^{(\rm II)} + P_{\rm out}^{(\rm III)}$ and 1D Fubini integral reductions.
- [`ExactOutageTheorem.lean`](Papers/arxiv_2208_07155/ExactOutageTheorem.lean): Appendix A closed-form evaluations, Theorem 1 (`eq:Pout_GFU`), Corollary 2 exact formula (`eq:Pout_single`), and an intended-domain $K = 2$ Rayleigh witness.
- [`HighSNRApproximation.lean`](Papers/arxiv_2208_07155/HighSNRApproximation.lean): Appendix B polynomial integral identities (`app:Q0`–`app:QKp1`) and uniform high-SNR Taylor remainder bounds.
- [`HighSNRAsymptotics.lean`](Papers/arxiv_2208_07155/HighSNRAsymptotics.lean): Theorem 2 (Eq. (31), `eq:Pout_app`, repaired), Corollary 1 and Corollary 2 high-SNR asymptotics, Remark 7 diversity gain $K$, Remark 1 equal admission probability $1/K$, and compiling counterexamples for `## Formalization Notes`.

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source (`SGF_NOMA_RS_v4.2_-_Arxiv.tex`, `arXiv:2208.07155v1`) during formalization:

### 1. Omitted $\epsilon_0^2$ Factor in Appendix B (`app:QKm1`) and Theorem 2, Eq. (31) (`eq:Pout_app`)

- **Location**: `SGF_NOMA_RS_v4.2_-_Arxiv.tex`, Section III, Theorem 2, Eq. (31) (`eq:Pout_app`, line 492) and Appendix B (`app:QKm1`, line 860).
- **Issue**: When evaluating the second integral in line 858,
  $$-\frac{\varphi_0}{K-1} \int_{\eta_0}^{\eta_0(1+\epsilon_s)} \epsilon_0^{-(K-1)} (\epsilon_0^{-1} + 1) x \left(x - \frac{\epsilon_0}{P_s}\right)^{K-1} dx,$$
  via the substitution $x = \eta_0 t = (\epsilon_0 / P_s) t$ (with $dx = (\epsilon_0 / P_s) dt$), the prefactor $\epsilon_0^{-(K-1)}$ combines with $x \propto \epsilon_0$, $(x - \epsilon_0 / P_s)^{K-1} \propto \epsilon_0^{K-1}$, and $dx \propto \epsilon_0$ to yield $\epsilon_0^{-(K-1) + 1 + (K-1) + 1} = \epsilon_0^2$. Both `app:QKm1` (line 860) and `eq:Pout_app` (line 492) omit this $\epsilon_0^2$ factor, writing
  $$-\frac{\varphi_0 \epsilon_s^K (\epsilon_0^{-1} + 1) (K(1+\epsilon_s) + 1)}{P_s^{K+1} K(K-1)(K+1)}$$
  instead of
  $$-\frac{\varphi_0 \epsilon_0^2 \epsilon_s^K (\epsilon_0^{-1} + 1) (K(1+\epsilon_s) + 1)}{P_s^{K+1} K(K-1)(K+1)}.$$
  Because $\epsilon_0^2 (\epsilon_0^{-1} + 1) = \epsilon_0(1+\epsilon_0)$, the true sum of the two terms in `app:QKm1` simplifies to $\frac{\varphi_0 \epsilon_0 (1 + \epsilon_0) \epsilon_s^{K+1}}{P_s^{K+1} K(K-1)(K+1)}$.
- **Counterexample and formalization**: Formalized in [`HighSNRAsymptotics.lean`](Papers/arxiv_2208_07155/HighSNRAsymptotics.lean) as `erratum_theorem_two_missing_epsilon0_sq_counterexample`: for $K = 2$, $P_s = 1$, $\hat R_0 = 2$ ($\epsilon_0 = 3$), and $\hat R_s = 1$ ($\epsilon_s = 1$), the exact `app:QKm1` integral equals $4$, whereas the un-repaired source expression `highSNRApproxIIKSubOneSource 2 1 2 1` evaluates to $196 / 9 \ne 4$. The amended definition `highSNRApproxIIKSubOne` restores the $\epsilon_0^2$ factor and matches the integral identically (`integral_Ioo_poly_caseIIKSubOne`).

### 2. Omitted Summation $\sum_{k=1}^{K-2}$ in Theorem 2, Eq. (31) (`eq:Pout_app`)

- **Location**: `SGF_NOMA_RS_v4.2_-_Arxiv.tex`, Section III, Theorem 2, Eq. (31) (`eq:Pout_app`, line 486).
- **Issue**: When assembling the intermediate Case II high-SNR approximation `app:Qk` (line 836, valid for $1 \le k \le K-2$) into Theorem 2 (`eq:Pout_app`), the outer summation $\sum_{k=1}^{K-2}$ was omitted, leaving $k$ as an unbound index in the second term of `eq:Pout_app` and dropping a positive $O(P_s^{-(K+1)})$ contribution whenever $K \ge 3$.
- **Counterexample and formalization**: Formalized in [`HighSNRAsymptotics.lean`](Papers/arxiv_2208_07155/HighSNRAsymptotics.lean) as `erratum_theorem_two_k3_missing_sum_counterexample`: for $K = 3$, $P_s = 1$, $\hat R_0 = 1$, and $\hat R_s = 1$, the omitted sum $\sum_{k=1}^{3-2} \text{highSNRApproxIIk}(3, k, 1, 1, 1)$ evaluates to $1 \ne 0$. Restoring $\sum_{k=1}^{K-2}$ in `outageProbHighSNRApprox` yields the amended Theorem 2 (`theorem_two_high_snr_approx`).

### 3. Minor Intermediate Notation Typos in Appendix A and Duplicate Equation Label

- **Location**: `SGF_NOMA_RS_v4.2_-_Arxiv.tex`, Section II-A (lines 279 and 286) and Appendix A (lines 651, 709, 748).
- **Notes**:
  1. Equations (3) and (5) in Section II-A both carry the TeX label `eq:SINR_rs1`; they define $\gamma_{\ell,1}$ and $\gamma_{\ell,2}$, respectively, which are separated as `sinrGFU1` and `sinrGFU2` in [`SystemModel.lean`](Papers/arxiv_2208_07155/SystemModel.lean).
  2. In Appendix A, `ap:S0` (line 651) writes $\tilde\mu_5 = e^{-\frac{K(\eta_0 + \eta_s + \eta_0 \eta_s)}{P_s}}$ with $\eta_0, \eta_s$ in place of $\epsilon_0, \epsilon_s$, `ap:S_k_2` (line 709) uses $\ell$ as a dummy summation index while `ap:S_k_3` (line 718) renames it to $n$, and `ap:PDF_3` (line 748) writes $e^y$ for $e^{-y}$ in the joint PDF of $(|h_{K-1}|^2, |h_K|^2)$. None of these intermediate typos affect the final closed-form expressions in Theorem 1 (`eq:Pout_GFU`) or Corollary 2 (`eq:Pout_single`), which are verified directly in [`ExactOutageTheorem.lean`](Papers/arxiv_2208_07155/ExactOutageTheorem.lean).

## Source & Attribution

- **Title**: *Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions*
- **Author(s)**: Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, H. Vincent Poor
- **Copyright**: Copyright © 2022 Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07155 (`arXiv:2208.07155v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
