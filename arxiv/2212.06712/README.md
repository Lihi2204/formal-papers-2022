# Analysis of the Outage Probability of Ground-Based Relaying for Satellite Systems (`arXiv:2212.06712v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical discrepancies identified in the source preprint *Analysis of the Outage Probability of Ground-Based Relaying for Satellite Systems* (`arXiv:2212.06712v1`, Hadi Hashemi, Beatriz Soret, and M. Carmen Aguayo-Torres) during formal verification.

### 1. Section II, Eq. (7): Quadrature Node Expression for $\delta_i$

- **Compiled location**: `arXiv:2212.06712v1`, Section II, Eq. (7) (`Main.tex`, line 112).
- **Statement in source**: In the finite-sum representation of the Fluctuating Two-Ray (FTR) squared-envelope density $f_{|H_{\mathrm{FTR}}|^2}(x)$, the source writes
  $$\delta_i = \frac{\Delta \cos((i-1)\pi)}{2M-1}, \qquad i = 1, \dots, M.$$
- **Why this is mathematically discrepant**: The Lagrange-interpolation approximation of Romero-Jerez et al. (2017) cited by the paper samples $\cos\theta$ on $[0, \pi]$ at Chebyshev-type nodes $\theta_i = \frac{(i-1)\pi}{2M-1}$, giving $\delta_i = \Delta \cos\!\left(\frac{(i-1)\pi}{2M-1}\right)$. Placing the division by $2M-1$ outside $\cos(\cdot)$ replaces $\cos((i-1)\pi/(2M-1))$ with $(-1)^{i-1}/(2M-1)$, which does not match the Chebyshev nodes for $M \ge 2$.
- **Formal counterexample**: `Papers.arxiv_2212_06712.erratum_eq7_node_mismatch` in `Papers/arxiv_2212_06712/OutageProbability.lean` constructs an explicit valid FTR channel parameter tuple $(m = 1, V_1 = 1, V_2 = 1/2, \sigma = \sqrt{5/8})$ with $K = 1$, $\Delta = 4/5$, and $M = 2$, proving that at $i = 2$ the literal source expression evaluates to $-4/15$ whereas the intended Romero-Jerez node evaluates to $2/5 \ne -4/15$.
- **Repair formalized**: `Papers/arxiv_2212_06712/FTRChannel.lean` and `Papers/arxiv_2212_06712/OutageProbability.lean` formalize both the literal source expression (`ftrNodePaper`, `ftrSqPDFPaper`, `ftrOutagePaper`, whose total mass `integral_ftrSqPDFPaper_eq_one` is still proved equal to $1$) and the intended Romero-Jerez node formulation (`ftrNodeApprox`, `ftrSqPDFApprox`, `ftrOutageApprox`, establishing nonnegativity for $M \le 4$ in `ftrSqPDFApprox_nonneg_of_le_four` and end-to-end outage properties in `ftrOutageApprox_lt_one`, `perfectTotalOutage_lt_imperfect_approx`, and `perfectTotalOutage_anti_snr_approx`).

### 2. Section III-A, Eq. (8): Normalization Exponent in the Perfect-CSI Precoder

- **Compiled location**: `arXiv:2212.06712v1`, Section III-A, Eq. (8) (`Main.tex`, line 124).
- **Statement in source**: Under perfect channel state information (CSI), the source writes the maximum-ratio transmission (MRT) precoding vector as
  $$\boldsymbol{w} = \frac{\boldsymbol{h}_{sr}^*}{\sqrt{\|\boldsymbol{h}_{sr}\|_2}},$$
  and immediately deduces in Eq. (9) (`Main.tex`, line 129) that $y_{sr} = \sqrt{P_s G \|\boldsymbol{h}_{sr}\|_2}\,s + n$ and $\Lambda_r = \frac{P_s G (|h_{sr,1}|^2 + |h_{sr,2}|^2)}{N_0}$.
- **Why this is mathematically discrepant**: Under the standard Euclidean norm $\|\boldsymbol{h}_{sr}\|_2 = \sqrt{|h_{sr,1}|^2 + |h_{sr,2}|^2}$, dividing $\boldsymbol{h}_{sr}^*$ by $\sqrt{\|\boldsymbol{h}_{sr}\|_2}$ produces a vector of squared Euclidean norm $\|\boldsymbol{h}_{sr}\|_2$ rather than a unit-norm transmit precoder ($\|\boldsymbol{w}\|_2 = 1$), and yields $\boldsymbol{h}_{sr}^T \boldsymbol{w} = \|\boldsymbol{h}_{sr}\|_2^{3/2}$ rather than $\|\boldsymbol{h}_{sr}\|_2$. Unit transmit power normalization and Eq. (9) require dividing by $\|\boldsymbol{h}_{sr}\|_2 = \sqrt{|h_{sr,1}|^2 + |h_{sr,2}|^2}$ (i.e. interpreting $\|\boldsymbol{h}_{sr}\|_2$ in Eq. (8) as the squared Euclidean norm $\|\boldsymbol{h}_{sr}\|_2^2$).
- **Formal counterexample**: `Papers.arxiv_2212_06712.erratum_eq8_mrt_norm` in `Papers/arxiv_2212_06712/OutageProbability.lean` evaluates the literal formula $\boldsymbol{w}_{\mathrm{lit}} = \boldsymbol{h}^* / \sqrt{\|\boldsymbol{h}\|_2}$ at $\boldsymbol{h} = (2, 0) \in \mathbb{C}^2$, proving $\|\boldsymbol{w}_{\mathrm{lit}}\|_2^2 = 2 \ne 1$ whereas the normalized MRT precoder `perfectCSIPrecoder h` satisfies $\|\boldsymbol{w}\|_2^2 = 1$.
- **Repair formalized**: `Papers/arxiv_2212_06712/RelaySNR.lean` defines `perfectCSIPrecoder h` with Euclidean norm denominator $\sqrt{|h_1|^2 + |h_2|^2}$, proving unit norm (`perfectCSIPrecoder_normSq`), the exact received signal identity (`perfectCSIRelaySignal_eq`), and the resulting post-combining SNR $\Lambda_r = \bar{\rho}(|h_{sr,1}|^2 + |h_{sr,2}|^2)$ (`perfectCSIRelaySNR_eq_sum`).

## Source & Attribution

- **Title**: *Analysis of the Outage Probability of Ground-Based Relaying for Satellite Systems*
- **Author(s)**: Hadi Hashemi, Beatriz Soret, M. Carmen Aguayo-Torres
- **Copyright**: Copyright © 2022 Hadi Hashemi, Beatriz Soret, M. Carmen Aguayo-Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06712 (`arXiv:2212.06712v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes the analytical derivations of Hashemi, Soret, and Aguayo-Torres (`arXiv:2212.06712v1`) for a two-hop decode-and-forward (DF) satellite-terrestrial relay system in which a two-antenna satellite transmits over Shadowed-Rician (SR) fading links to a ground relay, which decodes and forwards over a single-antenna Fluctuating Two-Ray (FTR) millimeter-wave link to the destination.

All theorems and lemmas in `Papers/arxiv_2212_06712/` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2212_06712.ChannelModels` | Section II, Eqs. (1)–(5) | `SRChannelParams`, `srSqPDFKummer`, `srSqPDF`, `srSqPDFKummer_eq_srSqPDF`, `srBasebandChannel`, `hasLaw_normSq_srBasebandChannel`, `hasLaw_norm_srBasebandChannel`, `decodingThreshold` |
| `Papers.arxiv_2212_06712.FTRChannel` | Section II, Eqs. (6)–(7) | `FTRChannelParams`, `ftrBasebandChannel`, `integral_normSq_ftrBasebandChannel`, `ftrNodeApprox`, `ftrNodePaper`, `ftrSqPDFApprox`, `ftrSqPDFPaper`, `integral_ftrSqPDFApprox_eq_one`, `ftrSqPDFApprox_nonneg_of_le_four` |
| `Papers.arxiv_2212_06712.RelaySNR` | Section III, Eqs. (8)–(18) | `perfectCSIPrecoder`, `perfectCSIRelaySignal_eq`, `perfectCSIRelaySNRPDF`, `hasLaw_perfectCSIRelaySNR`, `imperfectCSIPrecoder`, `imperfectCSIRelaySignal_eq`, `amplitudeSumPDF`, `hasLaw_totalChannelAmplitude`, `imperfectCSIRelaySNRPDF`, `hasLaw_imperfectCSIRelaySNR`, `cdf_perfectCSIRelaySNR_le_imperfect` |
| `Papers.arxiv_2212_06712.RelayOutage` | Sections IV-A and IV-B, Eqs. (20)–(23) | `perfectCSIRelayOutage`, `perfectCSIRelayOutage_eq_measureReal`, `imperfectCSIRelayOutage`, `imperfectCSIRelayOutage_eq_measureReal`, `perfectCSIRelayOutage_le_imperfect`, `perfectCSIRelayOutage_lt_imperfect` |
| `Papers.arxiv_2212_06712.OutageProbability` | Section IV (Eq. (19)) and Section IV-C (Eqs. (24)–(25)) | `totalOutageProb`, `measureReal_union_prod_eq_totalOutageProb`, `ftrOutageApprox`, `ftrPhysicalOutage`, `perfectTotalOutage_lt_imperfect_approx`, `perfectTotalOutage_lt_imperfect_physical`, `perfectTotalOutage_anti_snr_approx`, `imperfectTotalOutage_anti_snr_approx`, `erratum_eq7_node_mismatch`, `erratum_eq8_mrt_norm` |

## Scope & Verification

- **Formalized results**: Every analytical probability density function, closed-form integral identity, end-to-end outage probability formula, strict CSI outage comparison, and monotonicity property in Sections II–IV of `arXiv:2212.06712v1` is formalized and verified from first principles. Numerical simulation plots in Section V (Figs. 2–5) are empirical Monte-Carlo/curve illustrations and are outside the scope of deductive theorem statements.
- **Discrepancies documented in `## Formalization Notes`**: Two minor typographical discrepancies in Sections II and III-A of `arXiv:2212.06712v1` (the quadrature node placement in Section II, Eq. (7) and the square-root norm exponent in the perfect-CSI precoder of Section III-A, Eq. (8)) are documented with formal counterexamples and amended formulations in `## Formalization Notes`.
