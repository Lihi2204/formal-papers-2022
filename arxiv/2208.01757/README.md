# Conditional Contact Angle Distribution in LEO Satellite-Relayed Transmission (`arXiv:2208.01757v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruibo Wang, Anna Talgat, Mustafa A. Kishk, and Mohamed-Slim Alouini, *"Conditional Contact Angle Distribution in LEO Satellite-Relayed Transmission"* (`arXiv:2208.01757v1`).

## Scope & Verification

All definitions, intermediate geometric and measure-theoretic lemmas, theorems, corollaries, non-vacuity witnesses, and formalization notes counterexamples are formalized in Lean 4 inside `namespace Papers.arxiv_2208_01757` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Papers/arxiv_2208_01757.lean`**: Root module re-exporting all formalization components.
- **`Papers/arxiv_2208_01757/SystemModel.lean`**: Section II system model — dome angle (`domeAngle`, Definition 1), radial sphere scaling and ground chordal-angle identity (`domeAngle_ground_eq`), transmitter and receiver reliable spherical caps (`closedRelCap`, `openRelCap`), and necessary and sufficient conditions for nonempty and positive-measure cap overlap (Eq. (1), `openRelCap_inter_nonempty_iff`, `closedRelCap_inter_nonempty_iff`).
- **`Papers/arxiv_2208_01757/CutCapGeometry.lean`**: Lemma 1 and Appendix A — cut spherical caps (`cutSphericalCap`), exact spherical surface area via spherical triangle and sector decomposition (`exactCutCapArea`, `toSphere_volume_cutSphericalCap`), boundary evaluations at $\theta_o = 0$, $\theta_o = \theta_d / 2$, and $\theta_o = \theta_d$, and comparison with the integral formula Eq. (2) (`paperCutCapArea`).
- **`Papers/arxiv_2208_01757/ContactAngleDistribution.lean`**: Section III and Appendix B — homogeneous Binomial Point Process (`satelliteBPP`, `satelliteCount`) via `Measure.pi` and `TauCeti.Probability.uniformSphereMeasure`, conditional contact angle (`condContactAngle`, Definition 2), domain bounds (Eq. (6)), exact cutting-plane decomposition of two spherical caps (`exactLensBetaOne`, `toSphere_inter_closedSphericalCap_lens`, `uniformSphereMeasure_real_capInter_eq_exact`), full-domain exact conditional contact angle CDF (`exactCondContactAngleCDF`, `satelliteBPP_condContactAngle_le_eq`), and Theorem 1's second-order Taylor approximation (`paperThetaOOne`, `paperThetaOTwo`, `paperCondContactAngleCDF`, Eqs. (3)–(5)).
- **`Papers/arxiv_2208_01757/ApplicationsAndErrata.lean`**: Section IV and Section V — single-relay LEO outage probability (`singleRelayOutageProb`, Definition 3, Corollary 1, Eq. (7)), multi-relay bent-pipe terrestrial geodesic chain via `Metric.slerp` (`terrestrialRelayChain`, Corollary 2, Eq. (8)), conditional contact distance and Law of Cosines (`condContactDistance`, `law_of_cosines_ground_sat`, Eq. (9)), and non-vacuity witnesses for SpaceX ($h = 550\text{ km}$) and OneWeb ($h = 1200\text{ km}$) constellations.
- **`## Formalization Notes`**: Mathematical notes and compiling Lean counterexamples for Eqs. (2), (8), (18)–(19), and (24).

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Ruibo Wang, Anna Talgat, Mustafa A. Kishk, and Mohamed-Slim Alouini, *"Conditional Contact Angle Distribution in LEO Satellite-Relayed Transmission"* (`arXiv:2208.01757v1`, compiled source `Draft_v0.19.tex`).

### 1. Cut Spherical Cap Surface Area Formula (Lemma 1, Eq. (2))

- **Compiled location**: `Draft_v0.19.tex`, Lemma 1 (lines 171–177, Eq. (2)).
- **Note**: Equation (2) evaluates the cut spherical cap area by integrating the chord-based arc length directly with respect to the planar projection coordinate $l$ perpendicular to the chord:
  $$S(\theta_d, \theta_o) = \int_{R_{\mathrm{Sat}} \cos(\theta_d/2) \tan(\theta_d/2 - \theta_o)}^{R_{\mathrm{Sat}} \sin(\theta_d/2)} 2 R_{\mathrm{Sat}} \arcsin\!\left(\frac{\sqrt{R_{\mathrm{Sat}}^2 \sin^2(\theta_d/2) - l^2}}{R_{\mathrm{Sat}}}\right) \mathrm{d}l.$$
  Because the spherical surface area element differs from the planar disk element $\mathrm{d}l$ by the Jacobian factor $1 / \cos\phi$, Eq. (2) underestimates the true spherical surface area whenever $\theta_d > 0$.
- **Counterexamples**:
  - At $\theta_d = \pi$, $\theta_o = \pi / 2$ on the unit sphere $R_{\mathrm{Sat}} = 1$, `paperCutCapArea 1 π (π / 2)` evaluates to $2$, whereas the exact spherical quarter-sphere area `exactCutCapArea 1 π (π / 2)` is $\pi$ (`paperCutCapArea_hemisphere_half`, `paperCutCapArea_ne_exactCutCapArea_hemisphere_half` in `Papers/arxiv_2208_01757/CutCapGeometry.lean`; the full-hemisphere limit $\theta_d \to \pi^-$ evaluates to $4 \neq 2\pi$ in `paperCutCapArea_symmetric_unit_integral`).
  - In the strict interior regime $0 < \theta_d < \pi$ and $0 < \theta_o \le \theta_d$, taking $\theta_d = 2 \arccos(1/4)$ and $\theta_o = \arccos(1/4)$ gives `paperCutCapArea 1 θ_d θ_o ≤ 2`, whereas `exactCutCapArea 1 θ_d θ_o = 3π / 4` (`paperCutCapArea_ne_exactCutCapArea_interior` in `Papers/arxiv_2208_01757/CutCapGeometry.lean`).
- **Formalization**: Exact spherical cut-cap area `exactCutCapArea` computed via spherical triangle and spherical sector decomposition (`toSphere_volume_cutSphericalCap` in `Papers/arxiv_2208_01757/CutCapGeometry.lean`), which satisfies `exactCutCapArea_half` ($\pi R_{\mathrm{Sat}}^2 (1 - \cos(\theta_d / 2))$ at $\theta_o = \theta_d / 2$) and `exactCutCapArea_full` ($2\pi R_{\mathrm{Sat}}^2 (1 - \cos(\theta_d / 2))$ at $\theta_o = \theta_d$).

### 2. Missing $1/2$ Factor in Second-Order Cosine Taylor Expansion (Appendix B, Eqs. (18)–(19))

- **Compiled location**: `Draft_v0.19.tex`, Appendix B (lines 427–434, Eqs. (18) and (19)).
- **Note**: Equation (18) writes $\cos(\theta_d / 2 - \theta_o) \approx 1 - (\theta_d / 2 - \theta_o)^2$, omitting the $1/2$ coefficient in the Maclaurin expansion $\cos x = 1 - x^2 / 2 + O(x^4)$, and substitutes this into Eq. (19). The quadratic root formulas in Theorem 1 (Eq. (4)) and Appendix B (Eq. (20)) are in fact the solutions to the corrected system $a / (1 - x^2 / 2) = b / (1 - y^2 / 2)$ with $x + y = c$.
- **Counterexample**: At the strict interior lens-regime parameters $a = 49/50$, $b = 41/50$, $c = 4/5$ (satisfying $|\arccos a - \arccos b| < c < \arccos a + \arccos b$), the roots $(x, y) = (1/5, 3/5)$ of Eq. (20) have strictly positive denominators $1 - x^2 = 24/25$ and $1 - y^2 = 16/25$, satisfy the true second-order Taylor system $a / (1 - x^2 / 2) = b / (1 - y^2 / 2) = 1$, and fail Eq. (19) without the $1/2$ factor since $a / (1 - x^2) = 49/48 \neq 41/32 = b / (1 - y^2)$ (`paperThetaO_taylor_system` and `paper_taylor_missing_half_discrepancy` in `Papers/arxiv_2208_01757/ContactAngleDistribution.lean`).

### 3. Contradictory Line-of-Sight Bound (Appendix B, Eq. (24))

- **Compiled location**: `Draft_v0.19.tex`, Appendix B (lines 460–462, Eq. (24)).
- **Note**: Equation (24) states $\theta_m^{(i)} < 2\arcsin(d / (2 R_\oplus))$ for $i = 1, 2$ as a line-of-sight condition. Summing the two inequalities gives $\theta_m^{(1)} + \theta_m^{(2)} < 4\arcsin(d / (2 R_\oplus))$, which contradicts the cap-intersection requirement Eq. (1), $\theta_m^{(1)} + \theta_m^{(2)} > 4\arcsin(d / (2 R_\oplus))$.
- **Counterexample**: Formalized directly in `paper_los_bound_contradicts_overlap` (`Papers/arxiv_2208_01757/ContactAngleDistribution.lean`).

### 4. Independence Assumption in Multi-Relay Outage Probability (Subsection IV-B, Corollary 2, Eq. (8))

- **Compiled location**: `Draft_v0.19.tex`, Subsection IV-B, Corollary 2 (lines 244–252, Eq. (8)).
- **Note**: Equation (8) gives the multi-hop outage probability across $N_h$ equal-dome-angle hops as
  $$P_e^M(N_h, d) = 1 - \left(1 - P_e^S\!\left(2 R_\oplus \sin\!\left(\frac{1}{N_h}\arcsin\!\left(\frac{d}{2 R_\oplus}\right)\right)\right)\right)^{N_h}.$$
  This product form holds when the $N_h$ hops are evaluated against independent homogeneous BPPs (`multiRelayOutageProb_indep_eq` in `Papers/arxiv_2208_01757/ApplicationsAndErrata.lean`), whereas on a single shared constellation of $N_{\mathrm{Sat}}$ satellites the hop outage events are correlated.
- **Counterexample**: For every $N_{\mathrm{Sat}} \ge 1$ and $N_h = 2$, taking distinct non-antipodal ground endpoints at dome angle $2\pi/3$ and $\theta_m^{(1)} = \theta_m^{(2)} = \pi/2$ on `terrestrialRelayChain` satisfies Eq. (1) strictly on both hops with disjoint positive-measure hop overlap regions of equal probability $p \in (0, 1/2]$, so the exact shared-BPP outage probability $2(1-p)^{N_{\mathrm{Sat}}} - (1-2p)^{N_{\mathrm{Sat}}}$ strictly exceeds the independent-hop product $1 - (1 - (1-p)^{N_{\mathrm{Sat}}})^2$ (`sharedBPP_terrestrialRelayChain_ne_indep`, together with the open-hemisphere witness `jointMultiRelayOutageProb_ne_paperMultiRelayOutageProb`, in `Papers/arxiv_2208_01757/ApplicationsAndErrata.lean`).

## Source & Attribution

- **Title**: Conditional Contact Angle Distribution in LEO Satellite-Relayed Transmission
- **Authors**: Ruibo Wang, Anna Talgat, Mustafa A. Kishk, Mohamed-Slim Alouini
- **Source**: `arXiv:2208.01757v1` (<https://arxiv.org/abs/2208.01757>)
- **Copyright**: Copyright © 2022 Ruibo Wang, Anna Talgat, Mustafa A. Kishk, Mohamed-Slim Alouini (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see CC BY 4.0 §5).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation of the original preprint `arXiv:2208.01757v1` (translated from LaTeX into formal Lean 4 statements and proofs). No endorsement of this adaptation by the original authors is implied.
