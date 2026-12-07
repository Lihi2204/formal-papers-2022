# Formalization of arXiv:2207.04601v1 — Some Discussions on PHY Security in DF Relay

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the physical-layer security decode-and-forward (DF) relay channel models,
exact secrecy outage probability (SOP) formulas, high-SNR asymptotic expansions, secrecy diversity
orders, and analytical comparisons from Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang,
*Some Discussions on PHY Security in DF Relay* (`arXiv:2207.04601v1`), verified completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified while formalizing
`conference_101719.tex` (`arXiv:2207.04601v1`):

### 1. Transposed Case I / Case II Inequalities in Remark 6

- **Source location**: `conference_101719.tex`
  (`arXiv:2207.04601v1`), Section III.D (Remark 6, lines 330–332).
- **Description**: Remark 6 states that when $\bar{\gamma}_D > \bar{\gamma}_R$,
  $\mathcal{P}_3 > \mathcal{P}_1 > \mathcal{P}_2$, and when $\bar{\gamma}_D \le \bar{\gamma}_R$,
  $\mathcal{P}_3 > \mathcal{P}_2 \ge \mathcal{P}_1$. By the closed-form expressions proved in
  Theorems 1 and 4,
  $$\mathcal{P}_1 = 1 - \frac{\mathrm{e}^{-\frac{2^{\mathcal{R}}-1}{\bar{\gamma}_R} - \frac{2^{\mathcal{R}}-1}{\bar{\gamma}_D}}}{1 + \frac{2^{\mathcal{R}}}{\bar{\gamma}_D}\bar{\gamma}_E}, \qquad \mathcal{P}_2 = 1 - \frac{\mathrm{e}^{-\frac{2^{\mathcal{R}}-1}{\bar{\gamma}_D} - \frac{2^{\mathcal{R}}-1}{\bar{\gamma}_R}}}{1 + \frac{2^{\mathcal{R}}}{\bar{\gamma}_R}\bar{\gamma}_E}.$$
  Since both expressions share the same numerator exponential factor, when
  $\bar{\gamma}_D > \bar{\gamma}_R > 0$ (and $\bar{\gamma}_E > 0$, $\mathcal{R} > 0$), the
  denominator $1 + 2^{\mathcal{R}}\bar{\gamma}_E/\bar{\gamma}_D$ is strictly smaller than
  $1 + 2^{\mathcal{R}}\bar{\gamma}_E/\bar{\gamma}_R$, yielding $\mathcal{P}_1 < \mathcal{P}_2$
  (and hence $\mathcal{P}_3 > \mathcal{P}_2 > \mathcal{P}_1$), which also matches Section IV
  (Fig. 2, line 377) where $\bar{\gamma}_R = 0.5\bar{\gamma}_D$ yields
  $\mathcal{P}_3 > \mathcal{P}_2 > \mathcal{P}_1$. Similarly, when
  $0 < \bar{\gamma}_D \le \bar{\gamma}_R$, one has $\mathcal{P}_3 > \mathcal{P}_1 \ge \mathcal{P}_2$.
- **Compiling Lean counterexamples**: `Papers.arxiv_2207_04601.remark6_counterexample_gt`
  (canonical Rayleigh space `TauCeti.Probability.properComplexGaussianMeasure 0 1` at
  $\bar{\gamma}_D = 2 > \bar{\gamma}_R = 1$, $\bar{\gamma}_E = 1$, $\mathcal{R} = 1$, giving
  $\mathcal{P}_1 < \mathcal{P}_2$) and `Papers.arxiv_2207_04601.remark6_counterexample_le`
  (at $\bar{\gamma}_D = 1 < \bar{\gamma}_R = 2$, $\bar{\gamma}_E = 1$, $\mathcal{R} = 1$, giving
  $\mathcal{P}_2 < \mathcal{P}_1$) in `Papers/arxiv_2207_04601/Comparisons.lean`.
- **Amended formalized statements**: `Papers.arxiv_2207_04601.sop_order_of_gt`
  ($\bar{\gamma}_D > \bar{\gamma}_R \implies \mathcal{P}_1 < \mathcal{P}_2 < \mathcal{P}_3$) and
  `Papers.arxiv_2207_04601.sop_order_of_le`
  ($\bar{\gamma}_D \le \bar{\gamma}_R \implies \mathcal{P}_2 \le \mathcal{P}_1 < \mathcal{P}_3$).

### 2. Boundary Strict Inequality in Remark 7

- **Source location**: `conference_101719.tex`
  (`arXiv:2207.04601v1`), Section III.D (Remark 7, lines 336–338).
- **Description**: Remark 7 asserts that when $\alpha \le 1$,
  $\mathcal{M}_3 > \mathcal{M}_2 > \mathcal{M}_1$. Since
  $\mathcal{M}_1 = (2^{\mathcal{R}}-1)(1 + 1/\alpha) + 2^{\mathcal{R}}\bar{\gamma}_E$ and
  $\mathcal{M}_2 = (2^{\mathcal{R}}-1)(1 + 1/\alpha) + 2^{\mathcal{R}}\bar{\gamma}_E/\alpha$,
  the strict inequality $\mathcal{M}_2 > \mathcal{M}_1$ holds for $0 < \alpha < 1$, whereas at
  the boundary $\alpha = 1$ equality holds ($\mathcal{M}_2 = \mathcal{M}_1$).
- **Compiling Lean counterexample**: `Papers.arxiv_2207_04601.remark7_counterexample_eq_one`
  ($\alpha = 1 \le 1$ with $\bar{\gamma}_E = 1$, $\mathcal{R} = 1$, giving
  `asympSlope2 1 1 1 = asympSlope1 1 1 1`) in `Papers/arxiv_2207_04601/Comparisons.lean`.
- **Amended formalized statements**: `Papers.arxiv_2207_04601.asympSlope_order_of_lt`
  ($0 < \alpha < 1 \implies \mathcal{M}_1 < \mathcal{M}_2 < \mathcal{M}_3$) and
  `Papers.arxiv_2207_04601.asympSlope_order_of_le`
  ($0 < \alpha \le 1 \implies \mathcal{M}_1 \le \mathcal{M}_2 < \mathcal{M}_3$).

## Source & Attribution

- **Title**: *Some Discussions on PHY Security in DF Relay*
- **Author(s)**: Chongjun Ouyang, Hao Xu, Xujie Zang, Hongwen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2207.04601 (`arXiv:2207.04601v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, theorems, and analytical remarks of
  `conference_101719.tex` (`arXiv:2207.04601v1`), Sections II–IV
  (including the DF wiretap system model for Cases I–III, exact vs. conventional Case I secrecy
  capacities, closed-form exact SOP expressions, high-SNR first-order asymptotics with
  $O(\bar{\gamma}_D^{-2})$ remainder bounds and secrecy diversity order $1$ in Scenarios 1 and 2,
  analytical cross-case orderings, and canonical Rayleigh parameter witnesses for the numerical
  configurations of Section IV). Monte Carlo simulation curves in Section IV are empirical plots
  and outside the scope of theorem formalization.

## Canonical Upstream Carriers Used

- `TauCeti.Probability.properComplexGaussianMeasure`: proper complex Gaussian channel vector law
  $\mathcal{CN}(0, I)$ on `DFLink → ℂ`, from which unit-rate exponential power gains
  `HasLaw (fun ω ↦ ‖h ω l‖ ^ 2) (expMeasure 1) P` and mutual link independence `iIndepFun` are
  derived.
- `InformationTheory.complexAWGNCapacityBits`: canonical scalar complex AWGN channel capacity in
  bits per channel use, matched to `channelCapacity` and `avgSNR`.
- `ProbabilityTheory.expMeasure`, `ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_nonpos`, and
  `ProbabilityTheory.integral_exp_sub_mul_Ioi`: canonical exponential distribution and closed-form
  bivariate threshold probability integration.
- `Asymptotics.IsEquivalent`, `Asymptotics.IsBigO`, and `Filter.Tendsto`: asymptotic expansions,
  remainder bounds, high-SNR ceilings, and secrecy diversity orders.

## Module & Source Correspondence

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2207_04601.SystemModel` | Section II (`sec2`, `sec3a`–`sec3c`), Section III (`sec4`) | `DFLink`, `avgSNR`, `channelCapacity`, `linkSecrecyCapacity`, `secrecyCapacityI`, `conventionalCapacityI`, `secrecyCapacityI_ne_conventionalCapacityI`, `secrecyCapacityII`, `secrecyCapacityIII`, `sopI`, `sopII`, `sopIII`, `hasLaw_normSq_rayleigh`, `iIndepFun_normSq_rayleigh` |
| `Papers.arxiv_2207_04601.ExactSOP` | Section III.A–C (Theorems 1, 4, 7) | `sop1Expr`, `sop2Expr`, `sop3Expr`, `prob_channelCapacity_ge`, `prob_linkSecrecyCapacity_lt`, `prob_linkSecrecyCapacity_ge`, `sopI_eq`, `sopII_eq`, `sopIII_eq`, `sopI_eq_avgSNR`, `sopII_eq_avgSNR`, `sopIII_eq_avgSNR`, `exists_rayleigh_df_sop_witness` |
| `Papers.arxiv_2207_04601.HighSNR` | Section III.A–C (Theorems 2–3, 5–6, 8–9, Remarks 1–5) | `asympSlope1`–`3`, `sopLimit1`–`3`, `asympSlopeLim1`–`3`, `sop*_scenario1_*`, `sop*_scenario2_*` |
| `Papers.arxiv_2207_04601.Comparisons` | Section III.D (Remarks 6–9), Section IV (Figs. 2–4) | `sop_order_of_gt`, `sop_order_of_le`, `remark6_counterexample_*`, `asympSlope_order_of_*`, `remark7_counterexample_eq_one`, `sopLimit_order_of_*`, `asympSlopeLim_order_of_*`, `sec5_scenario*_witness` |
| `Papers.arxiv_2207_04601` | Root export | Re-exports all four modules |

## Verification

Verified on `HEAD` with zero warnings and zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2207_04601`
- `lake exe axioms --module Papers.arxiv_2207_04601`
