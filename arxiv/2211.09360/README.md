# Achieving Social Optimality for Energy Communities via Dynamic NEM Pricing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmed S. Alahmed and Lang Tong, *Achieving Social Optimality for Energy
Communities via Dynamic NEM Pricing* (`arXiv:2211.09360v1`, IEEE Power & Energy Society General
Meeting (PESGM), 2023, pp. 1–5).

## Formalization Notes

All formalization notes below refer strictly to the compiled LaTeX source of Ahmed S. Alahmed and
Lang Tong, *Achieving Social Optimality for Energy Communities via Dynamic NEM Pricing*,
`arXiv:2211.09360v1` (`AlahmedTong_PESGM_v3.tex` and its `\input` files).

### 1. Unadjusted Payment Monotonicity under Positive Fixed Charges

- **Source location (`arXiv:2211.09360v1`)**: `Appendix_Axioms_v3.tex`, Axiom 4 (`\label{ax:monotonicity}`,
  line 21), and `AppendixProofs_v3.tex`, Section B-C, item 4 (line 189).
- **Note**: Axiom 4 is stated for unadjusted member payments: for distinct members
  $i, j \in \mathcal{H}$ with $|z_i| \ge |z_j|$ and $z_i z_j \ge 0$, $|P_i^{\pi_c}(\cdot)| \ge
  |P_j^{\pi_c}(\cdot)|$. Unlike Axioms 5 and 6 immediately below it (which use fixed-charge-adjusted
  payments $\tilde{P}_i^{\pi_c} = P_i^{\pi_c} - \pi^0_c$), Axiom 4 omits the fixed-charge adjustment,
  even though Section II-B (`formulation_v3.tex`, line 19) allows $\pi^0 \in \mathbb{R}_+$ and
  Appendix B.3 (`AppendixProofs_v3.tex`, lines 177–181) explicitly retains $\pi^0$ and
  $\pi^0_c = \pi^0 / H$. When $\pi^0 > 0$, net-producing members ($z_i \le z_j < 0$) have
  $P_i^{\pi_c}(z_i) = \lambda z_i + \pi^0 / H$, whose magnitude need not be monotone in $|z_i|$.
- **Lean counterexample**: `Papers.arxiv_2211_09360.exists_counterexample_unadjusted_monotonicity`
  (and `counterexample_unadjusted_monotonicity_optimality`) in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2211_09360/ErrataCounterexamples.lean) constructs an admissible two-member,
  single-device community with strictly concave, strictly increasing quadratic utilities
  $U_{i,0}(d) = 3d - d^2$ on $[0, 1]$, tariff $\pi = (1, 1, 2)$ ($\pi^+ = \pi^- = 1 > 0$,
  $\pi^0 = 2 > 0$, $\pi^0_c = 1$), and renewable generation $(2, 11/10)$. At the unique welfare- and
  surplus-optimal outcome, $z_0^* = -1$ and $z_1^* = -1/10$ satisfy $|z_1^*| \le |z_0^*|$ and
  $z_0^* z_1^* > 0$, yet $P_0^{*,\pi_c} = 0$ and $P_1^{*,\pi_c} = 9/10$, so
  $|P_0^{*,\pi_c}| = 0 < 9/10 = |P_1^{*,\pi_c}|$.
- **Formalization**: Stated in terms of fixed-charge-adjusted payments
  $|\tilde{P}_i^{\pi_c}| \ge |\tilde{P}_j^{\pi_c}|$ (`IsAdjustedMonotonicRule`), monotonicity holds
  for all $\pi^0 \ge 0$ (`isAdjustedMonotonicRule_dynamicNem`, `dynamicNem_cost_causation_conformity`);
  when $\pi^0 = 0$, unadjusted monotonicity (`IsMonotonicRule`) holds as stated
  (`isMonotonicRule_dynamicNem`, `exists_monotonicity_restored_of_zero_fixedCharge`).

### 2. Strict Inequalities in Cost-Causation Penalty and Cost-Mitigation Reward at Zero Export Rate

- **Source location (`arXiv:2211.09360v1`)**: `Appendix_Axioms_v3.tex`, Axioms 5 and 6 (lines 27–28),
  and `AppendixProofs_v3.tex`, Section B-C, items 5 and 6 (lines 190–191).
- **Note**: Axioms 5 and 6 require strict inequalities $\tilde{P}_i^{\pi_c}(\cdot) > 0$
  when $z_i > 0$ and $\tilde{P}_i^{\pi_c}(\cdot) < 0$ when $z_i < 0$ (note that the prose in
  `AppendixProofs_v3.tex`, line 190 describes a "non-negative volumetric charge" before writing
  `> 0`). Under the standing tariff assumption $\pi^+, \pi^-, \pi^0 \in \mathbb{R}_+$ with
  $\pi^- \le \pi^+$ (`formulation_v3.tex`, line 19), $\pi^- = 0$ is permitted. Whenever $\pi^- = 0$
  and the community operates in the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$, the
  Dynamic NEM volumetric rate equals $\pi^- = 0$, so $\tilde{P}_i^{*,\pi_c} = 0$ for every member.
- **Lean counterexample**:
  `Papers.arxiv_2211_09360.exists_counterexample_strict_cost_causation_zero_sellRate` (and
  `counterexample_strict_cost_causation_optimality`) in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2211_09360/ErrataCounterexamples.lean) constructs an admissible two-member,
  single-device community with strictly concave, strictly increasing quadratic utilities
  $U_{0,0}(d) = 4d - d^2$ on $[0, 3/2]$ and $U_{1,0}(d) = 4d - d^2$ on $[0, 1]$, tariff
  $\pi = (1, 0, 0)$ ($\pi^- = 0$), and generation $(0, 3)$. Here $g_{\mathcal{H}} = 3 > 5/2 =
  d_{\mathcal{H}}^-$ places the community in the net-producing zone with rate $0$, while optimal
  net consumptions are $z_0^* = 3/2 > 0$ (net-consuming non-adopter) and $z_1^* = -2 < 0$
  (net-producing adopter), both having $\tilde{P}_i^{*,\pi_c} = 0$.
- **Formalization**: For all $\pi^- \ge 0$, Dynamic NEM satisfies the weak inequalities
  $\tilde{P}_i^{\pi_c} \ge 0$ for $z_i > 0$ and $\tilde{P}_i^{\pi_c} \le 0$ for $z_i < 0$
  (`dynamicNem_weak_cost_causation_conformity`); under the additional hypothesis $\pi^- > 0$, the
  strict inequalities hold in all three zones (`dynamicNem_cost_causation_conformity`).

## Source & Attribution

- **Title**: *Achieving Social Optimality for Energy Communities via Dynamic NEM Pricing*
- **Author(s)**: Ahmed S. Alahmed, Lang Tong
- **Copyright**: Copyright © 2022 Ahmed S. Alahmed, Lang Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09360 (`arXiv:2211.09360v1`); DOI: https://doi.org/10.1109/PESGM52003.2023.10253295; IEEE Power & Energy Society General Meeting (PESGM), 2023, 1-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every formal mathematical definition, policy, axiom, lemma, and theorem in
  Sections II–III and Appendices A–B of `arXiv:2211.09360v1` is formalized and proved inside
  `namespace Papers.arxiv_2211_09360` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Unformalized empirical sections**: Section I (literature overview) and Section IV (numerical
  case studies using external PecanStreet 2018 residential load/solar datasets and ERCOT real-time
  wholesale price series) contain empirical data experiments rather than formal mathematical
  theorems; however, Section IV's quadratic concave utility model is instantiated in explicit
  non-vacuity and sharpness theorems.
- **Statement refinements (`## Formalization Notes`)**: Two boundary/fixed-charge edge cases in Appendix A
  (`Appendix_Axioms_v3.tex`, Axiom 4 and Axioms 5–6) and Appendix B.3 (`AppendixProofs_v3.tex`) are
  documented in `## Formalization Notes`, accompanied by compiling counterexamples on genuine
  quadratic-utility energy communities and sharp repaired conformity theorems (covering both the
  general $\pi^0 \ge 0$, $\pi^- \ge 0$ regime and the $\pi^0 = 0$, $\pi^- > 0$ specialization).

## Module Overview

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2211_09360.lean`](Papers/arxiv_2211_09360/) | Re-exports all four modules |
| Section II & Appendix A (Formulation, Tariffs, Axioms) | [`Formulation.lean`](Papers/arxiv_2211_09360/Formulation.lean) | `NemTariff`, `DynamicNemPolicy`, `nemCharge_eq_twoThresholdCost`, `communityPayment`, `benchmarkPayment`, `memberSurplus`, `communityWelfare`, `IsCentralizedWelfareOpt`, `IsIndividualSurplusOpt`, `IsBenchmarkSurplusOpt`, `IsCostCausationCompliant`, `IsWeakCostCausationCompliant`, `IsUnadjustedCostCausationCompliant` |
| Section III & Appendix B.1 (Dynamic NEM & Market Efficiency) | [`DynamicNem.lean`](Papers/arxiv_2211_09360/DynamicNem.lean) | `clampedDemand`, `netConsumingThreshold`, `netProducingThreshold`, `netZeroPrice`, `dynamicNemPolicy`, `dynamicNemPayment`, `optimalConsumption`, `aggConsumption_optimalConsumption_eq`, `centralized_welfare_maximization`, `individual_surplus_maximization`, `decentralized_welfare_maximization` |
| Section III-B & Appendices A, B.2–B.3 (Individual Rationality & Cost Causation) | [`RationalityAndCostCausation.lean`](Papers/arxiv_2211_09360/RationalityAndCostCausation.lean) | `benchmarkOptimalSurplus`, `individual_rationality_dynamicNem`, `non_adopter_individual_rationality`, `community_welfare_ge_sum_benchmark`, `rooftop_concavity_ineq`, `surplus_gain_nine_piece_decomposition`, `dynamicNem_cost_causation_conformity`, `dynamicNem_weak_cost_causation_conformity`, `dynamicNem_unadjusted_cost_causation_conformity`, `clampedDemand_eq_clampBox_inv`, `exists_quadratic_community_strict_gain`, `exists_quadratic_community_strict_gain_pos_fixedCharge` |
| Appendix A/B Edge-Case Counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2211_09360/ErrataCounterexamples.lean) | `exists_counterexample_unadjusted_monotonicity`, `exists_monotonicity_restored_of_zero_fixedCharge`, `exists_counterexample_strict_cost_causation_zero_sellRate` |

## Main Formalized Results

1. **Threshold-Based Dynamic NEM Policy (`DynamicNem.lean`, `Formulation.lean`)**: Given an admissible
   utility NEM X tariff $\pi = (\pi^+, \pi^-, \pi^0)$ with $0 \le \pi^- \le \pi^+$ (connected to
   canonical `SeparableTariff.twoThresholdCost` via `nemCharge_eq_twoThresholdCost` and
   `SeparableTariff.clampBox` via `clampedDemand_eq_clampBox_inv`) and strictly concave
   continuously differentiable device utilities $U_{ik}$ on $[\underline{d}_{ik}, \overline{d}_{ik}]$,
   the aggregate threshold demands satisfy $d_{\mathcal{H}}^+ \le d_{\mathcal{H}}^-$, the net-zero
   clearing price $\pi^z(g_{\mathcal{H}}) \in [\pi^-, \pi^+]$ solves the aggregate demand-generation
   balance equation on $[d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$ and decreases strictly with
   $g_{\mathcal{H}}$, and optimal aggregate consumption satisfies
   $d_{\mathcal{H}}^*(g_{\mathcal{H}}) = \max\{d_{\mathcal{H}}^+, \min\{g_{\mathcal{H}}, d_{\mathcal{H}}^-\}\}$.
2. **Centralized & Decentralized Welfare Maximization (`DynamicNem.lean`)**: Formalizes and proves
   centralized welfare maximization (`centralized_welfare_maximization`), individual member surplus
   maximization (`individual_surplus_maximization`), profit-neutrality (`isProfitNeutral_dynamicNem`),
   and decentralized market efficiency (`decentralized_welfare_maximization`), without restricting
   to $\pi^0 = 0$.
3. **Individual Rationality & Nine-Piece Surplus Decomposition (`RationalityAndCostCausation.lean`)**:
   Proves $S_i^{*,\pi_c}(z_i^*, g_{\mathcal{H}}) \ge S_i^{*,\pi}(g_i)$ for all members (including
   non-adopters $g_i = 0$) and aggregate community welfare dominance
   $W_{\mathcal{H}}^{*,\pi}(g_{\mathcal{H}}) \ge \sum_{i \in \mathcal{H}} S_i^{*,\pi}(g_i)$ in full
   generality (arbitrary $K$, box constraints, and $\pi^0 \ge 0$), as well as the nine-piece
   concavity decomposition in the $K = 1$, $\pi^0 = 0$ interior regime.
4. **Cost-Causation Conformity & Non-Vacuity (`RationalityAndCostCausation.lean`, `ErrataCounterexamples.lean`)**:
   Establishes conformity with all six cost-causation axioms (`dynamicNem_cost_causation_conformity`,
   `dynamicNem_weak_cost_causation_conformity`, `dynamicNem_unadjusted_cost_causation_conformity`)
   and instantiates the full framework on concrete quadratic-utility energy communities with strict
   surplus gains for both adopters and non-adopters under both $\pi^0 = 0$
   (`exists_quadratic_community_strict_gain`) and $\pi^0 > 0$
   (`exists_quadratic_community_strict_gain_pos_fixedCharge`).
