# Strong XOR Lemma for Communication with Bounded Rounds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Huacheng Yu, *Strong XOR Lemma for Communication with
Bounded Rounds* (`arXiv:2208.11152`, CC BY 4.0). All definitions, lemmas, propositions, claims,
theorems, and Appendix A (Shaltiel's XOR lemma for discrepancy) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2208_11152`.

## Overview

The formalization builds on `Mathlib`, `Cslib` (`Cslib.BitString`,
`Cslib.Foundations.Data.BitString`), and `CslibFrontier`
(`CslibFrontier.Computability.RandomizedCost`, `CslibFrontier.Communication.Discrepancy`,
`CslibFrontier.Probability.{IID,PMF.Event,PMF.Expect,PMF.ToReal,PMF.Uniform}`):

- **Deterministic & standard bounded-round protocols** (`DetProtocol.lean`, `StandardProtocol.lean`,
  `StatefulProtocol.lean`): prefix-free $r$-round deterministic protocols (`DetRoundProtocol`),
  public- and private-coin standard protocols (`StandardProtocol`), stateful randomized protocols
  (`StatefulProtocol`), parallel repetition (`DetRoundProtocol.runAllParallel`), Yao's minimax
  interface (`DetRoundProtocol.randomizedCost`), and discrepancy bounds.
- **Generalized protocols, costs, & rectangle properties** (`Prob.lean`, `Defs.lean`,
  `Decompose.lean`, `Potential.lean`): $\chi^2$- and KL-divergence, advantage (`adv`,
  `expectedAdvOn`, `weightedAdvOn`), $\theta$-cost and $\chi^2$-costs (`thetaCost`, `chiSqCostA`,
  `chiSqCostB`), full and partial rectangle properties (`HasRectProp`, `HasPartialRectProp`),
  protocol decomposition ($\pi_{<k}$, $\pi_k$), potential function (`phi`, `phiCost`, `phiAdv`),
  and upper/lower potential bounds (`lem_potential_standard`, `lem_potential_low_bound`).
- **Event resolution** (`ResolveEvent.lean`): resolving any event $W$ into a generalized protocol
  $\rho'$ with bounded cost overhead and bounded advantage loss (`lem_resolve_event`,
  `cl_prob_drop`).
- **One-way correlated sampling & protocol compression** (`CorrelatedSampling.lean`,
  `CompressionLemmas.lean`, `CompressionParts.lean`, `CompressionProtocol.lean`,
  `CompressionAnalysis.lean`, `Compression.lean`): finite-randomness one-way correlated sampling
  (`lem_cor_sample_pq`), small-probability tail bounds (`lem_small_prob`, `lem_small_prob_2`),
  ideal protocol analysis (`cl_ideal_tau`), two-part compression protocol (`compTau`), and the
  generalized-to-standard compression theorem (`lem_compression`).
- **Induction & main theorems** (`InductionSetup.lean`, `HighCost.lean`, `Induction.lean`,
  `Main.lean`, `DiscrepancyXOR.lean`): maximal partial-rectangle event $U$ (`lem_max_U`,
  `prop_max_U_*`), cost-drop and advantage-decomposition lemmas (`lem_cost_drop_thec`,
  `lem_cost_drop_chis_A`, `lem_cost_drop_chis_B`, `lem_cost_decs_adv_part1`,
  `lem_cost_decs_adv_part2`), high-cost and low-cost cases (`lem_high_cost`, `cl_high_cost`,
  `lem_low_cost`, `cl_low_cost`), inductive step (`lem_induction`), distributional and
  non-distributional strong XOR lemmas (`thm_main`, `thm_main_ge_two`, `thm_main_nondist`),
  Shaltiel's XOR lemma for discrepancy (`shaltiel_xor_lemma`), and unconditional non-degenerate
  joint-hypothesis witnesses via Lindsey's lemma (`discrepancy_innerProdMod2_le`,
  `thm_main_nonvacuity_witness`, `headline_bool_witness`).

## Main Results Mapping

| Source item (`arXiv:2208.11152`) | Lean declaration(s) in `Papers.arxiv_2208_11152` | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm_main_nondist`, `intro.tex:43-50`) | `thm_main_nondist` | `Main.lean` |
| Theorem 2 (`thm_main`, `intro.tex:67-81`) | `thm_main`, `thm_main_ge_two` | `Main.lean` |
| $\chi^2$-divergence (`notations.tex:32-38`) | `chiSqDiv` | `Prob.lean` |
| KL-divergence (`notations.tex:41-47`) | `klDivBase2` | `Prob.lean` |
| Proposition `prop_xor` (`notations.tex:50-53`) | `prop_xor` | `Prob.lean` |
| Definition `def_standard` (`notations.tex:73-91`) | `DetRoundProtocol`, `StandardProtocol`, `maxSuccessProb`, `commComplexity` | `DetProtocol.lean`, `StandardProtocol.lean` |
| Definition `def_gen_protocol` (`notations.tex:100-106`) | `GenProtocol`, `ProtocolView` | `Defs.lean` |
| Advantage (`notations.tex:116-123`) | `adv`, `advOn`, `expectedAdvOn`, `weightedAdvOn` | `Defs.lean` |
| Lemma `lem_adv_super_additivity` (`notations.tex:137-155`) | `lem_adv_super_additivity` | `Defs.lean` |
| Proposition `prop_adv_know_more` (`notations.tex:158-174`) | `prop_adv_know_more`, `expectedAdvOn_know_more` | `Defs.lean` |
| Definition `def_theta_cost` (`notations.tex:179-202`) | `thetaCostAt`, `thetaCost`, `thetaCostView` | `Defs.lean` |
| Proposition `prop_expect_theta_inv` (`notations.tex:222-235`) | `prop_expect_theta_inv_le`, `prop_expect_theta_inv_counterexample` | `Defs.lean` |
| Proposition `prop_thec_condition_increase` (`notations.tex:238-252`) | `prop_thec_condition_increase` | `Defs.lean` |
| Definition `def_chi_cost` (`notations.tex:255-275`) | `chiSqCostAAt`, `chiSqCostBAt`, `chiSqCostA`, `chiSqCostB`, `chiSqCostAView`, `chiSqCostBView` | `Defs.lean` |
| Proposition `prop_expect_chis_inv` (`notations.tex:287-296`) | `prop_expect_chis_inv_A_le`, `prop_expect_chis_inv_B_le`, `prop_expect_chis_inv_counterexample` | `Defs.lean` |
| Proposition `prop_chis_condition_increase` (`notations.tex:298-307`) | `prop_chis_condition_increase_A`, `prop_chis_condition_increase_B` | `Defs.lean` |
| Definition `def_rect` (`notations.tex:312-321`) | `HasRectProp`, `HasRectPropOn` | `Defs.lean` |
| Definition `def_partial_rect` (`notations.tex:328-338`) | `HasPartialRectProp`, `HasPartialRectPropOn` | `Defs.lean` |
| Proposition `prop_independent_x<k_yk` (`notations.tex:340-358`) | `prop_independent_x_lt_k_y_k` | `Defs.lean` |
| Definition `def_cU_pi` (`notations.tex:363-373`) | `IsRectEvent`, `IsPartialRectEvent` | `Defs.lean` |
| Proposition `prop_cs_partial` (`notations.tex:378-402`) | `prop_cs_partial_i`, `prop_cs_partial_ii`, `prop_cs_partial_iii`, `prop_cs_partial_iv_rect`, `prop_cs_partial_iv_pt` | `Defs.lean` |
| Definition `def_potential` (`setup.tex:34-47`) | `phiCost`, `phiAdv`, `phi`, `phiPtAdv`, `phiPt` | `Potential.lean` |
| Lemma `lem_potential_low_bound` (`setup.tex:61-87`) | `lem_potential_low_bound` | `Potential.lean` |
| Lemma `lem_potential_standard` (`setup.tex:91-132`) | `lem_potential_standard` | `Potential.lean` |
| Lemma `lem_induction` (`setup.tex:136-144`, `proof_induction.tex:3-70`) | `lem_induction` | `Induction.lean` |
| $\pi_{<k}$ and $\pi_k$ (`decompose.tex:8-48`) | `piLtView`, `piLastView` | `Decompose.lean` |
| Proposition `prop_pi<k_pk_rect` (`decompose.tex:49-75`) | `prop_pi_lt_rect`, `prop_pi_last_rect` | `Decompose.lean` |
| Proposition `prop_pi<k_pik_S_rect` (`decompose.tex:78-94`) | `prop_pi_lt_S_rect`, `prop_pi_last_S_rect` | `Decompose.lean` |
| Lemma `lem_sum_thetacost` (`decompose.tex:98-140`) | `lem_sum_thetacost` | `Decompose.lean` |
| Lemma `lem_sum_chicost` (`decompose.tex:143-178`) | `lem_sum_chicost_A`, `lem_sum_chicost_B` | `Decompose.lean` |
| Lemma `lem_max_U` (`induction.tex:18-54`) | `exists_max_U`, `lem_max_U` | `InductionSetup.lean` |
| Proposition `prop_max_U` (`induction.tex:56-98`) | `prop_max_U_part1`, `prop_max_U_part2` | `InductionSetup.lean` |
| Lemma `lem_cost_drop_thec` (`induction.tex:104-155`) | `lem_cost_drop_thec` | `InductionSetup.lean` |
| Lemma `lem_cost_drop_chis` (`induction.tex:158-176`) | `lem_cost_drop_chis_A`, `lem_cost_drop_chis_B` | `InductionSetup.lean` |
| Lemma `lem_cost_decs_adv` (`induction.tex:180-203`) | `lem_cost_decs_adv_part1`, `lem_cost_decs_adv_part2` | `InductionSetup.lean` |
| Lemma `lem_high_cost` (`high_cost.tex:100-108`) | `lem_high_cost` | `HighCost.lean` |
| Claim `cl_high_cost` (`high_cost.tex:160-169`) | `cl_high_cost` | `HighCost.lean` |
| Lemma `lem_low_cost` (`low_cost.tex:32-39`) | `lem_low_cost` | `Induction.lean` |
| Claim `cl_low_cost` (`low_cost.tex:70-79`) | `cl_low_cost` | `Induction.lean` |
| Lemma `lem_resolve_event` & Claim `cl_prob_drop` (`high_cost.tex:138-140`, `proof_resolve.tex:3-155`) | `lem_resolve_event`, `ResolveResult` | `ResolveEvent.lean` |
| Lemma `lem_cor_sample_pq` (`compression.tex:8-101`) | `lem_cor_sample_pq` | `CorrelatedSampling.lean` |
| Lemma `lem_small_prob` (`compression.tex:106-190`) | `lem_small_prob` | `CompressionLemmas.lean` |
| Lemma `lem_small_prob_2` (`compression.tex:194-231`) | `lem_small_prob_2` | `CompressionLemmas.lean` |
| Claim `cl_ideal_tau` (`compression.tex:310-315`) | `cl_ideal_tau`, `approx_ideal_tau_ge` | `CompressionLemmas.lean` |
| Claims `cl_part1_tau`, `cl_part2_tau` & Lemma `lem_compression` (`low_cost.tex:57-59`, `compression.tex:446-747`) | `part1Dist_agree_le`, `part1Dist_agree_ge`, `part2AcceptProb_in_window`, `part2AcceptProb_outside_window`, `compTau_sucProb_ge`, `lem_compression`, `lem_compression_maxSuccessProb` | `CompressionParts.lean`, `CompressionProtocol.lean`, `CompressionAnalysis.lean`, `Compression.lean` |
| Appendix A: Shaltiel's XOR lemma (`proof_disc.tex:1-30`) | `shaltiel_xor_lemma`, `abs_two_mul_sucProb_sub_one_le_discrepancy`, `half_add_discrepancy_div_two_le_maxSuccessProb` | `DetProtocol.lean`, `StandardProtocol.lean`, `DiscrepancyXOR.lean` |

## Formalization Notes

Two minor boundary inequalities in Section 3 (`arXiv:2208.11152`) are stated as equalities in the
source text when the underlying generalized protocol $\pi$ may have smaller support than $\mu$; in
both cases the proof in the paper uses only the sharp upper bound $\le 1$, which holds for every
generalized protocol $\pi$ and suffices for all downstream arguments:

1. **Proposition `prop_expect_theta_inv`** (`notations.tex:222-235`,
   `arXiv:2208.11152`): states $\mathbb{E}_\pi[\theta_\pi(X,Y,\mathbf{M})^{-1}] = 1$ for any
   protocol $\pi$. When the input distribution $\mu$ assigns positive probability to an input pair
   $(x, y)$ that occurs with probability $0$ under $\pi$, the standardized distribution $\tau$ has
   positive mass outside $\mathrm{supp}(\pi)$, so summing $\pi(x,y,m)\cdot (\tau(x,y,m)/\pi(x,y,m))$
   only over $\mathrm{supp}(\pi)$ yields a value strictly less than $1$. The compiling counterexample
   `Papers.arxiv_2208_11152.prop_expect_theta_inv_counterexample` (`Defs.lean`) exhibits a concrete
   protocol on `Bool × Bool` with $\mathbb{E}_\pi[\theta_\pi(X,Y,\mathbf{M})^{-1}] = 1/2 < 1$, and
   `Papers.arxiv_2208_11152.prop_expect_theta_inv_le` proves the sharp bound
   $\mathbb{E}_\pi[\theta_\pi(X,Y,\mathbf{M})^{-1}] \le 1$, which supports every downstream use
   (`evProb_le_thetaCostView`, `lem_potential_low_bound`, `lem_small_prob_2`).
2. **Proposition `prop_expect_chis_inv`** (`notations.tex:287-296`,
   `arXiv:2208.11152`): states $\mathbb{E}_\pi[\chi^2_{\pi,A}(X,Y,\mathbf{M})^{-1}] = 1$ and
   $\mathbb{E}_\pi[\chi^2_{\pi,B}(X,Y,\mathbf{M})^{-1}] = 1$ for any protocol $\pi$. When
   $\mu(X \mid Y)$ or $\mu(Y \mid X)$ places positive mass outside the conditional support of
   $\pi(X \mid Y, \mathbf{M})$ or $\pi(Y \mid X, \mathbf{M})$, the expectation over $\pi$ can be
   strictly less than $1$. The compiling counterexample
   `Papers.arxiv_2208_11152.prop_expect_chis_inv_counterexample` (`Defs.lean`) exhibits a concrete
   protocol on `Bool × Bool` where both inverse expectations equal $1/2 < 1$, and
   `Papers.arxiv_2208_11152.prop_expect_chis_inv_A_le` and
   `Papers.arxiv_2208_11152.prop_expect_chis_inv_B_le` prove the sharp $\le 1$ bounds used
   throughout the rest of the paper.

## Source & Attribution

- **Title**: *Strong XOR Lemma for Communication with Bounded Rounds*
- **Author(s)**: Huacheng Yu
- **Copyright**: Copyright © 2022 Huacheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11152 (`arXiv:2208.11152v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
