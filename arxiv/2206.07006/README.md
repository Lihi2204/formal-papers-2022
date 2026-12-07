# Stability of a Stochastic Ring Network (`arXiv:2206.07006v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stability of a Stochastic Ring Network* (`arXiv:2206.07006v2`, submitted
2022-06-14; DOI `10.1016/j.peva.2023.102355`; *Performance Evaluation* 162 (2023) 102355), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external megatheorem axioms and zero conditional conjecture hypotheses.

## Formalization Notes

None. Every mathematical definition, lemma, proposition, theorem, and equation in the compiled
LaTeX source of *Stability of a Stochastic Ring Network* (`arXiv:2206.07006v2`, submitted
2022-06-14; DOI `10.1016/j.peva.2023.102355`) holds as stated under standard Lean axioms.

### Formalization Convention Notes

- **Boundary-parameter state-space restriction (`arXiv:2206.07006v2`, `Stability1_9_sec3.tex`, lines 17–21)**:
  Following the paper's parenthetical convention omitting unreachable cell configurations when
  boundary parameters $p_j = 0$ or $q_{ij} = 1$ occur, irreducibility
  (`isIrreducible_roundaboutSubtype`) and aperiodicity (`isAperiodic_roundaboutSubtype`) are stated
  on the canonical closed communicating class `reachableRoundaboutSet net` of states reachable from
  `emptyRoundaboutState L`, while `RingNetwork.IsStable` is defined directly on `RoundaboutState L`
  and shown in `tfae_isStable` to be equivalent to positive recurrence on `reachableRoundaboutSet`
  and to existence and uniqueness of a stationary probability measure on `RoundaboutState L`.

## Source & Attribution

- **Title**: *Stability of a Stochastic Ring Network*
- **Author(s)**: Pieter Jacob Storm (Jaap Storm), Wouter Kager, Michel Mandjes, Sem Borst
- **Copyright**: Copyright © 2022 Jaap Storm, Wouter Kager, Michel Mandjes, Sem Borst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07006 (`arXiv:2206.07006v2`, staged 2022-06-14 source archive); DOI: https://doi.org/10.1016/j.peva.2023.102355; Performance Evaluation 162 (2023) 102355
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, and equations of
`arXiv:2206.07006v2` across Sections 1–7 and Appendices A–B are formalized inside
`namespace Papers.arxiv_2206_07006` under standard Lean axioms:

1. **Cellular-automaton roundabout model & sojourn/visit distributions (`Model.lean`, Sections 2 & 3.1)**:
   - `RingNetwork L` parameterizing external arrival rates $p_i \in [0, 1)$ and departure
     probabilities $q_{ij} \in [0, 1]$ with $\prod_{\ell=1}^L (1 - q_{\ell j}) < 1$, together with
     the discrete-time Markov transition kernel `roundaboutKernel` on `RoundaboutState L`.
   - Closed-class irreducibility (`isIrreducible_roundaboutSubtype`) and aperiodicity
     (`isAperiodic_roundaboutSubtype`) on the reachable state set `reachableRoundaboutSet`
     (formalizing the state-space restriction when boundary parameters $p_j = 0$ or $q_{ij} = 1$
     occur), and the five-way stability equivalence `tfae_isStable`.
   - Explicit sojourn distribution `sojournPMF`, closed-form expected visit counts `b` and
     `b_eq_piecewise` (the explicit visit-count formula), expectation identity
     `expectation_visits_eq_b` (Lemma 1), ring recurrence `b_ring_equation`, and offered-load cell
     marginals `marginalStationaryProb` (the marginal probability formula).

2. **Marginal stationary distribution & necessity (`MarginalAndNecessity.lean`, Section 3)**:
   - Ergodic rate balance for cell occupancy (`stationary_cell_prob_eq_b_mul_entryRate`) and ring
     entry (`stationary_entryRate_eq_arrivalProb`), yielding the unique stationary marginal cell
     distribution `marginal_stationary_distribution` (Proposition 1).
   - Necessity of the subcritical empty-cell rate condition $p_i < \pi_{i0}$ for positive
     recurrence: `necessity_of_stability_condition` (Proposition 2).

3. **Multiclass queueing network & sample-path coupling (`MulticlassNetwork.lean`, Section 4 & Appendix A)**:
   - Multiclass network state space `MulticlassState L` over customer classes
     `NetworkClass L = Fin L × Fin (L + 1)`, substochastic routing matrix `routingMatrix`
     (the routing matrix definition), station-class incidence matrix `incidenceMatrix`, and Markov
     kernel `multiclassKernel`.
   - Bijection `stateEquiv : RoundaboutState L ≃ MulticlassState L`, equivalence of positive
     recurrence `isStable_iff_multiclassKernel_isPositiveRecurrent`, and explicit i.i.d. uniform
     sample-path coupling `coupling_roundabout_multiclass` (Lemma 2).

4. **Discrete queueing equations, fluid model & fluid convergence (`FluidModel.lean`, `QueueingEquations.lean`, `QueueingAndFluidLimit.lean`, Sections 5.1–5.3 & Appendix B)**:
   - Monotone functional law of large numbers `tendstoUniformlyOn_scaled_monotone` /
     `tendsto_sSup_scaled_monotone` (Lemma 5) and uniform-on-compacts composition and
     Lebesgue–Stieltjes integral convergence `uoc_convergence_of_sequences` (Lemma 6).
   - Discrete-time queueing equations `queueing_eq_one` through `queueing_eq_six`
     (the discrete-time queueing equations), path-law equivalence `hasLaw_queueStateProcess`,
     almost-sure strong law of large numbers `ae_slln_exogArrivals_and_cumRouting`, fluid model
     specification `IsFluidModelSolution` (the fluid model equations), and fluid-model stability
     `IsFluidStable` (the fluid model stability definition).
   - Almost-sure subsequential uniform-on-compacts fluid-limit convergence
     `convergence_to_fluid_limit` (Theorem 5.1) via Arzelà–Ascoli compactness and the strong law
     of large numbers.
   - Positive recurrence from fluid stability `multiclass_isPositiveRecurrent_of_isFluidStable` /
     `isStable_of_isFluidStable` (Proposition 3), proved via the state-dependent multi-step
     Foster–Lyapunov criterion
     `ProbabilityTheory.Kernel.isPositiveRecurrent_of_stateDependentFoster_integral` in
     `PaperLib.Probability.MarkovChain.StateDependentFoster`.

5. **Traffic equations, ring circularity & fluid stability (`FluidStability.lean`, Section 5.3 & Section 7)**:
   - Nonsingularity and Neumann series of $I - P^\top$ (`isUnit_one_sub_routingMatrix_transpose`,
     `inv_one_sub_routingMatrix_transpose`, `hasSum_transpose_routingMatrix_pow`), effective class
     arrival rates `trafficRate`, station loads `stationLoad`, and load equivalence
     `stationLoad_lt_one_iff` (Lemma 3).
   - Residual work `residualWork` (the residual work definition), ring circularity bound
     `circularity_bound_residualWork` (Lemma 4), linear decay on nonempty-queue intervals
     `IsFluidModelSolution.residualWork_sub_eq_of_pos_Ioc`, and global fluid stability
     `stability_fluid_limit_model` (Theorem 5.2) with explicit draining horizon
     $\delta = (1 + \max_{i,j} b_{ij}) / (1 - \max_i \rho_i)$.
   - Supercritical linear fluid growth `linear_growth_classL1Norm_of_one_lt_stationLoad`
     (Section 7).

6. **Related models (`SlottedRing.lean`, `RelatedModels.lean`, Sections 6.1–6.3 & Appendix A)**:
   - Slotted-ring network (`SlottedRingNetwork`), discrete-time $n \le c$ ring embedding
     `slottedRingToRingNetworkLe` (`slottedRingToRingNetworkLe_isStable_iff`), and $n > c$
     least-common-multiple ring construction with constrained fluid stability
     `slotted_ring_constrained_fluid_stability` and non-degenerate unit-mass draining witness
     `exists_nondegenerate_slottedRing_fluid_witness`. Section 6.1's informal prose remarks on
     continuous-time Poisson arrivals and $tL$-subsampled $\tau$-stability are formalized via the
     discrete-time $n \le c$ ring embedding (`slottedRingToRingNetworkLe_isStable_iff`) and the
     $n > c$ constrained fluid model (`slotted_ring_constrained_fluid_stability`).
   - Immediate-entry roundabout Markov kernel `oldRoundaboutKernel`, pathwise bounded-difference
     coupling `coupling_old_new_model` (Proposition 4), and positive recurrence equivalence
     `isStable_iff_oldRoundaboutKernel_isPositiveRecurrent`.
   - General sojourn-distribution visit expectation identity `general_expectation_visits_eq` and
     finite-support specialization `general_expectation_visits_eq_of_finite_support`, formalizing
     Section 6.3's prose route extensions.

7. **Main stability theorem, consequences & supercritical transience (`MainStability.lean`, Sections 1, 3.2, 6 & 7)**:
   - Necessary and sufficient stability characterizations `isStable_iff_forall_p_lt_marginal`,
     `isStable_iff_forall_p_lt_one_sub_sum`, and `isStable_iff_forall_stationLoad_lt_one`
     (Theorem 3.1).
   - System capacity monotonicity `isStable_mono_arrivalProb` and convexity of the stability
     polytope `convex_stabilityRegion`.
   - Unconditional global stability regions `oldRoundaboutKernel_isPositiveRecurrent_iff` and
     `slottedRingToRingNetworkLe_isStable_iff`.
   - Explicit $L = 1$ (`b_finOne`, `isStable_finOne_iff`), $L = 2$ (`b_finTwo_zero_one`,
     `b_finTwo_one_one`, `isStable_finTwo_iff`), and Figure 1 (`figure1Network`,
     `isStable_figure1Network_iff`, `exists_nondegenerate_figure1_stable_and_unstable`) formulas
     and intended-domain witnesses.
   - Almost-sure total queue divergence `ae_tendsto_multiclassNorm_atTop_of_one_lt_stationLoad`,
     Markov-chain transience `isTransient_multiclassKernel_of_one_lt_stationLoad` and
     `isTransient_roundaboutKernel_of_one_lt_stationLoad` when $\max_i \rho_i > 1$, and the
     Section 7 fixed-point characterization `marginalStationaryProb_solves_unstableSystem_of_isStable`.

## Shared Library Addition

- `PaperLib/Probability/MarkovChain/StateDependentFoster.lean`: Robert (2003, Theorem 8.6) /
  Dai & Meyn (1995) state-dependent multi-step Foster–Lyapunov criterion for positive recurrence
  and unique invariant probability measures of irreducible Markov kernels, together with
  closed-class subtype transfer lemmas and sharpness witnesses, proved under standard Lean axioms.

## Verification

```bash
lake build --no-ansi -q PaperLib.Probability.MarkovChain.StateDependentFoster 'Papers.arxiv_2206_07006'
lake exe runLinter --no-build PaperLib.Probability.MarkovChain.StateDependentFoster 'Papers.arxiv_2206_07006'
lake exe axioms --module PaperLib.Probability.MarkovChain.StateDependentFoster
lake exe axioms --module 'Papers.arxiv_2206_07006'
```
