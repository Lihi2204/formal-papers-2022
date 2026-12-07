# Bounds for Synchronizing Markov Decision Processes (`arXiv:2204.12814`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Laurent Doyen and Marie van den Bogaard,
*Bounds for Synchronizing Markov Decision Processes* (`arXiv:2204.12814`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 17 Lean modules
in `namespace Papers.arxiv_2204_12814`.

## Source & Attribution

- **Title**: *Bounds for Synchronizing Markov Decision Processes*
- **Author(s)**: Laurent Doyen, Marie van den Bogaard
- **Copyright**: Copyright © 2022 Laurent Doyen, Marie van den Bogaard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12814 (`arXiv:2204.12814v1`); arXiv:2204.12814
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, lemma, remark, theorem, counterexample, and complexity classification from the
compiled source `main.tex` is formalized in full under standard
Lean axioms:

- **Section 2 (Definitions, reachability, and end components)**: MDPs, randomized history-dependent
  strategies, induced state-distribution sequences, Ionescu–Tulcea path measure, synchronizing
  modes (`always`, `event`, `weakly`, `strongly`) and winning modes (`sure`, `almost`, `limit`,
  `positive`, `bounded`), `Lemma 1` (uniform almost-sure reachability bound), and `Lemma 2`
  (end-component recurrence and limit-infimum probability `1`).
- **Section 3 (Eventually synchronizing)**: `Lemma 3`, `Remark 1`, `Theorem 1` (probability
  threshold `1 - α₀ · α^((n + 1) · 2^n)` for non-limit-sure distributions), `Remark 2`,
  and Section 3.3 (almost-sure = limit-sure characterization via `trackCounter`).
- **Section 4 (Weakly synchronizing)**: `Lemma 4` (surely weakly synchronizing characterization),
  `Lemma 5` (limit-sure = almost-sure weakly synchronizing), and `Theorem 2` (probability threshold
  for non-almost-surely weakly synchronizing distributions).
- **Section 5 (Always and strongly synchronizing)**: `Theorem 3` (all three bullets: always
  synchronizing bound `1 - ε_a`, sure strongly synchronizing gap bound `≤ n`, and almost-sure
  strongly synchronizing bound `1 - ε_s`), including the sharp `|Q| = 1` boundary note below.
- **Section 6 (Adversarial synchronizing objectives & complexity)**: `Remark 3` (all six
  inclusions and identities between winning regions), `Figure 1` (Markov chain separating positive
  and bounded modes), `Lemma 6` (exact characterizations of positive and bounded winning via
  uniform and freezing strategies), and `Theorem 4` / `Table 2` (complete `NL`-completeness,
  `P`-completeness, and `coNP`-completeness proofs via logspace and polynomial-time reductions).

## Upstream Foundations Reused

- **Mathlib**: `PMF`, `MeasureTheory.ProbabilityTheory.Kernel.traj` (Ionescu–Tulcea trajectory
  measure), `Filter.liminf`/`Filter.limsup`, `Relation.ReflTransGen`/`Relation.TransGen`,
  `Nat.four_pow_lt_mul_centralBinom`, `Nat.pow_factorization_choose_le`, and
  `Nat.chineseRemainderOfList`.
- **Cslib / CslibFrontier**: `Cslib.Probability.PMF.uniformOfFintype` / `uniformOfFinset`,
  `Cslib.Complexity.{NL, P, NP, coNP, LogSpaceComplete, coNPComplete}`,
  `Cslib.Complexity.Reachability_nlComplete`, `Cslib.Complexity.ThreeSAT_npComplete`,
  `Cslib.Circuits.Boolean.Tableau` / `Cslib.Circuits.Monotone.DualRail` /
  `Cslib.Complexity.MonotoneCircuitValue`, `Turing.MultiTapeTM.QueryMachine`,
  `Turing.MultiTapeTM.ComputableInLogSpace`, `Turing.MultiTapeTM.ComputableInPolyTime`, and
  `Cslib.BitString.binaryValue` / `binaryWord`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2204_12814.lean` | Root umbrella re-exporting all 17 submodules. |
| `Defs.lean` | Core MDP, strategy, distribution, winning-region, end-component, and `trackCounter` definitions. |
| `Basic.lean` | `pre`/`apre` monotonicity and periodicity, history distributions, Markov/midpoint strategies, support invariance, and `liminf`/`limsup` characterizations. |
| `PathMeasure.lean` | Ionescu–Tulcea path measure `MDP.pathMeasure`, cylinder probabilities, and `always`/`reach` event probabilities. |
| `ReachabilityAndEC.lean` | `Lemma 1` (almost-sure reachability fixed point and quantitative bound) and `Lemma 2` (end-component cycling). |
| `EventuallySync.lean` | `Lemma 3`, `Remark 1`, `Theorem 1`, `Remark 2`, and Section 3.3. |
| `WeaklySyncSureLoop.lean` | Countdown/loop strategies and probabilistic decay bounds for weakly synchronizing MDPs. |
| `WeaklySyncBuild.lean` | Construction of almost-sure weakly synchronizing strategies (`MDP.winAlmost_weakly_of_cond`). |
| `WeaklySync.lean` | `Lemma 4`, `Lemma 5`, and `Theorem 2`. |
| `AlwaysSync.lean` | Safety fixed point `MDP.safeSet` and `Theorem 3` (bullet 1: always synchronizing). |
| `AlwaysStronglySync.lean` | Sure reachability fixed point `MDP.sureReachSet`, `Theorem 3` (bullets 2 & 3: strongly synchronizing), and the `|Q| = 1` counterexample. |
| `AdversarialSync.lean` | `Remark 3`, `WalkRel`, eventual periodicity, `Lemma 6`, `Figure 1`, and the positive weakly synchronizing cycle counterexample. |
| `ComplexityDefs.lean` | Binary encodings `encMDP` and `encMC`, all 9 decision problems, and exact graph/walk characterizations. |
| `ComplexityNL.lean` | `NL`-completeness of `PosEventSync`, `BoundEventSync`, `PosWeaklySync`, and `BoundWeaklySyncMC`. |
| `ComplexityMEC.lean` | Polynomial-time maximal end-component mask `MDPInstance.ecMask` and `BoundWeaklySync ∈ P encMDP`. |
| `ComplexityP.lean` | Logspace dual-rail tableau reduction proving `P`-completeness of `BoundWeaklySync` on general MDPs and `BoundWeaklySync ∈ NL encMDP ↔ ∀ enc, P enc = NL enc`. |
| `ComplexityCoNPMem.lean` | Polynomial-time binary matrix exponentiation verifiers proving `coNP` membership of `PosAlwaysSync`, `PosStronglySync`, `BoundStronglySync`, and `BoundAlwaysSync`. |
| `ComplexityCoNP.lean` | Elementary Chebyshev prime bound, Stockmeyer–Meyer CRT reduction proving `coNP`-completeness of all four always/strongly problems, and the consolidated `theo_pos_bound_complexity` theorem. |

## Theorem & Definition Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2204_12814.*`) |
| :--- | :--- |
| §2 Definitions, Table 1 (L355–480, L502–678) | `MDP`, `Strategy`, `MDP.dist`, `probMass`, `SyncMode`, `WinMode`, `MDP.winRegion`, `MDP.winSet`, `MDP.IsEndComponent`, `MDP.endComponentUnion`, `MDP.trackCounter`, `MDP.pathMeasure` |
| Lemma 1 (`lem:almost-sure-reach-MDP`, L679) | `MDP.mem_almostSureReachSet_iff`, `MDP.isAlmostSureWinning_reachEvent_iff`, `MDP.not_almostSureReach_bound`, `MDP.not_almostSureReach_probMass_le` |
| Remark 1 / §2 (`rem:almost-sure-reach-MDP`, L775) | `MDP.exists_memoryless_almostSureReach_uniform` |
| Lemma 2 (`lem:ec`, L971) | `MDP.pathProb_isEndComponent_infStates`, `MDP.tendsto_endComponentUnion_one`, `MDP.liminf_endComponentUnion_eq_one` |
| Lemma 3 (`lem:sure-eventually`, L1096) | `MDP.mem_winRegion_event_sure_iff`, `MDP.not_sure_event_bound`, `MDP.not_sure_event_bound_of_state` |
| Remark 1 / §3 (`rem:sure-eventually-support`, L1113) | `MDP.winRegion_support_invariant`, `MDP.not_sure_event_bound_of_state` |
| Theorem 1 (`theo:epsilon-eventually`, L1134) | `MDP.winRegion_event_limit_eq_union_pre`, `MDP.mem_winRegion_event_limit_iff_trackCounter`, `MDP.not_limit_event_bound` |
| Remark 2 (`rem:epsilon-eventually-support`, L1235) | `MDP.not_limit_event_bound_of_subset` |
| §3.3 Almost-sure eventually synchronizing (L1242) | `MDP.winRegion_event_almost_eq` |
| Lemma 4 (`lem:sure-weakly`, L1270) | `MDP.mem_winRegion_weakly_sure_iff`, `MDP.not_sure_weakly_card_le` |
| Lemma 5 (`lem:ls-weakly`, L1310) | `MDP.mem_winRegion_weakly_limit_iff`, `MDP.winRegion_weakly_limit_eq_almost`, `MDP.mem_winRegion_weakly_almost_iff` |
| Theorem 2 (`theo:epsilon-weakly`, L1342) | `MDP.not_almost_weakly_bound` |
| Theorem 3, bullet 1 (`theo:epsilon-always-strongly`, L1563–1576) | `MDP.mem_winRegion_always_sure_iff`, `MDP.winRegion_always_sure_eq_limit`, `MDP.winRegion_always_sure_eq_almost`, `MDP.not_sure_always_bound_le`, `MDP.not_sure_always_bound_lt` (see Note 1) |
| Theorem 3, bullet 2 (`theo:epsilon-always-strongly`, L1577–1583) | `MDP.mem_winRegion_strongly_sure_iff`, `MDP.not_sure_strongly_gaps` |
| Theorem 3, bullet 3 (`theo:epsilon-always-strongly`, L1584–1590) | `MDP.mem_winRegion_strongly_limit_iff`, `MDP.winRegion_strongly_limit_eq_almost`, `MDP.mem_winRegion_strongly_almost_iff`, `MDP.not_almost_strongly_bound_le`, `MDP.not_almost_strongly_bound_lt` (see Note 1) |
| Remark 3 (`rem:expressiveness`, L1637) | `MDP.winRegion_always_subset_strongly`, `MDP.winRegion_strongly_subset_weakly`, `MDP.winRegion_weakly_subset_event`, `MDP.winRegion_bounded_subset_positive`, `MDP.winRegion_event_positive_eq_bounded`, `MDP.winRegion_always_bounded_eq_inter` |
| Figure 1 (`fig:mc`, L276–295) | `fig1MDP`, `fig1_positive_not_bounded` |
| Lemma 6 (`lem:pos-bounded`, L1700) | `MDP.mem_winRegion_positive_iff_uniform`, `MDP.mem_winRegion_always_positive_iff_uniform`, `MDP.mem_winRegion_strongly_positive_iff_uniform`, `MDP.mem_winRegion_event_positive_iff_reach`, `MDP.mem_winRegion_weakly_positive_iff_reach_cycle` (see Note 2), `MDP.mem_winRegion_strongly_bounded_iff_uniform`, `MDP.mem_winRegion_always_bounded_iff_uniform`, `MDP.mem_winRegion_weakly_bounded_iff_reach_ec`, `MDP.event_bounded_explicit_bound` |
| Theorem 4 & Table 2 (`theo:pos-bound-complexity`, `tab:complexity`, L482–499, L1877–1880) | `posEventSync_logSpaceComplete_NL`, `boundEventSync_logSpaceComplete_NL`, `posWeaklySync_logSpaceComplete_NL`, `boundWeaklySync_logSpaceComplete_P` (see Note 3), `boundWeaklySyncMC_logSpaceComplete_NL`, `posAlwaysSync_coNPComplete`, `boundAlwaysSync_coNPComplete`, `posStronglySync_coNPComplete`, `boundStronglySync_coNPComplete`, `theo_pos_bound_complexity` |

## Formalization Notes

Three minor discrepancies in the compiled source `main.tex`
(`arXiv:2204.12814`) were encountered during formalization; in each case a compiling witness under
standard Lean axioms and the sharp repaired statement are included in the formalization.

1. **Boundary case `|Q| = 1` in Theorem 3 (`theo:epsilon-always-strongly`, `main.tex` L1563–1590)**:
   In the proof preceding Theorem 3 (`main.tex` L1558), the probability mass in $T$ is shown to
   satisfy the non-strict inequality $\mathcal{M}^\sigma_{i_j}(T) \le 1 - \epsilon_s$, while the
   statement of Theorem 3 (`main.tex` L1574–1575 and L1588) writes "not $(1-\epsilon)$-synchronized"
   (meaning $< 1 - \epsilon$ per Section 2). For a 1-state MDP ($n = 1$) with $T = \emptyset$, we
   have $\alpha_0 = \alpha = 1$, hence $\epsilon_a = \epsilon_s = 1$ and $1 - \epsilon_a =
   1 - \epsilon_s = 0$, whereas $\mathcal{M}^\sigma_i(T) = 0$ fails the strict inequality $< 0$.
   This boundary case is witnessed by
   `Papers.arxiv_2204_12814.theo3_strict_counterexample_card_one` (`AlwaysStronglySync.lean`).
   The formalization proves both the non-strict bounds for all $n \ge 1$
   (`MDP.not_sure_always_bound_le`, `MDP.not_almost_strongly_bound_le`) and the sharp strict bounds
   for all $n \ge 2$ (`MDP.not_sure_always_bound_lt`, `MDP.not_almost_strongly_bound_lt`).

2. **Graph criterion for positively weakly synchronizing (`main.tex` L1671–1672)**:
   The informal graph description at `main.tex` L1671–1672 states that for positive weakly
   synchronizing it suffices to find a state in $T$ that is both reachable and can reach itself.
   That condition is sufficient, but strictly stronger than necessary: a reachable cycle vertex $v$
   need not itself belong to $T$ so long as some target state $q \in T$ is reachable from $v$.
   A 3-state Markov chain counterexample (states $\{0, 1, 2\}$, $0 \to \{0, 1\}$ uniformly,
   $1 \to 2$, $2 \to 2$, $d_0 = \delta_0$, $T = \{1\}$, where $M_i(T) = 2^{-i} > 0$ for all
   $i \ge 1$ while $1$ cannot reach itself) is formalized in
   `Papers.arxiv_2204_12814.positive_weakly_self_cycle_counterexample` (`AdversarialSync.lean`).
   The exact characterization `MDP.mem_winRegion_weakly_positive_iff_reach_cycle`
   ($\exists q_0 \in \mathrm{Supp}(d_0),\, \exists v,\, \exists q \in T,\;
   q_0 \to^* v \land v \to^+ v \land v \to^* q$) is proved and shown `NL`-complete in
   `Papers.arxiv_2204_12814.posWeaklySync_logSpaceComplete_NL`.

3. **Complexity of boundedly weakly synchronizing on general MDPs vs. Markov chains
   (`tab:complexity` & `theo:pos-bound-complexity`, `main.tex` L482–499, L1850–1854, L1877–1880)**:
   Table 2 (`main.tex` L482–499) and the accompanying paragraph (`main.tex` L1850–1854) list
   boundedly weakly synchronizing as `NL`-complete on MDPs, citing graph reachability to
   $T \cap \mathcal{E}$ in the uniform-strategy Markov chain. However, while reachability in that
   graph is in `NL` given $\mathcal{E}$, deciding whether a state belongs to an end component
   $\mathcal{E}$ in an arbitrary MDP is `P`-complete (via a logspace reduction from the Circuit
   Value Problem). Consequently:
   - On general MDPs, `BoundWeaklySync` is **`P`-complete** under logspace reductions
     (`Papers.arxiv_2204_12814.boundWeaklySync_logSpaceComplete_P`), and belongs to `NL` if and
     only if `P = NL` (`Papers.arxiv_2204_12814.boundWeaklySync_mem_NL_iff_P_eq_NL`).
   - Restricted to Markov chains ($|\mathrm{Act}| = 1$, where $\mathcal{E}$ is the union of bottom
     strongly connected components), `BoundWeaklySyncMC` is **`NL`-complete**
     (`Papers.arxiv_2204_12814.boundWeaklySyncMC_logSpaceComplete_NL`).
