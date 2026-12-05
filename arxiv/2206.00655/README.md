# Learning-Augmented Algorithms for Online TSP on the Line (`arXiv:2206.00655v1`)

Lean 4 (`v4.36.0`) formalization of Themis Gouleakis, Konstantinos Lakis, and Golnoosh
Shahkarami, *"Learning-Augmented Algorithms for Online TSP on the Line"* (`arXiv:2206.00655v1`),
inside `namespace Papers.arxiv_2206_00655` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope summary:** Every main theorem (Theorems 1–6), algorithm (`FARFIRST`, `NEARFIRST`,
`PIVOT`), definition (Definition 1, phase), and lemma (Lemma 1, Lemma 2, Lemma 3, and Lemma 4
in Appendix A) in `main.tex` is formally proved in full. Two auxiliary claims in Appendix B
(Claim B.1 and Claim B.2) are formally repaired with compiling counterexamples to their literal
statements, and Lemma 5 (Appendix A, `main.tex:730-757`, claiming a `1.64` lower bound for
closed online TSP with known `n`) is **formally refuted** via a causal closed-feasible online
algorithm achieving competitive ratio `131 / 80 = 1.6375 < 1.64` on every instance. See
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Learning-Augmented Algorithms for Online TSP on the Line*
- **Author(s)**: Themis Gouleakis, Konstantinos Lakis, Golnoosh Shahkarami
- **Copyright**: Copyright © 2022 Themis Gouleakis, Konstantinos Lakis, Golnoosh Shahkarami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00655v1 (`arXiv:2206.00655v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Lemma 5 (Appendix A, `main.tex:730-757`, `arXiv:2206.00655v1`):**
  The lemma states that for any $\varepsilon > 0$, no online algorithm can be
  $(1.64 - \varepsilon)$-competitive for closed online TSP on the line without predictions when
  the number of requests $n$ is known in advance. Under all standing problem definitions
  (`OnlineAlg`, `OnlineAlg.FeasibleClosed`, `closedMakespan`, `closedOpt`), we formally construct
  a causal closed-feasible online algorithm `Papers.arxiv_2206_00655.knownNClosedAlg`
  (`Papers.arxiv_2206_00655.knownNClosedAlg_feasibleClosed`) and prove it achieves competitive
  ratio `131 / 80 = 1.6375 = 1.64 - 1/400` on every instance
  (`Papers.arxiv_2206_00655.theorem_knownN_closed_upper`). This yields the direct negation
  `Papers.arxiv_2206_00655.refutation_knownN_closed` and existential disproof
  `Papers.arxiv_2206_00655.refutation_knownN_closed_exists`, paired with the non-degenerate
  witness `Papers.arxiv_2206_00655.witness_knownN_closed`, all strictly under standard Lean
  axioms.

Downstream results not formalized (depend on refuted Lemma 5 (Appendix A)): None — Theorems 1–6,
Lemma 1, Lemma 2, Lemma 3, and Lemma 4 (Appendix A) do not depend on Lemma 5 (Appendix A).

## Formalization Notes

1. **Lemma 5 (Appendix A, `main.tex:730-757`, `arXiv:2206.00655v1`) — Known-`n` closed online TSP
   lower bound of `1.64`:**
   In the proof sketch of Lemma 5 (Appendix A, `main.tex:736-757`), the authors pad Ausiello et
   al.'s unknown-`n` 3-request attack to always emit exactly `n_max = 3` requests at the final
   release time, arguing that adding requests cannot reduce an algorithm's makespan. However,
   when `n` is known in advance, the algorithm learns the moment all `n` requests have been
   released and can immediately commit to an optimal closed tour of all remaining requests
   (`finalClosedTail`) rather than staying cautious against hypothetical later adversary
   releases. Exploiting this final-release transition, the causal closed-feasible algorithm
   `Papers.arxiv_2206_00655.knownNClosedAlg` (`KnownNClosedAlg.lean`) maintains an inductive
   competitive invariant (`GoldInv`, `KnownNClosedInv.lean` and `KnownNClosedMotion.lean`) at
   ratio `cRatio = 131 / 80 = 1.6375`, proved across all instances in
   `Papers.arxiv_2206_00655.theorem_knownN_closed_upper` (`KnownNClosed.lean`). This directly
   refutes the literal `1.64` lower bound (`Papers.arxiv_2206_00655.refutation_knownN_closed`
   and `Papers.arxiv_2206_00655.refutation_knownN_closed_exists`), verified on a non-degenerate
   instance in `Papers.arxiv_2206_00655.witness_knownN_closed`.

2. **Claim B.1 (Appendix B, `main.tex:815-822`, `arXiv:2206.00655v1`) — Boundary
   release at `t_drop`:**
   The literal claim takes `t_next` to be the earliest release time *strictly after* `t_drop`,
   which allows a request to be released *at* `t_drop` itself. When a request is released at
   `t_drop`, the inclusive unreleased extremum `L_U[t]` (`leftUnrelOpenGe`) can jump rightward
   immediately after `t_drop`, causing `D(t')` (`openDelayD`) to exceed `M` on `(t_drop, t_next]`.
   We prove a concrete counterexample on `chainSawExInst` (`q₀ = (0, 0)`, `q₁ = (-1, 1)`,
   `q₂ = (2, 10)`) with exact predictions `chainSawExPred` (`M = 0`), where `D(1) ≤ 0`, the
   next release after `1` is `10`, and `D(2) = 2 > 0`
   (`Papers.arxiv_2206_00655.counterexample_claim_OpenChainSaw`). Requiring no request to be
   released in the half-open interval `[t_drop, t_next)` (with at least one release at
   `≥ t_next`) yields the sharp repaired statement
   `Papers.arxiv_2206_00655.claim_OpenChainSaw_repaired`, which suffices for the downstream
   delay analysis and is witnessed on a non-degenerate instance in
   `Papers.arxiv_2206_00655.witness_openClaims`.

3. **Claim B.2 (Appendix B, `main.tex:844-849`, `arXiv:2206.00655v1`) — Strict
   inequality vs. equality for makespan:**
   The literal claim states `pos(t') = L_U[t_chase]` and the equality `|ALG| = t' + |pos(t') - R|`
   at `t' = t_chase + D(t_chase)`. When all requests at `R` have already been served before
   `t_chase`, the algorithm finishes at `pos(t') = L_U[t_chase]` without needing to return to
   `R`, so `|ALG| < t' + |pos(t') - R|`. We prove a concrete counterexample on `fastFinishExInst`
   (`q₀ = (0, 0)`, `q₁ = (1, 10)`, `q₂ = (5, 0)`) with predictions `fastFinishExPred`
   (`p₀ = 0, p₁ = 5, p₂ = 5`, `M = 4`), where `t_chase = 10`, `D(10) = 4`, `t' = 14`,
   `pos(14) = 1 = L_U[10]`, and `|NEARFIRST| = 14 ≠ 18 = t' + |pos(t') - R|`
   (`Papers.arxiv_2206_00655.counterexample_claim_OpenFastFinish`). Replacing `=` with `≤`
   gives the repaired makespan inequality `|ALG| ≤ t_chase + D(t_chase) + |L_U[t_chase] - R|`
   proved directly in `Papers.arxiv_2206_00655.claim_OpenFastFinish_repaired` without asserting
   `pos(t') = L_U[t_chase]` separately (since right-first cleanup at `t_release` can bypass
   `L_U[t_chase]` at `t'`). This repaired inequality is all that Lemma 3 (`main.tex:874-878`)
   uses; both `Papers.arxiv_2206_00655.lemma_OpenDelay_nearFirst` and
   `Papers.arxiv_2206_00655.lemma_OpenDelay_pivot` (and consequently Theorems 3 and 5) are
   proved in full without modification.

## Statement-by-Statement Mapping

| Source item (`main.tex`, `arXiv:2206.00655v1`) | Lean declaration(s) in `Papers.arxiv_2206_00655` | Status |
| :--- | :--- | :--- |
| Lemma 1 (`main.tex:325-329`) | `lemma_LOCATIONS` (`Defs.lean`) | Proved |
| Algorithm 1 (`FARFIRST`, `main.tex:362-384`) | `FARFIRST`, `FARFIRST_feasibleClosed` (`ClosedCore.lean`) | Proved |
| Definition 1 (phase, `main.tex:387-389`) | `IsPhase` (`ClosedCore.lean`), `witness_isPhase` (`Witnesses.lean`) | Formalized |
| Theorem 1 (`main.tex:151-154, 394`) | `theorem_FarFirstBound` (`ClosedLocations.lean`), `theorem_FarFirstBound_robust` (`ClosedCore.lean`) | Proved |
| Theorem 2 (`main.tex:159-163, 411`) | `theorem_CompetitiveRatio` (`ClosedLowerBound.lean`) | Proved |
| Algorithm 2 (`NEARFIRST`, `main.tex:459-484`) | `NEARFIRST`, `NEARFIRST_feasibleOpen` (`OpenCore.lean`) | Proved |
| Lemma 2 (`main.tex:507-510, 762-791`) | `lemma_OpenRobustness_nearFirst`, `lemma_OpenRobustness_pivot` (`OpenCore.lean`) | Proved |
| Lemma 3 (`main.tex:511-517, 792-880`) | `lemma_OpenDelay_nearFirst`, `lemma_OpenDelay_pivot` (`OpenCore.lean`) | Proved |
| Theorem 3 (`main.tex:173-185`) | `nearFirstBound`, `theorem_NearFirstBound` (`OpenBounds.lean`) | Proved |
| Theorem 4 (`main.tex:190-194, 524`) | `theorem_CompetitiveRatioOpen` (`OpenBounds.lean`) | Proved |
| Algorithm 3 (`PIVOT`, `main.tex:541-565`) | `PIVOT`, `PIVOT_feasibleOpen` (`OpenCore.lean`) | Proved |
| Theorem 5 (`main.tex:203-215, 570`) | `pivotBound`, `theorem_PivotBound` (`OpenBounds.lean`) | Proved |
| Theorem 6 (`main.tex:221-225`) | `theorem_LFAttack` (`OpenBounds.lean`) | Proved |
| Lemma 4 (Appendix A, `main.tex:713-728`) | `theorem_knownN_open_lower`, `knownNOpenAlg`, `knownNOpenAlg_feasibleOpen`, `theorem_knownN_open_upper` (`KnownN.lean`) | Proved |
| Lemma 5 (Appendix A, `main.tex:730-757`) | `knownNClosedAlg`, `knownNClosedAlg_feasibleClosed`, `theorem_knownN_closed_upper`, `refutation_knownN_closed_exists`, `refutation_knownN_closed`, `witness_knownN_closed` (`KnownNClosedAlg.lean`, `KnownNClosed.lean`) | Refuted (see above) |
| Claim B.1 (Appendix B, `main.tex:815-822`) | `counterexample_claim_OpenChainSaw`, `claim_OpenChainSaw_repaired` (`OpenClaims.lean`) | Repaired (see above) |
| Claim B.2 (Appendix B, `main.tex:844-849`) | `counterexample_claim_OpenFastFinish`, `claim_OpenFastFinish_repaired` (`OpenClaims.lean`) | Repaired (see above) |

## Module Overview

- `Papers/arxiv_2206_00655.lean` — Root export importing all submodules.
- `Papers/arxiv_2206_00655/Defs.lean` — Core problem definitions (`Request`, `Instance`,
  `LocationsPred`, `LFPred`, `Trajectory`, `OnlineAlg`, `LocationsAlg`, `LFAlg`, makespans,
  offline optima, normalized error measures `eta` and `delta`) and `lemma_LOCATIONS` (Lemma 1).
- `Papers/arxiv_2206_00655/OptTheory.lean` — Piecewise-linear waypoint trajectories (`Waypoints`),
  existence of optimal offline tours (`exists_openOpt_traj`, `exists_closedOpt_traj`), and
  structural offline lower bounds.
- `Papers/arxiv_2206_00655/PlanRunner.lean` — Generic event-driven causal waypoint runner
  (`StepPlanner`, `runPlanTraj`, causality, and inductive invariant theorems).
- `Papers/arxiv_2206_00655/ClosedCore.lean` — `IsPhase` (Definition 1), reflection symmetry,
  `FARFIRST`, closed feasibility, and `3`-robustness.
- `Papers/arxiv_2206_00655/ClosedLocations.lean` — Proof of Theorem 1 (`theorem_FarFirstBound`).
- `Papers/arxiv_2206_00655/ClosedLowerBound.lean` — Proof of Theorem 2 (`theorem_CompetitiveRatio`).
- `Papers/arxiv_2206_00655/OpenCore.lean` — `NEARFIRST`, `PIVOT`, open feasibility,
  Lemma 2 (`lemma_OpenRobustness_*`), and Lemma 3 (`lemma_OpenDelay_*`).
- `Papers/arxiv_2206_00655/OpenBounds.lean` — Proofs of Theorems 3–6 (`theorem_NearFirstBound`,
  `theorem_CompetitiveRatioOpen`, `theorem_PivotBound`, `theorem_LFAttack`).
- `Papers/arxiv_2206_00655/OpenClaims.lean` — Concrete counterexamples and sharp repairs for
  Claim B.1 and Claim B.2 (Appendix B).
- `Papers/arxiv_2206_00655/KnownN.lean` — Proof of Lemma 4 (Appendix A: `2`-competitiveness
  lower and matching upper bound for open online TSP with known `n`).
- `Papers/arxiv_2206_00655/KnownNClosedCore.lean` — Pairwise offline lower bound (`reqPairBound`),
  timed waypoint runner (`TimedStepper`, `runTimedTraj`), causality, and induction principle.
- `Papers/arxiv_2206_00655/KnownNClosedAlg.lean` — Reflection symmetry, `cRatio = 131 / 80`,
  `fwGoldStepper`, `knownNClosedAlg`, closed feasibility, and linear-arithmetic closure lemmas.
- `Papers/arxiv_2206_00655/KnownNClosedInv.lean` — Inductive invariant `GoldInv` and preservation
  under initialization, reflection, arrivals, return-to-origin, and move-left segments.
- `Papers/arxiv_2206_00655/KnownNClosedMotion.lean` — Full single-step motion preservation
  (`GoldInv_motion`) including hold mode and crossing into the reflected side.
- `Papers/arxiv_2206_00655/KnownNClosed.lean` — Proof of `theorem_knownN_closed_upper`
  (`131 / 80`), refutations `refutation_knownN_closed_exists` and `refutation_knownN_closed` of
  Lemma 5 (Appendix A), and witness `witness_knownN_closed`.
- `Papers/arxiv_2206_00655/Witnesses.lean` — Non-degenerate joint witnesses
  (`witness_main_theorems`, `witness_isPhase`, `witness_openClaims`).

## Building

```bash
lake build
```
