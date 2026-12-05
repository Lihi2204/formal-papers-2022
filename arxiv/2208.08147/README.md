# On Specifications and Proofs of Timed Circuits (`arXiv:2208.08147v1`)

Lean 4 (`v4.36.0`) formalization of **Matthias Függer, Christoph Lenzen, Ulrich Schmid**,
*On Specifications and Proofs of Timed Circuits* (`arXiv:2208.08147v1`).

All sound definitions, lemmas, theorems, corollaries, and circuit examples from Sections 3–7 of the
source preprint are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a sharp repair and boundary counterexample for
Lemma 1 and formal refutations of both claims of Corollary 2 under all standing hypotheses.

## Source & Attribution

- **Title**: *On Specifications and Proofs of Timed Circuits*
- **Author(s)**: Matthias Függer, Christoph Lenzen, Ulrich Schmid
- **Copyright**: Copyright © 2022 Matthias Függer, Christoph Lenzen, Ulrich Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08147v1 (`arXiv:2208.08147v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

| Module | Scope (`main.tex`) |
| --- | --- |
| `Papers.arxiv_2208_08147` | Top-level entry point exporting all submodules |
| `Papers.arxiv_2208_08147.Defs` | Contiguous time intervals, signals, basic/interval modules (Definitions 1, 5–8), compound modules (Definition 2), stabilization (Definition 9), FIFO/fixed channels, gates |
| `Papers.arxiv_2208_08147.PermanentFaults` | Permanent crash/Byzantine faults (Definition 3), strict fault tolerance and fault-tolerant implementations (Section 4, Definition 4), Figure 4 1-bit adder, TMR |
| `Papers.arxiv_2208_08147.Forgetfulness` | Forgetfulness (Definition 10), feedback-free circuits (Definition 11), Theorem 1, Corollary 1, Figure 4 self-stabilization |
| `Papers.arxiv_2208_08147.Oscillator` | Figure 1 resettable oscillator, watchdog memory `Mem`, `osc` spec, Figure 5 self-stabilizing oscillator, Lemma 1 sharp repair (`0 ≤ d < T`) & boundary counterexample (`0 < T ≤ d`) |
| `Papers.arxiv_2208_08147.WeirdModule` | Coverings & unique limits, limit-closure (Definition 12), finite/bounded delay (Definition 13), Lemma 2, weird module `WM`, extendibility vs. limit-closure |
| `Papers.arxiv_2208_08147.DelayPreservation` | Primitive BD bounds, refutations of both claims of Corollary 2, series-delay non-vacuity witness |
| `Papers.arxiv_2208_08147.Espf` | Initial-zero and inertial delay channels, `eSPF'` feedback circuit, Kronecker density & pigeonhole proof of feedback BD non-preservation |

## Refuted Key Results

The following claims in the source preprint (`arXiv:2208.08147v1`) do not hold as stated under the
framework's standing definitions and have been formally refuted under standard Lean axioms:

- **Corollary 2, Sentence 1 (finite-delay preservation in feedback-free composition, `main.tex:1717-1719`)**: Refuted by `Papers.arxiv_2208_08147.not_preserves_hasFiniteDelay_feedbackFree` via the 2-submodule acyclic, `0`-forgetful, extendible compound module `fdNotPreservedCompound`. (The preprint itself subsequently notes at `main.tex:1771-1775` that finite delay is not preserved in feedback-free compositions.)
- **Corollary 2, Sentence 2 (bounded-delay preservation in feedback-free composition, `main.tex:1720-1725`)**: Refuted by `Papers.arxiv_2208_08147.not_preserves_boundedDelay_feedbackFree` via the 2-submodule acyclic, `0`-forgetful, extendible, causal, time-invariant compound module `bdNotPreservedCompound` (`And ∘ Const`), whose submodules have bounded delay `1` and `0` yet whose compound module is not bounded-delay for any `B ≥ 0`.

Standing-hypothesis non-vacuity witness: `Papers.arxiv_2208_08147.seriesDelayCompound_hasBoundedDelay` proves that a 2-stage series chain of fixed-delay channels (`d₁, d₂ ≥ 0`) satisfies all hypotheses of Corollary 2 and preserves bounded delay with bound `d₁ + d₂`.

Downstream results not formalized (depend on refuted Corollary 2): None (no subsequent theorem or corollary in `arXiv:2208.08147v1` depends on Corollary 2).

## Formalized Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2208_08147.*`) | Status |
| --- | --- | --- |
| Definition 1 (`444-461`) | `BasicModule`, `BasicModule.IsExecution`, `BasicModule.IsCausal`, `BasicModule.Implements` | Faithful |
| Definition 2 (`480-514`) | `CompoundModule`, `CompoundModule.toBasicModule`, `CompoundModule.toIntervalModule` | Faithful |
| Fig. 1 & Fig. 2 oscillator (`520-576`, `622-630`) | `resetOscCompound`, `resetOscCompound_unique_of_stepEnable` | Faithful |
| FIFO channel (`584-620`) | `IsFifoDelay`, `fifoChannel`, `IsFifoDelay.orderIso` | Faithful |
| Definition 3 (`808-837`) | `FaultType`, `crashFault`, `byzantineFault`, `CompoundModule.withFaults` | Faithful |
| Sec. 4 strict fault tolerance & remark (`898-922`) | `StrictlyToleratesFaults`, `strictCrash_sink_forces_stuckAt` | Faithful |
| Definition 4 (`926-951`) | `ToleratesFaultsImpl`, `IsFTolerantImpl`, `isFTolerantImpl_of_byzantine` | Faithful |
| Fig. 4 adder & TMR (`953-1027`) | `ftAdderCompound_tolerates_branch_byzantine`, `ftAdderCompound_not_strictCrash_voter`, `tmrAdderCompound_isOneTolerant` | Faithful |
| Definitions 5–8 (`1063-1119`) | `IntervalModule`, `BasicModule.toIntervalModule_isSubsetClosed`, `IntervalModule.IsExtendible` | Faithful |
| Definition 9 (`1151-1182`) | `IntervalModule.IsStabilizingImpl`, `IntervalModule.IsSelfStabilizingImpl` | Faithful |
| Sec. 5 oscillator remark (`1185-1193`) | `resetOscCompound_not_selfStabilizing` | Faithful |
| Definition 10 & FIFO example (`1220-1245`) | `IntervalModule.IsForgetful`, `fifoChannel_isForgetful` | Faithful |
| Definition 11 (`1248-1255`) | `CompoundModule.circuitGraph`, `CompoundModule.IsFeedbackFree` | Faithful |
| **Theorem 1** (`1260-1269`) | `theorem_forgetful` | Faithful |
| **Corollary 1** (`1279-1291`) | `cor_selfStabilizing_of_forgetful` | Faithful |
| Fig. 4 self-stabilization (`1194-1197`) | `ftAdderCompound_isSelfStabilizing` | Faithful |
| `Mem` & `osc` specs (`1352-1376`) | `watchdogMem`, `watchdogMem_zeroSet_isClosed`, `oscModule` | Faithful |
| **Lemma 1** (`1541-1575`) | `ssOsc_isStabilizingImpl_of_lt`, `ssOsc_not_selfStabilizing_of_le`, `ssOsc_fig6_witness`, `ssOsc_boundary_counterexample` | Repaired (`0 ≤ d < T`) + boundary counterexample |
| Coverings & limits (`1611-1625`) | `SignalCovering`, `ExecutionCovering`, `ExecutionCovering.limit_unique` | Faithful |
| Definition 12 (`1626-1632`) | `IntervalModule.IsLimitClosed` | Faithful |
| Weird module `WM` & remark (`1636-1661`) | `weirdModule_isExtendible`, `weirdModule_not_isLimitClosed`, `weirdModule_not_hasFiniteDelay`, `limitClosedNotExtendible_isLimitClosed`, `limitClosedNotExtendible_not_isExtendible` | Faithful |
| Definition 13 (`1663-1686`) | `IntervalModule.HasFiniteDelay`, `IntervalModule.HasBoundedDelay`, `IntervalModule.IsBoundedDelay`, `IntervalModule.not_mem_spec_iff_exists_compact` | Faithful (compact intervals) |
| **Lemma 2** (`1693-1709`) | `IntervalModule.isLimitClosed_iff_hasFiniteDelay` | Faithful |
| **Corollary 2** (`1716-1726`) | `not_preserves_hasFiniteDelay_feedbackFree`, `not_preserves_boundedDelay_feedbackFree`, `seriesDelayCompound_hasBoundedDelay` | Refuted (both claims) |
| `eSPF` / `eSPF'` feedback (`1728-1760`) | `espfPrimeCompound_sub_isBoundedDelay`, `espfPrime_eventually_high`, `espfPrime_low_up_to`, `espfPrimeCompound_not_isBoundedDelay` | Faithful |

## Formalization Notes

1. **Lemma 1 boundary condition (`main.tex:1541-1575`, `arXiv:2208.08147v1`)**: The preprint states
   Lemma 1 for `T ≥ d` (and remarks at `main.tex:1574-1575` that stabilization fails when `d > T`).
   At the boundary `T = d > 0`, however, Step 6 of the informal proof (`main.tex:1564-1565`) claims
   that `X(t) = 0` holds on `(t₀ + d, t₀ + T + d) ⊇ (t₀ + T, t₀ + T + d)`, whereas at the left
   endpoint `t₀ + T = t₀ + d` one has `X(t₀ + d) = ¬Y(t₀) = 1` and `Y(t₀ + d) = 0`, immediately
   re-triggering `Mem`. Indeed, `Y(t) = decide (∀ z : ℤ, t ≠ z * T)` is a feasible full-line
   execution of `ssOscCompound T d` whenever `d = m * T` (`m ≥ 1`), including `T = d > 0`, and
   never matches `osc`. Under the sharp condition `0 ≤ d < T`, Lemma 1 holds with the exact
   stabilization time `T + 2d` (`ssOsc_isStabilizingImpl_of_lt`, instantiated at the Figure 6
   parameters in `ssOsc_fig6_witness`), while `ssOsc_not_selfStabilizing_of_le` proves that
   self-stabilization fails for all `0 < T ≤ d` (instantiated at `T = d = 1` in
   `ssOsc_boundary_counterexample`).
2. **Corollary 2 (`main.tex:1716-1726`, `arXiv:2208.08147v1`)**: Both sentences of Corollary 2 do
   not hold in general under the framework's standing definitions because compound module semantics
   existentially hides internal ports (the exact phenomenon discussed informally at
   `main.tex:1777-1789`):
   - Sentence 1 (feedback-free preservation of FD) is explicitly contradicted later in the same
     section (`main.tex:1771-1775`), and formally refuted by
     `not_preserves_hasFiniteDelay_feedbackFree`.
   - Sentence 2 (feedback-free preservation of BD with bound `max_path ∑ B_S`) fails even for
     basic extendible, causal, time-invariant, `0`-forgetful submodules (`constModule` with bound
     `1` feeding `andGate` with bound `0`), as formally refuted by
     `not_preserves_boundedDelay_feedbackFree`.
3. **Compact intervals in Definition 13 and Lemma 2 (`main.tex:1663-1709`, `arXiv:2208.08147v1`)**:
   The converse proof of Lemma 2 (`main.tex:1705-1708`) relies on every "finite interval"
   `I ⊆ ⋃ᵢ Iᵢ` being contained in some `Iᵢ`, which holds for compact (closed bounded) contiguous
   intervals (`TimeInterval.IsCompact`) and fails for arbitrary bounded non-compact intervals
   (`hitUnitIco_bounded_infeasible_not_limitClosed`). Formalizing `HasFiniteDelay` and
   `HasBoundedDelay` with compact contiguous subintervals makes Lemma 2 exact.

## Upstream Dependencies Reused

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`)
- `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity` (`Digraph.IsDipath`)
- `CslibFrontier.Foundations.Relation.Acyclic` (`Relation.Acyclic.exists_rank`, `Relation.acyclic_of_rank`)
