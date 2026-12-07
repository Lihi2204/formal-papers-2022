# Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taichi Inoue, Naoki Kitamura, Taisuke Izumi, and Toshimitsu Masuzawa,
*Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs*
(`arXiv:2211.00332`).

All compiled definitions, claims, lemmas, and Theorem 1 are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms, reusing `SimpleGraph.IsEdgeConnected` from `Mathlib` and
`Cslib.Distributed.LocalGraph.PortNumbering` from `CslibFrontier`. One minor literal wording
discrepancy in Definition 4 (`def:simulation`, `main.tex:230`) is documented with a compiling
counterexample and sharp repair in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs*
- **Author(s)**: Taichi Inoue, Naoki Kitamura, Taisuke Izumi, Toshimitsu Masuzawa
- **Copyright**: Copyright © 2022 Taichi Inoue, Naoki Kitamura, Taisuke Izumi, Toshimitsu Masuzawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00332 (`arXiv:2211.00332v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity`:
  `SimpleGraph.IsEdgeConnected` (2-edge-connectivity `G.IsEdgeConnected 2`) and
  `SimpleGraph.isEdgeConnected_two_iff_forall_preconnected`.
- `Mathlib.Combinatorics.SimpleGraph.Finite`: `SimpleGraph.degree`, `SimpleGraph.maxDegree`,
  `SimpleGraph.degree_le_maxDegree`, `SimpleGraph.maxDegree_lt_card_verts`.
- `CslibFrontier.Computability.Distributed.LocalGraph.Basic`:
  `Cslib.Distributed.LocalGraph.PortNumbering` (port-labeled anonymous graphs).

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_00332` and are re-exported by
`Papers/arxiv_2211_00332.lean`:

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2211_00332.lean` | Root export module re-exporting all submodules. |
| `Papers/arxiv_2211_00332/Defs.lean` | Model (Definitions 1–5), self-delimiting bitstring encoding, Algorithms 1–5 (`simAlg`, `simGamma`), legality and well-encodedness invariants. |
| `Papers/arxiv_2211_00332/CentralizedDFS.lean` | Centralized DFS state machine, port-transport helpers, 14-field stack invariant (`DfsInv`), and 2-edge-connectivity non-backtracking property. |
| `Papers/arxiv_2211_00332/DFSTrajectory.lean` | DFS termination (`dfsTermTime`, `M ≤ 2 * |V|^2`), Information Transfer Cycle (ITC) extraction (`dfsItcList_spec`), and Claim 1 (`dfs_lastInOut_injective`). |
| `Papers/arxiv_2211_00332/PhaseDFS.lean` | Phase correctness postconditions (Definition 6, `def:correctness`), Local Computation correctness (`localComp_phase_correct`), and Lemma 1 (`dfs_phase_correct`). |
| `Papers/arxiv_2211_00332/PhaseCleanUp.lean` | Clean-up Phase correctness (Lemma 2, `cleanup_phase_correct`). |
| `Papers/arxiv_2211_00332/PhaseTransferAndReset.lean` | Memory Transfer Phase correctness (Lemma 3, `transMem_phase_correct`) and Move-and-Reset Phase correctness (Lemma 4, `moveReset_phase_correct`). |
| `Papers/arxiv_2211_00332/MainTheorem.lean` | Single-round simulation (`one_round_simulation`), Theorem 1 (`main_theorem`), initial-port-independence corollary (`main_theorem_indepOfInitPort`), Definition 4 uniqueness counterexample (`not_simulatesLiteralUnique_finite`), and `K₃` witness (`main_theorem_nonvacuous_K3`). |

## Source-to-Lean Mapping

Every compiled definition, algorithm, claim, lemma, and theorem in
`main.tex` (`arXiv:2211.00332`) maps to `namespace Papers.arxiv_2211_00332`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: configuration (`main.tex:185`) | `Config`, `Config.IsValid`, `initConfig` |
| Definition 2: execution (`def:exec`, `main.tex:189`) | `MobileAgentAlg`, `FollowsTransition`, `stepConfig`, `exec`, `followsTransition_iff_eq_stepConfig` |
| Definition 3: $\gamma$-configuration (`def:gamma`, `main.tex:214`) | `GammaMap`, `GammaMap.apply` |
| Definition 4: simulation (`def:simulation`, `main.tex:224`) | `Simulates` (repaired existential), `SimulatesLiteralUnique` (literal `∃! T`), `not_simulatesLiteralUnique_finite` |
| Definition 5: round complexity (`main.tex:236`) | `SimulatesWithBound` |
| Algorithms 1–5 (`alg:main`–`alg:movereset`, `main.tex:345–615`) | `localCompStorage`, `dfsStep`, `cleanUpStep`, `transMemStep`, `moveResetStep`, `mainStep`, `simAlg`, `simGamma`, `simAlg_isOblivious` |
| Definition 6: correctness of phases (`def:correctness`, `main.tex:642`) | `LocalCompPost`, `DfsPhasePost`, `ItcCycleOriented`, `CleanUpPhasePost`, `TransMemPhasePost`, `MoveResetPhasePost`, `localComp_phase_correct` |
| Lemma 1: DFS phase (`lem:dfs`, `main.tex:681`) | `dfs_phase_correct` |
| Lemma 2: Clean-up phase (`main.tex:706`) | `cleanup_phase_correct` |
| Claim 1: distinct `(lastin, lastout)` (`clm:lastinout`, `main.tex:724`) | `dfs_lastInOut_injective` |
| Lemma 3: Memory transfer phase (`main.tex:756`) | `transMem_phase_correct` |
| Lemma 4: Move-and-reset phase (`main.tex:766`) | `moveReset_phase_correct` |
| Theorem 1: main theorem (`main.tex:780`) | `one_round_simulation`, `main_theorem`, `main_theorem_indepOfInitPort`, `main_theorem_nonvacuous_K3` |

## Modeling Conventions

- **Graph and port numbering**: Undirected finite graphs are represented by `G : SimpleGraph V`
  on `[Fintype V] [DecidableEq V] [Nontrivial V]` with 2-edge-connectivity `G.IsEdgeConnected 2`
  and local port bijections `N : Cslib.Distributed.LocalGraph.PortNumbering G`. On a finite graph,
  `Nontrivial V` together with `G.IsEdgeConnected 2` implies `|V| ≥ 3` and `2 ≤ G.degree u` for
  every vertex `u`.
- **Bitstring storage**: Node storage strings are `BitString := List Bool`, and simulator state
  `SimStorage` is encoded into `BitString` via a self-delimiting prefix code `encodeStorage` /
  `decodeStorage` satisfying `decodeStorage (encodeStorage st) = st` and bit length at most
  `lam + 24 + 12 * Nat.log 2 (B + 1)` (hence `≤ lam + 48 * Nat.log 2 G.maxDegree` whenever
  `2 ≤ G.maxDegree`).
- **Halting convention**: Following `main.tex:180` and `main.tex:201`, outgoing port `-1` halts the
  agent in place (`stepConfig N A C = C`), and `simAlg Astar` mirrors halting of `Astar` in a single
  round (`δ = 1`).
- **Initial entry port**: Because `simGamma.apply (initConfig (simAlg Astar) v p₀) = initConfig Astar v 0`,
  `main_theorem` matches `exec N Astar (initConfig Astar v 0)` for every valid initial port `p₀`;
  `main_theorem_indepOfInitPort` further shows agreement with `exec N Astar (initConfig Astar v p₀*)`
  for all `t ≥ 1` and arbitrary valid `p₀*` under the paper's initial-port independence assumption
  (`main.tex:204`, `MobileAgentAlg.IndepOfInitPort`).

## Formalization Notes

- **Definition 4 (`def:simulation`, `main.tex:230`, `arXiv:2211.00332`)**:
  Definition 4 states that there *uniquely exists* (`∃! T`) a strictly increasing sequence
  $T(0), T(1), \dots$ such that $T(0) = 0$ and $\gamma(C_{T(t)}) = C_t^\ast$ for every $t \ge 0$.
  On any finite graph where every vertex has positive degree, if $A^\ast$ uses bounded node storage
  ($\lambda^\ast$ bits per node), the deterministic configuration space of $A^\ast$ is finite, so
  the execution $(C_t^\ast)_{t \ge 0}$ is eventually periodic with some period $p > 0$ after some
  round $t_1$; replacing $T(t)$ with $T(t + p)$ for $t > t_1$ yields a second strictly increasing
  sequence satisfying the same equations.
  - **Compiling counterexample (standard Lean axioms)**:
    `Papers.arxiv_2211_00332.not_simulatesLiteralUnique_finite` proves
    `¬ SimulatesLiteralUnique N A Astar` for every finite graph with positive minimum degree, every
    bounded-storage algorithm `Astar`, and every candidate simulator `A`. The concrete witness
    `Papers.arxiv_2211_00332.main_theorem_nonvacuous_K3` confirms joint satisfiability of all
    standing and local hypotheses (a 2-edge-connected graph `K₃` and a valid,
    initial-port-independent, non-oblivious 1-bit algorithm) alongside this refutation.
  - **Repair and proof**: `Simulates` and `SimulatesWithBound` formalize the existential schedule
    condition (`∃ T`), while `Papers.arxiv_2211_00332.main_theorem` additionally proves the
    intended uniqueness property described in Section 3.1 (`main.tex:298–302`): there exists a
    *unique* strictly increasing sequence `T` enumerating all legal configurations
    (`∀ r, IsLegalConfig (exec N (simAlg Astar) C₀ r) ↔ r ∈ Set.range T`), and this unique legal-round
    schedule satisfies `T 0 = 0`, `simGamma.apply (C_{T t}) = C*_t`, and
    `T (t + 1) - T t ≤ 5 * |V|^2`.
