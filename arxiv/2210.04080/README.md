# Delivery to Safety with Two Cooperating Robots (`arXiv:2210.04080`)

## Source & Attribution

- **Title**: *Delivery to Safety with Two Cooperating Robots*
- **Author(s)**: Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce
- **Copyright**: Copyright © 2022 Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04080 (`arXiv:2210.04080v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 (`v4.36.0`) package formalizes *Delivery to Safety with Two Cooperating Robots*
(`arXiv:2210.04080`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`, zero custom axioms, and zero megatheorems.

The paper studies the **Bomb Squad** problem in the Euclidean plane `ℝ²`: two mobile robots with
positive maximum speeds `v₁, v₂` start at positions `p₁, p₂` and must carry a package (bomb)
initially at source `S` to distance at least `D > 0` from `S` as quickly as possible, across the
offline model and four online face-to-face (F2F) models (`OneAxis`, `NoAxis / VisibleBoundary`,
`NoAxis / DiscoverableBoundary`, and `NoAxis / InvisibleBoundary`).

**Scope and Refutation Summary**: Every sound definition, algorithm, upper bound, and lower bound
of `arXiv:2210.04080` is formalized and proved in full (Theorem 2.1 / Algorithm 1, Theorem 3.1,
Theorem 3.2 / Algorithm 2 and its Remark, Lemma 4.3 / Algorithm 3, Theorem 4.3 / Algorithm 4,
Theorem 4.4 / Algorithm 5, Theorem 4.5 / Algorithm 6, and a shift-decomposable repair of
Lemma 1.1). Three compiled claims in Section 4 — **Lemma 4.1**, **Lemma 4.2 / Theorem 4.1**, and
**Lemma 4.4** — are formally refuted by explicit valid online algorithms under all standing model
hypotheses (`O(2)` disoriented frames, rigid-motion equivariance, and F2F local causality).
**Theorem 4.2**, whose proof depends essentially on refuted Lemma 4.1, is omitted without
conditional wrappers; see `## Refuted Key Results` and `## Formalization Notes` below.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2210_04080` and are exported via
`Papers/arxiv_2210_04080.lean`:

- `Papers/arxiv_2210_04080/Geometry.lean`: Euclidean plane `Plane := EuclideanSpace ℝ (Fin 2)`,
  local frames `PlaneIsometry := Plane ≃ₗᵢ[ℝ] Plane`, `segTraj`, `circleTraj`, `spiralTraj`, and
  continuous `2π`-sweep collision guarantees (`exists_circle_collision`,
  `exists_spiral_collision`).
- `Papers/arxiv_2210_04080/Defs.lean`: `Instance`, `optTimeOrdered`, `offlineOptTime`,
  `DeliverySchedule`, `OneAxisAlg`, `NoAxisVisibleAlg`, `NoAxisDiscoverableAlg`, `InvisibleConfig`,
  `NoAxisInvisibleAlg`, and Lemma 1.1 (`lemma_start`, `lemma_start_counterexample_without_shift`).
- `Papers/arxiv_2210_04080/Offline.lean`: Algorithm 1 (`offlineAlgSchedule`) and Theorem 2.1
  (`theorem_offline_lower`, `theorem_offline_upper`, `theorem_offline`).
- `Papers/arxiv_2210_04080/OneAxis.lean`: Theorem 3.1 (`theorem_oneaxis_lower`, lower bound
  `1.48102`), Algorithm 2 (`oneAxisAlg`), Remark (`oneAxisAlg_radius_independent`), and Theorem 3.2
  (`theorem_oneaxis_upper`, `theorem_oneaxis_tight`, tight competitive ratio `(5 + 4√2) / 7`).
- `Papers/arxiv_2210_04080/Relay.lean`: general continuous first-collision relay constructor
  `mkRelaySchedule`, rigid-motion equivariance, and local causality helpers.
- `Papers/arxiv_2210_04080/NoAxisVisible.lean`: Algorithm 3 (`visibleBoundaryAlg`) and Lemma 4.3
  (`lemma_vb_upper`, `lemma_vb_upper_tight`, tight competitive ratio `1 + √2`).
- `Papers/arxiv_2210_04080/Lemma41Refute.lean`: `circleRendezvousAlg` (competitive ratio
  `(5/4)(1 + √2)`) and refutation of Lemma 4.1 (`refute_lemma_meet_at_source`).
- `Papers/arxiv_2210_04080/SpiralTraj.lean`, `SpiralAlg.lean`, `NoAxisVisibleRefute.lean`:
  quantized logarithmic-spiral algorithm `spiralVisibleBoundaryAlg` achieving competitive ratio
  `≤ 2412 / 1000 < 1 + √2`, refuting Lemma 4.2 (`refute_lemma_vb_lower`) and Theorem 4.1
  (`refute_theorem_vb_optimal`).
- `Papers/arxiv_2210_04080/NoAxisDiscoverable.lean`: Algorithm 4 (`discoverableBoundaryAlg`),
  Theorem 4.3 (`theorem_discoverable_upper`, `theorem_discoverable_tight`, tight competitive ratio
  `15 / 4`), and `discoverable_case2_witness_beaten`.
- `Papers/arxiv_2210_04080/ZigZagTraj.lean`, `ZigZagAlg.lean`, `NoAxisInvisible.lean`:
  Algorithm 5 (`invisibleBoundaryAlg`) and Theorem 4.4 (`theorem_zigzag_upper`, competitive ratio
  `(7 + √17) / 2` for `D ≥ 1`); Algorithm 6 (`ZigZagStrategy`) and Theorem 4.5
  (`theorem_zigzag_lower`, lower bound `2 + √5`).
- `Papers/arxiv_2210_04080/DyadicSpiralTraj.lean`, `NoAxisInvisibleRefute.lean`: infinite
  converging dyadic-spiral algorithm `discretizedSpiralInvisibleAlg` achieving competitive ratio
  `≤ 32` for all `D > 0`, refuting Lemma 4.4 (`refute_lemma_need_lower_bound_D`).
- `Papers/arxiv_2210_04080/Witnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses
  for all custom structures and headline theorems.

## Main Results

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1.1 `lm:start` (`main.tex:121-135`) | `Papers.arxiv_2210_04080.lemma_start`, `lemma_start_counterexample_without_shift` | Source omits the shift-decomposition inequality used in its proof (`main.tex:129-133`); Lean makes `hsplit : cost I ≤ I.dist₁ / I.speed₁ + cost (shiftedInstance I)` explicit alongside `1 ≤ c`, `v₁ ≤ v₂`, `d₁ / v₁ ≤ d₂ / v₂`, and `hzero`. | Exact match: `cost I ≤ c * offlineOptTime I`; counterexample shows `cost` without `hsplit` can exceed `B * offlineOptTime I` for arbitrary `B`. | `Instance`, `shiftedInstance`, `offlineOptTime` on `EuclideanSpace ℝ (Fin 2)`. | Joint satisfiability proved in `witness_lemma_start_joint` (`D = 2, d₁ = 1, d₂ = 3, v₁ = 1, v₂ = 3`); positive speeds guard all divisions. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Algorithm 1 `alg:offline` & Theorem 2.1 `thm:offline` (`main.tex:184-240`) | `Papers.arxiv_2210_04080.offlineAlgSchedule`, `theorem_offline_lower`, `theorem_offline_upper`, `theorem_offline` | Exact match: `I : Instance` with `I.speed₁ ≤ I.speed₂` (plus arbitrary `S : DeliverySchedule I` for the lower bound); zero extra binders. | Exact match: `(offlineAlgSchedule I).time = optTimeOrdered ...` and every valid `DeliverySchedule I` takes time `≥ optTimeOrdered ...`. | `Instance`, `DeliverySchedule`, `optTimeOrdered`, `offlineOptTime`, `segTraj` on `EuclideanSpace ℝ (Fin 2)`. | Joint witness `witness_offline_joint` (`pos₁ ≠ S`, `pos₂ ≠ S`, `v₁ < v₂`); `v₁, v₂, D > 0` guard divisions; continuous Lipschitz bomb handover enforced. | `FAITHFUL` |
| Theorem 3.1 `lm:oneaxis_lower` (`main.tex:248-317`) | `Papers.arxiv_2210_04080.theorem_oneaxis_lower` | Exact match: arbitrary `A : OneAxisAlg` (satisfying F2F local causality) and `c : ℝ` with `A.HasCompetitiveRatio c`. | Exact match: `148102 / 100000 ≤ c` (`c ≥ 1.48102`), proved via an explicit 1D adversary construction matching the paper's numeric bound. | `OneAxisAlg`, `OneAxisAlg.HasCompetitiveRatio`, `Instance`, `DeliverySchedule`. | Joint witness `witness_oneaxis_joint` inhabits `OneAxisAlg` via `oneAxisAlg`; no toy or finite-set restrictions. | `FAITHFUL` |
| Algorithm 2 `alg:oneaxis`, Theorem 3.2 `lm:oneaxis_upper`, Remark (`main.tex:319-382`) | `Papers.arxiv_2210_04080.oneAxisAlg`, `theorem_oneaxis_upper`, `theorem_oneaxis_tight`, `oneAxisAlg_radius_independent` | Exact match: no extra hypotheses on `theorem_oneaxis_upper` or `theorem_oneaxis_tight`; Remark explicitly quantifies over pairs `I, I'` agreeing on all fields except `radius`. | Exact match: `oneAxisAlg.HasCompetitiveRatio ((5 + 4 * √2) / 7)`, exact tightness at `(D = 1, d₁ = 0, d₂ = √2, v₁ = √2 - 1, v₂ = 1)`, and radius-independence of trajectories. | `OneAxisAlg`, `oneAxisSchedule`, `offlineOptTime`. | Joint witness `witness_oneaxis_joint`; exact `√2` irrational arithmetic verified without rounding. | `FAITHFUL` |
| Lemma 4.1 `lm:meet_at_source` (`main.tex:392-417`) | `Papers.arxiv_2210_04080.circleRendezvousAlg`, `circleRendezvousAlg_competitive`, `refute_lemma_meet_at_source` | Exact standing model hypotheses (`NoAxisVisibleAlg`: `O(2)` equivariance, F2F local causality, constant CR `c = (5/4)(1 + √2)`), slow robot at `S` (`pos₁ = S`, `v₁ < v₂`). | Negates the literal claim: for `I` (`D = 1, d₁ = 0, v₁ = 1, d₂ = 155, v₂ = 100`) and every `(O₁, O₂) : O(2)²`, the robots meet strictly away from `S` and never meet at `S`. | `NoAxisVisibleAlg`, `circleTraj`, `mkRelaySchedule`, `exists_circle_collision`. | Joint witness `witness_visible_joint`; `circleRendezvousAlg` satisfies full `O(2)` equivariance and both F2F local-causality axioms on all instances. | `SOURCE_REFUTED (disproved by Papers.arxiv_2210_04080.refute_lemma_meet_at_source; logged in README.md ## Formalization Notes)` |
| Theorem 4.1 (`main.tex:430-437`) | `Papers.arxiv_2210_04080.refute_theorem_vb_optimal` | Exact standing `NoAxisVisibleAlg` model hypotheses (`O(2)` disoriented frames, F2F local causality, visible boundary `D`). | Negates optimality of `1 + √2`: proves `¬ (∀ A : NoAxisVisibleAlg, ∀ c, A.HasCompetitiveRatio c → 1 + √2 ≤ c)` via `spiralVisibleBoundaryAlg` (`c = 2.412`). | `NoAxisVisibleAlg`, `spiralVisibleBoundaryAlg`. | Joint witness `witness_visible_joint`; `2412 / 1000 < 1 + √2` verified exactly. | `SOURCE_REFUTED (disproved by Papers.arxiv_2210_04080.refute_theorem_vb_optimal; logged in README.md ## Formalization Notes)` |
| Lemma 4.2 `lm:vb_lower` (`main.tex:440-476`) | `Papers.arxiv_2210_04080.spiralVisibleBoundaryAlg`, `spiralVisibleBoundaryAlg_competitive`, `refute_lemma_vb_lower` | Exact standing `NoAxisVisibleAlg` model hypotheses across all instances `I` and all frames `(O₁, O₂) : O(2)²`. | Negates the `1 + √2` lower bound: constructs `spiralVisibleBoundaryAlg : NoAxisVisibleAlg` with `HasCompetitiveRatio (2412 / 1000)` and `2412 / 1000 < 1 + √2`. | `NoAxisVisibleAlg`, `spiralTraj`, `qSpeed`, `mkRelaySchedule`, `exists_spiral_collision`. | Joint witness `witness_visible_joint`; exponential and polynomial bounds proved analytically under standard Lean axioms. | `SOURCE_REFUTED (disproved by Papers.arxiv_2210_04080.refute_lemma_vb_lower; logged in README.md ## Formalization Notes)` |
| Algorithm 3 `alg:online_noaxis_visibleboundary` & Lemma 4.3 `lm:vb_upper` (`main.tex:480-557`) | `Papers.arxiv_2210_04080.visibleBoundaryAlg`, `lemma_vb_upper`, `lemma_vb_upper_tight` | Exact match: universal over all `I : Instance` and `(O₁, O₂) : O(2)²`; tightness quantifies over all `ε > 0`. | Exact match: `visibleBoundaryAlg.HasCompetitiveRatio (1 + √2)` and supremum ratio equals `1 + √2`. | `NoAxisVisibleAlg`, `visibleBoundarySchedule`, `waitThenRay`, `mkSingleCarrier₁Schedule`. | Joint witness `witness_visible_joint`; continuous trajectories, `O(2)` equivariance, and F2F causality verified. | `FAITHFUL` |
| Theorem 4.2 (`main.tex:564-590`) | Not formalized — depends on refuted Lemma 4.1 (`Papers.arxiv_2210_04080.discoverable_case2_witness_beaten` illustrates the Case-2 break) | Case 2 (`main.tex:580-583`) relies essentially on refuted Lemma 4.1 (`lm:meet_at_source`). | Not formalized (no conditional wrappers); `discoverable_case2_witness_beaten` shows a valid spiral handover strictly beats ratio `3` on the paper's explicit Case-2 witness `(D = 1, d₁ = 0, v₁ = 1, d₂ = 1/2, v₂ = 9/2)`. | `NoAxisDiscoverableAlg`, `spiralTraj`, `mkRelaySchedule`. | Consistent with the refutations in Section 4; omitted without conditional wrappers. | `DOWNSTREAM_OF_REFUTED (Lemma 4.1 -> Papers.arxiv_2210_04080.refute_lemma_meet_at_source; omitted per README.md)` |
| Algorithm 4 `alg:online_noaxis_discoverableboundary` & Theorem 4.3 (`main.tex:594-709`) | `Papers.arxiv_2210_04080.discoverableBoundaryAlg`, `theorem_discoverable_upper`, `theorem_discoverable_tight` | Exact match: universal over all `I : Instance` and `(O₁, O₂) : O(2)²`; tightness over all `ε > 0`. | Exact match: `discoverableBoundaryAlg.HasCompetitiveRatio (15 / 4)` and supremum ratio equals `15 / 4`. | `NoAxisDiscoverableAlg`, `discoverableBoundarySchedule`, `discoverPrepTraj`, `discoverCarryTraj`. | Joint witness `witness_discoverable_joint`; full discoverable-boundary causality (no `D` dependence prior to distance `D` crossing) verified. | `FAITHFUL` |
| Lemma 4.4 `lm:need_lower_bound_D` (`main.tex:720-739`) | `Papers.arxiv_2210_04080.discretizedSpiralInvisibleAlg`, `discretizedSpiralInvisibleAlg_competitive`, `refute_lemma_need_lower_bound_D` | Exact standing `NoAxisInvisibleAlg` model on `Dom I := I.pos₁ = I.source ∨ I.pos₂ = I.source` with zero lower bound on `D = I.radius > 0`. | Negates impossibility without `D ≥ 1`: constructs a valid radius-independent algorithm with constant CR `32` for all `D > 0` and witnesses instances with `D < ε` for every `ε > 0`. | `NoAxisInvisibleAlg`, `InvisibleConfig`, `dyadicSpeed`, `dsSearchTraj`, `exists_spiral_collision`. | Joint witness `witness_invisible_joint`; trajectories depend strictly on `InvisibleConfig` (`D`-free), satisfy global `v`-Lipschitz continuity across the infinite spiral accumulation point `T_∞ ≤ 4 d₂ / v₂`, `O(2)` equivariance, and F2F causality. | `SOURCE_REFUTED (disproved by Papers.arxiv_2210_04080.refute_lemma_need_lower_bound_D; logged in README.md ## Formalization Notes)` |
| Algorithm 5 `alg:online_noaxis_invisibleboundary` & Theorem 4.4 `hm:zigzag` (`main.tex:748-979`) | `Papers.arxiv_2210_04080.invisibleBoundaryAlg`, `theorem_zigzag_upper` | Exact match: `NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius)` with `D`-independent trajectories (`zzTrajs`), `O(2)` equivariance, and F2F local causality. | Exact match: `invisibleBoundaryAlg.HasCompetitiveRatio ((7 + √17) / 2)`. | `NoAxisInvisibleAlg`, `zzA`, `zzCR`, `zzRoundStart`, `zzRobotDist`, `zzBombDist`, `zzTrajs`. | Joint witness `witness_invisible_joint` (`witnessInstance.radius = 2 ≥ 1`); exact `(3 + √17) / 4` expansion ratio verified algebraically. | `FAITHFUL` |
| Algorithm 6 `alg:line2` & Theorem 4.5 `thm0-lb` (`main.tex:985-1065`) | `Papers.arxiv_2210_04080.ZigZagStrategy`, `theorem_zigzag_lower` | Exact match: any strictly increasing unbounded turning-point sequence `X : ZigZagStrategy` with `X.HasCompetitiveRatio c` on `1 ≤ D`, `pos₁ = S`, `v₁ = 1 < v₂`. | Exact match: `2 + √5 ≤ c`. | `ZigZagStrategy`, `ZigZagStrategy.deliveryTime`, `ZigZagStrategy.HasCompetitiveRatio`, `offlineOptTime`. | Joint witness `witness_zigzag_lower_joint` (`witnessZigZagStrategy` with `turn k = 2 ^ k`); proved via finite-speed adversary `v₂ = (1 + √5) / 2`. | `FAITHFUL` |

## Refuted Key Results

Under all standing model assumptions of `arXiv:2210.04080` (Euclidean plane `ℝ²`, arbitrary
disoriented orthogonal frames `O₁, O₂ : O(2)`, rigid-motion equivariance, continuous speed-bounded
trajectories, and face-to-face local causality), the following compiled results are formally refuted
under standard Lean axioms:

- **Lemma 4.1 (`lm:meet_at_source`, `main.tex:392-417`, `arXiv:2210.04080`)** — disproved by
  `Papers.arxiv_2210_04080.refute_lemma_meet_at_source` (using
  `Papers.arxiv_2210_04080.circleRendezvousAlg` and
  `Papers.arxiv_2210_04080.circleRendezvousAlg_competitive`).
- **Lemma 4.2 (`lm:vb_lower`, `main.tex:440-476`, `arXiv:2210.04080`)** — disproved by
  `Papers.arxiv_2210_04080.refute_lemma_vb_lower` (using
  `Papers.arxiv_2210_04080.spiralVisibleBoundaryAlg` and
  `Papers.arxiv_2210_04080.spiralVisibleBoundaryAlg_competitive`, achieving competitive ratio
  `2412 / 1000 = 2.412 < 1 + √2`).
- **Theorem 4.1 (`main.tex:430-437`, `arXiv:2210.04080`)** — disproved by
  `Papers.arxiv_2210_04080.refute_theorem_vb_optimal` (direct corollary of
  `Papers.arxiv_2210_04080.refute_lemma_vb_lower`).
- **Lemma 4.4 (`lm:need_lower_bound_D`, `main.tex:720-739`, `arXiv:2210.04080`)** — disproved by
  `Papers.arxiv_2210_04080.refute_lemma_need_lower_bound_D` (using
  `Papers.arxiv_2210_04080.discretizedSpiralInvisibleAlg` and
  `Papers.arxiv_2210_04080.discretizedSpiralInvisibleAlg_competitive`, achieving constant
  competitive ratio `32` across all `D > 0` without any lower bound on `D`).

Downstream results not formalized (depend on refuted Lemma 4.1): **Theorem 4.2**
(`main.tex:564-590`, `arXiv:2210.04080`, `NoAxis / DiscoverableBoundary` lower bound `3`).

## Formalization Notes

1. **Lemma 1.1 (`lm:start`, `main.tex:121-135`, `arXiv:2210.04080`) — Shift-decomposition
   hypothesis**: The proof at `main.tex:129-133` reduces an instance with `v₁ ≤ v₂` and
   `d₁ / v₁ ≤ d₂ / v₂` to the time-shifted instance `shiftedInstance I` (with `pos₁ = S`) by
   invoking `A(I) ≤ d₁ / v₁ + A(shiftedInstance I)`. In the literal statement at `main.tex:121-123`,
   this shift-decomposition property is omitted; `lemma_start_counterexample_without_shift` shows
   that without it a cost function can match `offlineOptTime` on every `pos₁ = S` instance while
   exceeding any bound `B * offlineOptTime I` when `pos₁ ≠ S`. Adding the exact hypothesis
   `hsplit : cost I ≤ I.dist₁ / I.speed₁ + cost (shiftedInstance I)` yields `lemma_start`, whose
   hypotheses are jointly witnessed by `witness_lemma_start_joint`.

2. **Lemma 4.1 (`lm:meet_at_source`, `main.tex:392-417`, `arXiv:2210.04080`) — Off-source
   rendezvous**: The argument at `main.tex:396-416` assumes that if a slower robot leaves `S`
   before the faster robot arrives, an adversary can choose local frames `(O₁, O₂)` so that the
   robots never meet away from `S`. However, if the slower robot pauses briefly at radius `D / 2`
   while the faster robot sweeps a full circle of radius `D / 2` around `S`, the intermediate value
   theorem on the angle difference guarantees an off-source collision for every `(O₁, O₂) ∈ O(2)²`.
   `circleRendezvousAlg` implements this protocol as a valid `NoAxisVisibleAlg` with competitive
   ratio `(5 / 4) * (1 + √2)` (`circleRendezvousAlg_competitive`), and `refute_lemma_meet_at_source`
   exhibits a concrete instance (`D = 1, d₁ = 0, v₁ = 1, d₂ = 155, v₂ = 100`) where the two robots
   meet strictly away from `S` (and never at `S`) under all `O(2)` frame choices.

3. **Lemma 4.2 (`lm:vb_lower`, `main.tex:440-476`) and Theorem 4.1 (`main.tex:430-437`,
   `arXiv:2210.04080`) — Beating `1 + √2` via logarithmic spiral search**: The lower-bound
   argument for `1 + √2` relies on Lemma 4.1 to restrict handovers to `S`. By quantizing the slow
   robot's speed to powers of `α = 51 / 50`, waiting at `S` until `t_base = (23 / 25) * D / u₁`
   before moving out along a ray at speed `u₁` to radius `D / 2`, and having a faster robot infer
   `u₁` from its arrival time and sweep a single `2π` logarithmic spiral matching cone `r(t) = u₁ * (t - t_base)`,
   `spiralVisibleBoundaryAlg` guarantees an off-source interception in the bottleneck speed window
   `b ∈ [2.15, 3.85]` while maintaining full `O(2)` equivariance and F2F causality. Theorem
   `spiralVisibleBoundaryAlg_competitive` proves competitive ratio `≤ 2412 / 1000 = 2.412 < 1 + √2`,
   refuting Lemma 4.2 (`refute_lemma_vb_lower`) and Theorem 4.1 (`refute_theorem_vb_optimal`).

4. **Theorem 4.2 (`main.tex:564-590`, `arXiv:2210.04080`) — Dependence on Lemma 4.1**: Case 2 of
   the proof of Theorem 4.2 (`main.tex:580-583`) cites Lemma 4.1 to assume that the robots cannot
   meet away from `S` on the witness instance `(D = 1, d₁ = 0, v₁ = 1, d₂ = 1/2, v₂ = 9/2)` once
   the slow robot leaves `S`. As formalized in `discoverable_case2_witness_beaten`, a `2π`
   logarithmic spiral handover catches the slow robot away from `S` and delivers the bomb in time
   strictly less than `3 * offlineOptTime I` for every `(O₁, O₂) ∈ O(2)²` without observing `D`
   prior to delivery. Because the theorem's argument depends essentially on refuted Lemma 4.1,
   Theorem 4.2 is omitted rather than proved conditionally.

5. **Lemma 4.4 (`lm:need_lower_bound_D`, `main.tex:720-739`, `arXiv:2210.04080`) — Constant
   competitive ratio without a lower bound on `D`**: The argument at `main.tex:724-738` considers a
   single-robot waiting / zigzag trade-off and concludes that no `NoAxis / InvisibleBoundary`
   algorithm can achieve a constant competitive ratio without a lower bound on `D` (such as
   `D ≥ 1`). In fact, because the faster robot knows `d₂` and `v₂` (hence `t_arr = d₂ / v₂ > 0`),
   when the slower robot departs `S` immediately at its dyadic speed `u₁ = 2 ^ ⌊log₂ v₁⌋ ∈ (v₁ / 2, v₁]`,
   the faster robot can execute an infinite converging sequence of `2π` logarithmic spirals at
   dyadic target speeds `v₂ / 16, v₂ / 32, ...` whose total duration is bounded by
   `T_∞ ≤ 4 * d₂ / v₂`, independent of `D`. Whenever `v₂ ≥ 16 * u₁`, the exact epoch `m` with
   `dsSpeed v₂ m = u₁` intercepts the slower robot before `4 * d₂ / v₂`, and otherwise solo
   delivery already achieves ratio `≤ 32`. `discretizedSpiralInvisibleAlg` satisfies all
   `NoAxisInvisibleAlg` axioms on `Dom I := I.pos₁ = I.source ∨ I.pos₂ = I.source` for all `D > 0`
   with competitive ratio `≤ 32` (`discretizedSpiralInvisibleAlg_competitive`), refuting Lemma 4.4
   (`refute_lemma_need_lower_bound_D`).

6. **Theorem 4.5 (`thm0-lb`, `main.tex:1025-1065`, `arXiv:2210.04080`) — Finite-speed golden-ratio
   proof**: The lower-bound statement `c ≥ 2 + √5` for any `ZigZagStrategy` is valid and proved in
   full (`theorem_zigzag_lower`). In the paper's proof at `main.tex:1041-1058`, the asymptotic
   `v₂ → ∞` calculation drops a factor of `2` on the round-trip prefix sum in the second branch;
   our proof avoids the `v₂ → ∞` limit altogether by using a concrete finite-speed adversary with
   `v₂ = φ = (1 + √5) / 2`, `d₂ = φ * (2 * s + δ)`, and `D = x_k + δ`, for which the exact
   identity `(2 + √5) * (D / φ + (2 * s + δ) * (√5 - 2)) = T_alg + 3 * δ` yields `2 + √5 ≤ c`
   directly across all `s ≥ 0`.
