# Your Blockchain Needn't Care How the Message is Spread (`arXiv:2208.11241`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Wolfgang Jeltsch and Javier Díaz, *"Your Blockchain Needn't Care How the Message is Spread"* (`arXiv:2208.11241`), built over `Cslib.LTS` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Your Blockchain Needn't Care How the Message is Spread*
- **Author(s)**: Wolfgang Jeltsch, Javier Díaz
- **Copyright**: Copyright © 2022 Wolfgang Jeltsch, Javier Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11241 (`arXiv:2208.11241v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper models a four-node blockchain broadcast protocol embedded in an asynchronous channel process calculus and proves that implementing global broadcast by local flooding over point-to-point multicast links (`M`) is behaviorally equivalent to idealized direct broadcast over an internal unreliable medium (`D`)—provided equivalence is taken up to packet loss at the receive channels `r₀, r₁, r₂, r₃`.

Our formalization establishes:

1. An asynchronous value-passing channel calculus (`Proc Chan Val`) equipped with a `Cslib.LTS` labelled transition system, strong and weak bisimilarity (`Cslib.LTS.HomBisimilarity` and `Cslib.LTS.HomWeakBisimilarity`), a sound up-to-strong-bisimilarity proof technique (`IsSWBisimulationUpToStrong`), and congruence of weak bisimilarity under parallel composition and channel restriction.
2. Process-calculus combinators for unreliable broadcast (`distributor`, `bridge`, `loser`, `duplicator`, `duploser`), weak bisimilarity up to receive-channel loss (`WeakBisimUpToLoss`), and the concrete networks `directBroadcast` (`D`, Eq. (1)) and `multicastBroadcast` (`M`, Eq. (2)).
3. The Distributor Splitting Lemma (`distributor_splitting`, Figure 4) and its Step 1 application (`multicast_step1_distributor_split`, Figure 3).
4. A general theorem (`general_multicast_equiv_direct_broadcast`) showing that any unreliable multicast network whose local links reach every receive channel is weakly bisimilar up to receive loss to direct broadcast, specializing directly to the main result `multicast_equiv_direct` (`WeakBisimUpToLoss [r 0, r 1, r 2, r 3] M D`, Section 4) and `multicastAfterSplit_equiv_direct`.
5. The motivating negative theorems from Section 3 (`not_weakBisim_multicast_direct`, `not_weakBisim_lossy_multicast_direct`), a sharpness counterexample (`not_weakBisim_distributor_splitting_nil`) showing why distributor splitting requires a nonempty target list `bs ≠ []`, and an unconditional 14-channel witness (`broadcast_correctness_witness`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2208_11241` ([arxiv-2208.11241.lean](Papers/arxiv_2208_11241/)) | Umbrella re-export module |
| `Papers.arxiv_2208_11241.AsyncChannel` ([AsyncChannel.lean](Papers/arxiv_2208_11241/AsyncChannel.lean)) | Asynchronous channel calculus over `Cslib.LTS`, up-to-strong weak bisimulation, congruence & structural laws |
| `Papers.arxiv_2208_11241.CommunicationNet` ([CommunicationNet.lean](Papers/arxiv_2208_11241/CommunicationNet.lean)) | `distributor`, `bridge`, `loser`, `duplicator`, `duploser`, `WeakBisimUpToLoss`, `D` & `M`, packet-bag algebra |
| `Papers.arxiv_2208_11241.DistributorSplitting` ([DistributorSplitting.lean](Papers/arxiv_2208_11241/DistributorSplitting.lean)) | `distributor_splitting` (Figure 4) and `multicast_step1_distributor_split` (Figure 3) |
| `Papers.arxiv_2208_11241.BroadcastCorrectness` ([BroadcastCorrectness.lean](Papers/arxiv_2208_11241/BroadcastCorrectness.lean)) | `general_multicast_equiv_direct_broadcast`, `multicast_equiv_direct`, `multicastAfterSplit_equiv_direct` |
| `Papers.arxiv_2208_11241.NecessityAndWitness` ([NecessityAndWitness.lean](Papers/arxiv_2208_11241/NecessityAndWitness.lean)) | Negative necessity results (`§3`), sharpness for `bs = []`, and `broadcast_correctness_witness` |

## Source Correspondence (`arXiv:2208.11241`)

| Source Item | Lean Declaration (`Papers.arxiv_2208_11241.*`) |
| :--- | :--- |
| Process syntax (`0`, `∥`, `ν`, `!`, asynchronous send/recv) | `Proc`, `Proc.Tr`, `Proc.lts` |
| Weak bisimilarity (`≈`) | `Proc.WeakBisim` (`Cslib.LTS.HomWeakBisimilarity`) |
| Distributors, bridges, losers, duplicators, duplosers (`§2`) | `Proc.distributor`, `Proc.bridge`, `Proc.loser`, `Proc.duplicator`, `Proc.duploser` |
| Direct broadcast network `D` (`§2`, Eq. (1)) | `directBroadcast` |
| Broadcast-via-multicast network `M` (`§2`, Eq. (2)) | `multicastBroadcast` |
| Weak bisimilarity up to loss in `r₁, ..., rₙ` (`§3`) | `WeakBisimUpToLoss` |
| `M ≉ D` without lossy receive channels (`§3`) | `not_weakBisim_multicast_direct` |
| `?r₀ ∥ ... ∥ ?r₃ ∥ M ≉ D` with unilateral loss (`§3`) | `not_weakBisim_lossy_multicast_direct` |
| Distributor splitting lemma (`§4`, Fig. 4) | `distributor_splitting` |
| Step 1 splitting of `M` to `multicastAfterSplit` (`§4`, Fig. 3) | `multicast_step1_distributor_split`, `multicastAfterSplit_equiv_direct` |
| Main equivalence `?r₀ ∥ ... ∥ ?r₃ ∥ M ≈ ?r₀ ∥ ... ∥ ?r₃ ∥ D` (`§4`) | `multicast_equiv_direct` (via `general_multicast_equiv_direct_broadcast`) |

## Formalization Notes

- **Asynchronous calculus embedding**: Rather than introducing a separate inductive term language for binders, `Proc.recv` takes a continuation `Val → Proc Chan Val` inside an asynchronous channel-based labelled transition system (`Proc.lts : Cslib.LTS (Proc Chan Val) (Act Chan Val)`), with `Proc.rep p` providing replication so that `distributor a bs` reduces directly to iterated asynchronous reception followed by `sendAll bs v` (`§2`, line 571 of `main.tex`). All bisimilarity proofs work directly against `Cslib.LTS.HomBisimilarity` and `Cslib.LTS.HomWeakBisimilarity`.
- **Nonempty distributor target list (`bs ≠ []`)**: In Figure 4 of `arXiv:2208.11241`, the distributor splitting identity `+ a ∥ ?b₁ ∥ ... ∥ ?bₙ ∥ (a ⇒ [b₁, ..., bₙ]) ≈ + a ∥ ?b₁ ∥ ... ∥ ?bₙ ∥ (a → b₁) ∥ ... ∥ (a → bₙ)` writes target channels `b₁, ..., bₙ` (`n ≥ 1`). In `Papers.arxiv_2208_11241.distributor_splitting`, this `n ≥ 1` precondition is recorded explicitly as `(hbs : bs ≠ [])`. The companion theorem `Papers.arxiv_2208_11241.not_weakBisim_distributor_splitting_nil` proves that the equivalence fails when `bs = []` (when `[Nonempty Val]` holds): `+ a ∥ (a ⇒ []) = + a ∥ ?a` can silently absorb an input on `a`, whereas `+ a ∥ 0` retains buffered duplicates observable via `send a v`. All distributors split in Step 1 (`multicast_step1_distributor_split`) have two or three targets and therefore satisfy `bs ≠ []` unconditionally.
- **Channel distinctness**: Following Equations (1)–(2) of `arXiv:2208.11241`, the main theorem `multicast_equiv_direct` states the exact freshness conditions separating internal links (`l₀₁, l₀₂, l₁₃, l₂₃, l₃₀`) and the direct medium (`m`) from the external send and receive channels (`s 0..3`, `r 0..3`), while `not_weakBisim_multicast_direct` uses distinctness (`Nodup`) of the 14 named channels, jointly inhabited by `broadcast_correctness_witness` on `Fin 14` and `ℕ`.
