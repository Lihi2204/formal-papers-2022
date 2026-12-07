# Infinite Separation between General and Chromatic Memory (`arXiv:2208.02691`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alexander Kozachinskiy, *"Infinite Separation between General and
Chromatic Memory"* (`arXiv:2208.02691`), proved unconditionally under standard Lean axioms with
zero `sorry`s and zero megatheorems.

## Overview

In infinite-duration two-player games played on finite edge-colored arenas, Protagonist strategies
may use either *general* memory (a finite automaton reading edges) or *chromatic* memory (a finite
automaton reading only edge colors). This paper resolves the question of whether finite general
memory complexity implies finite chromatic memory complexity over a finite set of colors: it
constructs the **Rope Ladder** winning condition $\mathsf{RL} \subseteq \mathbb{M}^\omega$ over
monotone self-maps of the poset $\Omega = (\mathbb{N} \times \{0, 1\}, \preceq)$, proves that
$\mathsf{GenMem}(\mathsf{RL}) = 2$, and extracts a 5-color subset $C \subseteq \mathbb{M}$ such
that the restricted condition $W = \mathsf{RL} \cap C^\omega$ (a countable union of safety
conditions, hence in $\Sigma_2^0$) satisfies $\mathsf{GenMem}(W) = 2$ and
$\mathsf{ChrMem}(W) = +\infty$.

All declarations live in `namespace Papers.arxiv_2208_02691` and are exported via the umbrella
module `Papers/arxiv_2208_02691.lean`.

## Source-to-Lean Mapping

Every compiled definition, fact, lemma, proposition, and theorem in
`main.tex` is formalized 1-to-1:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2208_02691.*`) | Module |
| :--- | :--- | :--- |
| Basic inequalities (`L118`, `L162`) | `genMem_le_chrMem`, `genMem_eq_one_iff_chrMem_eq_one` | `Defs.lean` |
| Definition 1 (`L132-134`, Muller) | `IsMuller`, `isMuller_iff` | `Defs.lean` |
| Theorem 1 (, `L156-162`) | `uniform_separation`, `uniform_separation_five_colors` | `LowerBound.lean` |
| Safety-union structure (`L161`, `L168`) | `IsSafetyCondition`, `ropeLadder_eq_iUnion_safety`, `fiveColorSet_eq_iUnion_safety` | `LowerBound.lean` |
| Definition 2 (`L213-273`, Arenas, strategies, memory, `GenMem`/`ChrMem`) | `Arena`, `FinPath`, `InfPath`, `Strategy`, `MemoryStructure`, `MemoryStructure.IsChromatic`, `genMem`, `chrMem` | `Defs.lean` |
| Poset $\Omega$, $\mathbb{M}$, Definition 3 (, `L276-312`) | `Omega`, `Omega.zero`, `MonotoneMap`, `antPos`, `ropeLadder`, `mem_ropeLadder_iff`, `mem_ropeLadder_iff_layer_bdd` | `RopeLadder.lean` |
| Fact 1 (, `L319-322`) | `chrMem_ropeLadder_gt_one`, `genMem_ropeLadder_gt_one` | `NotPositional.lean` |
| Proposition 1 (`L452-454`) | `genMem_ropeLadder_eq_two`, `hasGeneralMemoryBound_ropeLadder_two` | `UpperBound.lean` |
| Proposition 2 (`L531-533`) | `exists_finite_subset_chrMem_eq_top`, `chrMem_fiveColorSet_eq_top`, `card_fiveColorSet` | `LowerBound.lean`, `Indistinguishability.lean` |
| Definition 4 (`L567-570`, incremental) | `IsIncremental`, `IsIncremental.monotone` | `RopeLadder.lean` |
| Lemma 1 (, `L574-579`) | `exists_xor_distinguishing_sequences` | `Indistinguishability.lean` |

Concrete non-vacuity witnesses are also proved in `LowerBound.lean`:
- `witness_isMuller_buchi`: exhibits the Büchi winning condition over `Bool` as a nontrivial
  `IsMuller` condition.
- `witness_two_state_optimal`: exhibits `notPositionalArena` as admitting an optimal 2-state
  general-memory strategy for `ropeLadder` and no optimal 1-state strategy.

## Modules

| File | Role |
| :--- | :--- |
| `Papers/arxiv_2208_02691.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv_2208_02691/Defs.lean` | Finite edge-colored arenas, finite/infinite paths, Protagonist strategies, general/chromatic memory structures, Muller conditions, `genMem`, `chrMem` |
| `Papers/arxiv_2208_02691/Transport.lean` | Color-relabeling and vertex-equivalence transport for arenas, strategies, memory structures, `genMem`, and `chrMem` |
| `Papers/arxiv_2208_02691/RopeLadder.lean` | Poset `Ω = (ℕ × {0, 1}, ≼)`, `MonotoneMap`, `antPos`, `ropeLadder`, two-maxima lemma, and `IsIncremental` |
| `Papers/arxiv_2208_02691/NotPositional.lean` | Fact 1 (`1 < genMem ropeLadder` and `1 < chrMem ropeLadder`) via the 2-vertex arena and trap maps $f_0, f_1$ |
| `Papers/arxiv_2208_02691/UpperBound.lean` | Proposition 1 (`genMem ropeLadder = 2`) via regular/irregular plays, the maximal-ant subset $U(v)$, and 2-state general memory |
| `Papers/arxiv_2208_02691/Indistinguishability.lean` | Drop map $d$, $Q$-indistinguishability over deterministic automata, Lemma 1 (`exists_xor_distinguishing_sequences`), step maps $p^0, p^1$, and the 5-color set $C$ (`card_fiveColorSet = 5`) |
| `Papers/arxiv_2208_02691/LowerBound.lean` | Gadget arenas $\mathcal{A}_{x, y}$, Proposition 2, Theorem 1 (`uniform_separation`, `uniform_separation_five_colors`), safety-union theorems, and non-vacuity witnesses |

## Upstream Reuse

The formalization directly builds on canonical upstream types from `Cslib` and `Mathlib`:
- `Cslib.Automata.DA` and `Cslib.FLTS.mtr` (`Cslib.Computability.Automata.DA.Basic`,
  `Cslib.Foundations.Semantics.FLTS.Basic`) for deterministic memory automata and multistep
  transitions (`MemoryStructure`, `Indistinguishable`).
- `Cslib.ωSequence` and `Cslib.ωSequence.infOcc`
  (`Cslib.Foundations.Data.OmegaSequence.{Defs,InfOcc}`) for infinite plays, color streams, and
  infinitely-often occurring colors in `IsMuller`.
- `Cslib.ωLanguage` (`Cslib.Computability.Languages.OmegaLanguage`) for winning conditions.
- `OrderHom` (`Mathlib.Order.Hom.Basic`) for $\mathbb{M} = (\Omega \to_o \Omega)$ and `ℕ∞`
  (`Mathlib.Data.ENat.Lattice`) for $\mathsf{GenMem}(W)$ and $\mathsf{ChrMem}(W)$.

## Source & Attribution

- **Title**: *Infinite Separation between General and Chromatic Memory*
- **Author(s)**: Alexander Kozachinskiy
- **Copyright**: Copyright © 2022 Alexander Kozachinskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02691 (`arXiv:2208.02691v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
