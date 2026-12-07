# Playing Safe, Ten Years Later (`arXiv:2212.12024v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Playing Safe, Ten Years Later* by Thomas Colcombet, Nathanaël Fijalkow,
and Florian Horn (`arXiv:2212.12024v4`, LMCS 20(1:10), 2024).

## Source & Attribution

- **Title**: *Playing Safe, Ten Years Later*
- **Author(s)**: Thomas Colcombet, Nathanaël Fijalkow, Florian Horn
- **Copyright**: Copyright © 2022 Thomas Colcombet, Nathanaël Fijalkow, Florian Horn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12024 (`arXiv:2212.12024v4`); DOI: https://doi.org/10.46298/lmcs-20(1:10)2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies all definitions, upper-bound lemmas, main memory characterizations,
half-positionality criteria, and all four Section 5 applications from `arXiv:2212.12024v4` inside
`namespace Papers.arxiv_2212_12024` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s.

- All upper-bound results (Lemmas 1–5), the unconditional half-positionality sufficiency
  directions, the Figure 1 example, and all four Section 5 applications (Outbidding Games,
  Energy Games, Generalized Safety Games, and Boundedness Games with Counters) are proved
  unconditionally.
- Under Section 2's literal colored-edge arena definition (`main.tex:141-145`), where every edge
  carries a color `c : E → A` with no uncolored transitions, the general lower-bound construction
  (Figure 2, `main.tex:613-615`) uses uncolored edges from `v'_0` to `v_1, ..., v_K`. As
  documented in `## Formalization Notes` below, we prove both that the literal lower bound,
  Theorem 1, and Half-Positionality Corollary fail without uncolored transitions or a neutral
  letter (`Counterexample.lean`), and that all three hold sharply once the objective admits a
  neutral letter (`HasNeutralLetter W`, `LowerBound.lean`). For any non-empty safety objective
  (`W ≠ ⊥`) with a neutral letter, `lower_bound_of_neutral` constructs a single finite-degree game
  (along a neutral-letter ray when the residual width is infinite) requiring at least
  `posetWidth (residuals W)` memory states, without requiring `[Finite A]`.

### Upstream Reuse

- **`Cslib`**: `Cslib.Foundations.Data.OmegaSequence.{Defs, Init, Topology}` (`ωSequence`,
  `++ω`, `take`, `drop`, `map`, `const`, `cons`), `Cslib.Computability.Languages.OmegaLanguage`
  (`ωLanguage`), and `Cslib.Computability.Languages.SafetyLiveness` (`ωLanguage.IsSafety`,
  `isSafety_iff`).
- **`CslibFrontier`**: `CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth`
  (`exists_chain_coloring_iff`), extended to infinite posets via Tychonoff compactness in
  `UpperBounds.lean`.
- **`Mathlib`**: `Mathlib.Combinatorics.SetFamily.LYM` (`IsAntichain.sperner` for Generalized
  Safety Games), `Mathlib.Topology.Compactness.Compact`, `Mathlib.Order.Antichain`,
  `Mathlib.Data.Set.Card`, and `Mathlib.Order.WellFounded`.

## Modules

- `Papers/arxiv_2212_12024/Defs.lean` — arenas (`Arena`, `Arena.isEve`, `Arena.FiniteDegree`), plays, Eve/Adam
  strategies, outcomes, memory structures (`Memory`, `MemoryStrategy`, `PositionalStrategy`,
  product arena `Arena.prodMemory`), safety conditions (`safetyCondition`), safety objectives
  (`safeObj`), left quotients (`leftQuotient`, `stepQuotient`), residuals (`residuals`),
  neutral letters (`HasNeutralLetter`), poset width (`posetWidth`), memory requirements
  (`gameMem`, `mem`, `memFD`), and half-positionality (`IsHalfPositional`, `IsHalfPositionalFD`).
- `Papers/arxiv_2212_12024/UpperBounds.lean` — Lemma 1 (Folklore memoryless safety conditions),
  Lemma 2 (trivial residual upper bound), infinite Dilworth's theorem, well-foundedness chain
  characterization, Lemma 3 (regular safety objectives), Lemma 4 (well-founded residuals), and
  Lemma 5 (finite-degree arenas).
- `Papers/arxiv_2212_12024/Counterexample.lean` — regular two-word safety objective
  `counterexampleObj = { b a b^ω, b b^ω }` refuting the literal Lower Bound Lemma, Theorem 1,
  and Half-Positionality Corollary in the absence of uncolored transitions or a neutral letter.
- `Papers/arxiv_2212_12024/LowerBound.lean` — unconditional sufficiency of linear residual order
  for half-positionality, plus the repaired Lower Bound Lemma (`lower_bound_finite_antichain_of_neutral`,
  `lower_bound_of_neutral`), Theorem 1 (`memFD_eq_posetWidth_of_neutral`,
  `mem_eq_posetWidth_of_wellFounded_of_neutral`), and Half-Positionality Corollary
  (`isHalfPositionalFD_iff_isChain_of_neutral`,
  `isHalfPositional_iff_isChain_of_wellFounded_of_neutral`) under `HasNeutralLetter W`.
- `Papers/arxiv_2212_12024/Outbidding.lean` — Section 5 Outbidding Games (`Color3`,
  `outbiddingObj`, `isSafety_outbiddingObj`, `infinite_residuals_outbiddingObj`,
  `posetWidth_residuals_outbiddingObj`, unconditional `memFD_outbiddingObj`, and Figure 4's
  infinite-degree game `exists_outbidding_infinite_memory` & `mem_outbiddingObj`).
- `Papers/arxiv_2212_12024/Applications.lean` — Figure 1 (`avoidBothObj`), Section 5 Energy Games
  (`energyObj`, `energy_games_halfPositional`, `infinite_residuals_basicEnergyObj`), Generalized
  Safety Games (`genSafetyObj`, `posetWidth_residuals_genSafetyObj`, `genSafety_upper_bound`,
  `genSafety_lower_bound`, `mem_genSafetyObj_eq`, `memFD_genSafetyObj_eq`), Boundedness Games
  with Counters (`boundednessObj`, `boundedness_games_halfPositional`), and joint non-vacuity
  witnesses.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2212_12024` | Notes |
| :--- | :--- | :--- |
| Section 2, Figure 1 (`main.tex:229-253`) | `avoidBothObj`, `isSafety_avoidBothObj`, `two_le_memFD_avoidBothObj`, `two_le_mem_avoidBothObj`, `not_safetyCondition_avoidBothObj` | Unconditional |
| Lemma 1 (Folklore, `lem:memoryless_internal_safety`, `main.tex:256-259`) | `exists_uniform_positional_of_safetyCondition`, `positional_winning_of_safetyCondition` | Unconditional |
| Section 3 well-foundedness remark (`main.tex:282`) | `wellFounded_lt_iff_forall_chain_has_min` | Unconditional |
| Theorem 1 (`thm:main`, `main.tex:286-292`) | `memFD_eq_posetWidth_of_neutral`, `mem_eq_posetWidth_of_wellFounded_of_neutral` (disproof without neutral letter: `not_main_theorem_without_neutral_letter`) | Repaired with `HasNeutralLetter W` (see Formalization Notes) |
| Half-Positionality Corollary (`main.tex:299-303`) | `isHalfPositionalFD_of_isChain`, `isHalfPositional_of_wellFounded_of_isChain`, `isHalfPositionalFD_iff_isChain_of_neutral`, `isHalfPositional_iff_isChain_of_wellFounded_of_neutral` (disproof without neutral letter: `not_halfPositional_iff_linear_without_neutral_letter`) | `⇐` unconditional; `↔` repaired with `HasNeutralLetter W` |
| Lemma 2 (`lem:upper_bound_trivial`, `main.tex:310-315`) | `upper_bound_trivial`, `mem_le_residuals_encard`, `memFD_le_residuals_encard` | Unconditional |
| Lemma 3 (`lem:upper_bound_tight_regular`, `main.tex:377-383`) | `upper_bound_tight_regular` | Unconditional |
| Lemma 4 (`lem:upper_bound_tight_well_founded`, `main.tex:438-446`) | `upper_bound_tight_well_founded`, `mem_le_posetWidth_of_wellFounded` | Unconditional (via infinite Dilworth `exists_chain_coloring_of_posetWidth_le`) |
| Lemma 5 (`lem:upper_bound_tight_finite_degree`, `main.tex:455-463`) | `upper_bound_tight_finite_degree`, `memFD_le_posetWidth` | Unconditional |
| Lemma 6 (`main.tex:552-557`) | `lower_bound_finite_antichain_of_neutral`, `posetWidth_le_memFD_of_neutral`, `posetWidth_le_mem_of_neutral`, `lower_bound_of_neutral` (disproof without neutral letter: `not_lower_bound_without_neutral_letter`) | Repaired with `HasNeutralLetter W` (plus `W ≠ ⊥` in `lower_bound_of_neutral`; see Formalization Notes) |
| Section 5, Outbidding Games & Figures 3–4 (`main.tex:649-765`) | `outbiddingObj`, `isSafety_outbiddingObj`, `infinite_residuals_outbiddingObj`, `posetWidth_residuals_outbiddingObj`, `memFD_outbiddingObj`, `exists_outbidding_infinite_memory`, `mem_outbiddingObj` | Unconditional (`memFD = 3`, `mem = ⊤`) |
| Section 5, Energy Games Corollary (`main.tex:767-825`) | `energyObj`, `isSafety_energyObj`, `isChain_residuals_energyObj`, `wellFounded_residuals_energyObj`, `energy_games_halfPositional`, `monotone_energy_example_actions`, `infinite_residuals_basicEnergyObj` | Unconditional (all arenas) |
| Section 5, Generalized Safety Corollary (`main.tex:827-895`) | `genSafetyObj`, `isSafety_genSafetyObj`, `hasNeutralLetter_genSafetyObj`, `posetWidth_residuals_genSafetyObj`, `genSafety_upper_bound`, `genSafety_lower_bound`, `mem_genSafetyObj_eq`, `memFD_genSafetyObj_eq` | `genSafety_upper_bound` unconditional; `0 < k` for exact/lower-bound theorems (see Formalization Notes) |
| Section 5, Boundedness Games Corollary (`main.tex:897-915`) | `boundednessObj`, `isSafety_boundednessObj`, `residuals_boundednessObj_finite`, `isChain_residuals_boundednessObj`, `boundedness_games_halfPositional`, `monotone_counter_example_actions` | Unconditional (all arenas) |

## Formalization Notes

### Neutral-Letter / Uncolored-Transition Hypothesis in the Lower Bound (`main.tex:141-145`, `286-303`, `552-615`)

In Section 2 of `arXiv:2212.12024v4` (`main.tex:141-145`, `151`, `224`), every edge in an arena
carries a color `c : E → A` (there are no uncolored `ε`-transitions). However, the lower-bound
construction in Section 4 (Lemma 6, `main.tex:552-557`; Figure 2,
`main.tex:613-615`) uses uncolored edges from `v'_0` to `v_1, ..., v_K` so that Eve can choose
which separating word `u_i` to play without emitting an extra color first.

Under the literal colored-edge arena definition without uncolored transitions or a neutral
letter, the literal Lower Bound Lemma (`main.tex:552-557`), both parts of Theorem 1 (`thm:main`,
`main.tex:286-292`), and both halves of the Half-Positionality Corollary (`main.tex:299-303`) do
not hold as stated. Specifically, in `Papers/arxiv_2212_12024/Counterexample.lean`, we consider
the regular two-word safety objective `counterexampleObj = { b a b^ω, b b^ω }` over `Bool`
(`true = b`, `false = a`):

- `counterexampleObj` is a regular safety objective (`isSafety_counterexampleObj`,
  `residuals_counterexampleObj_finite`, `residuals_counterexampleObj_wellFounded`) whose residual
  poset `Res(W) = { W, { a b^ω, b^ω }, { b^ω } }` has width `2`
  (`posetWidth_residuals_counterexampleObj`) and is not linearly ordered
  (`not_isChain_residuals_counterexampleObj`).
- Yet `counterexampleObj` is half-positional over **all** arenas
  (`counterexampleObj_halfPositional`, `mem_counterexampleObj : mem counterexampleObj = 1`,
  `memFD_counterexampleObj : memFD counterexampleObj = 1`): because every winning word starts
  with `b` and continues with at most one `a`, any arena where Eve wins admits a positional
  strategy that takes any `b`-edge when available and otherwise relies on a forced `a`-edge.
- This yields formal disproofs under standard Lean axioms of the literal unguarded statements:
  `Papers.arxiv_2212_12024.not_lower_bound_without_neutral_letter`,
  `Papers.arxiv_2212_12024.not_main_theorem_without_neutral_letter`, and
  `Papers.arxiv_2212_12024.not_halfPositional_iff_linear_without_neutral_letter`.

Adding the sharp condition `HasNeutralLetter W` (`∃ e : A, ∀ w : List A, leftQuotient W (w ++ [e]) = leftQuotient W w`),
which faithfully models Figure 2's uncolored edges inside Section 2's colored-edge arena model,
restores the full lower bound (`lower_bound_finite_antichain_of_neutral`,
`posetWidth_le_memFD_of_neutral`, `posetWidth_le_mem_of_neutral`, and `lower_bound_of_neutral`
under `W ≠ ⊥`), both parts of Theorem 1 (`memFD_eq_posetWidth_of_neutral`,
`mem_eq_posetWidth_of_wellFounded_of_neutral`), and both halves of the Half-Positionality
Corollary (`isHalfPositionalFD_iff_isChain_of_neutral`,
`isHalfPositional_iff_isChain_of_wellFounded_of_neutral`) in `LowerBound.lean`, together with
the non-vacuity witness `nonvacuity_main_theorem_neutral` in `Applications.lean`.

### Non-Degeneracy Hypotheses and Totalization Guards (`main.tex:552-557`, `767-780`, `832-836`, `890-895`)

- **Non-empty objective (`W ≠ ⊥`) in `lower_bound_of_neutral`**: Lemma 6 (`main.tex:552-557`)
  asserts the existence of a finite-degree game `(𝒜, W)` and initial vertex `v₀` where Eve has a
  winning strategy; when `W = ⊥`, no winning game can exist (`not_eveWins_bot`), so `W ≠ ⊥` is
  necessary for the witness-existence statement. Note that the inequality statements
  `posetWidth_le_memFD_of_neutral` and `posetWidth_le_mem_of_neutral`, Theorem 1
  (`memFD_eq_posetWidth_of_neutral`, `mem_eq_posetWidth_of_wellFounded_of_neutral`), and the
  Half-Positionality Corollary hold unconditionally even when `W = ⊥` (where both sides equal `0`),
  and all of these results hold over arbitrary alphabets `A : Type u` without requiring `[Finite A]`.
- **Positive color count (`0 < k`) in Generalized Safety Games**: Section 5 (`main.tex:832-833`)
  uses the color set `{1, ..., k}`, implicitly taking `k ≥ 1`. When `k = 0`, `genSafetyObj 0 = ⊥`
  has empty residual set (`posetWidth (residuals (genSafetyObj 0)) = 0 = mem (genSafetyObj 0) =
  memFD (genSafetyObj 0)`) and admits no winning game, whereas `Nat.choose 0 0 = 1`. Thus `0 < k`
  is explicitly required in `posetWidth_residuals_genSafetyObj`, `mem_genSafetyObj_eq`,
  `memFD_genSafetyObj_eq`, and `genSafety_lower_bound`, while `genSafety_upper_bound` holds for
  all `k : ℕ`.
- **Integer energy level (`ℤ → ℤ`) in Energy Games**: Section 5 (`main.tex:770-778`) defines
  energy actions informally so that consuming energy below `0` violates non-negativity. Because
  Lean's `ℕ` subtraction truncates at `0`, `energyLevel` and `energyObj` model actions on
  `ℤ → ℤ` with the explicit non-negativity guard `0 ≤ energyLevel act e₀ (w.take k)`, preserving
  the exact threshold semantics of `main.tex:778` (while `boundednessObj` uses `ℕ → ℕ` actions
  bounded above by `N`).
