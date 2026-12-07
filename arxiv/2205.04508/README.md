# Energy Games over Totally Ordered Groups (`arxiv-2205.04508`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Kozachinskiy's paper *Energy Games over Totally Ordered Groups* (`arXiv:2205.04508`).

## Source & Attribution

- **Title**: *Energy Games over Totally Ordered Groups*
- **Author(s)**: Alexander Kozachinskiy
- **Copyright**: Copyright © 2022 Alexander Kozachinskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04508 (`arXiv:2205.04508v2`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, examples, and conjecture reductions across Sections 1–6 of `main.tex` (`arXiv:2205.04508`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms:

- **Gimbert–Zielonka sufficiency theorem**: proved unconditionally by strong induction on total excess out-degree (`FairlyMixing.halfPositional` and `FairlyMixing.biPositional`).
- **Bi-positionality of ETOG conditions**: proved for arbitrary totally ordered (bi-ordered) groups via the cut-and-delete decomposition of infinite word concatenations (`wordLanguage_fairlyMixing`, `energyCondition_biPositional`), together with the embedding of parity games into `Lex (Fin d → ℤ)` (`parityCondition_eq_energyCondition`).
- **Refutation of Kopczyński's union conjecture (, Section 5)**: proved over the rank-2 free group `FreeGroup (Fin 2)` equipped with a bi-invariant total order and its dual using Infinite Ramsey's theorem (`not_halfPositional_etogUnion`, `not_kopczynskiConjecture`), along with both Additional remarks (non-permuting behavior and failure of 1-to-2-player lifting for half-positionality).
- **Period characterizations and free-group conjecture reductions (Section 6)**: proved unconditionally (`periods_characterization`, `periods_energyCondition`, `kozachinskiyPeriodicConjecture_iff_periodSetConjecture`, `exists_strictPos_compl_valuation`, `kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture`). The open conjectures of Section 1 and Section 6 (`KopczynskiConjecture`, `KozachinskiyPeriodicConjecture`, `KozachinskiyPeriodSetConjecture`, `KozachinskiyFreeGroupConjecture`) are defined as `Prop` statements.

## Module Structure

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_04508.lean` | Sections 1–6 | Top-level module re-exporting all formalization modules |
| `Papers/arxiv_2205_04508/WordsAndArenas.lean` | Section 2 | Finite/periodic/infinite words, edge-colored finite arenas `Arena V C`, general and positional strategies, `HalfPositional`, `BiPositional`, `FairlyMixing` |
| `Papers/arxiv_2205_04508/GimbertZielonka.lean` | Section 2 | Proof of the Gimbert–Zielonka theorem: `FairlyMixing.halfPositional`, `FairlyMixing.biPositional` |
| `Papers/arxiv_2205_04508/EnergyConditions.lean` | Sections 3–4 | `EnergyCondition`, `parityCondition_eq_energyCondition`, `wordLanguage_fairlyMixing`, `energyCondition_biPositional` |
| `Papers/arxiv_2205_04508/KopczynskiRefutation.lean` | Sections 1, 5 | `KopczynskiConjecture`, `etogW₁`, `etogW₂`, `refuteArena`, `not_halfPositional_etogUnion`, `not_kopczynskiConjecture`, `exists_not_isPermuting_etog`, `etogUnion_halfPositionalBobFree` |
| `Papers/arxiv_2205_04508/PeriodConjectures.lean` | Sections 1, 6 | `periods_characterization`, `periods_energyCondition`, `KozachinskiyPeriodicConjecture`, `KozachinskiyPeriodSetConjecture`, `exists_strictPos_compl_valuation`, `IsInvariantSubsemigroup`, `KozachinskiyFreeGroupConjecture`, `kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture` |
