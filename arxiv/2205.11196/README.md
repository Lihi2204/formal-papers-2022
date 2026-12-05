# Zero-Sum Games and Linear Programming Duality (`arXiv:2205.11196`)

Lean 4 formalization of Bernhard von Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`).

## Formalization Notes

Bernhard von Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`, DOI: `10.1287/moor.2022.0149`).

None.

## Source & Attribution

- **Title**: *Zero-Sum Games and Linear Programming Duality*
- **Author(s)**: Bernhard von Stengel
- **Copyright**: Copyright © 2024 Bernhard von Stengel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11196 (`arXiv:2205.11196`); DOI: https://doi.org/10.1287/moor.2022.0149; Mathematics of Operations Research (Rank #67)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and examples across Sections 2–10 of `arXiv:2205.11196` are formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2205_11196`, built on canonical linear programming and zero-sum matrix game carriers in `Mathlib`, `TauCeti`, and `PaperLib`.

## Module Map

### Paper Formalization (`Papers/arxiv_2205_11196/`)

- [`Papers/arxiv_2205_11196.lean`](Papers/arxiv_2205_11196/) — Top-level module re-exporting all formalization leaves in `Papers.arxiv_2205_11196`.
- [`Defs.lean`](Papers/arxiv_2205_11196/Defs.lean) — Section 2: inequality-form primal `(P)` and dual `(D)` linear programs, weak duality `(WD)`, strong LP duality, zero-sum matrix games on `Convexity.StdSimplex`, min-max/max-min/saddle strategies, von Neumann's minimax theorem, payoff-shift invariance, and skew-symmetric zero-value games.
- [`FarkasGordanVille.lean`](Papers/arxiv_2205_11196/FarkasGordanVille.lean) — Sections 3 and 4: equivalence of the three forms of Farkas's lemma, mutual equivalence of Farkas's lemma and strong LP duality, and mutual equivalence of Gordan's theorem, Ville's theorem, and the minimax theorem.
- [`StiemkeLoomis.lean`](Papers/arxiv_2205_11196/StiemkeLoomis.lean) — Section 5: linear equation alternative, rowspace/nullspace orthogonal complements, Stiemke's theorem, Gordan's theorem from Stiemke's theorem, Loomis's theorem, Loomis's direct induction proof of the minimax theorem, and the `2 × 3` matrix game example.
- [`DantzigTucker.lean`](Papers/arxiv_2205_11196/DantzigTucker.lean) — Sections 6 and 7: Dantzig's skew-symmetric game matrix `B` and Theorem 5, complementarity implication, Tucker's lemma variants and equivalence with Farkas's lemma, Tucker's theorem from Gordan's theorem, and Goldman–Tucker strict complementarity.
- [`ExtendedSkewGame.lean`](Papers/arxiv_2205_11196/ExtendedSkewGame.lean) — Section 8: Carathéodory–Adler basic feasible attainment, slack-augmented auxiliary basic systems, and Theorem 8 for the extended skew-symmetric game `D_M`.
- [`ExtendedDantzigGame.lean`](Papers/arxiv_2205_11196/ExtendedDantzigGame.lean) — Section 8: extended Dantzig game `B_M` (`\label{t-BM}`, parts (a) and (b)), polynomial-bit-size rational bound `M = ℓ! ℓ α^ℓ β^(ℓ^2 + ℓ) + 1` (part (c)), and non-vacuity witnesses.
- [`BrooksRenyMatrix.lean`](Papers/arxiv_2205_11196/BrooksRenyMatrix.lean) — Section 9: objective perturbation counterexample and the Brooks–Reny matrix `hatA`, scale `α`, shift `d`, and game matrix `P`.
- [`BrooksRenyGame.lean`](Papers/arxiv_2205_11196/BrooksRenyGame.lean) — Section 9: Brooks and Reny's theorem (`\label{t-BR}`, Remark 7) and explicit `Fin 1` / `Fin 2` witnesses for Cases (a) and (b).
- [`MinimallyInfeasible.lean`](Papers/arxiv_2205_11196/MinimallyInfeasible.lean) — Section 10: Conforti–Di Summa–Zambelli theorem and Adler's strictly positive dual certificate proof of Farkas's lemma.
- `## Formalization Notes` — Formalization notes record (`None.`).

### Reusable Library Extensions (`PaperLib/`)

- [`PaperLib/Optimization/LinearProgramming/BasicFeasible.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/BasicFeasible.lean) — Basic solutions and basic feasible solutions (`IsBasicSolution`, `IsBasicFeasible`), Carathéodory–Adler basic feasible attainment without strong LP duality, matrix Tucker's theorem and Goldman–Tucker strict complementarity, and minimally infeasible linear systems (Conforti–Di Summa–Zambelli theorem and Adler's strict dual certificate) over linearly ordered fields.
