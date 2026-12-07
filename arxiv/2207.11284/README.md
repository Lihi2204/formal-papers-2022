# Formalization of *Towards the shortest DRAT proof of the Pigeonhole Principle*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards the shortest DRAT proof of the Pigeonhole Principle*
- **Author(s)**: Isaac Grosof, Naifeng Zhang, Marijn J. H. Heule
- **Copyright**: Copyright © 2022 Isaac Grosof, Naifeng Zhang, Marijn J. H. Heule (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11284 (`arXiv:2207.11284v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, DRAT proof constructions, validity proofs, exact clause-count formulas, and asymptotic comparisons from Grosof, Zhang, and Heule, *Towards the shortest DRAT proof of the Pigeonhole Principle* (`arXiv:2207.11284`), unconditionally under standard Lean axioms.

The formalization builds directly on the propositional CNF, unit propagation, and Pigeonhole Principle encodings in `CslibFrontier` (`Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.unitPropagate`, and `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`).

- **Formalized mathematical content**:
  - DRAT proof system (`resolvent`, `UnitImplies`/`IsRUP`, `IsRAT`, `DRATStep`, `ValidDRATSteps`, `IsDRATRefutation`, `dratProofLength`), soundness of RUP, RAT, and DRAT refutations, and the worked examples from Sections 2.1–2.2.
  - Injective embedding of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` into `PHPVar`, exact clause count of `PHP(n)`, Cook's base-variable definitions, and shared recursive reduction lemmas (Sections 2.3, 4.2.1, 4.4).
  - Recursive 3-literal At-Most-One (AMO) encoding, exact-one and recursive AMO equivalence semantics, and the level-`k` AMO unit-propagation invariant (Section 4.1).
  - Full DRAT validity of Grosof–Zhang–Heule's $O(n^3)$ proof `amoDRATProof n` for all $n \ge 1$ and the resulting unsatisfiability of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` (Section 4).
  - Full DRAT validity of Cook's $O(n^4)$ proof `cookDRATProof n` for all $n \ge 1$ (Sections 2.3 and 5.2).
  - Exact closed-form clause counts for both proofs, strict length comparison for all $n > 1$, concrete $n = 100$ counts (`2,456,527` vs `26,169,100`), and asymptotic limits $5/2$, $1/4$, and $1/10$ (Sections 5 and 6).
- **Modeling conventions**:
  - Following standard DRAT semantics, clause deletion operates on the current formula $F_i$ and the empty clause `[]` is justified directly by RUP (`IsRUP F []`, whereas `IsRAT` requires a pivot literal $l \in C$). Neither `amoDRATProof` nor `cookDRATProof` uses deletions (`main.tex:375`).
  - Matching Section 4.2.2 (`main.tex:530-545`) and Section 5.1 (`main.tex:730-748`), each hole at level $k$ introduces $\lfloor k/2 \rfloor - 1$ auxiliary variables $y'_{gh}$ (indices $0 \le g < \lfloor k/2 \rfloor - 1$, empty for $k \le 3$; the overview at `main.tex:454` writes $0 \le g \le \lfloor k/2 \rfloor$).
- **Non-mathematical / empirical content outside formal scope**:
  - Empirical SAT solver runtime and proof-length experiments (`CaDiCaL`, `Kissat`, and `drat-trim` verification logs in Section 6, `main.tex:816-950`) and the hardcoded `CaDiCaL`/`drat-trim -O` small-$n$ optimization ($n \le 7$, Section 7, `main.tex:963-981`) are computational experiments and solver outputs rather than mathematical theorems.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2207_11284/DRAT.lean` | DRAT proof system, unit-propagation forward-chaining calculus, RUP/RAT/DRAT soundness, worked examples |
| `Papers/arxiv_2207_11284/Pigeonhole.lean` | `PHPVar`, `phpCNF` embedding of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`, base definitions, shared RUP lemmas |
| `Papers/arxiv_2207_11284/AMOEncoding.lean` | Recursive 3-literal AMO clauses, semantics, Phase-2 auxiliary validity, `HasLevelAMOProp`, per-iteration counts |
| `Papers/arxiv_2207_11284/AMOProof.lean` | Phase-3 RAT validity, full DRAT validity of `amoDRATProof n` (`n ≥ 1`), PHP unsatisfiability, counterexample witness |
| `Papers/arxiv_2207_11284/CookProof.lean` | Full DRAT validity of Cook's proof `cookDRATProof n` (`n ≥ 1`) |
| `Papers/arxiv_2207_11284/Counting.lean` | Exact clause counts for both proofs, strict comparison for `n > 1`, `n = 100` check, asymptotic limits |
| `Papers/arxiv_2207_11284.lean` | Top-level barrel importing all six submodules |

## Main Results Mapping

| Paper reference (`main.tex`, `arXiv:2207.11284`) | Lean declaration (`Papers.arxiv_2207_11284.*`) |
| :--- | :--- |
| Section 2.1 (`main.tex:207-208`): Unit propagation conflict example | `unitProp_example_conflict` |
| Section 2.2 (`main.tex:249-250`): RAT preserves satisfiability | `satisfiable_append_singleton_of_isRAT` |
| Section 2.2 (`main.tex:230-250`): Soundness of DRAT refutations | `not_satisfiable_of_isDRATRefutation` |
| Section 2.2 (`main.tex:252-259`): Worked RAT example | `rat_example_valid` |
| Section 2.3 (`main.tex:276-295`): `PHP(n)` encoding & clause count | `phpCNF`, `satisfiable_phpCNF_iff`, `phpCNF_length` |
| Section 2.3 / 4.2.1 (`main.tex:304`, `495`): Base variable definition semantics | `eval_baseDefClauses_iff` |
| Section 4.1 (`main.tex:404-418`): Recursive AMO decomposition equivalence | `eval_amoDecompStep_iff` |
| Section 4.1 (`main.tex:420-425`): Non-final group exact-one constraint | `eval_nonFinalGroupClauses_iff` |
| Section 4.2.1 (`main.tex:478-520`): Validity of base variable definitions | `validDRATSteps_allBaseDefClausesOpt` |
| Section 4.2.2 (`main.tex:521-568`): Validity of auxiliary variable definitions | `validDRATSteps_allAuxDefClauses` |
| Section 4.3 (`main.tex:569-665`): Validity of derived pairwise RAT clauses | `isRAT_derived_clause`, `validDRATSteps_allDerivedClauses` |
| Section 4.4 (`main.tex:666-706`): Validity of pigeon RUP clauses | `isRUP_levelPigeonClause`, `validDRATSteps_allLevelPigeonClauses` |
| Section 4 (`main.tex:361-706`): Validity of our $O(n^3)$ DRAT proof | `amoDRATProof_valid`, `not_satisfiable_pigeonhole_via_amoDRAT` |
| Section 5.1 (`main.tex:725`, `745-747`): Base & group clause counts | `length_allBaseDefClausesOpt`, `length_groupClausesPerHole`, `length_groupClausesPerHole_one` |
| Section 5.1 (`main.tex:756-760`): Iteration clause counts (`k = 1` and `k > 1`) | `length_amoIterClauses_one`, `length_amoIterClauses` |
| Section 5.1 (`main.tex:767-774`): Closed-form proof length (even & odd `n > 1`) | `amoDRATProof_length_even_rat`, `amoDRATProof_length_odd_rat`, `amoDRATProof_length_even_real`, `amoDRATProof_length_odd_real` |
| Section 5.2 (`main.tex:776-815`): Validity & exact clause count of Cook's proof | `cookDRATProof_valid`, `length_cookIterClauses`, `cookDRATProof_length_rat`, `cookDRATProof_length_real` |
| Section 6 (`main.tex:952`): Strict length advantage for all `n > 1` | `amoDRATProof_shorter_than_cook` |
| Section 6 (`main.tex:958-961`): Exact `n = 100` counts & ratio | `amoDRATProof_length_100`, `cookDRATProof_length_100`, `cook_div_amo_100_bounds` |
| Section 6 (`main.tex:96`, `184`, `953-957`, `992`): Asymptotic limits `5/2`, `1/4`, `1/10` | `tendsto_amoDRATProof_length_div_cube`, `tendsto_cookDRATProof_length_div_fourth`, `tendsto_cook_div_amo_div_n` |

## Formalization Notes

During formalization of `arXiv:2207.11284` (`main.tex`), two minor prose discrepancies in the preprint were identified and resolved in accordance with the paper's main construction and formulas:

1. **Final-group parity in clause counting (`main.tex:738-740`, `arXiv:2207.11284`)**: The prose in Section 5.1 states that the final group has $3$ clauses when $k \equiv 1 \pmod 2$ and $6$ clauses when $k \equiv 0 \pmod 2$. For $k \ge 2$, the final group actually contains $3$ literals ($\binom{3}{2} = 3$ pairwise clauses) when $k \equiv 0 \pmod 2$ and $4$ literals ($\binom{4}{2} = 6$ pairwise clauses) when $k \equiv 1 \pmod 2$. This repaired parity matches the paper's own formula $f(k) = \lfloor \frac{7}{2} k \rfloor - 4$ (`main.tex:745`), closed-form total (`main.tex:769-773`), and $n = 100$ count $2{,}456{,}527$ (`main.tex:959`). Witnessed under standard Lean axioms by `Papers.arxiv_2207_11284.length_finalGroupClauses` (proving `3` for even `k ≥ 2` and `6` for odd `k ≥ 3`) and `Papers.arxiv_2207_11284.length_groupClausesPerHole`.
2. **Initial-group literal polarity (`main.tex:590-591`, `arXiv:2207.11284`)**: Section 4.3 notes that for group $g = 0$, $y'_{(g-1)h}$ in equations (9)–(10) is replaced by $x'_{0h}$. Since the first literal of group $g \ge 1$ is $\neg y'_{(g-1)h}$ (whose negation is $+y'_{(g-1)h}$), whereas the first literal of group $0$ is $+x'_{0h}$ (as in `main.tex:415-417`), the corresponding literal in equations (9)–(10) is $\neg x'_{0h}$. Witnessed under standard Lean axioms by the disproof `Papers.arxiv_2207_11284.unnegated_group0_clause_not_isRAT` (proving that at $n = 3, k = 2, h = 0$ the un-negated clause $(\neg x'_{1h} \lor x'_{0h})$ fails `IsRAT` on $\neg x'_{1h}$, while the repaired construction succeeds in `Papers.arxiv_2207_11284.amoDRATProof_valid`).
