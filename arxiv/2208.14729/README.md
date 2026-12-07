# Non-Returning Finite Automata With Translucent Letters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of František Mráz and Friedrich Otto,
*"Non-Returning Finite Automata With Translucent Letters"* (`arXiv:2208.14729`,
DOI `10.4204/EPTCS.367.10`), built under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of `Mathlib` and `Cslib` / `CslibFrontier`.

## Source & Attribution

- **Title**: *Non-Returning Finite Automata With Translucent Letters*
- **Author(s)**: František Mráz, Friedrich Otto
- **Copyright**: Copyright © 2022 František Mráz, Friedrich Otto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14729 (`arXiv:2208.14729v1`); DOI: https://doi.org/10.4204/EPTCS.367.10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, examples, normal-form constructions, separation and
incomparability theorems, closure and non-closure properties, and logarithmic-cost RAM complexity
upper bounds in `main.tex` under namespace
`Papers.arxiv_2208_14729`, exported through `Papers/arxiv_2208_14729.lean`:

- **Models and normal forms**: `NFAwtl` (returning finite automata with translucent letters),
  `NrNFAwtl` (non-returning variant with sweeps and cycles), determinism, shuffle and disjoint
  shuffle, loop elimination (`noLoop`), complete-erasure normal form (`completeErase`,
  Proposition 9), and the embedding `NFAwtl → NrNFAwtl` (Theorem 10).
- **Hierarchy, unary characterization, and examples**: strict inclusion
  `L(NFAwtl) ⊂ L(nrNFAwtl)` and `L(DFAwtl) ⊂ L(nrDFAwtl)` via `langABC` (Example 7, Corollary 11),
  regularity of unary `nrNFAwtl` languages (Proposition 12), non-semi-linear intersection with
  regular sets (Example 13), emptiness non-combinability (Example 20), and Example 3 & Example 8.
- **Pumping and separations**: run-length block sweep and multi-cycle pumping engine (`BlockSweep`),
  non-membership of `langVee` in `InNrDFAwtl` (Claim & Proposition 14), and non-membership of the
  palindrome-like language `langP2` in `InNrNFAwtl` (Theorem 15).
- **Closure and non-closure**: closure of `InNrNFAwtl` under union and disjoint shuffle
  (Theorem 16), closure of `InNrDFAwtl` under complementation and disjoint shuffle, and non-closure
  of `InNrDFAwtl` under union, intersection, and letter-to-letter morphisms (Theorem 17), yielding
  `InNrDFAwtl ⊂ InNrNFAwtl` and incomparability of `InNFAwtl` and `InNrDFAwtl`.
- **Complexity upper bounds**: additive-fragment `Cslib.WordRAM` static binary segment trees,
  deterministic `O(n log n)` word-RAM and `O(n (log n)^2)` Cook–Reckhow logarithmic-cost
  `Cslib.RAM` simulation of every finite-state `nrDFAwtl` (Theorem 18), and nondeterministic
  `O(n (log n)^2)` Cook–Reckhow RAM membership for every finite-state `nrNFAwtl` both via a direct
  nondeterministic RAM (`NondetRAM`) on pure word inputs and via a deterministic logarithmic-cost
  certificate verifier (Corollary 19).

## Upstream Reuse

This formalization directly builds on canonical upstream declarations from `Mathlib` and
`CslibFrontier` (`Cslib`):

- `Mathlib`: `Language`, `Language.IsRegular`, `DFA`, `DFA.eval`, `Relation.ReflTransGen`,
  `Nat.log`, `Finite`, `Fintype`.
- `CslibFrontier` (`Cslib`): `Cslib.WordRAM.Code`, `Cslib.WordRAM.Program`,
  `Cslib.WordRAM.ExecWithin`, `Cslib.WordRAM.Executes`, `Cslib.WordRAM.Program.IsAdditive`,
  `Cslib.WordRAM.ToRAM.preparedProgram`, `Cslib.WordRAM.ToRAM.haltsWithResultInTime_prepared`,
  `Cslib.RAM.Instr`, `Cslib.RAM.Program`, `Cslib.RAM.State`, `Cslib.RAM.logCost`,
  `Cslib.RAM.bitLength`, `Cslib.RAM.Input.encode`, `Cslib.RAM.HaltsWithResultInTime`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_14729.lean` | Barrel module re-exporting all submodules |
| `Papers/arxiv_2208_14729/Defs.lean` | `NFAwtl`, `NrNFAwtl`, `EndAction`, `Sweep`, `Cycle`, `IsDet`, `In*`, `IsShuffle`, `disjointShuffle` |
| `Papers/arxiv_2208_14729/NormalForm.lean` | `noLoop`, `completeErase`, Example 8, Proposition 9, Theorem 10 |
| `Papers/arxiv_2208_14729/ExamplesBasic.lean` | Example 3 (`exDFAwtlAuto`), `ABC`, `langABC`, Example 7 (`ex1Auto`) |
| `Papers/arxiv_2208_14729/InclusionAndUnary.lean` | `langABC_not_inNFAwtl`, Corollary 11, regular inclusion, Proposition 12 |
| `Papers/arxiv_2208_14729/Examples.lean` | Example 13 (`exExp3Auto`), Example 20 (`exEmptinessAuto`) |
| `Papers/arxiv_2208_14729/BlockSweep.lean` | Run-length block sweep and multi-cycle pumping engine |
| `Papers/arxiv_2208_14729/Separations.lean` | `langVee`, Claim (`prop1GlobalDet_claim`), Proposition 14 |
| `Papers/arxiv_2208_14729/P2Separation.lean` | `ABCD`, `langP2`, Theorem 15 |
| `Papers/arxiv_2208_14729/ClosureNFA.lean` | Union, disjoint shuffle, Theorem 16, deterministic complementation |
| `Papers/arxiv_2208_14729/Closure.lean` | Theorem 17, `inNrDFAwtl_ssubset_inNrNFAwtl`, `inNFAwtl_incomparable_inNrDFAwtl` |
| `Papers/arxiv_2208_14729/SegmentTreeRAM.lean` | Additive `Cslib.WordRAM` static binary segment trees (build, insert, delete) |
| `Papers/arxiv_2208_14729/SegmentTreeQuery.lean` | Additive `Cslib.WordRAM` `O(log n)` successor query (`nextGeCode`) |
| `Papers/arxiv_2208_14729/ComplexityMask.lean` | Word encoding, active-bit mask subwords, `minNextGe`, `NrNFAwtl.Step` bridge |
| `Papers/arxiv_2208_14729/ComplexityShared.lean` | Shared `Fin 28` additive Word-RAM simulation subroutines |
| `Papers/arxiv_2208_14729/ComplexityDet.lean` | Deterministic simulator `simNrDFAwtlCode` and Theorem 18 (`thmCompl`) |
| `Papers/arxiv_2208_14729/NondetRAM.lean` | Nondeterministic Cook–Reckhow RAMs (`NondetRAMInstr`, `guessCertPrefix`) |
| `Papers/arxiv_2208_14729/ComplexityVer.lean` | Certificate semantics (`IsValidCert`) and single-step verifier `stepVerStateCode` |
| `Papers/arxiv_2208_14729/Complexity.lean` | Full verifier correctness and Corollary 19 (`corCompl`) |

## Paper-to-Lean Coverage Table

All declarations reside in `namespace Papers.arxiv_2208_14729`.

| Paper Item | Source Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Definition 1 (`DefNFAwtl1`) | `main.tex:274` | `NFAwtl`, `NFAwtl.Step`, `NFAwtl.Accepts`, `NFAwtl.language`, `InNFAwtl` | `Defs.lean` |
| Definition 2 (`DefDFAwtl`) | `main.tex:330` | `NFAwtl.IsDet`, `InDFAwtl` | `Defs.lean` |
| Example 3 (`ExDFAwtl`) | `main.tex:342` | `exDFAwtlAuto`, `exDFAwtlAuto_isDet`, `exDFAwtlAuto_language`, `exDFAwtlAuto_accepts_sample` | `ExamplesBasic.lean` |
| Definition 4 (`DefnrNFAwtl`) | `main.tex:394` | `EndAction`, `NrNFAwtl`, `NrNFAwtl.Step`, `NrNFAwtl.Accepts`, `NrNFAwtl.language`, `InNrNFAwtl` | `Defs.lean` |
| Definition 5 (`DefCycle`) | `main.tex:451` | `NrNFAwtl.LetterStep`, `NrNFAwtl.Sweep`, `NrNFAwtl.Cycle`, `NrNFAwtl.steps_accept_iff_cycles` | `Defs.lean` |
| Definition 6 (`DefnrDFAwtl`) | `main.tex:477` | `NrNFAwtl.IsDet`, `InNrDFAwtl` | `Defs.lean` |
| Example 7 (`Ex1`) | `main.tex:489` | `langABC`, `ex1Auto`, `ex1Auto_isDet`, `ex1Auto_aabbcc_sweep_and_cycle`, `ex1Auto_language` | `ExamplesBasic.lean` |
| Example 8 (`Ex2`) | `main.tex:527` | `ex2Auto`, `ex2_infinite_comp`, `ex2_noLoop_branch_rejects_and_accepts` | `NormalForm.lean` |
| Proposition 9 (`LemNFnrNFAwtl`) | `main.tex:562` | `NrNFAwtl.noLoop`, `NrNFAwtl.completeErase`, `lemNFnrNFAwtl` | `NormalForm.lean` |
| Theorem 10 (`ThmNFAwtlInnrNFAwtl`) | `main.tex:573` | `NFAwtl.toNrNFAwtl`, `thmNFAwtlInNrNFAwtl`, `inNFAwtl_subset_inNrNFAwtl`, `inDFAwtl_subset_inNrDFAwtl` | `NormalForm.lean` |
| Corollary 11 (`CorNFAwtlInnrNFAwtl`) | `main.tex:615` | `langABC_not_inNFAwtl`, `corNFAwtlInNrNFAwtl` | `InclusionAndUnary.lean` |
| Proposition 12 (`PropUnAlph`) | `main.tex:625` | `isRegular_subset_inNrDFAwtl`, `propUnAlph` | `InclusionAndUnary.lean` |
| Example 13 (`ExExp3`) | `main.tex:676` | `exExp3Auto`, `exExp3Auto_isDet`, `exExp3_parikh_eq`, `exExp3_claim` | `Examples.lean` |
| Claim & Proposition 14 (`Prop1GlobalDet`) | `main.tex:820` | `langVee`, `prop1GlobalDet_claim`, `prop1GlobalDet` | `Separations.lean` |
| Theorem 15 (`ThmP2NotInNRNFAwtl`) | `main.tex:936` | `langP2`, `thmP2NotInNrNFAwtl` | `P2Separation.lean` |
| Theorem 16 (`ThmClosureNRNFAwtl`) | `main.tex:1018` | `NrNFAwtl.union`, `NrNFAwtl.disjointShuffleAuto`, `thmClosureNrNFAwtl` | `ClosureNFA.lean` |
| Theorem 17 (`ThmClosureNRDFAwtl`) | `main.tex:1074` | `inNrDFAwtl_compl`, `thmClosureNrDFAwtl`, `inNrDFAwtl_ssubset_inNrNFAwtl`, `inNFAwtl_incomparable_inNrDFAwtl` | `ClosureNFA.lean`, `Closure.lean` |
| Theorem 18 (`ThmCompl`) | `main.tex:1145` | `simNrDFAwtlCode`, `thmCompl` | `ComplexityDet.lean` |
| Corollary 19 (`CorCompl`) | `main.tex:1153` | `NondetRAMAcceptsInTime`, `verifyNrNFAwtlCode`, `corCompl` | `NondetRAM.lean`, `ComplexityVer.lean`, `Complexity.lean` |
| Example 20 (`ExEmptiness`) | `main.tex:1178` | `exEmptinessAuto`, `exEmptinessAuto_isDet`, `exEmptinessAuto_three_patterns`, `exEmptinessAuto_language` | `Examples.lean` |

## Verification

Every module compiles cleanly with `--wfail`, passes the module-system, axiom, and linter gates,
and relies solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe module-system Papers.arxiv_2208_14729
lake exe axioms --module Papers.arxiv_2208_14729
lake exe runLinter --no-build
```
