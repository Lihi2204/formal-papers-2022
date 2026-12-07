# Formalization of *A Report on Achieving Complete Regular-Expression Matching using Mealy Machines*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ricardo Almeida's preprint *"A Report on Achieving Complete
Regular-Expression Matching using Mealy Machines"* (`arXiv:2206.04944`), proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
additional axioms.

## Source & Attribution

- **Title**: *A Report on Achieving Complete Regular-Expression Matching using Mealy Machines*
- **Author(s)**: Ricardo Almeida
- **Copyright**: Copyright © 2022 Ricardo Almeida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04944 (`arXiv:2206.04944v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops an automata-theoretic pipeline that converts a pattern regular expression with
input and output symbols into the unique minimal complete Mealy machine performing *complete
matching* (reporting all matching patterns and sub-patterns, including overlapping occurrences,
while reading each input symbol once).

This formalization builds directly on canonical upstream formalizations in `Mathlib`
(`RegularExpression`, `Language`, `DFA`, `εNFA`, `Language.toDFA` / Myhill–Nerode) and `Cslib`
(`RegularExpression.toEpsilonNA` Thompson construction, `Language.NerodeCongruenceDA`,
`DA.FinAcc.IsMinimalAutomaton`), covering:

1. **Pattern regular expressions, FSTs, and Mealy machines** (`Defs.lean`): Definitions 3.1, 3.2,
   and 3.3, lifting FST reachability and $\varepsilon$-closure directly from `Mathlib`'s `εNFA`.
2. **Thompson FSTs and `subsetT` determinization** (`Determinization.lean`): Section 3.1
   Thompson FST construction via `Cslib`'s `RegularExpression.toEpsilonNA`, impossibility of
   determinizing $\varepsilon$-outputting FSTs, and **Proposition 3.1**.
3. **Indirect DFA minimization `minComp`** (`Minimization.lean`): all six steps of `minComp`
   via `Mathlib.Computability.MyhillNerode` (plus a bridge to `Cslib`'s
   `DA.FinAcc.IsMinimalAutomaton`), proving **Proposition 3.2**: behaviour preservation, finiteness, state-count
   minimality, and uniqueness up to unique `CompleteMealyIso`.
4. **Complete matching via `subsetTC` and input-only languages** (`CompleteMatching.lean`):
   soundness, completeness, and minimal uniqueness of `minComp ∘ subsetTC` for both FSTs and
   pattern regular expressions, plus the Section 3.4 note on input-only languages
   (`subsetNFATC`, `loopStartNFA`, and `(σ₁ + ... + σₙ)* · e`).
5. **Examples, witnesses, and Appendix A** (`ExamplesAndCounterexamples.lean`): Section 1 pulse
   waves (`lh⁺l`), Section 3.1 language-vs-behaviour examples, Table 1 expressions `e₁, e₂, e₃`
   verified on the Table 2 overlapping trace `s = abdbcabcbcdcd`, and Appendix A's counterexample
   refuting the necessity of Solov'ev's (2011) orthogonality state-merging condition.

## Module Structure & Paper Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 3.1 (, L399–405) | `Papers.arxiv_2206_04944.patternBehaviour`, `patternOutputBehaviour`, `prefixPatternBehaviour` | `Defs.lean` |
| Definition 3.2 (, L420–426) | `Papers.arxiv_2206_04944.FST`, `FST.stateBehaviour`, `FST.behaviour`, `FST.outputBehaviour`, `FST.Equiv` | `Defs.lean` |
| Section 2 Mealy machines (L351–368) | `Papers.arxiv_2206_04944.MealyMachine`, `CompleteMealyMachine`, `CompleteMealyIso` | `Defs.lean` |
| Definition 3.3 (, L673–678) | `Papers.arxiv_2206_04944.PerformsCompleteMatching`, `PerformsCompleteFSTMatching`, `PerformsCompletePrefixMatching` | `Defs.lean` |
| Section 3.1 Thompson FST & language-vs-behaviour (L407–414) | `Papers.arxiv_2206_04944.thompsonFST`, `patternBehaviour_congr_matches'`, `thompsonFST_behaviour_eq_prefixPatternBehaviour`, `thompsonFST_behaviour_eq_patternBehaviour` | `Determinization.lean` |
| Section 3.2 $\varepsilon$-output impossibility (L445) | `Papers.arxiv_2206_04944.not_exists_mealy_equiv_of_behaviour_nil_nonempty` | `Determinization.lean` |
| Proposition 3.1 (, L466–519) | `Papers.arxiv_2206_04944.FST.subsetT`, `FST.subsetT_step1`, `FST.subsetT_decodedBehaviour`, `FST.prop_subsetT` | `Determinization.lean` |
| Section 3.3 `minComp` steps 1–6 (L575–587) | `Papers.arxiv_2206_04944.MealyMachine.complete`, `CompleteMealyMachine.toCompleteDFA`, `MealyMachine.minDFA`, `minDFA_isMinimalAutomaton`, `MealyMachine.minComp` | `Minimization.lean` |
| Proposition 3.2 (, L591–646) | `Papers.arxiv_2206_04944.MealyMachine.minComp_outputBehaviour`, `minComp_card_le`, `minComp_unique_minimal`, `prop_correctnessMinimize` | `Minimization.lean` |
| Section 3.4 `subsetTC` & complete matching (L740–788) | `Papers.arxiv_2206_04944.FST.subsetTC`, `FST.evalTC_eq_iUnion_suffixes`, `FST.subsetTC_performsCompleteFSTMatching`, `subsetTC_thompsonFST_performsCompleteMatching`, `minComp_subsetTC_thompsonFST_minimal_completeMatching` | `CompleteMatching.lean` |
| Section 3.4 Note on languages over $\Sigma$ (L790–814) | `Papers.arxiv_2206_04944.subsetNFATC`, `loopStartNFA`, `subsetNFATC_accepts`, `loopStartNFA_accepts`, `subsetNFATC_equiv_loopStartNFA_toDFA`, `subsetNFATC_matches_allChars_star_mul` | `CompleteMatching.lean` |
| Section 1 & 3.1 examples, Table 1–2 (`e₁, e₂, e₃`, trace `s`) | `Papers.arxiv_2206_04944.example_diff_lang_same_behaviour`, `example_diff_lang_same_output`, `pulseRegexp_square_wave_overlapping`, `table2_traceS_overlapping_matches` | `ExamplesAndCounterexamples.lean` |
| Appendix A (, L820–866) | `Papers.arxiv_2206_04944.solovevCounterexample`, `appendixA_solovev_not_necessary` | `ExamplesAndCounterexamples.lean` |

## Formalization Notes

1. **Empty-word output standing hypothesis in Proposition 3.1 (`main.tex:445-446, 466-469, 515-516`, `arXiv:2206.04944`):**
   Immediately before Proposition 3.1, Section 3.2 states that FSTs emitting outputs before reading
   any input have no equivalent deterministic transducer, and restricts the construction to all
   other FSTs; the proof of Proposition 3.1 likewise uses $\B(I)(\varepsilon) = \emptyset$ at
   `main.tex:515-516`. In the formalization, this standing hypothesis is made explicit as
   `h_nil : M.behaviour [] = ∅` in `Papers.arxiv_2206_04944.FST.prop_subsetT` and
   `Papers.arxiv_2206_04944.FST.subsetTC_performsCompleteFSTMatching`, accompanied by the
   impossibility theorem `Papers.arxiv_2206_04944.not_exists_mealy_equiv_of_behaviour_nil_nonempty`
   and the unconditional nonempty-word equality
   `Papers.arxiv_2206_04944.FST.subsetT_decodedBehaviour_of_ne_nil`.

2. **Interior output symbols in Definition 3.1 vs. Thompson's FST (`main.tex:399-426`, `arXiv:2206.04944`):**
   Definition 3.1 defines $\B(e)(w\sigma)$ using complete words $u \cdot (\sigma, \gamma) \in \Lang(e)$,
   whereas Definition 3.2 defines transducer state behaviour $\B(p)(w\sigma)$ via transitions
   reachable after input $w\sigma$ without checking reachability of a final state $F$. For any
   `ZeroFree` pattern regular expression $e$ (matching the paper's Section 2 grammar without
   $\emptyset$), Thompson's FST realizes the prefix-output behaviour
   `Papers.arxiv_2206_04944.prefixPatternBehaviour` (`thompsonFST_behaviour_eq_prefixPatternBehaviour`),
   which agrees with Definition 3.1 whenever $e$ is `OutputAccepting` (`thompsonFST_behaviour_eq_patternBehaviour`,
   satisfied by all end-marked pattern expressions including `pulseRegexp`, $e_1$, $e_2$, and $e_3$).
   For expressions with an output at a non-accepting interior position such as $e = a\langle\alpha\rangle \cdot b$,
   `Papers.arxiv_2206_04944.counterexample_thompsonFST_non_outputAccepting` proves under standard
   Lean axioms that `ZeroFree e` holds while `patternBehaviour e [false] = ∅`,
   `(thompsonFST e).behaviour [false] = {()}`, and `subsetTC (thompsonFST e)` does not satisfy
   literal Definition 3.3 (while it does satisfy `PerformsCompletePrefixMatching`).

3. **Minor notational clarifications (`main.tex:640-641, 674`, `arXiv:2206.04944`):**
   - Definition 3.3 (`main.tex:674`) writes $U := \Sigma \times \Parts(\Gamma)$ whereas Section 3.1
     (`main.tex:382`) defines pattern regular expressions over $U = \Sigma \times (\Gamma \cup \{\varepsilon\})$
     (used throughout Table 1 and Section 3.4); the formalization uniformly uses
     `PatternAlphabet α Γ := α × Option Γ` for pattern regular expressions and nonempty subset
     alphabets `SubsetTOut` / `SubsetTCOut` for determinized Mealy machines.
   - In the proof of Proposition 3.2 (`main.tex:640-641`), the arriving state for $q'$ is written
     $p''$ (meaning $q''$) and the output alphabet $\Gamma$ (meaning $\Lambda$); the proposition
     statement itself is unaffected and proved in full generality in `Minimization.lean`.
   - Appendix A (`main.tex:820-866`) refutes the necessity of Solov'ev's (2011) orthogonality
     condition using the 3-state 1-symbol cycle $X(p, q) = X(q, r) = X(r, p) = 1$, formalized in
     `Papers.arxiv_2206_04944.appendixA_solovev_not_necessary`.
