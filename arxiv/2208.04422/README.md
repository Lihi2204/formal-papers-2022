# Truth Set Algebra: A New Way to Prove Undefinability

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sophia Knight, Pavel Naumov, Qi Shi, and Vigasan Suntharraj, *"Truth Set Algebra: A New Way to Prove Undefinability"* (`arXiv:2208.04422v2`).

## Formalization Notes

None.

All definitions, lemmas, theorems, diagram truth-set families, and closure tables in the compiled text of Sophia Knight, Pavel Naumov, Qi Shi, and Vigasan Suntharraj, *"Truth Set Algebra: A New Way to Prove Undefinability"* (`arXiv:2208.04422v2`, `main.tex`), were verified to be mathematically sound under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Routine tacit conventions in the source—such as distinctness of the two propositional variables $p \ne q$ in binary undefinability theorems over general variable alphabets and the zero-index boundary case $t = 0$ ($\{0, \dots, t - 1\} = \emptyset$) in the finite-horizon temporal family $\alpha_t \cup \beta_t$—are stated explicitly in the Lean definitions and theorem signatures.

## Source & Attribution

- **Title**: *Truth Set Algebra: A New Way to Prove Undefinability*
- **Author(s)**: Sophia Knight, Pavel Naumov, Qi Shi, Vigasan Suntharraj
- **Copyright**: Copyright © 2022 Sophia Knight, Pavel Naumov, Qi Shi, Vigasan Suntharraj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04422 (`arXiv:2208.04422v2`); arXiv cs.AI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, diagram families, and truth-table closures in Sections 2–5 of `arXiv:2208.04422v2`, proved completely (`sorry`-free) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no external axiomatic pillars or open-conjecture assumptions:

1. **Classical Propositional Logic (Section 2)**: Inductive syntax $\Phi_1$, Boolean valuation semantics, truth sets, semantic equivalence, classical interdefinability equivalences (including $\varphi \lor \psi \equiv (\varphi \to \psi) \to \psi$), closure of the six-element truth-set family $\{\llbracket p\rrbracket, \llbracket q\rrbracket, \llbracket p \lor q\rrbracket, \llbracket p \to q\rrbracket, \llbracket q \to p\rrbracket, \llbracket \top\rrbracket\}$ under $\to$ (all 36 cases) and $\lor$, exclusion of $\llbracket p \land q\rrbracket$, and undefinability of $p \land q$ from $\{\lor, \to\}$.
2. **Linear Temporal Logic (Section 3)**: Discrete-time linear temporal syntax $\Phi_2$ over $\mathbb{N}$, satisfaction (including both until $\mathsf{U}$ and weak until $\mathsf{W}$), truth sets, semantic equivalence, eight-element modulo-4 closure under $\mathsf{F}$ showing undefinability of $p\,\mathsf{U}\,q$ and $p\,\mathsf{W}\,q$ from $\{\neg, \lor, \mathsf{F}\}$, and the finite-horizon hierarchy $\alpha_t \cup \beta_t$ indexed by the number of $\mathsf{X}$ occurrences showing undefinability of $\mathsf{F}\,p$ from $\{\neg, \lor, \mathsf{X}\}$.
3. **Intuitionistic Propositional Logic (Section 4)**: Intuitionistic Kripke models $(W, \le, \pi)$ with upward-closed valuations (`UpperSet W`), forcing, truth sets, semantic equivalence, and mutual undefinability of each of $\to$, $\neg$, $\lor$, and $\land$ in terms of the remaining three connectives over finite 5-world and 3-world Kripke posets.
4. **Three-Valued Logic (Section 5)**: Three truth values $\{0, \tfrac{1}{2}, 1\}$ (`TriVal`) with order-preserving embedding into `unitInterval` (bridging to `lukasiewiczImplication`, `kleeneDienesImplication`, and `KleeneThreeChain`), negation, $\land$, $\lor$, Łukasiewicz implication $\to_{\mathrm{L}}$, Kleene implication $\to_{\mathrm{K}}$, fuzzy truth sets valued in `FuzzySet.LFuzzySet TriVal`, undefinability of $\neg p$ without $\neg$, all nine positive definability equivalences for $\land$, $\lor$, and $\to_{\mathrm{K}}$, the 18 fuzzy truth sets $A$–$R$ and their 324-cell closure table under $\to_{\mathrm{K}}$, and relation-preserving fuzzy-truth-set closures establishing undefinability of $\land$ from $\{\lor, \to_{\mathrm{K}}, \to_{\mathrm{L}}\}$, $\lor$ from $\{\land, \to_{\mathrm{K}}\}$, $\to_{\mathrm{K}}$ from $\{\land, \lor, \to_{\mathrm{L}}\}$, and $\to_{\mathrm{L}}$ from $\{\neg, \land, \lor, \to_{\mathrm{K}}\}$ (both without and with truth constants $0, \tfrac{1}{2}, 1$).

Every undefinability theorem is proved both on the minimal two-variable (or single-variable) alphabet used in the paper's diagram constructions and over an arbitrary variable type `V` with distinct variables `p ≠ q` (or `p` for unary targets).

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2208_04422.lean` | Re-exports all five formalization modules |
| Section 2 (Classical Propositional Logic) | `Papers/arxiv_2208_04422/Classical.lean` | `PropFormula₁`, `SemEquiv₁`, `classicalFamilyX`, `mem_classicalFamilyX_imp`, `not_semEquiv₁_and_of_usesOnlyOrImp` |
| Section 3 (Temporal Logic) | `Papers/arxiv_2208_04422/Temporal.lean` | `TemporalFormula`, `TemporalSatisfies`, `TemporalSemEquiv`, `temporalFamily8`, `not_temporalSemEquiv_untilOp_of_onlyNegOrF`, `not_temporalSemEquiv_weakUntil_of_onlyNegOrF`, `alphaSet`, `betaSet`, `not_temporalSemEquiv_eventually_of_onlyNegOrX` |
| Section 4 (Intuitionistic Logic) | `Papers/arxiv_2208_04422/Intuitionistic.lean` | `IntForces`, `intTruthSet`, `IntSemEquiv`, `FiveWorld`, `ThreeWorld`, `not_intSemEquiv_imp_of_usesNoImp`, `not_intSemEquiv_neg_of_usesNoNeg`, `not_intSemEquiv_or_of_usesNoOr`, `not_intSemEquiv_and_of_usesNoAnd` |
| Section 5.1 & Positive Equivalences | `Papers/arxiv_2208_04422/ThreeValued.lean` | `TriVal`, `PropFormula₃`, `fuzzyTruthSet`, `SemEquiv₃`, `not_semEquiv₃_neg_of_usesNoNeg`, `semEquiv₃_and_neg_limp`, `semEquiv₃_or_limp_limp`, `semEquiv₃_kimp_limp_neg_limp` |
| Subsections 5.2–5.6 (3-Valued Undefinability) | `Papers/arxiv_2208_04422/ThreeValuedAlgebra.lean` | `diagramA`–`diagramR`, `familyS`, `fuzzyKimp_mem_familyS`, `not_semEquiv₃_*_of_usesOnlyKimp`, `PreservesRel`, `not_semEquiv₃_and_of_usesOnlyOrKimpLimp`, `not_semEquiv₃_or_of_usesOnlyAndKimp`, `not_semEquiv₃_kimp_of_usesOnlyAndOrLimp`, `not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp`, `not_semEquiv₃Const_limp_of_usesOnlyNegAndOrKimp` |
