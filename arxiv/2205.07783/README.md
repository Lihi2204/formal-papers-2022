# Strong Equivalence of Logic Programs with Counting (`arXiv:2205.07783`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vladimir Lifschitz, *"Strong Equivalence of Logic Programs with Counting"* (`arXiv:2205.07783`). All definitions, Lemmas 1--5, Theorems 1--3, and the motivating strong-equivalence and separation examples from Sections 1 and 9 are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Strong Equivalence of Logic Programs with Counting*
- **Author(s)**: Vladimir Lifschitz
- **Copyright**: Copyright © 2022 Vladimir Lifschitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07783 (`arXiv:2205.07783v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper extends the first-order translation $\tau^*$ of mini-`gringo` logic programs into a two-sorted first-order language with arithmetic ($\mathrm{HTA}$) to **mini-`gringo` with counting** (`MGC`), where rule bodies may contain `#count` aggregate atoms over pure rules. By introducing counting predicate constants $\mathit{Atleast}^{\mathbf{X};\mathbf{V}}_F$ and $\mathit{Atmost}^{\mathbf{X};\mathbf{V}}_F$ together with their explicit first-order definitions $\mathit{Defs}$ (signature $\sigma_1$), the paper establishes:

1. Equivalence in $\mathrm{HT}^\infty + \mathit{gr}(\mathit{Defs})$ between the grounded first-order translation $\mathit{gr}(\tau^*(R))$ and the infinitary propositional semantics $\tau(R)$ of every pure rule $R$ (Theorem 1).
2. Exact characterization of strong equivalence of `MGC` programs via equivalence of $\mathit{gr}(\tau^*(\Pi_1))$ and $\mathit{gr}(\tau^*(\Pi_2))$ in $\mathrm{HT}^\infty + \mathit{gr}(\mathit{Defs})$ (Theorem 2), proved via conservativity of $\mathrm{HT}^\infty + \mathit{gr}(\mathit{Defs})$ over $\mathrm{HT}^\infty$ (Lemma 4).
3. Soundness of finitary first-order equivalence proofs in $\mathrm{HTA} + \mathit{Defs}$ for strong equivalence of `MGC` programs (Theorem 3), proved via grounding soundness of $\mathrm{HTA} + \mathit{Defs}$ into $\mathrm{HT}^\infty + \mathit{gr}(\mathit{Defs})$ (Lemma 5).

Every background result cited in the paper—including soundness and completeness of $\mathrm{HT}^\infty$, Harrison et al.'s (2017) characterization of strong equivalence of infinitary propositional formulas via $\mathrm{HT}^\infty$, and Lifschitz et al.'s (2019) Propositions 1--2 on `val_t(u)` and $\tau^B$—is proved directly from scratch inside this package under standard Lean axioms.

## Module Structure

All declarations live in `namespace Papers.arxiv_2205_07783` and are re-exported by `Papers/arxiv_2205_07783.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2205_07783.InfinitaryHT` | Infinitary propositional formulas `InfFormula`, classical/HT satisfaction, stable models, deductive system `ProvableHTInf` ($\mathrm{HT}^\infty$), soundness & completeness (`provableHTInf_iff_htValid`), and strong equivalence characterization (`stronglyEquivFormula_iff_equivHTInf`). |
| `Papers.arxiv_2205_07783.SyntaxSemantics` | Precomputed terms & orders (`PrecomputedOrder`, `gringoOrder`), mini-`gringo` terms & multi-valued evaluation `Term.values`, aggregate elements/atoms, pure rules (`PureRule`), `MGCProgram`, infinitary semantics `tauProgram` ($\tau$), and `StronglyEquivProgram`. |
| `Papers.arxiv_2205_07783.TargetLanguage` | Two-sorted signatures $\sigma_0$ (`Formula₀`) and $\sigma_1$ (`Formula₁`) with `AggPredIndex`, capture-avoiding substitutions, and grounding translations `gr₀` and `gr₁`. |
| `Papers.arxiv_2205_07783.Translation` | Value formulas `valFormula` / `valTupleFormula`, basic body translation `tauB` / `tauBList` ($\tau^B$), variable-containment lemmas, and HT-satisfaction characterizations. |
| `Papers.arxiv_2205_07783.CountingDefs` | Counting formulas `atleastFormula₀` ($\exists_{\ge r}$) and `atmostFormula₀` ($\exists_{\le r}$), explicit definitions `Defs` / `grDefs`, and the $\sigma_1$-translation `tauStarRule` / `tauStarProgram` ($\tau^*$). |
| `Papers.arxiv_2205_07783.HTA` | Two-sorted deductive system `ProvableHTA` ($\mathrm{HTA}$), `EquivHTA`, derived equality/quantifier rules, and **Lemma 5** (`lemma_gr`). |
| `Papers.arxiv_2205_07783.MainTheorems` | **Lemmas 1--4** (`lemma_prop1`, `lemma_prop2`, `lemma_newlemma`, `lemma_conserv`) and **Theorems 1--3** (`theorem_thm1`, `theorem_thm2`, `theorem_thm3`). |
| `Papers.arxiv_2205_07783.Examples` | Motivating examples `(g1)`, `(g3)`, `(g3a)`, `(g2)`, `(bad)` from Sections 1 and 9: direct `HTA + Defs` derivations, strong equivalence via Theorem 3, stable-model separation of `(g2)` from `(g3)`/`(g3a)`, and non-vacuity witnesses. |

## Formalized Results

| Paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2205_07783.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`\label{thm1}`, L743--746) | `theorem_thm1`, `equivHTInf_tauStarProgram` | `MainTheorems` |
| Theorem 2 (`\label{thm2}`, L755--762) | `theorem_thm2` | `MainTheorems` |
| Theorem 3 (`\label{thm3}`, L774--779) | `theorem_thm3` | `MainTheorems` |
| Lemma 1 (`\label{prop1}`, L821--826) | `lemma_prop1`, `lemma_prop1_single` | `MainTheorems` |
| Lemma 2 (`\label{prop2}`, L836--839) | `lemma_prop2` | `MainTheorems` |
| Lemma 3 (`\label{newlemma}`, L841--859) | `lemma_newlemma` | `MainTheorems` |
| Lemma 4 (`\label{conserv}`, L1045--1048) | `lemma_conserv` | `MainTheorems` |
| Lemma 5 (`\label{lemma-gr}`, L1094--1097) | `lemma_gr` | `HTA` |
| Section 1 & 9 Examples `(g1)` $\equiv_s$ `(g3)` $\equiv_s$ `(g3a)` (L113--123, L781--813) | `equivHTA_g1_g3`, `equivHTA_g3_g3a`, `stronglyEquiv_g1_g3`, `stronglyEquiv_g3_g3a`, `stronglyEquiv_g1_g3a` | `Examples` |
| Section 1 Separation `(g2)` $\not\equiv_s$ `(g3a)`, `(g3)` via `(bad)` (L125--135) | `stableModel_g3a_bad`, `no_stableModel_g2_bad`, `not_stronglyEquiv_g2_g3a`, `not_stronglyEquiv_g2_g3` | `Examples` |
