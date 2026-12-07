# Formalization of *Towards a Coq formalization of a quantified modal logic* (`arXiv:2206.03358v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards a Coq formalization of a quantified modal logic*
- **Author(s)**: Ana de Almeida Borges
- **Copyright**: Copyright © 2022 Ana de Almeida Borges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03358 (`arXiv:2206.03358v2`); Proceedings of the 4th Workshop on Automated Reasoning in Quantified Non-Classical Logics (ARQNL 2022): 13-27 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete Lean 4 formalization of Ana de Almeida Borges's paper *Towards a Coq formalization of a quantified modal logic* (`arXiv:2206.03358v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or external assumptions. All declarations reside under `namespace Papers.arxiv_2206_03358`.

In addition to all definitions, lemmas, and proofs developed in Sections 2–5 of the paper (strictly positive quantified syntax with decidable capture-freeness, the deeply embedded $\mathsf{QRC}_1$ calculus, syntactic modal-depth irreflexivity, finite varying-domain Kripke frames and models with total compatibility maps, type-hierarchy coercions, constant-replacement world restriction, and Kripke soundness), this formalization also proves the cited finite constant-domain irreflexive Kripke completeness theorem (`Theorem 4.5`) and constructs an executable Boolean decision procedure (`decideQRC1`, `Decidable (QRC1Proof φ ψ)`) witnessing the decidability of $\mathsf{QRC}_1$ discussed in Section 4.

## Section-to-Module Mapping

| Paper section | Mathematical content | Lean 4 module |
|:--- |:--- |:--- |
| Section 2 (`sec:language`) | Variable names, finite relational signatures, terms, strictly positive quantified modal formulas, `DecidableEq` and `Countable` instances, free/bound variables, unguarded substitution `sub`, decidable capture-freeness `FreeFor`, and binder-capture benchmarks | `Papers/arxiv_2206_03358/Syntax.lean` |
| Section 3 (`sec:QRC1`) | Deeply embedded $\mathsf{QRC}_1$ calculus (`QRC1Proof`, Definition 3.1), derived theorems and rules (Lemma 3.2), syntactic irreflexivity (`QRC1Proof.diam_irreflexive`), mutual derivability (`QRC1Equiv`), and fresh-bound-variable renaming (`Formula.cleanBound`) | `Papers/arxiv_2206_03358/ProofSystem.lean` |
| Section 4 (`sec:semantics`, `sec:coercions`) & Section 5.1 (`sec:Xeq`) | Finite varying-domain Kripke frames and models (`RawFrame`, `Frame`, `RawModel`, `Model`, Definitions 4.1–4.2), constant-domain and irreflexive predicates, commuting coercion diamond (Figure 1, Eq. (1)), assignments, $\Gamma$-alternative (`Xaltern`) and $\Gamma$-equivalent (`Xeq`, Definition 5.3) relations, Tarskian satisfaction (`Satisfies`, Definition 4.3), free-variable agreement (Lemmas 5.1 & 5.4), and semantic substitution (Lemma 5.2) | `Papers/arxiv_2206_03358/Semantics.lean` |
| Section 4 (Theorem 4.4) & Section 5.2 (`sec:ConstE`) | Constant-interpretation replacement (`replaceInterp`, `replaceConst`, Definition 5.5), reachable satisfaction equivalence (`sat_replace`), world restriction (`restrictReplace`), restricted replacement equivalence (`sat_restrict_replace`, Lemma 5.6), modal soundness (`QRC1Proof.soundness`, Theorem 4.4), and varying-domain unprovability benchmarks | `Papers/arxiv_2206_03358/Soundness.lean` |
| Section 4 (Theorem 4.5) | Explicit finite domain and world bounds (`domBound`, `worldBound`), canonical bounded strict-prefix tree countermodel, and completeness for finite, constant-domain, irreflexive adequate Kripke models (`QRC1Proof.completeness_constant_domain`) | `Papers/arxiv_2206_03358/Completeness.lean` |
| Section 4 (Decidability) | Four-way Kripke adequacy equivalence (`QRC1Proof.tfae_kripke_completeness`) and executable Boolean decision procedure (`decideQRC1`, `decideQRC1_eq_true_iff`, `instDecidableQRC1Proof`) | `Papers/arxiv_2206_03358/Decidability.lean` |
| Umbrella | Public re-export of all paper modules | `Papers/arxiv_2206_03358.lean` |
