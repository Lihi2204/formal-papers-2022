# Formalization of `arXiv:2203.16693`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Marco Castelli, *A characterization of finite simple set-theoretic
solutions of the Yang-Baxter equation* (`arXiv:2203.16693`, DOI `10.1090/proc/16329`,
*Proceedings of the American Mathematical Society*, 2023).

## Source & Attribution

- **Title**: *A characterization of finite simple set-theoretic solutions of the Yang-Baxter equation*
- **Author(s)**: Marco Castelli
- **Copyright**: Copyright © 2023 Marco Castelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16693 (`arXiv:2203.16693v1`); DOI: https://doi.org/10.1090/proc/16329; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, concrete example (`B_{8,27}`,
`B_{24,94}`, `B_{48,1532}`, `B_{32,24526}`, `B_{81,705}`), and concluding remark of
`main.tex` is formalized and proved with zero `sorry`s.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2203_16693`)

- `Papers/arxiv_2203_16693.lean`: Umbrella export for all paper modules.
- `Papers/arxiv_2203_16693/Basic.lean`: Section 1 (`Basic results`, `main.tex:127-280`) —
  Rump's correspondence (`corrisp`), simplicity properties (`indirr`), associated permutation group
  left brace (`esbrace`), $\lambda$-action (`action`), cycle set of a left brace, socle
  triviality (`soczero`), socle quotient isomorphism (`isosocle`), transitive cycle base
  embedding (`injtrans`), Rump's ideal–congruence correspondence (`prelicong`), and reusable
  finite-example verification lemmas.
- `Papers/arxiv_2203_16693/MainTheorems.lean`: Section 2 (`Simple solutions and left braces`,
  `main.tex:284-365`) — Lemma `prelcar` (`permGroupBraceEquivOfTransitiveCycleBase`),
  Lemma `preid` (`unique_minimal_ideal_and_quotient_of_simple_not_prime`),
  Theorem `bracestransi` (`isSimple_transitiveCycleBase_tfae`),
  Corollary `corcedo` (`isSimple_of_simple_nontrivial_leftBrace`), and the main characterization
  corollary (`isSimple_of_card_two`, `isSimple_cycleSet_characterization_tfae`).
- `Papers/arxiv_2203_16693/ExamplesSmall.lean`: Section 3 Examples 1–3 (`B_{8,27}`, `B_{24,94}`,
  `B_{48,1532}`, `main.tex:375-474`).
- `Papers/arxiv_2203_16693/ExamplesLarge.lean`: Section 3 Examples 4–5 (`B_{32,24526}`,
  `B_{81,705}`, `main.tex:476-614`) and the concluding remark (`main.tex:616-618`) proving that
  Examples 3 and 5 lie outside all three Cedó–Okniński families.

### Shared Library Modules Added in `PaperLib/`

- `PaperLib/Algebra/LeftBrace/CycleSetBrace.lean`: Holomorph construction of left braces and
  the canonical structure left brace $G(X)$ of a non-degenerate cycle set with its universal
  property.
- `PaperLib/Algebra/LeftBrace/PermGroupBrace.lean`: Associated permutation group left brace
  $\mathcal{G}(X)$, socle triviality for irretractable cycle sets, and $A/\mathrm{Soc}(A) \cong
  \mathcal{G}(A)$.
- `PaperLib/Algebra/LeftBrace/CycleBase.lean`: $\lambda$-invariant subsets, cycle bases and
  transitive cycle bases, Rump's ideal–congruence correspondence, minimal ideals, and embedding
  of indecomposable irretractable cycle sets into $\mathcal{G}(X)$.
- `PaperLib/Algebra/LeftBrace/PrimeCycleSet.lean`: Indecomposability and irretractability of
  finite simple cycle sets and the Etingof–Schedler–Soloviev classification of prime-size
  indecomposable non-degenerate cycle sets.

## Formalization Notes

None.
