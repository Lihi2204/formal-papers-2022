# Formalization of *The directed plump ordering* (`arXiv:2202.07329v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The directed plump ordering*
- **Author(s)**: Daniel Gratzer, Michael Shulman, Jonathan Sterling
- **Copyright**: Copyright © 2022 Daniel Gratzer, Michael Shulman, Jonathan Sterling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07329 (`arXiv:2202.07329v2`); arXiv cs.LO / math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`PaperLib.Order.WellFounded.ListDomination`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/WellFounded/ListDomination.lean)
  (**Section 2**): Buchholz–Nipkow elementwise list domination relation `List.DomLT`, its
  finite-index map characterization `List.domLT_iff_exists_fun`, permutation invariance
  (`List.DomLT.perm_left`, `List.DomLT.perm_right`, `List.Acc.domLT_perm`), cons splitting
  (`List.DomLT.split_cons`), inductive cons accessibility (`List.acc_domLT_cons_of_forall`,
  `List.acc_domLT_cons`), and well-foundedness `List.wellFounded_domLT`.
- [`Papers.arxiv_2202_07329.ContainerCoproduct`](Papers/arxiv_2202_07329/ContainerCoproduct.lean)
  (**Section 1**): containers `PFunctor` equipped with shape coproducts `CoprodClosure` (and
  equality specialization `CoprodClosure.ofEq`), binary and non-empty finite joins (`lub`,
  `foldLub`, `foldLubVec`), mutually inductive relations `PlumpLE` ($\le$) and `PlumpLT`
  ($\prec$), reflexivity (`plumpLE_refl`), mutual transitivity and flex (`plumpLE_trans`,
  `plumpLT_trans`, `plumpLT_of_lt_of_le`, `plumpLT_of_le_of_lt`), subrelation inclusion
  (`plumpLE_of_lt`), and universal properties of binary and finite joins (`foldLub_plumpLE_iff`,
  `foldLub_plumpLT_iff`, `foldLubVec_plumpLE_iff`, `foldLubVec_plumpLT_iff`, `lub_plumpLE_iff`,
  `lub_plumpLT`).
- [`Papers.arxiv_2202_07329.WellFoundedness`](Papers/arxiv_2202_07329/WellFoundedness.lean)
  (**Section 3 & Introduction Closure**): accessibility lemma `cov_wf_helper`, well-foundedness
  `plumpLT_wellFounded`, least elements from empty arities (`plumpLE_least_of_empty`), upper bounds
  for arbitrary `P.B a`-families (`plumpLE_bound_family`, `plumpLT_bound_family`), Theorem
  `directed_plump_theorem` (and equality-arity specialization `directed_plump_theorem_of_eq`),
  and the free list-closed container `(List P.A, listBranch P)` (`listPFunctor`, `listBranchEquiv`,
  `listCoprodClosure`, `listBot`, `listPFunctor_bound_orig_family`,
  `listPFunctor_satisfies_directed_plump`) satisfying all requirements of the introduction,
  together with concrete non-vacuity and sharpness witnesses.
- [`Papers.arxiv_2202_07329`](Papers/arxiv_2202_07329/): top-level library import module.

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).

None. Every compiled mathematical definition, lemma, theorem, and construction in
`main.tex` (`arXiv:2202.07329v2`) is formalized faithfully under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
