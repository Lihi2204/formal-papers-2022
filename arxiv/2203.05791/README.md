# Formalization of `arXiv:2203.05791v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A study for recovering the cut-elimination property in cyclic proof systems by restricting the arity of inductive predicates*
- **Author(s)**: Yukihiro Oda, Daisuke Kimura
- **Copyright**: Copyright © 2022 Yukihiro Oda, Daisuke Kimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05791 (`arXiv:2203.05791v2`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, proposition, lemma, theorem, and corollary in `arXiv:2203.05791v2`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture hypotheses.

The paper demonstrates that restricting all inductive and ordinary predicates to unary predicates does **not** recover the cut-elimination property in the cyclic proof systems $\mathsf{C}\mathcal{B}^{\omega}$ and $\mathsf{CLKID}^{\omega}$: specifically, using the unary inductive predicates $\mathrm{TeF}$ and $\mathrm{FsT}$, the sequent $\mathrm{TeF}(s) \vdash \mathrm{FsT}(e)$ is provable (with cuts) in both $\mathsf{C}\mathcal{B}^{\omega}$ and $\mathsf{CLKID}^{\omega}$, yet admits no cut-free proof in either system.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2203_05791` and are re-exported by [`Papers/arxiv-2203.05791.lean`](Papers/arxiv_2203_05791/).

| Module | Contents & Paper Correspondence |
|---|---|
| `Syntax.lean` | First-order language with inductive predicates (`InductiveSignature`, built on `FirstOrder.Language`), atomic/base formulas (`BaseFormula`), productions (`ProductionFor`, `IndDefSet`), finite-set sequents (`Sequent`), unary-predicate restriction (`IsUnaryPredicates`), and the counterexample signature/definitions (`counterexSig`, `counterexIndDefs`, `rootSequent`, `counterexSig_isUnaryPredicates`; §2). |
| `ProofSystem.lean` | Inference rules of $\mathcal{B}^{\omega}$ / $\mathsf{C}\mathcal{B}^{\omega}$ (`RuleApp`, `RuleInstance`), derivation trees (`DerivationTree`), paths, traces (`TraceStep`, `IsInfTrace`), progress points, global trace condition (`SatisfiesGTC`), tree-unfolding (`CBaseOmPreProof.treeUnfolding`), cycle-normality (`CBaseOmPreProof.IsCycleNormal`), and `(CutFree)ProvableCBaseOm` (§3.1–§3.3 & Fig. 1). |
| `CycleNormalization.lean` | Cycle normalization for $\mathsf{C}\mathcal{B}^{\omega}$ pre-proofs and proofs (`cycle_normalization`, `cycle_normalization_proof`; Proposition 16 `prop:cyclenormalization`, §3.3 & Appendix A). |
| `CyclicProofExample.lean` | Explicit 20-node cyclic proof of $\mathrm{TeF}(s) \vdash \mathrm{FsT}(e)$ with two cuts (`counterexProof`, `provable_tef_s_fst_e`; Fig. 2 & Theorem 17 `thm:main` item 1). |
| `TermCongruence.lean` | Cut-free sequent/rule shape characterization (`rem_cut_freeness`; Remark `rem:cut-freeness`), term equivalence $\cong_\Gamma$ and dependency $\sim_\Gamma$ (`TermEquiv`, `TermDep`), indices (`HasIndex`, `rootLikeIndex`), root-like sequents (`IsRootLike`; Defs. `def:equivrel`–`def:invariant`), and congruence/substitution/equality preservation lemmas (`lemma_subst_rel_equiv`, `lemma_subst_rel_deprel`, `lemma_eq_rel_equiv`, `lemma_eq_rel_deprel`, `lemma_strcl`, `lemma_right_asp`, `lemma_left_asp`; §4.2 & Appendix B). |
| `UnfinishedPath.lean` | Switching points (`IsSwitchingPoint`), unfinished paths (`IsUnfinishedFinPath`, `IsUnfinishedInfPath`), root-like invariant (`lemma_invariant_fin`, `lemma_invariant_inf`; Lemma `lemma:invariant`), trace index transitions (`lemma_index`; Lemma `lemma:index`), key switching-point lemma (`lemma_key_lemma`; Lemma `lemma:key_lemma`), and infinite rightmost paths (`lemma_rightmost`; Lemma `lemma:rightmost`; §4.2 & Appendix B). |
| `CLKIDDefs.lean` | Full first-order cyclic proof systems $\mathsf{CLKID}^{\omega}$ (with $(=L)$) and $\mathsf{CLKID}^{\omega}_a$ (with $(=L')$): formulas (`CLKIDFormula`), capture-avoiding substitution, all propositional/quantifier/equality/inductive rules (`CLKIDRuleInstance`), derivation trees, traces, tree-unfolding, and `(CutFree)ProvableCLKID(a)` (§3.1, Fig. 1, §4.3). |
| `CLKIDEqElim.lean` | Cut-free derivability of $(=L)$ in $\mathsf{CLKID}^{\omega}_a$ (`clkid_cutFree_to_clkida_cutFree`; §3.1 & §4.3). |
| `CLKIDBridge.lean` | Lifting $\mathsf{C}\mathcal{B}^{\omega}$ proofs to $\mathsf{CLKID}^{\omega}$ (`cbaseom_to_clkid`, `provable_clkid_tef_s_fst_e`), collapsing cut-free $\mathsf{CLKID}^{\omega}_a$ / $\mathsf{CLKID}^{\omega}$ proofs of atomic sequents to cut-free $\mathsf{C}\mathcal{B}^{\omega}$ proofs (`clkida_cutFree_to_cbaseom_cutFree`, `clkid_cutFree_to_cbaseom_cutFree`), and unconditional cut-free witness theorems (`cutFree_provable_clkid_witness`, `cutFree_provable_clkida_witness`, `provable_clkida_witness`, `cutFree_provable_cbaseom_witness`; §4.3). |
| `MainTheorem.lean` | Theorem 17 (`thm:main`: `not_cutFree_provable_tef_s_fst_e`, `thm_main`), Corollary 30 (`cor:main`: `not_cutFree_provable_clkid_tef_s_fst_e`, `cor_main`), and Corollary 31 (`cor:cut-elimination-and-arity`: `cor_cut_elimination_and_arity`; §4 & §4.3). |

## Formalization Notes

None.

Source paper: Yukihiro Oda, Daisuke Kimura, *A study for recovering the cut-elimination property in cyclic proof systems by restricting the arity of inductive predicates*, `arXiv:2203.05791v2` (https://arxiv.org/abs/2203.05791).
