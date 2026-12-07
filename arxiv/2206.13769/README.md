# A Tensor-Cube Version of the Saxl Conjecture (`arXiv:2206.13769`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A Tensor-Cube Version of the Saxl Conjecture"* by Nate Harman and
Christopher Ryba (`arXiv:2206.13769v2`, 2022; later published in *Algebraic Combinatorics*, 2023,
DOI `10.5802/alco.267`).

## Source & Attribution

- **Title**: *A Tensor-Cube Version of the Saxl Conjecture*
- **Author(s)**: Nate Harman, Christopher Ryba
- **Copyright**: Copyright © 2022 Nate Harman, Christopher Ryba (arXiv:2206.13769v2 preprint, 2022; published in *Algebraic Combinatorics*, 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13769v2 (`arXiv:2206.13769v2`, 2022); published version in *Algebraic Combinatorics* (2023), DOI: https://doi.org/10.5802/alco.267
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $n \ge 0$ be an integer and let $\rho_n = (n, n - 1, \ldots, 1)$ be the staircase partition of
$N = \binom{n+1}{2}$. While Saxl's 2012 conjecture predicts that every ordinary irreducible
representation $S^\lambda$ of the symmetric group $S_N$ appears in the tensor square
$S^{\rho_n} \otimes S^{\rho_n}$, Harman and Ryba give two independent proofs that every ordinary
irreducible representation of $S_N$ appears as a subrepresentation of the tensor cube
$(S^{\rho_n})^{\otimes 3}$:

1. **First Proof (Section 2, Combinatorics)**: Using Luo–Sellke / Ikenmeyer's Kronecker positivity
   theorem for partitions with distinct parts (`M^\mu \hookrightarrow S^\mu \otimes S^\mu`),
   Macdonald's internal-product expansion of $h_\mu * s_\mu$ into products of skew Schur functions
   along nested Young-diagram chains, and the row-deletion chain realizing the part-difference
   partition $C(\mu)$ (`M^{C(\mu)} \hookrightarrow M^\mu \otimes S^\mu`), one obtains
   $S^\lambda \hookrightarrow (S^\mu)^{\otimes 3}$ whenever $\mu$ has distinct parts and
   $\lambda \trianglerighteq C(\mu)$. Specializing to $\mu = \rho_n$ gives $C(\rho_n) = (1^N)$,
   which is dominated by every partition $\lambda \vdash N$.
2. **Second Proof (Section 3, Modular Representation Theory)**: Every $2$-regular partition
   $\lambda \vdash N$ has distinct parts and therefore dominates $\rho_n$, so $S^\lambda$ embeds
   into $S^{\rho_n} \otimes S^{\rho_n}$ in characteristic zero and every $2$-modular simple module
   $D^\lambda$ occurs as a composition factor of any mod-$2$ reduction of
   $S^{\rho_n} \otimes S^{\rho_n}$. Because $\rho_n$ is a $2$-core, $S_k^{\rho_n}$ is both simple
   and projective in characteristic $2$; tensoring with a third copy of $S_k^{\rho_n}$ splits all
   extensions and realizes $D^\lambda \otimes S_k^{\rho_n}$ — hence every projective
   indecomposable $k[S_N]$-module (establishing the tensor-cube version of the Bessenrodt–Bowman–Sutton
   $2$-modular strengthened Saxl conjecture) — as a direct summand of $(S_k^{\rho_n})^{\otimes 3}$.
   Lifting projective direct summands over the ring of Witt vectors $\mathcal{O} = W(k)$ to
   $K = \mathrm{Frac}(W(k))$ and descending Hom-space positivity to $\mathbb{Q}$ yields Theorem 1
   over $\mathbb{Q}$, $\mathbb{C}$, and every field of characteristic zero.

Every definition, lemma, theorem, corollary, example, and remark of `arXiv:2206.13769v2` — together
with all cited textbook and literature prerequisites (Luo–Sellke Appendix B / Ikenmeyer, Macdonald
Section I.7 Example 23(c), Serre Chapters 14–15, and James Chapter 6) — is formalized inside
`namespace Papers.arxiv_2206_13769` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `megatheorem` axioms and zero conditional hypotheses. See
`## Formalization Notes` below for routine formalization conventions.

## Section-to-Module Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2206_13769` and are re-exported
by `Papers/arxiv_2206_13769.lean`:

| Paper item (`main.tex`) | Paper module & declarations | Supporting `PaperLib` modules |
|:--- |:--- |:--- |
| Abstract & Section 1: staircase partition $\rho_n$ | `Papers/arxiv_2206_13769/Combinatorics.lean`: `staircasePartition`, `staircasePartition_parts`, `staircasePartition_parts_nodup`, `rowLen_ofPartition_staircasePartition`, `colLen_ofPartition_staircasePartition`, `staircasePartition_isTwoCore` | `PaperLib/Combinatorics/Young/CorePartition.lean` |
| Section 1, Theorem 1 (First Proof) | `Papers/arxiv_2206_13769/Combinatorics.lean`: `dominates_ones`, `existsUnique_nonempty_iso_spechtModuleBaseChange`, `theorem_main_specht_rat`, `theorem_main_specht_complex`, `theorem_main_specht_charZero`, `theorem_main_combinatorial_rat`, `theorem_main_combinatorial_complex`, `theorem_main_combinatorial_charZero`, `theorem_main_combinatorial_fdRep_charZero`, `theorem_main_combinatorial_finrank_pos` | `PaperLib/Combinatorics/Young/DominanceKostka.lean` |
| Section 2, Lemma 2 (Luo–Sellke / Ikenmeyer) | `Papers/arxiv_2206_13769/Combinatorics.lean`: `lemma_luoSellke_kronecker_pos`, `lemma_luoSellke_rat`, `lemma_luoSellke_charZero`, `lemma_luoSellke_complex`, `lemma_luoSellke_fdRep_charZero`, `exists_injective_permutationModule_tprod_specht_rat`, `exists_injective_permutationModule_tprod_specht_charZero`, `exists_injective_permutationModule_tprod_specht_complex` | `PaperLib/RepresentationTheory/SymmetricGroup/DistinctPartKronecker.lean` |
| Section 2, Definition 3 ($C(\mu)$) | `Papers/arxiv_2206_13769/Combinatorics.lean`: `partDiffPartition`, `partDiffPartition_parts`, `count_partDiffPartition_parts`, `hsymmPart_partDiffPartition` | — |
| Section 2, Example 4 (staircase $\rho_n$) | `Papers/arxiv_2206_13769/Combinatorics.lean`: `partDiffPartition_staircasePartition` | — |
| Section 2, Theorem 5 & $\mu = (10, 6, 4, 1)$ example | `Papers/arxiv_2206_13769/Combinatorics.lean`: `examplePartition21`, `partDiffPartition_examplePartition21_parts`, `shiftedDiagram`, `shiftedChain`, `isDiagramChain_shiftedChain`, `interlacedBy_shiftedChain_succ`, `chainSkewSchurPoly_shiftedChain`, `theorem_tensor_summand_finrank_le`, `theorem_tensor_summand_rat`, `theorem_tensor_summand_charZero`, `theorem_tensor_summand_complex`, `theorem_tensor_summand_fdRep_charZero` | `PaperLib/RepresentationTheory/Symmetric/InternalProduct.lean` |
| Section 2, Corollary 6 | `Papers/arxiv_2206_13769/Combinatorics.lean`: `corollary_general_constituents_rat`, `corollary_general_constituents_charZero`, `corollary_general_constituents_complex`, `corollary_general_constituents_finrank_pos`, `corollary_general_constituents_fdRep_charZero` | `PaperLib/RepresentationTheory/Symmetric/InternalProduct.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/DistinctPartKronecker.lean` |
| Section 3, Lemma 7 (Serre Ch. 14–15) | `Papers/arxiv_2206_13769/Modular.lean`: `lemma_projectives_one_equiv_simpleClasses`, `lemma_projectives_one_equiv_simpleFDRepClasses`, `lemma_projectives_one_card_simpleClasses`, `lemma_projectives_one_card_simpleFDRepClasses`, `lemma_projectives_one_card_pRegularConjClasses`, `lemma_projectives_one_counts`, `lemma_projectives_one_unique_pim_quotient`, `lemma_projectives_two_tensor_left`, `lemma_projectives_two_tensor_right`, `lemma_projectives_two_exists_simple_retract_left`, `lemma_projectives_two_exists_simple_retract_right`, `lemma_projectives_two_retract_of_subquotient`, `lemma_projectives_two_retract_of_jordanHolderMultiplicity_pos`, `wittVectorResidue_surjective`, `wittVectorResidue_ker`, `lemma_projectives_three_module_lift`, `lemma_projectives_three_fdRep_lift`, `lemma_projectives_three_indecomposable_iff`, `lemma_projectives_three_lift_split`, `lemma_projectives_three_lift_generic_split`, `lemma_projectives_four_module`, `lemma_projectives_four_fdRep` | `PaperLib/RepresentationTheory/Modular/BrauerSimpleCount.lean`, `PaperLib/RepresentationTheory/Modular/WittProjectiveLift.lean` |
| Section 3, Lemma 8 (James Ch. 6) | `Papers/arxiv_2206_13769/Modular.lean`: `lemma_symmodular_one_equiv_simpleClasses`, `lemma_symmodular_one_equiv_simpleFDRepClasses`, `lemma_symmodular_one_existsUnique`, `lemma_symmodular_one_existsUnique_module`, `lemma_symmodular_two_spechtModule`, `lemma_symmodular_two_lattice_baseChange`, `lemma_symmodular_two_lattice_quotient`, `lemma_symmodular_three_spechtModule_fdRep`, `lemma_symmodular_three_spechtModule_module`, `lemma_symmodular_three_lattice_baseChange`, `lemma_symmodular_three_lattice_quotient`, `lemma_symmodular_three_lattice_wittVector` | `PaperLib/RepresentationTheory/SymmetricGroup/IntegralSpecht.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/ModularSimple.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/CoreSpecht.lean` |
| Section 3, Second Proof of Theorem 1 | `Papers/arxiv_2206_13769/Modular.lean`: `dominates_staircasePartition_of_isPRegular_two`, `modularSpechtSimple`, `jordanHolderMultiplicity_pos_reduction_staircase_square`, `jordanHolderMultiplicity_pos_quotient_staircase_square`, `jordanHolderMultiplicity_pos_specht_staircase_square`, `exists_retract_spechtHead_tensor_staircase_cube`, `staircaseCubeRep`, `projective_wittVector_staircase_cube_lattice`, `theorem_main_modular_wittFrac`, `theorem_main_modular_specht_wittFrac`, `theorem_main_modular_specht_rat`, `theorem_main_modular_specht_complex`, `theorem_main_modular_specht_charZero`, `theorem_main_modular_rat`, `theorem_main_modular_complex`, `theorem_main_modular_charZero`, `theorem_main_modular_fdRep_charZero`, `theorem_main_modular_finrank_pos` | `PaperLib/RepresentationTheory/Modular/BrauerSimpleCount.lean`, `PaperLib/RepresentationTheory/Modular/WittProjectiveLift.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/ModularSimple.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/CoreSpecht.lean` |
| Section 3, Remark ($2$-modular strengthened Saxl tensor cube) | `Papers/arxiv_2206_13769/Modular.lean`: `remark_two_modular_saxl_cube` | `PaperLib/RepresentationTheory/Modular/BrauerSimpleCount.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/ModularSimple.lean`, `PaperLib/RepresentationTheory/SymmetricGroup/CoreSpecht.lean` |

## Formalization Notes

- **Lemma 7(2) nonzero convention**: In the second clause of Lemma 7(2), `lemma_projectives_two_exists_simple_retract_left` and `lemma_projectives_two_exists_simple_retract_right` make explicit the standard tacit nonzero assumption `[Nontrivial P]` on the fixed projective representation $P$ (if $P = 0$, then $P \otimes X = 0$ cannot contain a nonzero projective indecomposable summand).
- **Inclusion of $n = 0$**: The formalized statements of Theorem 1 and the staircase-partition lemmas hold for all $n : \mathbb{N}$ (including the degenerate case $n = 0$, $N = 0$), slightly generalizing the paper's $n > 0$ convention.
