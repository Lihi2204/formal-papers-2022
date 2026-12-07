# Central Products and the Chermak–Delgado Lattice (`arXiv:2206.12758v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of every compiled mathematical theorem,
proposition, lemma, corollary, and concrete witness appearing before `\end{document}` in
William Cocke and Ryan McCulloch, *Central Products and the Chermak–Delgado Lattice*
(`updates.tex`). All results are proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Formalization Notes

Source: William Cocke and Ryan McCulloch, *Central Products and the Chermak–Delgado Lattice*
(`arXiv:2206.12758v3`, *Journal of Pure and Applied Algebra* 2024, DOI
<https://doi.org/10.1016/j.jpaa.2024.107769>; compiled `updates.tex`).

### Minor Formalization Notes (Non-Formalization notes)

All compiled theorem, proposition, lemma, and corollary statements in `updates.tex` are true as
stated under the paper's standing assumptions. Two minor proof-exposition details worth noting when
reading the Lean proofs are:

1. **Intermediate inclusion in Lemma (, `updates.tex:252`)**:
   In the proof of , the text writes
   $x = h_2^{-1} h_1 = k_2 k_1^{-1} \in H_1 \cap K_1 \le A \cap B$, whereas $h_2^{-1} h_1 \in A$
   and $k_2 k_1^{-1} \in B$ give $x \in A \cap B$ directly (elements $h_2^{-1} h_1$ need not lie in
   $H_1 \cap K_1$ in general, since $h_2 \in H_2$ may fall outside $H_1$). The statement of
    itself is completely valid (and in fact holds without requiring $G = AB$ or
   $A \cap B \le H_1, K_1$ for the inclusion claim). See
   `Papers.arxiv_2206_12758.le_and_le_of_mul_subset_of_inf_le` and
   `Papers.arxiv_2206_12758.eq_and_eq_of_mul_eq_of_inf_le` in
   `Papers/arxiv_2206_12758/CentralProductMeasure.lean`.
2. **Height-2 quasi-antichain witness (, `updates.tex:312–316`)**:
   For , the paper cites Brewster, Haugland, and Wilcox
   (`Prop. 10` of `[Bre_14_2]`), which uses a direct construction of a height-2 Chermak–Delgado
   lattice having both abelian and nonabelian height-1 elements. In
   `Papers/arxiv_2206_12758/QuasiAntichain.lean`, we construct this witness directly from an
   explicit $64$-element height-$1$ base factor $H$ on $\mathbb{F}_2^3 \times \mathbb{F}_2^3$ and
   its $512$-element central product $H * H$ (`Papers.arxiv_2206_12758.QuasiAntichainProduct`).

## Source & Attribution

- **Title**: *Central Products and the Chermak–Delgado Lattice*
- **Authors**: William Cocke, Ryan McCulloch
- **Copyright Notice**: Copyright © 2022–2024 William Cocke and Ryan McCulloch (retained under the
  Creative Commons Attribution 4.0 International License)
- **Source Preprint & Publication**: `arXiv:2206.12758v3`
  (<https://arxiv.org/abs/2206.12758>); published in *Journal of Pure and Applied Algebra*
  (2024-12-01), DOI <https://doi.org/10.1016/j.jpaa.2024.107769>
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation files
  (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the
  source preprint and published article.
- **Non-Endorsement**: No endorsement of this formalization or its authors/maintainers by William
  Cocke, Ryan McCulloch, or the *Journal of Pure and Applied Algebra* is expressed or implied.

## Scope

- **Compiled Scope**: Covers every theorem, proposition, lemma, corollary, and explicit witness in
  the compiled LaTeX body of `updates.tex` (lines 48–450). The
  `%`-commented draft blocks at lines 213–233 and 445–446 are excluded as uncompiled source
  comments.
- **Umbrella Entrypoint**: `Papers/arxiv_2206_12758.lean` (module `Papers.arxiv_2206_12758`).

## Module Map & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2206_12758`.

| Module | Source Section / Labels (`updates.tex`) | Key Declarations (`Papers.arxiv_2206_12758.*`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2206_12758.CentralProductMeasure` | Sections 1–2: `thm:central_product`, unlabeled Corollary 1, `prop: almost`, `lem: iss`, `lem: an1`, `lem: an2`, `prop: direct`, `prop: nonproper`, `lem: prod`, `lem: pi_is_subgroup`, `lem: pi`, `cor: G_in_CD` | `IsCentralProduct.chermakDelgadoMax_eq`, `IsCentralProduct.chermakDelgadoMin_eq`, `IsCentralProduct.isChermakDelgado_sup_map`, `IsCentralProduct.maxChermakDelgadoMeasure_eq_div`, `chermakDelgadoMeasure_subgroupOf_div_le`, `isChermakDelgado_sup_and_inf_of_mul_centralizer`, `IsCentralProduct.isChermakDelgado_iff_of_disjoint`, `centralProductProjLeft`, `centralProductProjRight`, `isChermakDelgado_iff_of_mul_center_eq_univ`, `IsCentralProduct.top_isChermakDelgado_iff` |
| `Papers.arxiv_2206_12758.HeightAndAtoms` | Sections 1–2: `thm: levels`, `prop: small_CD_lattice`, unlabeled atom/coatom lemmas, `lem: abel_atoms`, `prop: heights_2_3`, height-4 witness $Q_8 * Q_8$ | `IsCentralProduct.height_sup_eq_add`, `IsCentralProduct.height_top_eq_add`, `IsCentralProduct.coheight_sup_eq_add`, `not_exists_isProperCentralProduct_of_chermakDelgado_eq_pair`, `isProperCentralProduct_centralizer_of_nonabelian_atom`, `isMulCommutative_of_isAtom_of_not_exists_isProperCentralProduct`, `centralizer_eq_map_center_or_isProperCentralProduct_of_isCoatom`, `not_exists_isProperCentralProduct_iff_isAtom_comm_of_height_two_or_three`, `QuaternionCentralProduct`, `height_top_quaternionCentralProduct`, `card_eq_four_and_isMulCommutative_of_isAtom_quaternionCentralProduct` |
| `Papers.arxiv_2206_12758.QuasiAntichain` | Section 2: `prop: antichain`, `prop: bad_antichain` | `QuasiAntichainBase`, `QuasiAntichainProduct`, `exists_chermakDelgado_height_two_abelian_and_nonabelian_atoms`, `properCentralProductCDGenerators`, `exists_isProperCentralProduct_latticeClosure_ne_chermakDelgado` |
| `Papers.arxiv_2206_12758.Intervals` | Section 3: interval notation, $Q_8$ interval remark, `lem: interval_of_product`, `cor: subgroups_in_CD`, $A_4$ remark, `cor: full_transitive` | `chermakDelgadoIcc`, `chermakDelgadoSet`, `natCard_chermakDelgadoIcc_center_top_quaternionGroup_two`, `chermakDelgadoSet_sup_centralizer`, `chermakDelgadoSet_of_isChermakDelgado`, `IsChermakDelgado.top_isChermakDelgado`, `not_isChermakDelgado_of_mulEquiv_alternatingGroup_fin_four`, `chermakDelgadoSet_eq_Icc_of_full`, `chermakDelgado_subgroup_eq_Icc_of_full` |

### Reusable Background Modules

General foundational machinery factored out alongside the paper formalization lives in:
- `PaperLib.GroupTheory.Subgroup.CentralProduct`: internal and proper central products of
  subgroups (`Subgroup.IsCentralProduct`, `Subgroup.IsProperCentralProduct`) and bridges to
  `Group.CentralProduct` and direct products.
- `PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight`: equality in the Chermak–Delgado
  supermodular inequality, direct-product decomposition (`ChermakDelgado.prodOrderIso`),
  height/coheight duality in modular Chermak–Delgado lattices, and concrete $Q_8$ and $A_4$
  computations.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build \
  'Papers.arxiv_2206_12758.CentralProductMeasure' \
  'Papers.arxiv_2206_12758.HeightAndAtoms' \
  'Papers.arxiv_2206_12758.Intervals' \
  'Papers.arxiv_2206_12758.QuasiAntichain'
lake exe axioms --module 'Papers.arxiv_2206_12758'
```
