# Non-commutative Propositional Logic with Short-Circuited Biconditional and NAND

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dalia Papuc and Alban Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND* (`arXiv:2203.09321v1`).

All definitions, lemmas, theorems, duality principles, equational consequences, finite-model
independence proofs, completeness theorems, three-valued extensions, and Conclusions results in
the paper are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Non-commutative propositional logic with short-circuited biconditional and NAND*
- **Author(s)**: Dalia Papuc, Alban Ponse
- **Copyright**: Copyright © 2022 Dalia Papuc, Alban Ponse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09321v1 (`arXiv:2203.09321v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

Root module: `Papers/arxiv_2203_09321.lean` (`namespace Papers.arxiv_2203_09321`).

- `Papers/arxiv_2203_09321/Conditional.lean`: Section 2 ($\mathrm{CP}$, duality, basic forms, free valuation congruence, Theorems 2.9 and 2.11).
- `Papers/arxiv_2203_09321/MemBasicForms.lean`: Section 3 ($\mathrm{CP}_{\mathit{mem}}$, duality, mem-basic forms $\mathrm{MBF}_A$, memorising valuation congruence, Theorems 3.4 and 3.5).
- `Papers/arxiv_2203_09321/MSCL.lean`: Section 4 ($\mathrm{MSCL}$ and $\mathrm{EqMSCL}$, Table 2).
- `Papers/arxiv_2203_09321/NandCalculus.lean`: Section 6 ($\mathrm{EqMSCL}_{\ell\mathrm{N}}$ syntactic derivations `(b1)`–`(b5)`, `(char)`, `(15)`–`(17)`).
- `Papers/arxiv_2203_09321/Nand.lean`: Sections 4 and 6 (Theorem 6.1, completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ and $\mathrm{EqMSCL}$, Table 3 consequences, duality, $\ell\mathrm{NOR}$).
- `Papers/arxiv_2203_09321/BiconditionalCalculus.lean`: Section 5 ($\mathrm{EqMSCL}_{\ell\mathrm{I}}$ syntactic derivations and Theorem 5.2(1)).
- `Papers/arxiv_2203_09321/Biconditional.lean`: Section 5 (Definition 5.1, Theorem 5.2(2)–(3), completeness, Section 5 consequences, Theorem 5.3 duality, dual $\ell\mathrm{XOR}$).
- `Papers/arxiv_2203_09321/ThreeValuedCP.lean`: Section 7 ($\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$, duality, $\mathrm{MBF}_A^{\mathsf{U}}$, and completeness).
- `Papers/arxiv_2203_09321/ThreeValued.lean`: Section 7 ($\mathrm{MSCL}^{\mathsf{U}}$, $\mathrm{EqMSCL}^{\mathsf{U}}$, $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$, Theorem 7.1, Definitions 7.2–7.3, Lemma 7.4, Theorem 7.5, bijection $\mathrm{MBF}_A^{\mathsf{U}} \simeq \mathrm{MF}_A^{\mathsf{U}}$, and completeness).
- `Papers/arxiv_2203_09321/ThreeValuedIff.lean`: Section 7 ($\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ completeness, consequences, and 7-axiom independence) and Section 8 / Conclusions.

## Correspondence with the Paper

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2203_09321` |
| :--- | :--- |
| Section 2, Table 1 ($\mathrm{CP}$) & duality (`L284–318`) | `CPTerm`, `CPProv`, `cp_duality` |
| Definition 2.1 (`def:basic`, `L322`) | `BasicForm`, `IsBasicForm` |
| Example 2.2 (`ex1`, `L354`) | `example_ex1_isBasicForm` |
| Lemma 2.3 (`la:2.5`, `L385`) | `exists_basicForm_cpProv` |
| Definition 2.4 (`def:bf`, `L390`) | `BasicForm.leafSubst`, `bf` |
| Lemma 2.5 (`la:bf`, `L415`) | `isBasicForm_bf`, `bf_toCPTerm`, `bf_of_isBasicForm` |
| Definition 2.6 (`def:freevca`, `L421`) | `FreeValCong` |
| Lemma 2.7 (`la:rephrase`, `L428`) | `freeValCong_refl`, `freeValCong_symm`, `freeValCong_trans`, `freeValCong_cond` |
| Lemma 2.8 (`la:nieuw`, `L436`) | `bf_cp4` |
| Theorem 2.9 (`thm:1a`, `L467`) | `cpProv_iff_freeValCong` |
| Section 2, Eq. `(1)`–`(3)`, duality (`L500–528`) | `MixedTerm`, `CPMixedProv`, `cpMixed_neg_tr`, `cpMixed_neg_neg`, `cpMixed_lor_eq_cond`, `cpMixed_duality` |
| Definition 2.10 (`def:mix`, `L551`) | `bfMixed`, `MixedFreeValCong` |
| Theorem 2.11 (`thm:1ab`, `L569`) | `cpMixedProv_iff_freeValCong` |
| Section 3, $\mathrm{CP}_{\mathit{mem}}$, duality, `(7)`–`(9)` (`L580–622`) | `CPMemProv`, `cpMem_duality`, `cpMem_mem1`, `cpMem_con1`, `cpMem_con2` |
| Definition 3.1 (`def:membf`, `L624`) | `IsMemBasicForm` |
| Definition 3.2 (`def:membfu`, `L646`) & Example (`L682`) | `BasicForm.leftRed`, `BasicForm.rightRed`, `BasicForm.mf`, `mbf`, `example_sec3_mbf` |
| Definition 3.3 (`def:memvc`, `L730`) | `MemValCong` |
| Theorem 3.4 (`thm:membf`, `L738`) | `cpMemProv_iff_memValCong` |
| Theorem 3.5 (`thm:membfb`, `L764`) | `CPMemMixedProv`, `mbfMixed`, `cpMemMixedProv_iff_memValCong` |
| Section 4, Table 2 ($\mathrm{EqMSCL}$), `(10)`–`(11)` (`L770–860`) | `SCLTerm`, `MSCLProv`, `EqMSCLProv`, `cpMemMixed_defcorres`, `eqMSCLProv_iff_msclProv`, `mscl_land_noncomm` |
| Section 4, Table 3, `(12)`, duality (`L866–950`) | `eqMSCL_tor`, `eqMSCL_for`, `eqMSCL_f3`, `eqMSCL_f5`, `eqMSCL_f6`, `eqMSCL_f7`, `eqMSCL_f8`, `eqMSCL_f9`, `eqMSCL_f10`, `eqMSCL_c1`, `eqMSCL_c2`, `eqMSCL_m1`, `eqMSCL_m2`, `eqMSCL_m3`, `eqMSCL_m3_or`, `eqMSCL_dis`, `eqMSCL_eq12`, `eqMSCL_duality` |
| Definition 5.1 (`def:liff`, `L977`), Footnote 3 (`L983`) | `MixedIffTerm`, `CPMixedIffProv`, `CPMemMixedIffProv`, `cpMemMixedIff_iff_eq_scl`, `cpMemMixed_fullAnd_eq` |
| Table 4 & Theorem 5.2 (`thm:c1`, `L988–1056`) | `IffTerm`, `IffAxiom`, `EqMSCLIffProv`, `eqMSCL_of_eqMSCLIff`, `eqMSCLIff_of_eqMSCLPlusIff`, `eqMSCLIff_independent` |
| Section 5 consequences & completeness (`L1057–1085`) | `eqMSCLIffProv_iff_eqMSCL_toSCL`, `eqMSCLIffProv_iff_cpMemMixedIff`, `eqMSCLIff_tr_comm`, `eqMSCLIff_fa_comm`, `eqMSCLIff_neg_liff`, `eqMSCLIff_liff_neg_neg`, `eqMSCLIff_lor_tr_liff`, `eqMSCLIff_liff_assoc`, `eqMSCLIff_ax4_dual`, `cpMixedIff_ax4_dual` |
| Theorem 5.3 (Duality, `L1104`) & dual $\ell\mathrm{XOR}$ (`L1086–1119`) | `IffXorTerm`, `EqMSCLIffXorProv`, `eqMSCLIffXor_duality`, `XorTerm`, `EqMSCLXorProv`, `eqMSCLXor_equiv_iffXor`, `eqMSCLXor_independent` |
| Section 6, Table 5 ($\mathrm{EqMSCL}_{\ell\mathrm{N}}$), Theorem 6.1 (`thm:c2`, `L1207`) | `NandTerm`, `NandAxiom`, `EqMSCLNandProv`, `eqMSCL_of_nandPlusDefs`, `eqMSCL_of_nandPlusDefsOr`, `eqMSCLNand_of_eqMSCLPlusNand`, `eqMSCLNand_independent`, `eqMSCLNandProv_iff_cpMemMixed` |
| Section 6 derivations `(15)`–`(17)`, `(b1)`–`(b5)`, `(char)`, $\ell\mathrm{NOR}$ (`L1250–1318`) | `eqMSCLNand_prime_prime`, `eqMSCLNand_tr_lnand`, `eqMSCLNand_eq17`, `eqMSCLNand_b1`, `eqMSCLNand_b2`, `eqMSCLNand_b3`, `eqMSCLNand_b4`, `eqMSCLNand_b5`, `eqMSCLNand_char`, `eqMSCLNand_cond_comm`, `eqMSCLNand_cond_char_comm`, `cp_lnor_eq_lnand` |
| Section 7, `(CP-U)` (`eq:und`), duality, $\mathrm{MBF}_A^{\mathsf{U}}$ (`L1326–1336`) | `CPUTerm`, `CPMemUProv`, `cpMemU_duality`, `BasicFormU`, `IsMemBasicFormU`, `mbfU`, `cpMemUProv_iff_memValCongU` |
| Section 7, Table 6, $\mathrm{MSCL}^{\mathsf{U}}$, $\mathrm{EqMSCL}^{\mathsf{U}}$, $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ (`L1338–1371`) | `SCLUTerm`, `MSCLUProv`, `EqMSCLUProv`, `eqMSCLUProv_iff_msclUProv`, `IffUTerm`, `EqMSCLIffUProv`, `eqMSCLIffU_und_land`, `eqMSCLIffU_und_lor`, `eqMSCLIffU_und_liff`, `eqMSCLIffU_fa_land_und`, `eqMSCLIffUProv_iff_msclUProv`, `eqMSCLIffU_independent`, `eqMSCLNandU_fa_lnand_und` |
| Theorem 7.1 (`thm:c2u`, `L1374`) | `NandUTerm`, `NandUAxiom`, `EqMSCLNandUProv`, `eqMSCLU_of_nandUPlusDefs`, `eqMSCLNandU_of_eqMSCLUPlusNand`, `eqMSCLNandU_independent`, `eqMSCLNandUProv_iff_cpMemMixedU` |
| Definition 7.2 (`def:msnfu`, `L1393`) | `MUNBF`, `MUNBF.toNandU`, `IsMUNBF` |
| Definition 7.3 (`def:rmau`, `L1407`) | `MUNBF.trueRed`, `MUNBF.falseRed`, `MUNBF.isMUNBF_trueRed`, `MUNBF.isMUNBF_falseRed` |
| Lemma 7.4 (`la:composeu`, `L1443`) | `eqMSCLNandU_trueRed`, `eqMSCLNandU_falseRed` |
| Theorem 7.5 (`thm:msnfu`, `L1504`) | `exists_munbf_eqMSCLNandU` |
| Section 7, bijection $\mathrm{MBF}_A^{\mathsf{U}} \simeq \mathrm{MF}_A^{\mathsf{U}}$ (`L1552–1557`) | `BasicFormU.toMUNBF`, `MUNBF.toBasicFormU`, `BasicFormU.toBasicFormU_toMUNBF`, `MUNBF.toMUNBF_toBasicFormU`, `BasicFormU.isMUNBF_toMUNBF`, `MUNBF.isMemBasicFormU_toBasicFormU` |
| Section 8 / Conclusions (`sec:conc`, `L1561–1650`) | `mscl_atom_lor_neg_ne_tr`, `mscl_atom_land_neg_ne_fa`, `mscl_atom_land_fa_ne_fa_land_atom`, `eqMSCLIffXor_neg_definable`, `iffXorOnly_cannot_express_land`, `exists_memBasicFormU_cpMemU`, `cpMixed_f9`, `cp_prime_cond_self`, `cpMixedIff_liff_assoc` |
