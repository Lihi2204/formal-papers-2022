# Invariance of Schur Multiplier, Bogomolov Multiplier and Minimal Number of Generators (`arXiv:2207.06005`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. E. Antony, Sathasivam K, and V. Z. Thomas, *"Invariance of Schur multiplier, Bogomolov multiplier and the minimal number of generators under a variant of isoclinism"* (`arXiv:2207.06005`, `AKTQBogo9.tex`).

Every compiled definition, lemma, proposition, theorem, corollary, and remark in `AKTQBogo9.tex` is formalized in `namespace Papers.arxiv_2207_06005` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Invariance of Schur multiplier, Bogomolov multiplier and the minimal number of generators under a variant of isoclinism*
- **Author(s)**: Ammu E. Antony, Sathasivam K, Viji Z. Thomas
- **Copyright**: Copyright © 2022 Ammu E. Antony, Sathasivam K, Viji Z. Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06005 (`arXiv:2207.06005v2`, `AKTQBogo9.tex`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standard Lean axioms**: `#print axioms` across `Papers.arxiv_2207_06005` and its supporting `PaperLib` modules depends exclusively on `propext`, `Classical.choice`, and `Quot.sound`.

## Formalization Notes

- **Theorem 3.12 (`AKTQBogo9.tex:259`) — source repair (nontriviality hypothesis)**: The paper states Theorem 3.12 for arbitrary finite $p$-groups $G$ and $H$, but without nontriviality the conclusion $d(G) = d(H)$ fails when $G = 1$ and $H = \mathbb{Z}/2\mathbb{Z}$ (since $d(1) = 0 \neq 1 = d(\mathbb{Z}/2\mathbb{Z})$ while both are exterior isoclinic with $G/Z^\wedge(G) \cong 1 \cong H/Z^\wedge(H)$, witnessed in Lean by `quotient_exteriorCenter_mulEquiv_and_rank_ne_punit_zmod_two`). The formalization repairs this by adding `[Nontrivial G] [Nontrivial H]` to `rank_eq_of_quotient_exteriorCenter_mulEquiv` and `rank_eq_of_isExteriorIsoclinic`, and `Nontrivial G ↔ Nontrivial H` in the `_of_nontrivial_iff` variants.
- **Definition 3.2 (`def:5.2`, `AKTQBogo9.tex:181`) — typographical slip**: The source prints $B \leqslant E^\wedge_q(G)$ where Theorem 3.3 (`T:5.1`, `AKTQBogo9.tex:185`) uses $B \leqslant E^\wedge_q(H)$; `IsWeakQExteriorIsoclinic` enforces `B ≤ exteriorQPowerCenter q H` to match Theorem 3.3.

## Module Architecture

- `Papers/arxiv_2207_06005/Defs.lean`: Power-commutator subgroup `powCommutatorSubgroup` ($G^q [G, G]$), $q = 0$ identifications (`schurMultiplierModZeroMulEquiv`, `exteriorQPowerCenter_zero_eq_exteriorCenter`), Section 3 predicates (`IsQExteriorIsoclinic`, `IsExteriorIsoclinic`, `IsWeakQExteriorIsoclinic`, `IsInternalCentralProduct`, `IsUnicentral`), and Section 4 objects (`commutingWedgeSubgroup`, `bogomolovMultiplierMod`, `commutingWedgePowSubgroup`, `hatBogomolovMultiplierMod`, `qCenter`, `hatQCenter`, `IsQIsoclinic`, `IsHatQIsoclinic`, `IsRelativeQIsoclinic`, `IsRelativeHatQIsoclinic`).
- `Papers/arxiv_2207_06005/TensorIdentities.lean`: Section 2 defining relations of $G \otimes^q G$, canonical $q = 0$ Brown–Loday isomorphism `tensorSquareModZeroMulEquiv` and natural maps `naturalTensorHom` / `naturalTensorHomOfTensorProduct`, and all 13 parts `(i)`–`(xiii)` of Lemma 2.2 (`L:1.2.3`) with separation witnesses.
- `Papers/arxiv_2207_06005/SchurInvariance.lean`: Classical Hall isoclinism (`IsIsoclinic`, `isIsoclinic_comm_diagram`), equivalence-relation properties and cyclic collapse (`isExteriorIsoclinic_punit_of_isCyclic`), Theorem 3.3 (`T:5.1`), and Corollaries 3.4, 3.5 (`C:5.1`), 3.7, and 3.8.
- `Papers/arxiv_2207_06005/ExteriorCenterAndRank.lean`: Lemma 3.9 (`P:5:1`), Corollaries 3.10 (`C:5.3`) and 3.11, and Theorem 3.12 (`unicentral_finite_abelian_isCyclic`, `rank_eq_of_quotient_exteriorCenter_mulEquiv`, `rank_eq_of_isExteriorIsoclinic`) with non-vacuity and sharpness witnesses.
- `Papers/arxiv_2207_06005/Bogomolov.lean`: Section 4 equivalence properties, exact-sequence diagrams (`bogomolovMultiplierMod_exact`, `hatBogomolovMultiplierMod_exact`), Theorem 4.3 (`T:4.2`), Remarks 1–3, and separation witnesses.
- `Papers/arxiv_2207_06005/TensorSplitting.lean`: Section 5 Lemma 5.1 (`L:5.1`), Theorem 5.2 (`T:5.3`), Corollary 5.3 (`C:5.4`), and Proposition 5.4 (`T:6.3`) with splitting and non-splitting witnesses.

Supporting reusable group-theoretic carriers and textbook results reside in `PaperLib`:

- `PaperLib.GroupTheory.ExteriorPower.NonabelianTensor` (`Group.NonabelianTensorProduct`)
- `PaperLib.GroupTheory.ExteriorPower.NonabelianSquare` (`NonabelianExteriorSquare`, `commutatorHom`)
- `PaperLib.GroupTheory.ExteriorPower.FreePresentation` (`kerCommutatorHomMulEquiv`, `Group.exteriorCenter`, `exteriorCenter_eq_epicenter`, `isCapable_iff_exteriorCenter_eq_bot`, `exteriorCenter_eq_top_of_isCyclic`)
- `PaperLib.GroupTheory.ExteriorPower.NonabelianTensorMod.Basic` (`NonabelianTensorSquareMod`, `tensorMod`, `diagMod`, `nablaMod`, `deltaMod`, `etaPre`)
- `PaperLib.GroupTheory.ExteriorPower.NonabelianTensorMod.Exterior` (`NonabelianExteriorSquareMod`, `wedgeMod`, `diagWedgeMod`, `mulEquivNonabelianExteriorSquare`, `etaHom`, `schurMultiplierMod`, `exteriorQCenter`, `exteriorQPowerCenter`, `exteriorSquareModQuotientMulEquiv`)
- `PaperLib.GroupTheory.FiniteAbelian.Capable` (`IsPGroup.isCapable_quotient_frattini`, `Group.isCapable_quotient_commutator_sup_agemo_of_abelianization_equiv`, `CommGroup.isCyclic_of_epicenter_eq_top`)
- `PaperLib.GroupTheory.QuotientGroup.CentralQuotient`, `PaperLib.GroupTheory.PGroup.Frattini`, `PaperLib.GroupTheory.PGroup.AgemoOhm`, `PaperLib.GroupTheory.GroupExtension.SchurMultiplier`

## Source-to-Lean Correspondence

| Paper item (`AKTQBogo9.tex`) | Lean declaration(s) in `Papers.arxiv_2207_06005` |
|:--- |:--- |
| Sec. 2 Def. & eqs. (1)–(6) (`eq:E:2.11`–`eq:E:2.16`) | `Group.NonabelianTensorMod.NonabelianTensorSquareMod`, `tensorMod_defining_relations`, `isTensorModHom_iff_of_pos` |
| Sec. 2 $q = 0$ Brown–Loday tensor square & $\nabla^q, \Delta^q, G \wedge^q G$ | `tensorSquareModZeroMulEquiv`, `naturalTensorHom`, `naturalTensorHomOfTensorProduct`, `Group.NonabelianTensorMod.nablaMod`, `deltaMod`, `NonabelianExteriorSquareMod` |
| Lemma 2.2 (`L:1.2.3`) `(i)`–`(xiii)` | `nablaMod_commute_naturalTensorHom_range`, `nablaMod_commute_naturalTensorHomOfTensorProduct_range`, `deltaMod_commute_naturalTensorHom_range`, `commute_tensorMod_diag_and_symm`, `exponent_nablaMod_dvd_pos`, `smul_mem_nablaMod_eq`, `smul_mem_deltaMod_eq`, `commutator_tensorMod_eq`, `inv_symmProd_inv_left`, `tensorMod_mul_diag`, `deltaMod_le_nablaMod_sec2`, `tensorMod_zpow_of_commute`, `conj_tensorMod_eq_commutator_smul`, `diagMod_mul_of_odd_of_commute_eq`, `symmProd_zpow_right`, `tensorMod_mem_commutator_eq_one`, `tensorMod_inv_diag_laws`, `diagMod_one_eq_one` |
| Sec. 3 Hall isoclinism & diagram | `IsIsoclinic`, `centralCommutatorMap`, `isIsoclinic_comm_diagram` |
| Sec. 3 $\eta, M^q(G), Z^\wedge(G), Z^\wedge_q(G), E^\wedge_q(G)$ | `etaHomToPowCommutator`, `Group.NonabelianTensorMod.schurMultiplierMod`, `schurMultiplierModZeroMulEquiv`, `Group.exteriorCenter`, `exteriorQCenter`, `exteriorQPowerCenter`, `exteriorQPowerCenter_zero_eq_exteriorCenter` |
| Def. 3.1 (`def:5.1`) & equivalence / cyclic collapse | `IsQExteriorIsoclinic`, `IsExteriorIsoclinic`, `isQExteriorIsoclinic_{refl,symm,trans}`, `isExteriorIsoclinic_punit_of_isCyclic` |
| Def. 3.2 (`def:5.2`) | `IsWeakQExteriorIsoclinic` |
| Theorem 3.3 (`T:5.1`) `(i)` & `(ii)` | `exteriorSquareModMulEquivOfQuotient`, `etaHomToPowCommutator_comp_exteriorSquareModMulEquivOfQuotient`, `schurMultiplierModMulEquivOfWeakQExteriorIsoclinic`, `schurMultiplierModMulEquivOfIsQExteriorIsoclinic` |
| Corollary 3.4 | `schurMultiplierMulEquivOfIsExteriorIsoclinic`, `schurMultiplierAddEquivOfIsExteriorIsoclinic` |
| Corollary 3.5 (`C:5.1`) | `schurMultiplierAddEquivOfSupExteriorCenter`, `schurMultiplierAddEquivOfMulSupExteriorCenter` |
| Definition 3.6 | `IsInternalCentralProduct` |
| Corollary 3.7 (`C:5.1`) | `IsInternalCentralProduct.right_le_exteriorCenter_of_isCyclic_of_coprime`, `schurMultiplierAddEquivOfInternalCentralProduct` |
| Corollary 3.8 | `schurMultiplierAddEquivProdOfIsCyclicOfCoprime` |
| Lemma 3.9 (`P:5:1`) | `exteriorCenter_le_of_isCapable_quotient` |
| Corollary 3.10 (`C:5.3`) | `exteriorCenter_le_frattini` |
| Corollary 3.11 | `exteriorCenter_le_commutator_sup_agemo_of_abelianization_equiv`, `exteriorCenter_le_commutator_of_isCapable_abelianization` |
| Theorem 3.12 | `unicentral_finite_abelian_isCyclic`, `rank_eq_of_quotient_exteriorCenter_mulEquiv`, `rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff`, `rank_eq_of_isExteriorIsoclinic`, `rank_eq_of_isExteriorIsoclinic_of_nontrivial_iff` |
| Sec. 4 $M_0^q(G), B_0^q(G), \widehat{M_0^q(G)}, \widehat{B_0^q(G)}, Z_q(G), \widehat{Z_q(G)}$ | `commutingWedgeSubgroup`, `bogomolovMultiplierMod`, `commutingWedgePowSubgroup`, `hatBogomolovMultiplierMod`, `qCenter`, `hatQCenter` |
| Defs. 4.1–4.2 ($q$- and $\widehat{q}$-isoclinism) | `IsQIsoclinic`, `IsHatQIsoclinic`, `IsRelativeQIsoclinic`, `IsRelativeHatQIsoclinic` |
| Theorem 4.3 (`T:4.2`) & exact-sequence diagram | `bogomolovMultiplierMod_exact`, `hatBogomolovMultiplierMod_exact`, `bogomolovMultiplierModMulEquivOfSubgroups_comm`, `hatBogomolovMultiplierModMulEquivOfSubgroups_comm`, `bogomolovMultiplierModMulEquivOfIsQIsoclinic`, `hatBogomolovMultiplierModMulEquivOfIsHatQIsoclinic` |
| Sec. 4 Remarks 1–3 | `bogomolovMultiplierModMulEquivOfRelativeQIsoclinic`, `hatBogomolovMultiplierModMulEquivOfRelativeHatQIsoclinic`, `bogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic`, `hatBogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic` |
| Lemma 5.1 (`L:5.1`) `(i)` & `(ii)` | `isMulCommutative_tensorSquareMod_of_commGroup`, `isMulCommutative_tensorSquareMod`, `fg_tensorSquareMod_of_commGroup_of_fg`, `fg_tensorSquareMod_of_fg` |
| Theorem 5.2 (`T:5.3`) | `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd_pow` |
| Corollary 5.3 (`C:5.4`) | `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_odd` |
| Proposition 5.4 (`T:6.3`) | `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_root`, `tensorSquareMod_mulEquiv_nablaMod_prod_exteriorSquareMod_of_even_unique_zpow_root` |
