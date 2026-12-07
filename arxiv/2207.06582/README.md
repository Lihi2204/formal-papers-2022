# Parastrophes and Cosets of Soft Quasigroups (`arXiv:2207.06582v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anthony Oyem and Tèmítọ́pẹ́ Gbọ́láhàn Jaiyéọlá, *Parastrophes and Cosets of Soft Quasigroups* (`arXiv:2207.06582v1`, submitted 2022-07-13, single version). All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Parastrophes and Cosets of Soft Quasigroups*
- **Author(s)**: Anthony Oyem, Temitope Gbolahan Jaiyeola
- **Copyright**: Copyright © 2022 Anthony Oyem, Temitope Gbolahan Jaiyeola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06582 (`arXiv:2207.06582`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all compiled definitions, lemmas, theorems, remarks, and finite examples in Sections 2 and 3 of `main.tex` (`arXiv:2207.06582v1`, single version) under standard Lean axioms.
- **Discrepancies repaired**: Three compiled statements/tables in `arXiv:2207.06582v1` contain mathematical or typographical errors (see [Formalization Notes](#formalization-notes) for full details and Lean counterexamples):
  1. Preliminaries Theorem 2.10 and the Section 3.2 quotient theorem (Theorem 3.5) claim that quotients $Q/H$ (and left/right quotient families $\{Q/F(a)\}_{a \in A}$, $\{Q\backslash F(a)\}_{a \in A}$) of normal distributive quasigroups (respectively, normal distributive soft quasigroups) are *commutative* distributive quasigroups. We formalize the corrected distributive quotient theorems (`thm2_10_normal_distributive_quotient`, `thm3_5_normal_distributive_quotient`) and exhibit explicit 4-element non-commutative counterexamples over `Quasigroup.AffineGF4` (`thm2_10_not_necessarily_commutative`, `thm3_5_not_necessarily_commutative`, `thm3_5_not_necessarily_commutative_proper_params`).
  2. Row 6 of Table 3.1 prints `5 6 7 8 4 2 3 l` (with an OCR `l` for `1` and transposed entries duplicating column values from Row 8), failing the Latin square property (`rawTable3_1_not_quasigroup`). Repairing Row 6 to `5 6 7 8 1 2 3 4` (`Q8`) yields a valid order-8 quasigroup satisfying Examples 3.1 and 3.2.
  3. In Table 2.2 (Example 2.1), while the first four tables (`·`, `\star`, `/`, `\`) match `Q6` and its parastrophes (`table2_2_first_four_match`), the fifth subtable (labeled `//`) prints `1 2 3 4 5 6` in Row 1 (instead of `1 2 4 3 5 6`) together with rows 2–6 of `\\`, failing the Latin square property (`rawTable2_2_opRdiv_not_quasigroup`), and the sixth subtable (labeled `\\`) prints the multiplication table of `//` rather than `\\` (`rawTable2_2_opLdiv_eq_parastropheOpRdiv`). Similarly, in Table 3.3 (Example 3.3), the `3 × 3` subtables for `//` and `\\` omit transposing rows 3 and 4 (`rawTable3_3_opRdiv_not_latin`, `rawTable3_3_opLdiv_eq_ldiv`).

## Module Overview

- [`Papers/arxiv_2207_06582.lean`](Papers/arxiv_2207_06582/): top-level re-export module for `Papers.arxiv_2207_06582`.
- [`Defs.lean`](Papers/arxiv_2207_06582/Defs.lean): parameterized soft sets (`ParamSoftSet`), non-nullity (`ParamSoftSet.IsNonNull`), soft set inclusion/equality and operations (`IsSoftSubset`, `IsSoftEqual`, `restrictedInter`, `extendedInter`, `extendedUnion`), soft groupoids/quasigroups/loops/groups (`IsSoftGroupoid`, `IsSoftQuasigroup`, `IsSoftLoop`, `IsSoftGroup`), soft subquasigroups (`IsSoftSubquasigroup`), the five parastrophes (`parastropheLdiv`, `parastropheRdiv`, `parastropheOp`, `parastropheOpRdiv`, `parastropheOpLdiv`), distributive/idempotent/flexible/nuclear soft quasigroups, left/right coset soft sets and families, soft quasigroup and family isomorphisms, and normal soft quasigroups.
- [`ExampleCarriers.lean`](Papers/arxiv_2207_06582/ExampleCarriers.lean): finite quasigroup carriers `Q6` (Table 2.2) and `Q8` (repaired Table 3.1) and raw printed Cayley tables (`rawTable2_2OpRdivMul`, `rawTable2_2OpLdivMul`, `rawTable3_1Mul`).
- [`Parastrophes.lean`](Papers/arxiv_2207_06582/Parastrophes.lean): equivalences between soft groups, soft loops, and division-parastrophe soft groupoids (`thm3_1_softGroup_tfae`), parastrophe invariance of soft quasigroups (`lem3_1_parastrophe_isSoftQuasigroup_tfae`), subgroupoid characterizations of soft quasigroups and soft loops (`thm3_2_softQuasigroup_iff_softGroupoids`, `thm3_2_softLoop_iff_softGroupoids`), parastrophe invariance of distributivity, idempotence, and flexibility (`thm3_3_distributive_parastrophes`), and non-nuclearity over nontrivial quasigroups (`lem3_2_distributive_not_nuclear`, `lem3_2_distributive_not_nuclear_pred`).
- [`CosetsAndMeans.lean`](Papers/arxiv_2207_06582/CosetsAndMeans.lean): coset families of distributive and normal soft quasigroups (`lem3_2_cosetFamily_distributive`, `thm3_4_cosetFamily_iso_and_normal`, `thm3_4_cosetFamily_familyIso`), canonical normal quotients and coset-space quotients (`quotientOfNormal`, `LeftCosetQuotient`, `RightCosetQuotient`, `softLeftQuotient`, `softRightQuotient`, `thm2_10_normal_distributive_quotient`, `thm3_5_normal_distributive_quotient`), non-commutativity counterexamples over `Quasigroup.AffineGF4` (`thm2_10_not_necessarily_commutative`, `thm3_5_not_necessarily_commutative`, `thm3_5_not_necessarily_commutative_proper_params`), and parastrophe invariance of soft order, distinct-subquasigroup order, proper-subquasigroup order, arithmetic mean, geometric mean, and AM-GM inequality (`thm3_6_parastrophe_order_and_means`, `thm3_6_finite_parastrophe_order_and_means`, `rem3_4_parastrophe_am_gm_ineq`).
- [`Examples.lean`](Papers/arxiv_2207_06582/Examples.lean): verification and errata refutations for Table 2.2 (`table2_2_first_four_match`, `rawTable2_2_opRdiv_not_quasigroup`, `rawTable2_2_opLdiv_eq_parastropheOpRdiv`) and Table 3.3 (`rawTable3_3_opRdiv_not_latin`, `rawTable3_3_opLdiv_eq_ldiv`), refutation of raw Table 3.1 (`rawTable3_1_not_quasigroup`), separation of soft groupoids from soft quasigroups (`rem3_1_softGroupoid_not_necessarily_softQuasigroup`), verification of Examples 3.1–3.3 (`exam3_1_isSoftQuasigroup`, `exam3_2_proper_softSubquasigroup`, `exam3_2_proper_softSubquasigroup_any`, `exam3_3_parastrophes`, `exam3_3_tables_match`), and intended-domain non-vacuity witnesses (`witness_zmod4_softGroup`, `witness_commLoop6_softLoop`, `witness_midpointZMod3_distributiveSoftQuasigroup`, `witness_affineGF4_normalDistributiveSoftQuasigroup`, `witness_exam3_1_orderAndMeans`).

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2.1, Example 2.1 (Table 2.2) | `Q6`, `Q6.instQuasigroup`, `table2_2_first_four_match`, `rawTable2_2_opRdiv_not_quasigroup`, `rawTable2_2_opLdiv_eq_parastropheOpRdiv` |
| Section 2.1, Theorem 2.10 | `thm2_10_normal_distributive_quotient`, `thm2_10_not_necessarily_commutative` |
| Section 2.2, Soft Set Operations (lines 371–413) | `ParamSoftSet`, `IsNonNull`, `IsSoftSubset`, `IsSoftEqual`, `restrictedInter`, `extendedInter`, `extendedUnion` |
| Section 3.1, Definition 3.1 & Remark 3.1 | `IsSoftGroupoid`, `IsSoftQuasigroup`, `IsSoftLoop`, `IsSoftGroup`, `IsSoftQuasigroup.toSoftGroupoid`, `rem3_1_softGroupoid_not_necessarily_softQuasigroup` |
| Section 3.1, Table 3.1 & Examples 3.1–3.2 | `rawTable3_1_not_quasigroup`, `Q8`, `exam3_1_isSoftQuasigroup`, `exam3_2_proper_softSubquasigroup`, `exam3_2_proper_softSubquasigroup_any` |
| Section 3.1, Theorem 3.1 | `thm3_1_softGroup_tfae`, `isSoftGroup_iff_isSoftLoop`, `isSoftGroup_iff_isSoftGroupoid_parastropheRdiv`, `isSoftGroup_iff_isSoftGroupoid_parastropheLdiv` |
| Section 3.1, Definition (lines 480–491) | `IsSoftSubquasigroup`, `isSoftSubquasigroup_antisymm_iff` |
| Section 3.2, Definition (lines 501–504) | `parastropheLdiv`, `parastropheRdiv`, `parastropheOp`, `parastropheOpRdiv`, `parastropheOpLdiv` |
| Section 3.2, Lemma 3.1 & Remark 3.2 | `lem3_1_parastrophe_isSoftQuasigroup_tfae`, `isSoftQuasigroup_parastrophe*_iff`, `exam3_3_parastrophes_not_equal` |
| Section 3.2, Theorem 3.2 (lines 538–550) | `thm3_2_softQuasigroup_iff_softGroupoids`, `thm3_2_softLoop_iff_softGroupoids` |
| Section 3.2, Example 3.3 (Table 3.3) | `exam3_3_parastrophes`, `exam3_3_tables_match`, `rawTable3_3_opRdiv_not_latin`, `rawTable3_3_opLdiv_eq_ldiv` |
| Section 3.2, Definition & Theorem 3.3 (lines 717–736) | `IsDistributiveSoftQuasigroup`, `IsIdempotentSoftQuasigroup`, `IsFlexibleSoftQuasigroup`, `thm3_3_distributive_parastrophes` |
| Section 3.2, Lemma 3.2 (lines 738–743) | `IsLeftNuclearSoftQuasigroup`, `IsRightNuclearSoftQuasigroup`, `lem3_2_distributive_not_nuclear`, `lem3_2_distributive_not_nuclear_pred` |
| Section 3.2, Definition & Lemma 3.3 | `leftCosetSoftSet`, `rightCosetSoftSet`, `leftCosetFamily`, `rightCosetFamily`, `lem3_2_cosetFamily_distributive`, `lem3_3_cosetFamily_distributive` |
| Section 3.2, Definitions & Theorem 3.4 | `IsSoftQuasigroupIso`, `IsSoftQuasigroupFamilyIso`, `IsNormalSoftQuasigroup`, `thm3_4_cosetFamily_iso_and_normal`, `thm3_4_cosetFamily_familyIso` |
| Section 3.2, Definition & Theorem 3.5 (lines 787–802) | `quotientOfNormal`, `LeftCosetQuotient`, `RightCosetQuotient`, `softLeftQuotient`, `softRightQuotient`, `thm3_5_normal_distributive_quotient`, `thm3_5_not_necessarily_commutative`, `thm3_5_not_necessarily_commutative_proper_params` |
| Section 3.2, Definitions, Theorem 3.6 & Remark 3.3 | `softOrder`, `softDistinctOrder`, `softProperDistinctOrder`, `softArithmeticMean`, `softGeometricMean`, `thm3_6_parastrophe_order_and_means`, `thm3_6_finite_parastrophe_order_and_means`, `rem3_4_parastrophe_am_gm_ineq` |

## Formalization Notes

The following discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2207.06582v1`, submitted 2022-07-13, single version) were identified and resolved during formalization.

### 1. Non-Commutativity of Quotients of Normal Distributive Quasigroups

- **Source location**: `main.tex`, Preliminaries Theorem 2.10 (line 364) and Section 3.2, Theorem 3.5 (lines 790–802).
- **Discrepancy**: Theorem 2.10 states that if $H \lhd Q$ is a normal subquasigroup of a distributive quasigroup $Q$, then the quotient $Q / H$ is a *commutative* distributive quasigroup; the Section 3.2 quotient theorem correspondingly states that for a normal and distributive soft quasigroup $(F, A)_Q$, the left and right quotients $\{Q/F(a)\}_{a \in A}$ and $\{Q\backslash F(a)\}_{a \in A}$ are families of *commutative* distributive quasigroups. While $Q / H$ is always a distributive quasigroup and stands in canonical bijection with the left (respectively, right) cosets of $H$, commutativity need not hold: taking $H = \{x\}$ with the diagonal normal congruence gives $Q / \{x\} \cong Q$, which is non-commutative whenever $Q$ itself is a non-commutative distributive quasigroup (note that non-commutative distributive quasigroups exist starting at order $4$, e.g., the affine quasigroup $x \star y = (1 - \omega)x + \omega y$ over $\mathbb{F}_4$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2207_06582.thm2_10_not_necessarily_commutative` in [`CosetsAndMeans.lean`](Papers/arxiv_2207_06582/CosetsAndMeans.lean) exhibits the singleton normal subquasigroup $H = \{\langle 0, 0 \rangle\} \lhd Q$ over `Quasigroup.AffineGF4`, proving that $Q / H$ is distributive yet non-commutative.
  - `Papers.arxiv_2207_06582.thm3_5_not_necessarily_commutative` and `Papers.arxiv_2207_06582.thm3_5_not_necessarily_commutative_proper_params` in [`CosetsAndMeans.lean`](Papers/arxiv_2207_06582/CosetsAndMeans.lean) construct normal distributive soft quasigroups $(F, A)_Q$ over `Quasigroup.AffineGF4` with $F(a) = \{\langle 0, 0 \rangle\}$, proving that the left and right quotients $Q / F(a)$ and $Q \backslash F(a)$ are distributive (`Quasigroup.IsDistributive`) yet fail commutativity (`¬ ∀ u v, u * v = v * u`).
- **Repaired formalization**: `Papers.arxiv_2207_06582.thm2_10_normal_distributive_quotient` and `Papers.arxiv_2207_06582.thm3_5_normal_distributive_quotient` in [`CosetsAndMeans.lean`](Papers/arxiv_2207_06582/CosetsAndMeans.lean) establish that for every normal subquasigroup $H \lhd Q$ (and every normal and distributive soft quasigroup $(F, A)_Q$), the quotient $Q / F(a)$ (and the coset-space quotients `LeftCosetQuotient`, `RightCosetQuotient`) is a distributive quasigroup in canonical bijection with both the left cosets $\{x \cdot F(a)\}_{x \in Q}$ and the right cosets $\{F(a) \cdot x\}_{x \in Q}$.

### 2. Row 6 Typographical Error in Table 3.1

- **Source location**: `main.tex`, Section 3.1, Table 3.1 (line 440), referenced in Examples 3.1 and 3.2 (lines 451–498).
- **Discrepancy**: Row 6 of Table 3.1 is typeset as `6 | 5 6 7 8 4 2 3 l`, containing an OCR lowercase `l` for `1` in column 8 and `4` in column 5. Because Row 8 already has `4` in column 5 and `1` in column 8, the printed table repeats `4` and omits `1` in column 5 (and repeats `1` and omits `4` in column 8), failing left cancellation and violating the Latin square property of a quasigroup.
- **Counterexample in Lean**: `Papers.arxiv_2207_06582.rawTable3_1_not_quasigroup` in [`Examples.lean`](Papers/arxiv_2207_06582/Examples.lean) proves that the raw printed multiplication table `rawTable3_1Mul` fails unique left solvability (`rawTable3_1Mul 5 4 = 3 = rawTable3_1Mul 7 4`).
- **Repaired formalization**: `Papers.arxiv_2207_06582.Q8` in [`ExampleCarriers.lean`](Papers/arxiv_2207_06582/ExampleCarriers.lean) corrects Row 6 to `5 6 7 8 1 2 3 4`, giving a genuine 8-element quasigroup (`Q8.instQuasigroup`) in which $\{1, 2\}$, $\{1, 2, 3, 4\}$, and $\{1, 2, 7, 8\}$ remain subquasigroups, so Examples 3.1 and 3.2 hold (`exam3_1_isSoftQuasigroup`, `exam3_2_proper_softSubquasigroup`, `exam3_2_proper_softSubquasigroup_any`).

### 3. Corrupted Fifth (`//`) and Mislabelled Sixth (`\\`) Parastrophe Tables in Table 2.2

- **Source location**: `main.tex`, Section 2.1, Example 2.1, Table 2.2 (lines 258–281).
- **Discrepancy**: Table 2.2 displays six $6 \times 6$ Cayley tables for $(Q, \cdot)$ and its five parastrophes $(Q, \star)$, $(Q, /)$, $(Q, \backslash)$, $(Q, //)$, and $(Q, \backslash\backslash)$. While the first four subtables (`·`, `\star`, `/`, `\`) match `Q6` and its first three parastrophes (`table2_2_first_four_match`), the fifth and sixth subtables are corrupted:
  1. The fifth subtable (labeled `//`, lines 258–269) prints `1 2 3 4 5 6` in Row 1 (instead of `1 2 4 3 5 6`) together with rows 2–6 of the transpose of `\`, repeating `3` in column 3 and `4` in column 4 and failing the Latin square property.
  2. The sixth subtable (labeled `\\`, lines 270–281) actually displays the multiplication table of $(Q, //)$ (the transpose of `/`) rather than $(Q, \backslash\backslash)$ (the transpose of `\`).
  (By contrast, Example 3.3 / Table 3.3 at lines 560–713 computes the restricted tables on $\{1\}$, $\{1, 2\}$, and $\{1, 3, 4\}$ from the true parastrophes of `Q6` rather than the corrupted fifth and sixth subtables of Table 2.2.)
- **Counterexamples in Lean**: `Papers.arxiv_2207_06582.rawTable2_2_opRdiv_not_quasigroup`, `Papers.arxiv_2207_06582.rawTable2_2_opRdiv_ne_parastropheOpRdiv`, `Papers.arxiv_2207_06582.rawTable2_2_opLdiv_eq_parastropheOpRdiv`, and `Papers.arxiv_2207_06582.rawTable2_2_opLdiv_ne_parastropheOpLdiv` in [`Examples.lean`](Papers/arxiv_2207_06582/Examples.lean).
- **Verified formalization**: `Papers.arxiv_2207_06582.table2_2_first_four_match` and `Papers.arxiv_2207_06582.exam3_3_tables_match` in [`Examples.lean`](Papers/arxiv_2207_06582/Examples.lean).

### 4. Transposition Omission in Fifth (`//`) and Sixth (`\\`) Subtables of Table 3.3

- **Source location**: `main.tex`, Section 3.2, Example 3.3, Table 3.3 (lines 679–686 and 705–712).
- **Discrepancy**: Table 3.3 displays the $3 \times 3$ subquasigroup tables on $F(\gamma_3) = \{1, 3, 4\}$ across $(Q, \cdot)$ and its five parastrophes. While the first four subtables (`·`, `\circledast`, `/`, `\`) match the true parastrophes of `Q6`, the fifth and sixth subtables omit taking transposes in rows 3 and 4:
  1. The fifth subtable (labeled `//`, lines 680–685) prints `1 3 4` in Row 1 (from `//`) followed by `3 1 4` and `4 3 1` (copied from `/`) instead of `4 1 3` and `3 4 1`, repeating `4` in column 4 at rows 1 and 3 and omitting `3`, failing the Latin square property.
  2. The sixth subtable (labeled `\\`, lines 706–711) repeats the `\` table (`1 3 4 / 4 1 3 / 3 4 1`) rather than its transpose (`1 4 3 / 3 1 4 / 4 3 1`).
- **Counterexamples and verification in Lean**: `Papers.arxiv_2207_06582.rawTable3_3_opRdiv_not_latin`, `Papers.arxiv_2207_06582.rawTable3_3_opLdiv_eq_ldiv`, and `Papers.arxiv_2207_06582.exam3_3_tables_match` in [`Examples.lean`](Papers/arxiv_2207_06582/Examples.lean).
