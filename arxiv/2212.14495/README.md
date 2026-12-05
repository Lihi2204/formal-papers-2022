# Formalization of `arXiv:2212.14495v1`

Lean 4 formalization of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Application of superalgebra homology groups to distinguish Engel-like structures*
(`arXiv:2212.14495v1`, December 2022).

**Scope summary:** All sound definitions, constructions, superalgebra homology machinery,
propositions, examples, and Mubarakzyanov classifications in the paper are formally proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. The
paper's main classification claim (**Theorem 4.1**, asserting that the six generic adapted
Engel-like Lie algebra families are mutually non-isomorphic) and the accompanying **Table 3**
extended-superalgebra homology entries distinguishing `Type 2` from `Type 4` are **formally
refuted**: every generic `Type 2` Lie algebra is isomorphic to a `Type 4` Lie algebra (and
conversely), so the six families divide into **five** pairwise non-isomorphic generic classes
`{Type 1}`, `{Type 2, Type 4}`, `{Type 3}`, `{Type 5}`, and `{Type 6}`. Several localized
typographical and computational discrepancies in Appendix A, Proposition 2.1, Remark 3.1,
Table 2, Section 5, and Section 6 are also formally disproved and sharply repaired; see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Application of superalgebra homology groups to distinguish Engel-like structures*
- **Author(s)**: Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato
- **Copyright**: Copyright © 2022 Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14495 (`arXiv:2212.14495v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4.1 (`engel-like-w3.tex:1310-1313`, `arXiv:2212.14495v1`)**: Claims that the six adapted Engel-like Lie algebra families `ourSolDep[1]`–`ourSolDep[6]` are mutually non-isomorphic in generic. Formally refuted under standard Lean axioms by `Papers.arxiv_2212_14495.theorem_4_1_false` and `Papers.arxiv_2212_14495.theorem_4_1_false_rat` via the explicit universal Lie algebra isomorphism `Papers.arxiv_2212_14495.type2_iso_type4` (`Type2Lie c143 c144 c234 c244 ≃ₗ⁅K⁆ Type4Lie (-(c144^2 + 4*c143)/c144^2) (1/(c144*c234 - c244)) 1` for `2 ≠ 0`, `c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`) and converse `Papers.arxiv_2212_14495.type4_iso_type2` (`c244 ≠ 0`); standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2212_14495.theorem_4_1_nonvacuity`, and the sharp 5-class classification `{Type 1}`, `{Type 2, Type 4}`, `{Type 3}`, `{Type 5}`, `{Type 6}` is proved in `Papers.arxiv_2212_14495.five_classes_pairwise_nonisomorphic`. Theorem 4.1 is the terminal classification claim of Section 4, so no subsequent results in the paper depend on it.
- **Table 3 & Remark 4.1 (`engel-like-w3.tex:1314-1467`, `arXiv:2212.14495v1`)**: Reports different weight `-3` extended-superalgebra homology dimensions for `Type 2` (`KerD_3 = 28`, `Bett_2 = 0`, `Bett_3 = 1`) and `Type 4` (`KerD_3 = 29`, `Bett_2 = 1`, `Bett_3 = 2`), and reports `KerD_6 = 1` at weight `-2` (and `KerD_7 = 1` at weight `-3`) even for non-unimodular families. Formally refuted under standard Lean axioms by `Papers.arxiv_2212_14495.table3_wt3_type2_vs_type4_impossible` (via `Papers.arxiv_2212_14495.extendedSuper_type2_kerDim_eq_type4` and `Papers.arxiv_2212_14495.extendedSuper_type2_betti_eq_type4`), `Papers.arxiv_2212_14495.table3_wt3_type2_printed_false`, `Papers.arxiv_2212_14495.table3_wt3_type4_printed_false`, and `Papers.arxiv_2212_14495.table3_wt2_printed_false`. On the true extended superalgebra, both generic `Type 2` and `Type 4` have `KerD = [6, 22, 31, 23, 7, 1, 0]` and `Bett = [0, 0, 2, 2, 0, 0, 0]` at `wt = -3`, while at `wt = -2` degrees `m = 1, 2, 3` match Table 3 and already yield the exact five classes in `Papers.arxiv_2212_14495.extended_wtNeg2_five_classes`. No subsequent results in Sections 5–6 depend on Table 3.

## Module Structure

All declarations live in `namespace Papers.arxiv_2212_14495` and are re-exported by
`Papers/arxiv_2212_14495.lean`.

- `Papers/arxiv_2212_14495/Defs.lean`: Engel-like structures (`IsEngelLike`), characteristic
  subspaces (`charSubspace`), unimodularity (`IsUnimodular`), Lie isomorphism invariants,
  coordinate 4D Lie algebras (`StructConst4`, `Lie4`), and adapted basis existence.
- `Papers/arxiv_2212_14495/SixTypes.lean`: The six adapted Jacobi solution families
  `type1Struct`–`type6Struct`, Jacobi proofs, Engel-like proofs, refutation of the printed
  Appendix A `ourSolDep[2]` formula, and exhaustive algebraic classification (`char ≠ 2`).
- `Papers/arxiv_2212_14495/IsomorphismClassification.lean`: Universal generic isomorphism
  `Type 2 ≃ₗ⁅K⁆ Type 4` and converse, refutation and non-vacuity of Theorem 4.1, and the sharp
  5-class Lie-algebra classification via derived series and unimodularity.
- `Papers/arxiv_2212_14495/SuperComplex.lean`: `ℤ`-graded Lie superalgebras (`ZGradedLieSuper`),
  homomorphisms, isomorphisms, canonical super-monomial chain spaces (`SuperWord`, `ChainSpace`),
  and functorial chain equivalences.
- `Papers/arxiv_2212_14495/SuperHomology.lean`: Bridge to `PaperLib.Algebra.LieSuperalgebra`,
  super Chevalley–Eilenberg boundary operator `boundary` (`∂² = 0`), naturality, isomorphism
  invariance of `kerDim` and `betti`, Euler characteristic identity, and triangular rank-nullity
  certificates.
- `Papers/arxiv_2212_14495/ExteriorOps.lean`: Bitmask exterior algebra on `K⁴`, functorial exterior
  powers `extLift`, Chevalley–Eilenberg coboundary `ceDeriv` (`d² = 0`), and Lie derivative
  `lieDeriv` (Cartan magic formula and naturality).
- `Papers/arxiv_2212_14495/TangentSuper.lean`: Tangent Schouten superalgebra
  `⊕_{ℓ=1}^4 Λ^ℓ g`, functoriality, and exact Table 1 `SpaceDim` tables (`wt = 0, 1, 2`).
- `Papers/arxiv_2212_14495/TangentHomology.lean`: Weight `0` tangent superalgebra homology for all
  six types, Euler characteristic `= 0`, and Remark 2.1 degenerate specializations.
- `Papers/arxiv_2212_14495/TangentHomologyWt2.lean`: Weight `2`, degree `6` separation of `Type 5`
  vs `Type 6`, Proposition 2.1 (4-class separation), and non-vacuity witness.
- `Papers/arxiv_2212_14495/CotangentSuper.lean`: Cotangent superalgebra `⊕_{ℓ=0}^4 Λ^ℓ g*`,
  functoriality, exact Section 3 and Table 2 `SpaceDim` tables (`wt = -5, -6, -7`), Table 2
  `SpaceDim_3 ≠ 76` refutation, and explicit `dz₁..dz₄` formulas matching `DualEngel-wt5kk*.pdf`.
- `Papers/arxiv_2212_14495/CotangentHomology.lean`: Complete symbolic `wt = -5` homology for all
  six types, 3-class separation, and sharp Remark 3.1 degenerate-branch analysis.
- `Papers/arxiv_2212_14495/CotangentHomologyWt6.lean`: Weight `-6` homology (`KerD_2 = 38`,
  refuting Table 2's printed `6` for `Type 5`), and separation of `Type 3` from `{Type 2, Type 4}`.
- `Papers/arxiv_2212_14495/ExtendedSuper.lean`: Extended superalgebra `⊕_{ℓ=0}^4 Λ^ℓ g* ⊕ g`,
  functoriality, exact Table 3 `SpaceDim` tables (`wt = -2, -3`), and `Type 2`/`Type 4` homology
  equality.
- `Papers/arxiv_2212_14495/ExtendedHomology.lean`: One-parameter `Type 4` normalization, exact
  `wt = -2` homology and 5-class separation, exact `wt = -3` homology of generic `Type 2` and
  `Type 4`, and refutations of printed Table 3 entries.
- `Papers/arxiv_2212_14495/CharacteristicFoliations.lean`: Section 5 characteristic foliations
  (1-dimensional for every Engel-like pair and all six adapted families) and repair of `mySol[3]`.
- `Papers/arxiv_2212_14495/Mubarakzyanov.lean`: Section 6 Proposition 6.1 and converse, all 12
  Mubarakzyanov 4D Lie algebras, exact Engel-like coefficient polynomial identities, existence and
  non-existence classification, and repairs for `Type[9]` and `Type[5]`.

## Formalization Notes

All discrepancies below refer to compiled statements in `arXiv:2212.14495v1` verified under all
standing and local paper hypotheses over fields of characteristic distinct from `2` (and `ℚ` / `ℝ`
for concrete witnesses):

1. **Theorem 4.1 (`engel-like-w3.tex:1310-1313`) — Refuted key result:**
   The theorem claims that the six generic adapted Engel-like families are mutually non-isomorphic.
   In fact, `Papers.arxiv_2212_14495.type2_iso_type4` constructs an explicit Lie algebra
   isomorphism from `Type2Lie c143 c144 c234 c244` to a `Type4Lie` algebra whenever `2 ≠ 0`,
   `c144 ≠ 0`, and `c144 * c234 - c244 ≠ 0`, and `Papers.arxiv_2212_14495.type4_iso_type2` gives
   the converse whenever `c244 ≠ 0`. Thus `Papers.arxiv_2212_14495.theorem_4_1_false` and
   `Papers.arxiv_2212_14495.theorem_4_1_false_rat` refute Theorem 4.1, with joint standing
   non-vacuity witnessed by `Papers.arxiv_2212_14495.theorem_4_1_nonvacuity`, while
   `Papers.arxiv_2212_14495.five_classes_pairwise_nonisomorphic` establishes the sharp 5-class
   classification.

2. **Table 3 & Remark 4.1 (`engel-like-w3.tex:1314-1467`) — Refuted table entries:**
   Because generic `Type 2` and `Type 4` are isomorphic Lie algebras, their extended superalgebras
   have identical `kerDim` and `betti` in every degree and weight
   (`Papers.arxiv_2212_14495.table3_wt3_type2_vs_type4_impossible`). Explicit computation on the
   true extended superalgebra (`Papers.arxiv_2212_14495.extendedSuper_wtNeg3_type2`,
   `Papers.arxiv_2212_14495.extendedSuper_wtNeg3_type4`) yields `KerD = [6, 22, 31, 23, 7, 1, 0]`
   and `Bett = [0, 0, 2, 2, 0, 0, 0]` at `wt = -3` for both families, refuting Table 3's printed
   `Type 2` and `Type 4` rows (`Papers.arxiv_2212_14495.table3_wt3_type2_printed_false`,
   `Papers.arxiv_2212_14495.table3_wt3_type4_printed_false`). At `wt = -2`, degrees `m = 1, 2, 3`
   agree with Table 3 and already separate all five isomorphism classes
   (`Papers.arxiv_2212_14495.extended_wtNeg2_five_classes`), whereas Table 3's upper-degree
   entries (`KerD_4 = 10`, and `KerD_6 = 1` for non-unimodular Types 1–4) are refuted in
   `Papers.arxiv_2212_14495.table3_wt2_printed_false` because the Maple script omitted the
   Lie-algebra boundary on the `Λ^{m-2} g ⊗ S²(1)` summand.

3. **Appendix A `ourSolDep[2]` (`UKE-Engel-99.tex:37-46`) — Transcription error:**
   In the typeset `[y₃, y₄]` formula of `ourSolDep[2]`, the `y₁`-coefficient repeats the factor
   `(C_{1,4,4} C_{2,3,4} - C_{2,4,4})` instead of `(C_{1,4,4} C_{2,3,4} - 2 C_{2,4,4})`, and the
   `y₄`-coefficient omits the leading minus sign (both appear correctly in the embedded Maple
   transcript `Engel-try-out5.pdf`). The printed formula violates the Jacobi identity
   (`Papers.arxiv_2212_14495.type2PrintedStruct_not_isJacobi`), while the corrected formula
   matching `Engel-try-out5.pdf` satisfies Jacobi (`Papers.arxiv_2212_14495.type2_isJacobi`).

4. **Proposition 2.1 (`engel-like-w3.tex:815`) — Typographical slip:**
   The four classes are printed as `Type(1), {Type(2), Type(3), Type(4)}, Type(4) and Type(6)`,
   repeating `Type(4)` where `Type(5)` is intended (as Table 1 shows). The repaired 4-class
   separation `{Type 1}`, `{Type 2, Type 3, Type 4}`, `{Type 5}`, `{Type 6}` is proved in
   `Papers.arxiv_2212_14495.proposition_2_1`.

5. **Remark 3.1 (`engel-like-w3.tex:1061-1090`) — Degenerate `Type 1, m = 3` branches:**
   Remark 3.1 states that for `Type 1` at `(m = 3, wt = -5)`, `C_{1,4,3} ≠ 0` suffices for
   `kerDim = 4` (rank 8), and when `C_{1,4,3} = 0`, `C_{1,4,4} C_{2,3,4} - C_{2,4,4} = 0` yields
   rank 6 (`kerDim = 6`) while `C_{2,4,4} = 0` yields rank 7 (`kerDim = 5`). In fact,
   `Papers.arxiv_2212_14495.remark_3_1_type1_m3` proves that `kerDim = 4` holds if and only if
   `(c144 ≠ 0 ∨ c244 ≠ 0) ∧ (c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0)`, and `kerDim = 5` otherwise;
   `kerDim = 6` never occurs (`Papers.arxiv_2212_14495.remark_3_1_type1_m3_ne_six`,
   `remark_3_1_type1_m3_c143_false`, `remark_3_1_type1_m3_A_zero_false`,
   `remark_3_1_type1_m3_c244_zero_false`).

6. **Table 2 (`engel-like-w3.tex:1129, 1220`) — Two typographical slips:**
   - At `wt = -7, m = 3`, `SpaceDim` is printed as `76`; its true value is `74`
     (`Papers.arxiv_2212_14495.cotangentSuper_spaceDim_wtNeg7`,
     `Papers.arxiv_2212_14495.table2_wt7_spaceDim3_printed_false`), matching the printed Betti
     numbers' Euler characteristic `-23`.
   - At `wt = -6, m = 2`, `KerD` for `Type 5` is printed as `6`; since `C_1^{[-6]} = 0`,
     `kerDim = 38` for every 4D Lie algebra (`Papers.arxiv_2212_14495.cotangentSuper_kerDim2_wtNeg6`,
     `Papers.arxiv_2212_14495.table2_wt6_type5_kerDim2_printed_false`), consistent with the
     printed `Bett_2 = 19` and `KerD_3 = 13`.

7. **Section 5 Characteristic Foliation of `mySol[3]` (`engel-like-w3.tex:1503`) — Inaccurate
   description:**
   The text writes `a y₁ + b y₂` for `mySol[3]` (`Type 3`), which would span all of `D`. In fact,
   every Engel-like pair has a 1-dimensional characteristic subspace
   (`Papers.arxiv_2212_14495.finrank_charSubspace_of_isEngelLike`), `y₁` never lies in the
   characteristic subspace of `Type 3` (`Papers.arxiv_2212_14495.type3_charSubspace_printed_false`),
   and the exact characteristic line is `span {c244 • y₁ - c144 • y₂}`
   (`Papers.arxiv_2212_14495.charSubspace_type3_eq_span_scaled`).

8. **Section 6 Mubarakzyanov `Type[9]` E-l-C & `Type[5]` Witness (`engel-like-w3.tex:1588-1590, 1626`)
   — Two localized slips:**
   - In the printed Engel-like coefficient of `Type[9]`, the factor `Det(1, 4)` multiplying `p₃`
     should be `Det(2, 4)` (`Papers.arxiv_2212_14495.elc_mub9_printed_false`, repaired in
     `Papers.arxiv_2212_14495.elc_mub9`).
   - For `Type[5]`, the printed witness `p = [0, 0, 0, 1]`, `q = [1, 0, 1, 0]` has vanishing
     `Det(2, 4)` and does not span an Engel-like structure for any parameters
     (`Papers.arxiv_2212_14495.mub5_printed_witness_not_engelLike`); replacing `q` by
     `[1, 1, 1, 0]` proves existence whenever `(a - 1)(b - 1)(a - b) ≠ 0`
     (`Papers.arxiv_2212_14495.mub5_exists_engelLike`).
