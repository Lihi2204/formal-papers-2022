# Jeff Smith's Theory of Ideals (`arXiv:2208.07941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert R. Bruner and Daniel C. Isaksen, *Jeff Smith's Theory of Ideals*
(`arXiv:2208.07941v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Jeff Smith's Theory of Ideals*
- **Author(s)**: Robert R. Bruner, Daniel C. Isaksen
- **Copyright**: Copyright © 2022 Robert R. Bruner, Daniel C. Isaksen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07941 (`arXiv:2208.07941v1`); arXiv math.AT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

This formalization covers all sound compiled mathematical definitions, lemmas, constructions, and
remarks in `arXiv:2208.07941v1` under standard Lean axioms, together with compiling disproofs of
two discrepancies in the source text: (i) a repairable whiskering transposition in Section 2,
Lemma 2(6) (`main.tex:378`), and (ii) the unproved Section 3 talk theorem (`main.tex:512`, lines
512–521), which fails at the triangulated homotopy level as noted by the authors in Section 4,
Item 6 (`main.tex:562`).

1. **Enriched Ideals and Central Bimodule Homomorphisms (Section 2)**:
   In an arbitrary monoidal category `V`, an `EnrichedIdeal R` of a monoid object `R : Mon V` is a
   `V`-enriched category on two objects `{a, b}` with hom-objects `R` on `(a, a)`, `(a, b)`, `(b, b)`
   and `I` on `(b, a)` whose `R ⊗ R ⟶ R` compositions agree with the multiplication of `R`. We
   derive unitality, all 16 associativity squares, the coincidence `j_L = j_R = j`, the centrality
   identity `(I ◁ j) ≫ μ_R = (j ▷ I) ≫ μ_L`, and the sharp whiskered relations
   `ν_L = (R.X ◁ j) ≫ μ` and `ν_R = (j ▷ R.X) ≫ μ`, establishing the equivalence of categories
   `enrichedIdealCatEquivalence : EnrichedIdeal R ≌ SmithIdeal R` between enriched Ideals and
   central `R`-`R`-bimodule morphisms `j : I ⟶ Bimod.regular R`.

2. **Homotopy Obstruction vs. Sharp Discrete & DGA Equivalences (Sections 1, 3, and 4)**:
   Section 3 records an unproved claim from Jeff Smith's 2006 talk asserting an equivalence between
   Ideals of `R` and rings under `R` via cofiber and fiber. As Bruner and Isaksen themselves note
   in Section 4 (Item 6), this equivalence fails in general at the triangulated homotopy level: in
   the symmetric monoidal closed tensor-triangulated category `PeriodicVectorCat ℚ` (which
   satisfies all Section 1 ambient hypotheses, `periodicVectorCatRat_standingHypotheses`),
   `SmithIdeal unitMonPeriodicRat` and `EnrichedIdeal unitMonPeriodicRat` are not equivalent to
   `Under unitMonPeriodicRat` (`isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat`,
   `isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat`), and the non-isomorphic algebras
   `ℚ[ε]/(ε²)` and `ℚ × ℚ` under `ℚ` share the same triangulated fiber Smith Ideal `(ℚ, 0)`
   (`dualNum_prod_same_fiber_smithIdeal`). In the discrete algebraic setting `ModuleCat.{u} k`,
   `quotientMonObj_unique` and `existsUnique_quotientMonObj` show that the quotient map
   `R ⟶ R/I` makes `R/I` a ring in a unique way, `isZero_quotientMon_unit` verifies that
   `R/I(μ) = 0`, and cokernel and kernel form an adjunction
   `cokernelKernelAdjunction : cokernelUnderFunctor R ⊣ kernelSmithIdealFunctor R` that restricts
   to categorical equivalences `monoSmithIdealEquivSurjUnder : MonoSmithIdeal R ≌ SurjUnder R` and
   `monoEnrichedIdealEquivSurjUnder : MonoEnrichedIdeal R ≌ SurjUnder R` between monomorphic Ideals
   and surjective ring maps under `R`. In the differential graded algebra setting (Section 4,
   Item 7), `isDGAlgebra_sqZeroDiff_iff` and `isDGAlgebra_sqZeroDiff_iff_isSmithCentral` prove that
   the trivial square-zero extension `TrivSqZeroExt A M` with differential `(a, m) ↦ (j m, 0)` is
   a differential graded algebra if and only if `j` is a Smith-central bimodule map.

3. **Standard Constructions & Benchmarks (Section 4)**:
   We formalize automatic Smith-centrality of monomorphic bimodule maps (`isSmithCentral_of_mono`),
   the criterion that `μ : R ⊗ R ⟶ R` is Smith-central if and only if `μ` is an isomorphism
   (`isSmithCentral_mulBimodHom_iff_isIso`) with a negative witness on `ℚ × ℚ`, terminal unit and
   initial zero Ideals (`SmithIdeal.isTerminalUnit`, `SmithIdeal.isInitialZero`), uniqueness of
   `(R, 𝟙_R)` as the Ideal generated by `μ` (`SmithIdeal.isoUnitOfMulFactors`), creation of
   connected limits, pullbacks, and cofiltered inverse limits
   (`hasLimitsOfShape_smithIdeal_of_isCofiltered`), and the non-unit, non-zero multiplication-by-`2`
   Ideal `eilenbergMacLaneIntTwoIdeal` on the integral Eilenberg–MacLane commutative ring spectrum
   `Hℤ` in `TauCeti.SymmetricSpectrum`.

## Formalization Notes

- **Section 2, Lemma 2(6) — transposed whiskered identities (`main.tex:378`, `main.tex:462`, `arXiv:2208.07941v1`)**:
  Line 378 states the outer whiskered identities as `ν_L = j μ_L = μ (j ∧ 1)` and
  `ν_R = j μ_R = μ (1 ∧ j)`, transposing `j ∧ 1` and `1 ∧ j` (since `ν_L : R ∧ I → R` whereas
  `μ (j ∧ 1) : I ∧ R → R`, and even when `I = R`, neither transposed identity holds in general).
  Additionally, `main.tex:462` cites associativity square `baab` where the displayed diagram on
  lines 464–478 deriving `ν_R = j μ_R` uses square `abba` (while `baab` gives `ν_L = j μ_L`).
  - **Counterexample (standard Lean axioms)**: In
    [`Papers/arxiv_2208_07941/Constructions.lean`](Papers/arxiv_2208_07941/Constructions.lean), `upperTriRatMon` models the
    algebra of $2 \times 2$ upper-triangular matrices over $\mathbb{Q}$ in `PeriodicVectorCat ℚ`,
    `upperTriErratumEnrichedIdeal` constructs an enriched Ideal whose underlying object equals
    `upperTriRatMon.X` definitionally (`upperTriErratumEnrichedIdeal_I`), and
    `Papers.arxiv_2208_07941.upperTriErratum_νL_ne_transposed` and
    `Papers.arxiv_2208_07941.upperTriErratum_νR_ne_transposed` prove
    `ν_L ≠ (j ▷ R) ≫ μ` and `ν_R ≠ (R ◁ j) ≫ μ`.
  - **Sharp repaired statements**: In
    [`Papers/arxiv_2208_07941/EnrichedIdeal.lean`](Papers/arxiv_2208_07941/EnrichedIdeal.lean),
    `Papers.arxiv_2208_07941.EnrichedIdeal.νL_eq_whiskerLeft_j_comp_mul` proves
    `ν_L = (R.X ◁ j) ≫ μ[R.X]` and
    `Papers.arxiv_2208_07941.EnrichedIdeal.νR_eq_whiskerRight_j_comp_mul` proves
    `ν_R = (j ▷ R.X) ≫ μ[R.X]`, matching the paper's proof diagram on lines 479–492.

- **Section 3, Main Theorem — triangulated homotopy obstruction (`main.tex:512`, `main.tex:562`, `arXiv:2208.07941v1`)**:
  Section 3 (`main.tex:512`, lines 512–521, also writing `Cof(f)` for `Cof(j)` at `main.tex:515`)
  records an unproved claim from Jeff Smith's 2006 talk asserting an equivalence between the
  category of Ideals of `R` and the category of rings under `R` via cofiber and fiber. As Bruner
  and Isaksen observe in Section 4, Item 6 (`main.tex:562`, lines 562–564), this equivalence fails
  in general at the triangulated homotopy level.
  - **Disproof (standard Lean axioms)**: In
    [`Papers/arxiv_2208_07941/TriangulatedObstruction.lean`](Papers/arxiv_2208_07941/TriangulatedObstruction.lean),
    `Papers.arxiv_2208_07941.periodicVectorCatRat_standingHypotheses` verifies that
    `PeriodicVectorCat ℚ` satisfies all standing Section 1 ambient-category hypotheses (symmetry,
    monoidal closedness with natural self-enriched tensors and cotensors, triangulation, and
    tensor-triangulation). Over the unit `unitMonPeriodicRat`,
    `Papers.arxiv_2208_07941.isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat` and
    `Papers.arxiv_2208_07941.isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat` prove that
    neither `SmithIdeal unitMonPeriodicRat` nor `EnrichedIdeal unitMonPeriodicRat` is equivalent to
    `Under unitMonPeriodicRat`, and `Papers.arxiv_2208_07941.dualNum_prod_same_fiber_smithIdeal`
    proves that the non-isomorphic algebras `ℚ[ε]/(ε²)` (`dualNumUnderPeriodicRat`) and `ℚ × ℚ`
    (`prodUnderPeriodicRat`) share the same triangulated fiber Ideal
    `zeroUnitSmithIdealPeriodicRat`.
  - **Downstream results not formalized**: none (the paper proves no downstream results depending
    on the Section 3 triangulated equivalence at `main.tex:512`; sharp discrete and DGA
    counterparts are proved in `QuotientEquivalence.lean` and `SquareZeroDGA.lean`).
  - **Sharp algebraic and DGA counterparts**: In
    [`Papers/arxiv_2208_07941/QuotientEquivalence.lean`](Papers/arxiv_2208_07941/QuotientEquivalence.lean),
    `cokernelKernelAdjunction`, `monoSmithIdealEquivSurjUnder`, and
    `monoEnrichedIdealEquivSurjUnder` establish the sharp adjunction and categorical equivalences in
    `ModuleCat.{u} k`. In [`Papers/arxiv_2208_07941/SquareZeroDGA.lean`](Papers/arxiv_2208_07941/SquareZeroDGA.lean),
    `isDGAlgebra_sqZeroDiff_iff` and `isDGAlgebra_sqZeroDiff_iff_isSmithCentral` characterize
    Smith-centrality via two-term square-zero differential graded algebras.

## Module Structure

| Source Section | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Section 2 (Ideals & Reduction Lemma) | [`Papers/arxiv_2208_07941/EnrichedIdeal.lean`](Papers/arxiv_2208_07941/EnrichedIdeal.lean) | `SmithObj`, `EnrichedIdeal`, `outerTensorBimod`, `IsSmithCentral`, `SmithIdeal`, `enrichedIdealEquivSmithIdeal`, `enrichedIdealCatEquivalence` |
| Section 3 & Section 4 (Discrete Quotients & Kernels) | [`Papers/arxiv_2208_07941/QuotientEquivalence.lean`](Papers/arxiv_2208_07941/QuotientEquivalence.lean) | `quotientMon`, `quotientMonObj_unique`, `existsUnique_quotientMonObj`, `isZero_quotientMon_unit`, `quotientMk`, `quotientMk_universal`, `cokernelKernelAdjunction`, `monoSmithIdealEquivSurjUnder`, `monoEnrichedIdealEquivSurjUnder` |
| Section 4, Item 7 (Square-Zero DGAs) | [`Papers/arxiv_2208_07941/SquareZeroDGA.lean`](Papers/arxiv_2208_07941/SquareZeroDGA.lean) | `sqZeroGrading`, `sqZeroDiff`, `isDGAlgebra_sqZeroDiff_iff`, `MonAlgCarrier`, `BimodModCarrier`, `isDGAlgebra_sqZeroDiff_iff_isSmithCentral` |
| Sections 1, 3, and 4, Item 6 (Triangulated Obstruction) | [`Papers/arxiv_2208_07941/TriangulatedObstruction.lean`](Papers/arxiv_2208_07941/TriangulatedObstruction.lean) | `periodicVectorCatRat_standingHypotheses`, `aut_smithIdeal_unitMonPeriodicRat_dichotomy`, `isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat`, `isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat`, `dualNum_prod_same_fiber_smithIdeal` |
| Section 4 (Constructions, `Hℤ` Benchmark & Section 2 Counterexample) | [`Papers/arxiv_2208_07941/Constructions.lean`](Papers/arxiv_2208_07941/Constructions.lean) | `isSmithCentral_of_mono`, `isSmithCentral_mulBimodHom_iff_isIso`, `SmithIdeal.isoUnitOfMulFactors`, `hasLimitsOfShape_smithIdeal_of_isCofiltered`, `eilenbergMacLaneIntTwoIdeal`, `upperTriErratum_νL_ne_transposed`, `upperTriErratum_νR_ne_transposed` |
| Umbrella Export | [`Papers/arxiv_2208_07941.lean`](Papers/arxiv_2208_07941/) | Re-exports all modules above in `namespace Papers.arxiv_2208_07941` |
