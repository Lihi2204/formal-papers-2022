# Formalization of *Decompositions of matrices by using commutators* (`arXiv:2209.03195v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Simion Breaz, Cristian Rafiliu
- **Publication**: *Linear Algebra and its Applications* 663 (2023), DOI `10.1016/j.laa.2022.12.019`
- **Source**: `main.tex` (`arXiv:2209.03195v1`)
- **Umbrella module**: `Papers.arxiv_2209_03195` (`Papers/arxiv_2209_03195.lean`)

## Formalization Notes

### Note 1: Missing Non-Triviality Hypothesis ($1 \ne 0$) in Proposition 3.5(a)

1. **Exact source location**:
   `main.tex` (`arXiv:2209.03195v1`), Section 3.2, line 302
   (definition of nilpotency index $k$) and lines 318–322 (Proposition 3.5(a)).

2. **Mathematical counterexample**:
   Line 302 explicitly defines a (non-unital) subring $S$ of a ring to be *nilpotent of nilpotency
   index $k$* if $S^k = 0$ and $S^{k - 1} \ne 0$. Proposition 3.5 assumes only that $R$ is a unital
   associative ring (`[Ring R]`, per line 211) admitting $r \in R$ with $\mathrm{ad}_r: s \mapsto
   r s - s r$ surjective, and asserts in part (a) that $R_3 = M_3(R)$ is a sum of three nilpotent
   subrings of nilpotency index $3$ ($S_i^3 = 0$ and $S_i^2 \ne 0$).
   In the zero unital ring $R = \{0\}$ (`PUnit`, where $1 = 0$), $\mathrm{ad}_0 : R \to R$ is
   surjective, satisfying every stated hypothesis of Proposition 3.5. However, $M_3(\{0\})$ has a
   single element, so every non-unital subring $S \subseteq M_3(\{0\})$ satisfies $S^2 = \{0\} = 0$,
   and no subring of $M_3(\{0\})$ has nilpotency index $3$.

3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2209_03195.erratum_prop_inner_surj_punit_witness` in
   `Papers/arxiv_2209_03195/InnerDerivation.lean` proves both `(∃ r: PUnit, Function.Surjective
   (Papers.arxiv_2209_03195.innerDerivation r))` and `¬ ∃ S₁ S₂ S₃: NonUnitalSubring
   (Matrix (Fin 3) (Fin 3) PUnit), Papers.arxiv_2209_03195.HasNilpotencyIndex S₁ 3 ∧
   Papers.arxiv_2209_03195.HasNilpotencyIndex S₂ 3 ∧
   Papers.arxiv_2209_03195.HasNilpotencyIndex S₃ 3 ∧ ∀ A, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃,
   A = s₁ + s₂ + s₃` (under standard Lean axioms only).

4. **Sharp amended theorem**:
   `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp` in
   `Papers/arxiv_2209_03195/InnerDerivation.lean` proves Proposition 3.5(a) under the sharp
   additional typeclass hypothesis `[Nontrivial R]` ($1 \ne 0$), using $E_{01} E_{12} = E_{02} \ne
   0$ in the strictly upper triangular subring, its transpose, and its $\mathrm{ad}_r$-shear
   conjugate. Part (b) (`Papers.arxiv_2209_03195.exists_isBraceable_ternarySet_eq_univ`) and
   Corollary 3.6 (`Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_of_infinite`
   and `Papers.arxiv_2209_03195.exists_hasNilpotencyIndex_three_add_decomp_quotient_rankLtIdeal`)
   hold without any added hypothesis, as infinite rank and infinite vector-space dimension
   automatically imply nontriviality.

## Source & Attribution

- **Title**: *Decompositions of matrices by using commutators*
- **Author(s)**: Simion Breaz, Cristian Rafiliu
- **Copyright**: Copyright © 2022 Simion Breaz, Cristian Rafiliu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03195 (`arXiv:2209.03195v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of every
compiled definition, lemma, proposition, corollary, and mathematical remark in `arXiv:2209.03195v1`
over genuine canonical carriers (non-commutative `[Ring R]`, arbitrary infinite-dimensional complex
Hilbert spaces `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]` with
`¬ FiniteDimensional ℂ H`, infinite-rank free `R`-modules `[Module.Free R F]` with
`Infinite (Module.Free.ChooseBasisIndex R F)`, simple quotient rings
`Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV`, bundled non-unital subrings
`NonUnitalSubring`, and trusses `Truss` / `Subtruss`). All paper-level declarations reside strictly
inside `namespace Papers.arxiv_2209_03195`.

### Module Architecture

- **Shared `PaperLib` foundations**:
  - `PaperLib.Algebra.Truss.Basic`: reusable theory of abelian heaps (`AbelianHeap`),
    Prüfer–Baer group retracts (`AbelianHeap.Retract`), associative two-sided trusses (`Truss`),
    ring-induced trusses (`Ring.instTruss`), bundled subtrusses (`Subtruss`), Brzeziński's
    correspondence between braceable trusses and two-sided braces
    (`BraceableTruss.instLeftBraceRetractOne`, `LeftBrace.toBraceableTruss`), and unipotent affine
    coset subtrusses (`NonUnitalSubring.oneAddSubtruss`).
  - `PaperLib.RingTheory.NonUnitalSubring.Idealizer`: shift-indexed multiplicative powers
    `NonUnitalSubring.powSucc` and nilpotency `NonUnitalSubring.IsNilpotent`.
  - `PaperLib.RingTheory.TwoSidedIdeal.Isomorphism`: maximal two-sided ideals
    (`TwoSidedIdeal.IsMaximal`) and quotient simplicity
    (`TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient`).
- **Paper modules (`Papers/arxiv_2209_03195/`)**:
  - `MatrixCommutator.lean`: Section 1 commutator predicates
    (`Papers.arxiv_2209_03195.IsCommutator`, `Papers.arxiv_2209_03195.IsSumOfCommutators`) and
    Section 2 (Lemma 2.1, Lemma 2.2, and Corollary 2.3).
  - `HilbertSpace.lean`: Section 3.1 (Proposition 3.1 and Corollary 3.2, including
    direct proofs under standard Lean axioms of Halmos's sum-of-two-commutators theorem and exact
    `orderOf = 3` continuous linear automorphism decompositions).
  - `InnerDerivation.lean`: Section 3.2 (Lemma 3.3, Lemma 3.4, Proposition 3.5 with Note 1 disproof
    and `[Nontrivial R]` repair, direct proof under standard Lean axioms of Mesyan's Proposition 12,
    unique maximality of `Papers.arxiv_2209_03195.rankLtIdeal hV` and simplicity of
    `Module.End K V ⧸ Papers.arxiv_2209_03195.rankLtIdeal hV`, Corollary 3.6, and Remark 3.7).
  - `TraceNilpotent.lean`: Section 3.3 (Lemma 3.8, Lemma 3.9, Proposition 3.10, and all four
    square-zero / nilpotency-index refinements in Remark 3.11).
