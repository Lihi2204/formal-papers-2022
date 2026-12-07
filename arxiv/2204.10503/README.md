# Centrally Essential Semirings (`arXiv:2204.10503`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Centrally Essential Semirings*
- **Author(s)**: Oleg Lyubimtsev, Askar Tuganbaev
- **Copyright**: Copyright © 2022 Oleg Lyubimtsev, Askar Tuganbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10503 (`arXiv:2204.10503v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All formalizable definitions, propositions, lemmas, theorems, corollaries, examples, and remarks
from `main.tex` (`arXiv:2204.10503`) are proved unconditionally
under standard Lean axioms with zero `sorry`s and zero external theorem axioms.

The two open questions in Section 4 (`main.tex`, lines 257–260) are non-asserted open problems
and are recorded below for completeness:
- **Open Question 4.2**: Existence of non-commutative semisubtractive centrally essential semirings
  without nonzero nilpotent elements (cf. Proposition 2.1, which requires additive cancellativity).
- **Open Question 4.3**: Existence of non-commutative centrally essential group semirings without
  zero-divisors over groups of nilpotence class `n > 2` (cf. Proposition 3.1).

Two minor statement discrepancies identified in the source preprint (Corollary 2.4 nontriviality
hypothesis and Example 2.5 identification of $D(S_{25})$) are documented with formal
counterexamples in [Formalization Notes](#formalization-notes).

## Module Overview

### Shared Mathematical Foundations (`PaperLib`)

- `PaperLib/Algebra/Semiring/CentrallyEssential/Basic.lean`: `Semiring.IsCentrallyEssential`,
  `Semiring.IsSemisubtractive`, `Semiring.IsChermnykhReduced`, `Semiring.IsSemiprimeSemiring`,
  `Semiring.IsComplementedIdempotent`, `RingHom.IsRingOfDifferences`, one-sided zero-divisor
  symmetry, centrality of complemented idempotents, matrix and block-triangular
  non-central-essentiality, and the Grothendieck ring of differences
  `Algebra.GrothendieckAddGroup`.
- `PaperLib/Algebra/Semiring/CentrallyEssential/Commutativity.lean`: Markov–Tuganbaev
  commutativity of centrally essential rings with reduced center, four-way semiprime equivalence,
  commutativity via `Algebra.GrothendieckAddGroup`, central essentiality of finite group semirings
  for nilpotency class `≤ 2` (`MonoidAlgebra.centerSum`, `TauCeti.MonoidAlgebra.augmentation`),
  multiplicatively cancellative and division semiring commutativity, and separating sharpness
  witnesses (`ℕ`, `BoolSemifield`, `ℚ≥0[Q₈]`, `ℚ[Q₈]`).

### Paper Formalization (`Papers.arxiv_2204_10503`)

- `Papers/arxiv_2204_10503/SubsetSemiring.lean`: Example 1.1 (`FiveSemigroup` and its
  `32`-element `SubsetSemiring`).
- `Papers/arxiv_2204_10503/Example25.lean`: Corollary 2.4 at rank `3` (`M_3(ℤ)`, `T_3(ℤ)`) and
  Example 2.5 (`S₂₅` and its ring of differences `R₂₅`).
- `Papers/arxiv_2204_10503/Example26Ring.lean`: Example 2.6 (`mat26` and the centrally essential
  `7 × 7` integer matrix ring `R₂₆`).
- `Papers/arxiv_2204_10503/Example26Subsemirings.lean`: Example 2.6 (`S₁`, `S₂`, and their rings
  of differences `D(S₁) ≃+* R₂₆` and `D(S₂) ≃+* R₂₆`).
- `Papers/arxiv_2204_10503/QuaternionSemiring.lean`: Example 3.2 presentation and five conjugacy
  classes of `QuaternionGroup 2`, explicit class-sum identities on `MonoidAlgebra.centerSum`,
  augmentation kernel on `TauCeti.MonoidAlgebra.augmentation`, ring-of-differences embedding
  `nnratToRatQ8`, tuple Wedderburn isomorphism `wedderburnEquiv`, orthogonal central idempotents
  `ePlus`/`eMinus`, and Theorem 1.2 witness.
- `Papers/arxiv_2204_10503/MainResults.lean`: Paper-level theorems, propositions, corollaries,
  remarks, and discrepancy counterexamples covering Sections 1–4.

## Correspondence With `main.tex`

| Source Item (`main.tex`) | Primary Lean Declaration(s) |
| :--- | :--- |
| §1 Defs (`IsCentrallyEssential`, `IsChermnykhReduced`, `IsRingOfDifferences`, zero-divisors) | `Semiring.IsCentrallyEssential`, `Semiring.IsChermnykhReduced`, `chermnykhReduced_iff_isReduced_ring`, `RingHom.IsRingOfDifferences`, `ringOfDifferences_unique_over`, `oneSidedZeroDivisor_iff_twoSidedZeroDivisor` |
| Example 1.1 (`Sub(M)`) | `FiveSemigroup`, `SubsetSemiring`, `SubsetSemiring.subsetSemiring_card`, `SubsetSemiring.subsetSemiring_isZeroSumFree`, `SubsetSemiring.subsetSemiring_add_idem`, `SubsetSemiring.subsetSemiring_mul_idem`, `SubsetSemiring.center_filter_eq_explicit`, `SubsetSemiring.subsetSemiring_centrallyEssential`, `SubsetSemiring.subsetSemiring_not_commutative` |
| Theorem 1.2 (existence & `D(S)` criterion) | `theorem_1_2_existence`, `theorem_1_2_grothendieck`, `theorem_1_2_ringOfDifferences`, `isReduced_of_isRingOfDifferences` |
| §2 Defs & Proposition 2.1 | `Semiring.IsSemiprimeSemiring`, `Semiring.IsSemisubtractive`, `proposition_2_1_grothendieck`, `proposition_2_1_tfae` |
| Remark 2.2 | `remark_2_2_subsetSemiring`, `remark_2_2_quaternionSemiring` |
| Proposition 2.3 | `proposition_2_3_complementedIdempotent`, `proposition_2_3` |
| Corollary 2.4 | `corollary_2_4_matrix`, `corollary_2_4_upperTriangular`, `erratum_corollary_2_4_trivial_semiring` |
| Example 2.5 | `S₂₅`, `mem_center_S₂₅_iff`, `S₂₅_centrallyEssential`, `R₂₅`, `ringOfDifferencesEquiv₂₅`, `R₂₅_lt_blockTriangular`, `R₂₅_idempotent_eq_zero_or_one`, `isEmpty_grothendieck_S₂₅_ringEquiv_matrix`, `not_isCentrallyEssential_grothendieck_S₂₅`, `example_2_5_summary` |
| Example 2.6 | `R₂₆`, `R₂₆_centrallyEssential`, `S₁`, `S₁_noZeroDivisors`, `not_isCentrallyEssential_S₁`, `ringOfDifferencesEquiv₁`, `S₂`, `S₂_centrallyEssential`, `ringOfDifferencesEquiv₂`, `example_2_6_summary` |
| Lemma 2.7 & Proposition 2.8 | `lemma_2_7_grothendieck`, `lemma_2_7_ringOfDifferences`, `proposition_2_8_grothendieck`, `proposition_2_8`, `nonCancelAdd_grothendieck_witness` |
| Proposition 3.1 | `proposition_3_1_noZeroDivisors`, `proposition_3_1_groupSemiring` |
| Example 3.2 (`ℚ≥0[Q₈]`) & §3.3 | `q8_card`, `mem_center_q8_iff`, `conjClass_q8_*`, `centerSum_q8_eq`, `single_*_mul_centerSum`, `MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo`, `MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo`, `Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat`, `wedderburnEquiv`, `MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo`, `MonoidAlgebra.not_isCentrallyEssential_rat_quaternionGroupTwo` |
| §4 Remark 4.1 & Division Semirings | `remark_4_1_leftCancelMulZero`, `remark_4_1_rightCancelMulZero`, `corollary_4_1_divisionSemiring`, `divisionSemiringToSemifield`, `divisionSemiring_non_ring_witnesses` |

## Formalization Notes

This document records statement discrepancies observed while formalizing Oleg Lyubimtsev and
Askar Tuganbaev, *Centrally Essential Semirings* (`arXiv:2204.10503`, compiled source
`main.tex`).

### 1. Corollary 2.4 (`main.tex`, line 115): Omitted Nontriviality Hypothesis

- **Source statement**: *"If $S$ is an additively cancellative semiring, then the semiring $M_n(S)$
  of all matrices and the semiring $T_n(S)$ of all upper triangular matrices over $S$ are not
  centrally essential for $n \ge 2$."*
- **Discrepancy**: The proof implicitly assumes $1 \neq 0$ in $S$ so that the matrix unit $E_{11}$
  fails to commute with $E_{12}$ (as $E_{11} E_{12} = E_{12} \neq 0 = E_{12} E_{11}$). If $S$ is
  the trivial (one-element) semiring $\{0\}$ with $1 = 0$, then $S$ is additively cancellative, yet
  $M_n(S)$ and $T_n(S)$ are also one-element semirings and therefore vacuously centrally
  essential.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2204_10503.erratum_corollary_2_4_trivial_semiring` in
    `Papers/arxiv_2204_10503/MainResults.lean` establishes for every `n : ℕ` that `ZMod 1` satisfies
    `IsCancelAdd (ZMod 1)` while both `Matrix (Fin n) (Fin n) (ZMod 1)` and
    `Matrix.blockTriangularSubsemiring (ZMod 1) (_root_.id : Fin n → Fin n)` satisfy
    `Semiring.IsCentrallyEssential`.
  - Repaired statements: `Papers.arxiv_2204_10503.corollary_2_4_matrix` and
    `Papers.arxiv_2204_10503.corollary_2_4_upperTriangular` (backed by
    `Matrix.not_isCentrallyEssential_fin` and
    `Matrix.not_isCentrallyEssential_blockTriangular_fin`) include the missing `[Nontrivial S]`
    hypothesis.

### 2. Example 2.5 (`main.tex`, line 151): Identification and Idempotents of $D(S)$

- **Source statement**: *"However, the ring of differences $D(S) = M_3(\mathbb{Z})$ is not a
  centrally essential ring, since the ring has non-central idempotents."*
- **Discrepancy**: Every generator of the semiring $S = S_{25}$ in Example 2.5 is an upper
  triangular $3 \times 3$ integer matrix with constant diagonal ($\alpha = a_{11} = a_{22} =
  a_{33}$). Differences $X - Y$ of elements $X, Y \in S_{25}$ preserve both upper triangularity
  and equal diagonal entries, so the subring generated by $S_{25}$ inside $M_3(\mathbb{Z})$ is
  the strictly smaller ring
  \[
    R_{25} = \left\{ \begin{pmatrix} \alpha & a & b \\ 0 & \alpha & c \\ 0 & 0 & \alpha
    \end{pmatrix} \;\middle|\; \alpha, a, b, c \in \mathbb{Z} \right\} \subsetneq T_3(\mathbb{Z})
    \subsetneq M_3(\mathbb{Z}).
  \]
  Consequently:
  1. $D(S_{25})$ is canonically ring-isomorphic to $R_{25}$, not $M_3(\mathbb{Z})$, and in fact no
     ring isomorphism $D(S_{25}) \simeq M_3(\mathbb{Z})$ exists at all (even abstractly).
  2. Every idempotent $e \in R_{25}$ satisfies $\alpha^2 = \alpha$, forcing $\alpha \in \{0, 1\}$
     and then $a = c = b = 0$, so $R_{25}$ (and $D(S_{25})$) has only the trivial central
     idempotents $0$ and $1$.
  3. The qualitative conclusion of Example 2.5 remains true for a different reason: $R_{25}$ is
     not centrally essential because the strictly upper-triangular matrix $E_{01} \in R_{25}$ has
     no nonzero central multiple (multiplying $E_{01}$ by any central element
     $\mathrm{mat}_{25}(\alpha, 0, b, 0)$ yields $\mathrm{mat}_{25}(0, \alpha, 0, 0)$, which is
     central only when $\alpha = 0$, i.e., when the product vanishes).
- **Formalized counterexample & proof**:
  - `Papers.arxiv_2204_10503.ringOfDifferencesEquiv₂₅`, `R₂₅_ne_top`, and
    `R₂₅_lt_blockTriangular` in `Papers/arxiv_2204_10503/Example25.lean` prove
    `Algebra.GrothendieckAddGroup S₂₅ ≃+* R₂₅` and `R₂₅ < T_3(ℤ)`.
  - `R₂₅_idempotent_eq_zero_or_one` and `R₂₅_idempotent_mem_center` prove every idempotent in
    $R_{25}$ is `0` or `1` (hence central), yielding `isEmpty_grothendieck_S₂₅_ringEquiv_matrix`.
  - `not_isCentrallyEssential_R₂₅` and `not_isCentrallyEssential_grothendieck_S₂₅` verify the
    intended negative conclusion that $D(S_{25})$ is not centrally essential.

### 3. Formalization Notes (Terminology and Standing Conventions)

- **"Reduced" semiring (§1, line 65 vs. Proposition 2.1(3), line 86)**: Section 1 defines a
  semiring to be *reduced* when $x^2 + y^2 = xy + yx \implies x = y$
  (`Semiring.IsChermnykhReduced`), whereas Proposition 2.1(3) and Remark 2.2 refer explicitly to
  semirings *"without non-zero nilpotent elements"* (`IsReduced`). Every
  `Semiring.IsChermnykhReduced` semiring is `IsReduced` (`Semiring.IsChermnykhReduced.to_isReduced`),
  and the two coincide for rings and via the Grothendieck completion for additively cancellative
  semirings, whereas `ℕ∞` and `SubsetSemiring` separate them
  (`PaperLib/Algebra/Semiring/CentrallyEssential/Basic.lean`,
  `Papers/arxiv_2204_10503/SubsetSemiring.lean`).
- **Standing embeddability into $D(S)$ and Proposition 2.8 (§2, lines 119, 174)**: The paper
  defines the ring of differences $D(S)$ so that $S$ is a subsemiring of $D(S)$
  (`RingHom.IsRingOfDifferences ι`), which holds in `Algebra.GrothendieckAddGroup S` precisely
  under `[IsCancelAdd S]`. Moreover, when $S$ embeds into $D(S)$, absence of zero-divisors in
  $D(S)$ already forces $S$ to have no zero-divisors (`noZeroDivisors_of_isRingOfDifferences`), so
  `proposition_2_8` and `proposition_2_8_grothendieck` strictly generalize Proposition 2.8 by
  omitting the redundant assumption `NoZeroDivisors S`. Conversely,
  `nonCancelAdd_grothendieck_witness` (`Papers/arxiv_2204_10503/MainResults.lean`) records that
  without `IsCancelAdd`, `MonoidAlgebra BoolSemifield (QuaternionGroup 2)` is non-commutative and
  centrally essential without zero-divisors while its Grothendieck completion collapses to `{0}`.
- **Division semirings (§4, line 253)**: Section 4 defines a division semiring to be one that is
  not a ring. Formalizing `corollary_4_1_divisionSemiring` and `divisionSemiringToSemifield` for
  arbitrary `[DivisionSemiring S] [Semiring.IsCentrallyEssential S]` strictly generalizes the
  statement to include division rings as well, while `divisionSemiring_non_ring_witnesses` checks
  non-vacuity on strict non-ring division semirings (`ℚ≥0` and `BoolSemifield`).
