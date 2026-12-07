# The Source Of Primeness Of Rings (`arXiv:2208.04722`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Didem Yeşil and Didem Karalarlıoğlu Camcı, *The Source Of Primeness Of Rings* (`arXiv:2208.04722v2`, submitted 2022-08-09).

## Source & Attribution

- **Title**: *The Source Of Primeness Of Rings*
- **Author(s)**: Didem Yeşil, Didem K. Camcı (Didem Karalarlıoğlu Camcı)
- **Copyright**: Copyright © 2022 Didem Yeşil, Didem K. Camcı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04722 (`arXiv:2208.04722v2`, submitted 2022-08-09); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and corollaries in `main.tex` are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Carrier generality**: Throughout the paper, a "ring" denotes an associative ring not necessarily possessing a multiplicative identity (`NonUnitalRing R` in Mathlib), while unital rings (`Ring R`) and commutative unital rings (`CommRing R`) are distinguished explicitly where assumed (such as Theorem 2.4 and Lemma 2.18(3)).
- **Shared mathematical structures**: Prime and semiprime rings (`IsPrimeRing`, `IsSemiprimeRing`), prime two-sided ideals (`TwoSidedIdeal.IsPrime`), the Baer–McCoy prime radical (`TwoSidedIdeal.primeRadical`), bundled two-sided ideals (`TwoSidedIdeal`), one- and two-sided ideal predicates on non-unital subrings (`NonUnitalSubring.IsLeftIdeal`, `NonUnitalSubring.IsRightIdeal`, `NonUnitalSubring.IsTwoSidedIdeal`), idempotent elements (`IsIdempotentElem`), nilpotent elements (`IsNilpotentElem`, bridged to Mathlib's `IsNilpotent` on unital rings), zero-divisors (`IsLeftZeroDivisor`/`IsRightZeroDivisor`, bridged to Mathlib's `IsLeftRegular`/`IsRightRegular`), non-unital ring homomorphisms (`NonUnitalRingHom`), and ring isomorphisms (`RingEquiv`) are stated directly on canonical shared types.
- **Statement discrepancies**: Two discrepancies in `main.tex` are formally disproved on genuine carriers and documented in [Formalization Notes](#formalization-notes): (1) Lemma 2.18(2) and Corollary 2.20(3) omit `R ≠ {0}` (`Nontrivial R`), refuted on `PUnit` (`not_isLeftZeroDivisor_punit`, `not_isRightZeroDivisor_punit`, `not_isZeroDivisor_punit`) and repaired with `[Nontrivial R]`; (2) the Introduction claim (`main.tex:83`) that $P_R = \{0\}$ occurs only when $R$ is a prime ring is false, refuted on `ℤ × ℤ` (`exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero`).

## Module Overview

- [`Papers/arxiv_2208_04722.lean`](Papers/arxiv_2208_04722/): Root export module re-exporting `Defs` and `Results`.
- [`Papers/arxiv_2208_04722/Defs.lean`](Papers/arxiv_2208_04722/Defs.lean):
  - Definition 2.1 (`sourceOfPrimenessAt` $S_R^a(A)$, `sourceOfPrimenessOf` $P_R(A)$, `sourceOfPrimenessAtUniv` $S_R^a$, `sourceOfPrimeness` $P_R$), the source of semiprimeness (`sourceOfSemiprimenessOf` $S_R(A)$, `sourceOfSemiprimeness` $S_R$), complement characterization (`notMem_sourceOfPrimeness_iff`), and zero-divisor / nilpotency predicates (`IsLeftZeroDivisor`, `IsRightZeroDivisor`, `IsZeroDivisor`, `IsNilpotentElem`) with Mathlib compatibility bridges (`isLeftZeroDivisor_iff_not_isLeftRegular`, `isRightZeroDivisor_iff_not_isRightRegular`, `posPow_eq_pow_succ`, `isNilpotentElem_iff_isNilpotent`).
  - Immediate inferences (`zero_mem_sourceOfPrimenessAt`, `sourceOfPrimenessAt_zero`, `subtype_image_sourceOfPrimenessAt_subset`, `sourceOfPrimenessOf_eq`) and bundled `NonUnitalSubring` structures (`sourceOfPrimenessAtSubring`, `sourceOfPrimenessOfSubring`, `sourceOfPrimenessSubring`).
  - Theorem 2.2 (`sourceOfPrimenessOf_prod`, `sourceOfPrimeness_prod`), Lemma 2.8 (`sourceOfPrimenessOf_anti`, `sourceOfPrimeness_subset_sourceOfPrimenessOf`, `inter_sourceOfPrimenessOf_subset_subtype`), and Theorem 2.10 (`sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf`).
- [`Papers/arxiv_2208_04722/Results.lean`](Papers/arxiv_2208_04722/Results.lean):
  - Theorem 2.4 (`sourceOfPrimeness_subset_sq_eq_zero`), Lemma 2.6 (`sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing`, `sourceOfPrimeness_eq_singleton_zero_of_forall_mul_mul_eq_zero`), Proposition 2.12 (`isRightIdeal_sourceOfPrimenessAtSubring`, `isLeftIdeal_sourceOfPrimenessAtSubring`, `isTwoSidedIdeal_sourceOfPrimenessAtSubring`, `sourceOfPrimenessAtIdeal`), Lemma 2.14 (`isTwoSidedIdeal_sourceOfPrimenessOfSubring`, `isTwoSidedIdeal_sourceOfPrimenessSubring`, `sourceOfPrimenessOfIdeal`, `sourceOfPrimenessIdeal`), Lemma 2.16 (`sourceOfPrimeness_subset_of_isPrime`, `sourceOfPrimenessIdeal_le_of_isPrime`, `sourceOfPrimeness_subset_primeRadical_bot`, `sourceOfPrimenessIdeal_le_primeRadical_bot`, plus `sourceOfSemiprimeness_subset_of_isPrime` and `sourceOfSemiprimeness_subset_primeRadical_bot`), Lemma 2.18 (`sourceOfPrimeness_eq_singleton_zero_of_forall_isIdempotentElem`, `isZeroDivisor_of_mem_sourceOfPrimeness`, `sourceOfPrimeness_eq_singleton_zero_of_ring`), Corollary 2.20 (`eq_zero_of_mem_sourceOfPrimeness_of_isIdempotentElem`, `isNilpotentElem_of_mem_sourceOfPrimeness`, `forall_mem_sourceOfPrimeness_isZeroDivisor`), and Proposition 2.21 (`rangeRestrict_image_sourceOfPrimeness_subset`, `rangeRestrict_image_sourceOfPrimeness_eq_of_injective`, plus ring-isomorphism preservation `image_sourceOfPrimeness_equiv` and `image_sourceOfSemiprimeness_equiv`).
  - Counterexamples and non-vacuity witnesses (`not_isLeftZeroDivisor_punit`, `not_isRightZeroDivisor_punit`, `not_isZeroDivisor_punit` on `PUnit`; `sourceOfPrimeness_int_prod_int`, `not_isPrimeRing_int_prod_int`, and `exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero` on `ℤ × ℤ`; and the non-commutative non-zero-multiplication ring `ℤ × strictUpperTri3Int` satisfying `{0} ⊂ P_R ⊂ R` with an explicit nonzero nilpotent zero-divisor in `P_R` via `exists_nonzero_mem_sourceOfPrimeness_isZeroDivisor_and_isNilpotentElem`).
- [Formalization Notes](#formalization-notes): Formalization notes on the omitted nontriviality hypothesis in zero-divisor statements and the false necessity claim in Section 1 (`main.tex:83`).

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Didem Yeşil and Didem Karalarlıoğlu Camcı, *The Source Of Primeness Of Rings* (`arXiv:2208.04722v2`, submitted 2022-08-09).

### 1. Omitted Nontriviality Hypothesis in Lemma 2.18(2) and Corollary 2.20(3)

- **Source location**: `main.tex`, Lemma 2.18(2) (line 215: *"If $a \in P_R$, then $a$ is a zero divisor element"*) and Corollary 2.20(3) (line 233: *"Every element in $P_R$ is zero divisor element"*).
- **Discrepancy**: In Section 1 (`main.tex:61-64`), an element $a \in R$ is defined to be a right (*resp.* left) zero-divisor if there exists a **nonzero** element $b \in R$ such that $ba = 0$ (*resp.* $ab = 0$). In the proof of Lemma 2.18(2) (`main.tex:222`), the authors explicitly invoke $R \neq (0)$ (*"Also, since $R \neq (0)$..."*), but $R \neq (0)$ is omitted from the statements of Lemma 2.18(2) and Corollary 2.20(3).
- **Counterexample**: Over the trivial zero ring $R = \{0\}$ (`PUnit`), $0 \in P_R$ (`zero_mem_sourceOfPrimeness_punit`), yet $R$ contains no nonzero element $b \in R$, so $0$ is neither a left nor a right zero-divisor (`not_isLeftZeroDivisor_punit`, `not_isRightZeroDivisor_punit`, and `not_isZeroDivisor_punit` in [`Papers/arxiv_2208_04722/Results.lean`](Papers/arxiv_2208_04722/Results.lean)).
- **Resolution**: Adding `[Nontrivial R]` ($R \neq \{0\}$) restores the exact statements in `isZeroDivisor_of_mem_sourceOfPrimeness` and `forall_mem_sourceOfPrimeness_isZeroDivisor` in [`Papers/arxiv_2208_04722/Results.lean`](Papers/arxiv_2208_04722/Results.lean).

### 2. False Necessity Claim for Trivial Source of Primeness in Section 1

- **Source location**: `main.tex`, Section 1 (line 83: *"The triviality of $P_R$ is only possible when $R$ is a prime ring"*).
- **Discrepancy**: While every prime ring satisfies $P_R = \{0\}$ (Lemma 2.6 and Lemma 2.16(1)), the converse fails under all standing hypotheses of the paper — indeed, Lemma 2.18(3) (`main.tex:216`) shows that *every* unital ring satisfies $P_R = \{0\}$, and Lemma 2.18(1) (`main.tex:214`) shows that *every* Boolean ring satisfies $P_R = \{0\}$, regardless of primeness.
- **Counterexample**: Over the nontrivial commutative unital ring $R = \mathbb{Z} \times \mathbb{Z}$, we have $P_{\mathbb{Z} \times \mathbb{Z}} = \{0\}$ (`sourceOfPrimeness_int_prod_int`) while $\mathbb{Z} \times \mathbb{Z}$ is not a prime ring (`not_isPrimeRing_int_prod_int`, witnessed by $(1, 0) \cdot r \cdot (0, 1) = (0, 0)$ for all $r$). Combined in the standard-Lean-axioms disproof `Papers.arxiv_2208_04722.exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero` in [`Papers/arxiv_2208_04722/Results.lean`](Papers/arxiv_2208_04722/Results.lean).
- **Resolution**: Only the sufficient direction (prime ring $\implies P_R = \{0\}$) holds and is formalized in `sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing` and `sourceOfPrimeness_eq_singleton_zero_of_forall_mul_mul_eq_zero`.
