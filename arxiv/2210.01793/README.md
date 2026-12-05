# On the Critical Group of Hinge Graphs (`arXiv:2210.01793v3`)

## Source & Attribution

- **Title**: *On the critical group of hinge graphs*
- **Author(s)**: Aren Martinian, Andrés R. Vindas-Meléndez
- **Copyright**: Copyright © 2022 Aren Martinian, Andrés R. Vindas-Meléndez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01793 (`arXiv:2210.01793v3`; submitted 2022-10-04, revised 2023-09-20, arXiv math.CO)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sound compiled mathematical definitions, propositions, lemmas,
theorems, corollaries, and numerical examples in `arxiv.tex`
(`arXiv:2210.01793v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axiomatizations (`megatheorem`s) and zero open-conjecture
assumptions. General graph-theoretic chip-firing foundations (critical group degree-zero quotient
bridge, Kirchhoff matrix-tree order formula, unique `q`-reduced representatives, and single-edge
toggle subgroup index divisibility bounds) and finite abelian invariant-factor infrastructure are
reused directly from `Mathlib`, `TauCeti`, and `PaperLib/`.

In Section 2, Lemma 2.11 (`\label{lemma:bgcd}`, `arxiv.tex:354-366`) and Remark 2.12
(`arxiv.tex:368-370`) hold verbatim and are proved in `Papers.arxiv_2210_01793.gcd_lcm_div_eq_one`,
`Papers.arxiv_2210_01793.gcd_erase_lcm_div_eq`,
`Papers.arxiv_2210_01793.gcd_erase_lcm_div_eq_one_iff`, and
`Papers.arxiv_2210_01793.gcd_erase_lcm_div_eq_one_of_exists_dvd`. Two localized Section 2
omissions—Proposition 2.9 (`\label{thm:obs2a}`, `arxiv.tex:323-327`) and Lemma 2.13
(`\label{thm:invariantgcd}`, `arxiv.tex:377-379`)—are documented below with compiling
counterexamples, positive witnesses, and proved repairs.

In Section 4, Theorem 4.1 (`\label{thm:general_order}`), Remark 4.2, Proposition 4.3
(`\label{diffdelta}`), Theorem 4.4 (`\label{thm:diffepsilon}`), Remark 4.5 (`\label{rmk:lcmep}`),
the three individual constructions of Theorem 4.6(i)–(iii) (`\label{thm:diffcyclebasis}`,
`Papers.arxiv_2210_01793.diffcyclebasis_item_one`,
`Papers.arxiv_2210_01793.diffcyclebasis_item_two`,
`Papers.arxiv_2210_01793.diffcyclebasis_item_three`), Example 4.7
(`Papers.arxiv_2210_01793.example_4_7_i`, `Papers.arxiv_2210_01793.example_4_7_ii`,
`Papers.arxiv_2210_01793.example_4_7_iii`), Lemma 4.8 (`\label{thm:gcd}`), and Example 4.10
(`Papers.arxiv_2210_01793.example_4_10_H4_4_4_6_6_24_7`,
`Papers.arxiv_2210_01793.example_4_10_divisor_orders`) are all proved unconditionally. Meanwhile,
the general direct-sum structure formula Theorem 4.9 (`\label{thm:critical}`,
`arxiv.tex:1001-1008`) does not hold in full generality as stated: it is refuted by public
standard-Lean-axioms counterexamples (`## Refuted Key Results` and `## Formalization Notes`) and
replaced by the exact Smith normal form invariant-factor decomposition
(`Papers.arxiv_2210_01793.criticalGroup_hingeGraph_equiv` and
`Papers.arxiv_2210_01793.invariantFactors_criticalGroup_hingeGraph`).

All fifteen PDF figures referenced by `\includegraphics` in `arxiv.tex`
(`Figures/Divisors.pdf` through `fignew.pdf`, Figures 1–15) were
inspected, and every mathematical construction, chip-firing process, and numerical example
illustrated in those figures (including `H_{5,3}`, `H_{2,3,4}`, `H_{4,4}`, `H_{4,4,7}`,
`H_{2,6,6}`, `H_{2,3,6,6}`, and the three-cycle `η` non-example) is verified formally in Lean 4.
(`Figures/figconjecture.pdf` is an unreferenced leftover file not included in `arxiv.tex`.)
Section 5 (`Further Directions`) consists solely of open research questions rather than mathematical
claims.

## Refuted Key Results

- **Theorem 4.9 (`\label{thm:critical}`, `arxiv.tex:1001-1008`, `arXiv:2210.01793v3`)**:
  Claims that for every hinge graph `H_{k_1-1, …, k_n-1}`, `K(H)` is isomorphic to the direct sum
  `⨁_p Z/α_p Z ⊕ ⨁_q Z/β_q Z ⊕ ⨁_r Z/γ_r Z ⊕ Z/(lcm(|ε_{x,y,i}|))Z` formed by combining all
  three bullets of Theorem 4.6. Refuted in general in both directions by
  `Papers.arxiv_2210_01793.not_thm_critical_H4_6_12`
  (`Papers.arxiv_2210_01793.critical_counterexample_H4_6_12`: for `k = ![5, 7, 13]` with
  `d = [4, 6, 12]`, unique-cycle factors `γ = [2, 2, 2]` and `lcm(|ε_{x,y,i}|) = 216` overcount
  the group as `(ZMod 2)^3 × ZMod 216` of rank `4` and order `1728`, whereas
  `AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 216]`,
  `AddGroup.rank = 2`, and `Nat.card = 432`),
  `Papers.arxiv_2210_01793.not_thm_critical_H6_10_15_30`
  (`Papers.arxiv_2210_01793.critical_counterexample_H6_10_15_30`: for `k = ![7, 11, 16, 31]` with
  `d = [6, 10, 15, 30]`, `γ = [6, 10, 15, 30]` and `lcm(|ε_{x,y,i}|) = 1230` overcount the group
  as `(ZMod 6 × ZMod 10 × ZMod 15 × ZMod 30) × ZMod 1230` of rank `5` and order `33210000`,
  whereas `AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [30, 1230]`,
  `AddGroup.rank = 2`, and `Nat.card = 36900`), and
  `Papers.arxiv_2210_01793.not_thm_critical_H4_4_6_6_12_12`
  (`Papers.arxiv_2210_01793.critical_counterexample_H4_4_6_6_12_12`: for
  `k = ![5, 5, 7, 7, 13, 13]` with `d = [4, 4, 6, 6, 12, 12]`, pair factors `β = [4, 6, 12]` and
  `lcm(|ε_{x,y,i}|) = 288` undercount the group as `(ZMod 4 × ZMod 6 × ZMod 12) × ZMod 288` of
  rank `4` and order `82944`, whereas
  `AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 12, 12, 288]`,
  `AddGroup.rank = 5`, and `Nat.card = 165888`). Replaced by the exact Smith normal form
  invariant-factor decomposition in `Papers.arxiv_2210_01793.criticalGroup_hingeGraph_equiv`
  and `Papers.arxiv_2210_01793.invariantFactors_criticalGroup_hingeGraph`, with
  standing-hypothesis positive witnesses
  `Papers.arxiv_2210_01793.diffcyclebasis_three_witness_H456` and
  `Papers.arxiv_2210_01793.invariantFactors_criticalGroup_H446`. Downstream results depending on
  refuted Theorem 4.9: None (`Theorem 4.9` is the final theorem of Section
  4; the concrete group isomorphism of Example 4.10 holds and is proved independently in
  `Papers.arxiv_2210_01793.example_4_10_H4_4_4_6_6_24_7` and
  `Papers.arxiv_2210_01793.example_4_10_divisor_orders`).

## Formalization Notes

Three discrepancies between statements compiled in `arxiv.tex`
(`arXiv:2210.01793v3`) and exact mathematical truth under the paper's standing hypotheses are
documented with compiling counterexamples, standing-hypothesis witnesses, and proved repairs in
Lean 4:

1. **Equal-Degree Hypothesis in the Augmented-Laplacian Row-Reduction Criterion (Proposition 2.9,
   `\label{thm:obs2a}`, `arxiv.tex:323-327`, `arXiv:2210.01793v3`)**:
   The proposition states that if all entries of the reduced row echelon form `R` of `[L | a - b]`
   are integers, then divisors `a` and `b` are linearly equivalent. Because `L` has kernel generated
   by the all-ones vector, its cokernel preserves total degree `∑_v D(v)`; when `deg(a) ≠ deg(b)`,
   the bottom row of `R` can become `[0, …, 0, 1]`.
   - **Counterexample**: `Papers.arxiv_2210_01793.augLapMatrix_rref_int_counterexample_top_fin_three`
     on `K₃` (`⊤ : SimpleGraph (Fin 3)`) with `a = ![1, 0, 0]` and `b = 0`.
   - **Positive witness & repaired formulations**:
     `Papers.arxiv_2210_01793.augLapMatrix_rref_int_witness_top_fin_three`,
     `Papers.arxiv_2210_01793.divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq`,
     `Papers.arxiv_2210_01793.divisorEquiv_iff_augNegLapMatrix_rref_int_of_divisorDeg_eq`,
     `Papers.arxiv_2210_01793.divisorEquiv_iff_augLapMatrix_rref_int_degZero`, and
     `Papers.arxiv_2210_01793.divisorEquiv_iff_augNegLapMatrix_rref_int_degZero`.

2. **Coprime `(1, 1)` Boundary Case for Unit-Distance Multiples (Lemma 2.13,
   `\label{thm:invariantgcd}`, `arxiv.tex:377-379`, `arXiv:2210.01793v3`)**:
   For `n = m = 1`, `1` and `1` are coprime positive integers, yet both sets `{n, …, mn}` and
   `{m, …, nm}` equal `{1}` and contain no two elements differing by `1`.
   - **Counterexample**: `Papers.arxiv_2210_01793.invariantgcd_one_one_counterexample`.
   - **Repaired formulation**: `Papers.arxiv_2210_01793.exists_mul_diff_eq_one_of_coprime` for all
     coprime positive `(n, m) ≠ (1, 1)`.

3. **General Different-Bases Structure Formula (Theorem 4.9, `\label{thm:critical}`,
   `arxiv.tex:1001-1008`, `arXiv:2210.01793v3`)**:
   Each individual lower-bound construction in Theorem 4.6(i)–(iii) (`\label{thm:diffcyclebasis}`,
   `arxiv.tex:834-849`) holds as proved in `Papers.arxiv_2210_01793.diffcyclebasis_item_one`,
   `Papers.arxiv_2210_01793.diffcyclebasis_item_two`, and
   `Papers.arxiv_2210_01793.diffcyclebasis_item_three`, and the concrete isomorphism of Example
   4.10 (`d = {4, 4, 4, 6, 6, 24, 7}`) holds as proved in
   `Papers.arxiv_2210_01793.example_4_10_H4_4_4_6_6_24_7` (where the authors manually restrict to
   `gcd(4, 4, 6) = 2` and `gcd(4, 6, 6) = 2` rather than applying item (ii)'s full `lcm` over all
   other values). In full generality, however, taking the direct sum `⨁_p ⊕ ⨁_q ⊕ ⨁_r ⊕ Z/(lcm(|ε_{x,y,i}|))Z`
   stated in Theorem 4.9 can both overcount rank/order when distinct unique cycles share factors
   and undercount rank/order when multiple pairs share factors.
   - **Counterexamples**: `Papers.arxiv_2210_01793.critical_counterexample_H4_6_12` /
     `Papers.arxiv_2210_01793.not_thm_critical_H4_6_12` (`k = ![5, 7, 13]`),
     `Papers.arxiv_2210_01793.critical_counterexample_H6_10_15_30` /
     `Papers.arxiv_2210_01793.not_thm_critical_H6_10_15_30` (`k = ![7, 11, 16, 31]`), and
     `Papers.arxiv_2210_01793.critical_counterexample_H4_4_6_6_12_12` /
     `Papers.arxiv_2210_01793.not_thm_critical_H4_4_6_6_12_12` (`k = ![5, 5, 7, 7, 13, 13]`).
   - **Positive witnesses & exact replacement**:
     `Papers.arxiv_2210_01793.diffcyclebasis_three_witness_H456`,
     `Papers.arxiv_2210_01793.invariantFactors_criticalGroup_H446`,
     `Papers.arxiv_2210_01793.criticalGroup_hingeGraph_equiv`, and
     `Papers.arxiv_2210_01793.invariantFactors_criticalGroup_hingeGraph` using the minor-gcd step
     quotients `Papers.arxiv_2210_01793.hingeSmallFactor` and
     `Papers.arxiv_2210_01793.hingeLargeFactor`.

## Module Inventory

- [Papers/arxiv-2210.01793.lean](Papers/arxiv_2210_01793/) — Root umbrella importing all eight paper
  modules.
- [DivisorArithmetic.lean](Papers/arxiv_2210_01793/DivisorArithmetic.lean) — `lcm`/`gcd` divisibility identities (Lemma
  2.11, Remark 2.12, Lemma 4.8), kernel-shift invariance, unit-distance multiples (Lemma 2.13),
  minor-gcd step quotients `hingeSmallFactor`, and subset-divisibility lemmas for Theorem 4.6.
- [HingeGraph.lean](Papers/arxiv_2210_01793/HingeGraph.lean) — Hinge graph carrier `HingeVertex`/`hingeGraph`,
  `sameBaseHingeGraph`, connectivity, vertex/edge counts, degrees, cycle/flip isomorphisms, special
  degree-zero divisors (`hingeDelta`, `hingeEpsilon`, `hingeEta`, `hingeEtaAdj`), and
  `consecutiveFiringVec`.
- [CoreReduction.lean](Papers/arxiv_2210_01793/CoreReduction.lean) — Cycle-sweep isomorphism identifying
  `(hingeGraph k).criticalGroup` with the integer cokernel of `hingeCoreMatrix k = diag(k_i - 1) + J`,
  closed-form determinant, spanning tree counts, and attachment recurrence.
- [DivisorOrderCriteria.lean](Papers/arxiv_2210_01793/DivisorOrderCriteria.lean) — Divisor group operations, `q`-reduced
  representatives, Laplacian nullspaces, repaired augmented-Laplacian reduced row echelon criterion
  with `K₃` unequal-degree counterexample, kernel-shift divisor-order criteria, edge-toggle
  specialization, and `q`-reducedness of special hinge divisors.
- [SameBase.lean](Papers/arxiv_2210_01793/SameBase.lean) — Section 3 results on `sameBaseHingeGraph k n`: order formula and
  recurrence, orders of `η`, `δ`, and `ε`, `ZMod (k - 1)`-linear independence, non-cyclicity for
  `n ≥ 3`, and explicit isomorphism and invariant factors.
- [DifferentBases.lean](Papers/arxiv_2210_01793/DifferentBases.lean) — Section 4 results on general `hingeGraph k`:
  quotient-sum order formula, Remark 4.2 specialization, and exact orders of `δ_{x,y}` and
  `ε_{x,y,i}`.
- [DifferentBasesStructure.lean](Papers/arxiv_2210_01793/DifferentBasesStructure.lean) — Exact Smith normal form
  invariant-factor decomposition, `n = 3` specialization, Theorem 4.6(i)–(iii), Example 4.7,
  Figures 13–15, Example 4.10, and Case-2 counterexamples refuting Theorem 4.9.
- [DifferentBasesQuotient.lean](Papers/arxiv_2210_01793/DifferentBasesQuotient.lean) — Quotient identities, Remark 4.5,
  sharp two-factor factorization of `|K(H)| / |δ_{x,y}|`, and Example 4.10 divisor-order
  verification.
