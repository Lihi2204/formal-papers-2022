# Formalization of `arXiv:2209.10045`: New Lower Bounds for Cap Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fred Tyrrell, *New Lower Bounds for Cap Sets* (`arXiv:2209.10045`, DOI `10.19086/da.91076`), corresponding to `main.tex` (Sections 1–5).

## Formalization Notes

The notes below record two mathematical discrepancies identified during the Lean 4 formalization of Fred Tyrrell, *New Lower Bounds for Cap Sets* (`arXiv:2209.10045`, `main.tex`, DOI `10.19086/da.91076`).

### 1. Displayed `6 × 10` Incidence Matrix in Lemma  (`main.tex:247–254`)

- **Source location**: `main.tex`, Section 2, proof of Lemma , lines 247–256.
- **Note**: The proof constructs a `(6, 3, 2)`-design on `{1, ..., 6}` with 10 blocks, displaying a `6 × 10` binary incidence matrix at lines 247–254 and listing the 10 nonzero 3-element support triples at line 256 (`123, 124, 135, 146, 156, 236, 245, 256, 345, 346`). In the displayed matrix at line 250 (row 3, 1-indexed), entries `(3, 5)` and `(3, 6)` are transposed: row 3 is printed as `[1, 0, 1, 0, 1, 0, 0, 0, 1, 1]` instead of `[1, 0, 1, 0, 0, 1, 0, 0, 1, 1]`. Because of this transposition, the literal displayed matrix has column 5 of weight `4`, column 6 of weight `2`, `3` shared `1`s between rows 1 and 3, and only `1` shared `1` between rows 2 and 3, so it is not the incidence matrix of a `(6, 3, 2)`-design.
- **Formal witness**: [`Papers.arxiv_2209_10045.erratum_displayedMatrix_not_design`](Papers/arxiv_2209_10045/LowerBounds.lean) (via `displayedMatrixEntry`) proves directly by `decide` that the literal matrix from `main.tex:247–254` has column weights `4` and `2` in columns 5 and 6 and row-pair intersections `3` and `1` for rows `(1, 3)` and `(2, 3)`.
- **Formalized resolution**: [`DesignCap.lean`](Papers/arxiv_2209_10045/DesignCap.lean) defines `designSupports` directly from the explicit `(6, 3, 2)`-design block list at `main.tex:256` (`123, 124, 135, 146, 156, 236, 245, 256, 345, 346`, corresponding to swapping entries `(3, 5)` and `(3, 6)` in the matrix), verifies all `(6, 3, 2)`-design properties (`designSupports_pair_count`), and proves `isExtendableCapTriple_design`.

### 2. Order of Magnitude in Remark After Theorem  (`main.tex:381`)

- **Source location**: `main.tex`, Section 3, Remark following the proof of Theorem `main`, line 381.
- **Note**: Line 381 states that the constructed cap set `A ⊆ 𝔽₃^{56232}` has cardinality `|A| ≈ 2.21 × 10^{19455}`. The exact cardinality established in Theorem `main`,
  $$\binom{11}{7}^{141} \cdot 6^{572} \cdot 12^{572} \cdot 112^{8800} \cdot 37 \cdot 142,$$
  equals approximately `2.2067 × 10^{19454}` (having `19,455` decimal digits) and is strictly less than `10^{19455}`, differing from the stated estimate by one order of magnitude (`10^1`). The `56232`-nd root `|A|^{1/56232} ≈ 2.218021` stated in the same remark and in Theorem `main` is unaffected.
- **Formal witness and adjusted formulation**: [`Papers.arxiv_2209_10045.erratum_remark381_orderOfMagnitude`](Papers/arxiv_2209_10045/LowerBounds.lean) proves the exact bracket
  `220669 * 10 ^ 19449 < card56232`, `card56232 < 220671 * 10 ^ 19449`, and `card56232 < 10 ^ 19455`.

## Source & Attribution

- **Title**: *New Lower Bounds for Cap Sets*
- **Author(s)**: Fred Tyrrell
- **Copyright**: Copyright © 2022 Fred Tyrrell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10045 (`arXiv:2209.10045v2`); DOI: https://doi.org/10.19086/da.91076; Published (math.CO, DOI 10.19086/da.91076)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 proofs in `Papers.arxiv_2209_10045` and its supporting `PaperLib` modules are checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

- **Conditional results in Section 4**: Conjecture `conj1` and Remark L431 assert the existence of `I(m, w)` for all `m > w > 0` and deduce asymptotic cap-set lower bounds of `(124^{1/6} - ε)^n` and `2.233^n`. Because `I(m, w)` existence in general is an open problem, these bounds are formalized conditionally on the canonical open-conjecture predicate `Additive.EdelAdmissibleSetConjecture` (`PaperLib.Combinatorics.Additive.ExtendedCapProduct`).
- **SAT solver execution & historical literature tables**: Section 5's mathematical CNF encoding (`admissibleCnf`), equisatisfiability theorem (`admissibleCnf_equisatisfiable`), and Section 5.2 heuristic clause families (`heuristicClauses11_7`, `heuristicClauses11_6`, `heuristicClauses10_6`, and extension soundness) are fully formalized in `CnfEncoding.lean`. External execution of the `kissat` SAT solver and historical lookup tables from Sections 1, 3.1, and 4 are outside Lean's mathematical claims; instead, the discovered witnesses `I(11, 7)`, `I(11, 6)`, `I(10, 6)`, and `S₀ ⊆ I(11, 3)` are verified directly inside Lean using the formally verified `TTrie` kernel checker. Edel's `480`-dimensional construction (`cardEdel480`) is formalized conditionally on an `I(10, 5)` witness (`edel480_of_constWeightAdmissible_10_5`) for the rate comparison in `remark_otherbounds`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2209_10045` and are re-exported by [`Papers/arxiv_2209_10045.lean`](Papers/arxiv_2209_10045/):

- [`Defs.lean`](Papers/arxiv_2209_10045/Defs.lean) — Cap-set vs. distinct-element 3AP-free equivalences (`def:cap`), baseline `{0, 1}ⁿ`, direct-product and asymptotic rate extraction (`def:ProdCap`, `prop:lower bound asymptotic`, Remark L115), direct products of admissible sets (`prop: ad prod`), and meta-extendable / meta-extended product theory (`IsMetaExtendable`, `metaCapProduct`, Lemma L331).
- [`DesignCap.lean`](Papers/arxiv_2209_10045/DesignCap.lean) — Explicit 6-dimensional `(6, 3, 2)`-design extendable cap-set triple `(capA0, capA1, capA2)` (`|capA0| = 12`, `|capA1| = |capA2| = 112`, `|capA1 ∩ capA2| = 32`, `capA1 + capA2 = univ \ capA0`) for Lemma `extendable caps`.
- [`TrieVerifier.lean`](Papers/arxiv_2209_10045/TrieVerifier.lean) — Ternary-trie data structure (`TTrie`) and kernel soundness theorems for `Finset.IsConstWeightAdmissible` and `IsMetaExtendable`.
- [`WitnessI10_6.lean`](Papers/arxiv_2209_10045/WitnessI10_6.lean), [`WitnessI11_7.lean`](Papers/arxiv_2209_10045/WitnessI11_7.lean), [`WitnessI11_6A.lean`](Papers/arxiv_2209_10045/WitnessI11_6A.lean), [`WitnessI11_6B.lean`](Papers/arxiv_2209_10045/WitnessI11_6B.lean), [`WitnessI11_6.lean`](Papers/arxiv_2209_10045/WitnessI11_6.lean) — Kernel-checked explicit witnesses `I(10, 6)` (210 vectors), `I(11, 7)` (330 vectors), and `I(11, 6)` (462 vectors).
- [`WitnessS0.lean`](Papers/arxiv_2209_10045/WitnessS0.lean) — Explicit `S₀ ⊆ I(11, 3)` (37 vectors) and verification of the meta-extendable collection `(setS0, setI11_7, setS2)` (Lemma `metacoll`).
- [`Asymptotics.lean`](Papers/arxiv_2209_10045/Asymptotics.lean) — Binomial cardinality upper bound (`card_extendedCapProduct_le_add_pow`), binary-entropy optimization (`prop:asymptotic limit`), conditional `Additive.EdelAdmissibleSetConjecture` theorems (`124^(1/6)` and `2.233`), and unconditional constant-weight families `I(m, 2)` and `I(m, 3)` (Remark L439).
- [`CnfEncoding.lean`](Papers/arxiv_2209_10045/CnfEncoding.lean) — Section 5 Boolean CNF formulas, Section 5.1 variable/clause encoding of `I(m, w)` with equisatisfiability (`admissibleCnf_equisatisfiable`), and Section 5.2 heuristic clauses with soundness (`soundness_cnf_extension`).
- [`LowerBounds.lean`](Papers/arxiv_2209_10045/LowerBounds.lean) — Combined Lemma `computer caps`, `thm:396` (`2.217981^n`), Remark `otherbounds` (`420`- and `462`-dimensional bounds beating `480` and below `396`), Lemma L366 (`T' ⊆ Fin 1562 → Fin 3`), Theorem `main` (`Fin 56232 → ZMod 3`, asymptotic `2.218021^n`), Remark L380–383 comparisons, and formal witnesses for `## Formalization Notes`.

## Shared Upstream Infrastructure

General reusable definitions and theorems promoted to shared libraries:

- `PaperLib.Combinatorics.Additive.CapSet` (`Finset.IsCapSet`, `Finset.isCapSet_iff_threeAPFree`).
- `PaperLib.Combinatorics.Additive.ExtendedCapProduct` (`Finset.capProd`, `Finset.capPow`, `Finset.IsExtendableCapTriple`, `Ternary.IsGoodTriple`, `Finset.IsAdmissibleTernary`, `Finset.IsRecursivelyAdmissible`, `Finset.extendedCapProduct`, `Finset.IsConstWeightAdmissible`, `Finset.IsConstWeightRecAdmissible`, `Finset.exists_constWeightRecAdmissible_pred`, `Additive.EdelAdmissibleSetConjecture`).
- `PaperLib.Combinatorics.Enumerative.BinomialAsymptotics` (`Real.choose_le_exp_mul_binEntropy`, `Real.exp_mul_binEntropy_div_le_choose`).
- `PaperLib.Combinatorics.BooleanFunction.{Literal, CNFFormula}`.
