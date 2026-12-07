# The Arithmetic-Periodicity of `CUT` for $\mathcal{C}=\{1,2c\}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 4, Lemma 12 (`main.tex` lines 438–497)

- **Source statement (`arXiv:2203.02457v1`)**:
  Assuming Theorem 3 holds up to $n$, for $p \ge 4$ and $\mathcal{C} = \{1, 2c\}$ ($c \ge 2$), every
  entering partition in $\mathcal{N}(n, p, \mathcal{C})$ without a part of size $1$ has the same
  nim-value as some *non-entering* partition in $\mathcal{N}(n, p, \mathcal{C})$.
- **Boundary discrepancy**:
  The proof reduces four parts modulo $12c$ via Proposition 4 and applies `(ob3.1)` in Case 1 when
  remainders modulo $12c$ repeat in pairs. When all four remainders modulo $12c$ equal $1$,
  decrementing a remainder crosses a period boundary ($k \cdot 12c + 1 \mapsto (k - 1) \cdot 12c +
  12c$) and alters the quotient XOR unless two quotients coincide or can be rearranged without
  remaining entering. At $p = 4$ and $n = 15(12c) + 4 = 180c + 4$, the entering partition
  $$O = (12c + 1,\, 24c + 1,\, 48c + 1,\, 96c + 1)$$
  has all parts strictly greater than $1$ and nim-value $\mathcal{G}_{\{1, 2c\}}(O) =
  8(1 \oplus 2 \oplus 4 \oplus 8) = 120$. Any $4$-part partition
  $O' = (12c q_1 + s_1, \dots, 12c q_4 + s_4)$ ($1 \le s_i \le 12c$) of $15(12c) + 4$ with
  $q_1 + q_2 + q_3 + q_4 \le 14$ satisfies $\mathcal{G}_{\{1, 2c\}}(O') \le 8 \cdot 14 + 7 = 119 <
  120$, whereas $q_1 + q_2 + q_3 + q_4 = 15$ forces $s_1 = s_2 = s_3 = s_4 = 1$, so every $4$-part
  partition of $15(12c) + 4$ with nim-value $120$ is itself an entering partition (for example,
  $(1, 180c + 1, 1, 1)$, which is entering and contains parts of size $1$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2203_02457.not_exists_nonEntering_partition_eq_nimVal_le`
    (`Papers/arxiv_2203_02457/Replacement.lean`)
  - `Papers.arxiv_2203_02457.counterexample_entering_lemma`
    (`Papers/arxiv_2203_02457/Extension.lean`, unconditional for all $c \ge 2$ on
    `cutGrundy {1, 2 * c}`)
- **Sharp amended statement and downstream impact**:
  Every entering $p$-part partition ($p \ge 4$, $c \ge 2$) without a part of size $1$ has the same
  nim-value as a distinct $p$-part partition of $n$ that is **either non-entering or contains a part
  of size $1$**:
  - `Papers.arxiv_2203_02457.exists_nonEntering_or_mem_one_partition_eq_nimVal_le`
    (`Papers/arxiv_2203_02457/Replacement.lean`)
  - `Papers.arxiv_2203_02457.exists_nonEntering_or_mem_one_partition_eq_nimVal`
    (`Papers/arxiv_2203_02457/Extension.lean`)

  Because both downstream applications of Lemma 12 — Corollary 13 (`main.tex`
  lines 512–514) and Case 2 of Lemma 16 (`main.tex` lines 742–745) — already treat
  partitions containing a part of size $1$ directly, Corollary 13, Lemma 16, Theorem 15, Theorem 3,
  Lemma 18, and Theorem 19 all hold unconditionally as stated in `arXiv:2203.02457v1`.

## Source & Attribution

- **Title**: *The Arithmetic-Periodicity of $\mathrm{CUT}$ for $\mathcal{C}=\{1,2c\}$*
- **Author(s)**: Paul Ellis, Thotsaporn Aek Thanatipanonda
- **Copyright**: Copyright © 2022 Paul Ellis, Thotsaporn Aek Thanatipanonda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02457 (`arXiv:2203.02457v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes `arXiv:2203.02457v1` in Lean 4 inside `namespace Papers.arxiv_2203_02457`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms or `megatheorem` dependencies:

- **Normal-play `CUT` and Sprague–Grundy realization**: single-pile recursive Grundy values
  (`cutGrundy`), option nim-sums (`optionNimVal`), and the multi-pile game digraph (`cutDigraph` on
  `Multiset ℕ`), proved equivalent to the canonical digraph Sprague–Grundy function
  (`grundy_cutDigraph_eq`, `isPPosition_singleton_iff_cutGrundy_eq_zero`,
  `isNPosition_singleton_iff_cutGrundy_pos`).
- **Known cut-set families and power-of-two saltus decomposition**: all four closed-form families
  summarized in Table 1 (`KnownResults.lean`) together with Proposition 4
  (`optionNimVal_eq_iff_of_arithPeriodic_le`, `optionNimVal_eq_iff_of_arithPeriodic`).
- **Main arithmetic-periodicity theorem (`Theorem 3` & `Theorem 15`)**: for every $c \ge 2$, the
  nim-sequence of $\mathrm{CUT}$ with cut-set $\mathcal{C} = \{1, 2c\}$ equals `targetNimSeq c`,
  having first period $(0,1)^c(2,3)^c, 1, 4, (5,4)^{c-1}, (3,2)^c(4,5)^c(6,7)^c$ and arithmetic
  period $12c$ with saltus $8$ (`cutGrundy_one_two_mul_eq_targetNimSeq`,
  `isArithPeriodicWith_cutGrundy_one_two_mul`), proved via the remainder-compression correspondence
  $\mathcal{G}_{\{1,2c\}}(n) = \mathcal{G}_{\{1,6\}}(\phi_1(n))$ for $c \ge 3$
  (`cutGrundy_eq_cutGrundy_one_six_phiMap_one`) and nim-set identity
  $\mathcal{N}(k+p-1, p, \{1,2c\}) = \mathcal{N}(\phi_p(k+p-1), p, \{1,6\})$ (`nimSet_phiMap_eq`,
  `nimSet_add_sub_one_eq_phiMap`).
- **Extension to arbitrary even cut-sets (`Lemma 18` & `Theorem 19`)**: for any nonempty family of
  even integers $2c_i \ge 4$, $\mathcal{G}_{\{1, 2c_1, 2c_2, \dots\}}(n) = \mathcal{G}_{\{1, 2c\}}(n)$
  where $c = \min_i c_i$ (`cutGrundy_insert_one_image_two_mul`,
  `cutGrundy_insert_one_range_two_mul`, `cutGrundy_insert_one_even_set`).
- **Open problems (`Section 7`)**: the three open conjectures on Families A, B, and C are formalized
  as `Prop` definitions (`FamilyAConjecture`, `FamilyBConjecture`, `FamilyCConjecture`) alongside
  proved special cases (`cutGrundy_familyA_singleton`), conditional periodicity consequences
  (`isArithPeriodicWith_of_familyBConjecture`), and the initial $36$ nim-values of Family D
  ($\mathcal{C} = \{1, 2\}$, `cutGrundy_one_two_first_36`).

## Section-to-Module Mapping

| Source section (`arXiv:2203.02457v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–5 (foundational definitions, Sprague–Grundy bridge, Proposition 4, observations `(ob1)`–`(ob3.4)`, nim-sets, floor/ceiling, $\phi_p$) | `Papers/arxiv_2203_02457/Defs.lean` | `IsPartitionOf`, `IsCutOption`, `cutGrundy`, `optionNimVal`, `cutDigraph`, `grundy_cutDigraph_eq`, `IsArithPeriodicWith`, `optionNimVal_eq_iff_of_arithPeriodic_le`, `targetNimSeq`, `nimSet`, `IsInnumber`, `IsOutnumber`, `partFloor`, `partCeil`, `phiMap` |
| Section 2, Table 1 (known cut-set formulas) | `Papers/arxiv_2203_02457/KnownResults.lean` | `cutGrundy_of_one_notMem`, `cutGrundy_of_one_mem_forall_odd`, `cutGrundy_of_one_two_three_subset`, `cutGrundy_one_three_two_mul` |
| Sections 2, 5, and 7 (base cases $c = 2, 3$, $\{1,6\}$ identities, Family D) | `Papers/arxiv_2203_02457/BaseCases.lean` | `cutGrundy_one_four_eq_targetNimSeq`, `cutGrundy_one_six_eq_targetNimSeq`, `optionNimVal_one_six_witness_27`, `nimSet_one_six_two_six_mul_add_five_eq`, `cutGrundy_one_two_first_36` |
| Section 4, Part 1 (Lemma 7, Definition 8, Corollary 9) | `Papers/arxiv_2203_02457/EnteringExiting.lean` | `exists_partition_nimVal_xor_one_of_not_entering_le`, `exists_partition_nimVal_xor_one_of_not_exiting_le`, `optionNimVal_eq_or_xor_one_of_partEquiv_le`, `exists_partition_optionNimVal_eq_of_between_floor_ceil_le` |
| Section 4, Part 2 (Lemma 10, Corollary 11, Lemma 12 & counterexample, Corollary 13) | `Papers/arxiv_2203_02457/Replacement.lean` | `exists_nonExiting_partition_eq_nimVal_le`, `mem_nimSet_succ_xor_one_le`, `not_exists_nonEntering_partition_eq_nimVal_le`, `exists_nonEntering_or_mem_one_partition_eq_nimVal_le`, `nimSet_succ_succ_eq_le` |
| Section 5 (Definition 14, Lemma 17, Tables 5–7) | `Papers/arxiv_2203_02457/PhiMap.lean` | `phiMap_mod_two`, `phiMap_one_bijOn_innumbers`, `phiMap_one_bijOn_outnumbers`, `sum_phiMap_one_eq_phiMap_sum`, `phiMap_partFloor_le_and_le_partCeil` |
| Sections 2 and 5 (Theorem 3, Theorem 15, Lemma 16, and Claims) | `Papers/arxiv_2203_02457/MainTheorem.lean` | `nimSet_phiMap_eq`, `nimSet_add_sub_one_eq_phiMap`, `cutGrundy_eq_cutGrundy_one_six_phiMap_one`, `cutGrundy_one_two_mul_eq_targetNimSeq`, `isArithPeriodicWith_cutGrundy_one_two_mul` |
| Sections 4, 6, and 7 (unconditional Section 4 results, Lemma 18, Theorem 19, Conjectures 1–3) | `Papers/arxiv_2203_02457/Extension.lean` | `counterexample_entering_lemma`, `nimSet_add_two_subset`, `cutGrundy_insert_one_image_two_mul`, `cutGrundy_insert_one_range_two_mul`, `FamilyAConjecture`, `FamilyBConjecture`, `FamilyCConjecture` |
