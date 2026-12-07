# Formalization of `arXiv:2202.03301v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between literal statements in `main.tex`
(`arXiv:2202.03301v1`) and the amended theorems proved in Lean 4 are documented below. All
counterexamples, universal disproofs, and adjusted formulations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 (`main.tex:240-268`): Off-Parameter `u` Formulas

In Lemma 1 (Eqs. (4)–(5), `main.tex:197`), the lower-row parameter is
`u = d - 1 - (⌊(d - δ)/(r + δ - 1)⌋ + 1)(δ - 1)`. When specializing to `d ∈ {2δ + 1, 2δ + 2, 3δ}`
in Theorem 1 (`main.tex:250, 258, 266`), the source inadvertently substitutes `d - δ` in place of
`d - 1`, writing `u = δ + 1 - ...`, `u = δ + 2 - ...`, and `u = 2δ - ...` instead of `2δ - ...`,
`2δ + 1 - ...`, and `3δ - 1 - ...`. The literal formulas are false under all standing hypotheses:

- **Part (i) (`d = 2δ + 1`, `main.tex:243-250`)**: For `q = 7, r = 2, δ = 3`, the literal formula
  gives `u = 0` and literal upper bound `0 < 8`, refuted by the `[8, 2, 7]_7` extended
  Reed–Solomon code (`Papers.arxiv_2202_03301.erratum1_part1_witness` and
  `Papers.arxiv_2202_03301.erratum1_part1_disproof` in [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean)).
- **Part (ii) (`d = 2δ + 2`, `main.tex:251-258`)**: For `q = 4, r = 2, δ = 3`, the literal formula
  gives `u = 1` and literal upper bound `4 * ⌊(4^1 - 1) / (3 * 4)⌋ = 0 < 20`, refuted by the
  `[20, 7, 8]_4` Sunflower LRC over `GaloisField 2 2` (`Papers.arxiv_2202_03301.erratum1_part2_witness`
  and `Papers.arxiv_2202_03301.erratum1_part2_disproof` in [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean)).
- **Part (iii) (`d = 3δ`, `main.tex:259-266`)**: For `q = 11, r = 4, δ = 3`, the literal formula
  gives `u = 2` and literal upper bound `6 * ⌊(11^2 - 1) / (10 * 20)⌋ = 0 < 12`, refuted by the
  `[12, 4, 9]_{11}` extended Reed–Solomon code (`Papers.arxiv_2202_03301.erratum1_part3_witness`
  and `Papers.arxiv_2202_03301.erratum1_part3_disproof` in [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean)).

**Repair**: [`GeneralUpperBounds.lean`](Papers/arxiv_2202_03301/GeneralUpperBounds.lean) (`theorem1_part1`..`theorem1_part3`
and `_floor` variants) proves all three bounds with the exact Lemma 1 values
`u = 2δ - ...`, `2δ + 1 - ...`, and `3δ - 1 - ...`.

### 2. Corollary 1(i) (Eq. (13), `main.tex:316-320`): Missing Divisibility and Length Hypotheses

The upper bound `n ≤ q + 1` holds unconditionally (`corollary1_part1_upper`). However, the
tightness equality `n_max(q, 2δ + 1, 2, δ) = q + 1` fails unless both `(δ + 1) ∣ (q + 1)` (needed
for `ℓ = (q + 1) / (δ + 1)` disjoint repair groups of size `δ + 1`) and `2(δ + 1) ≤ q + 1` (since
`ℓ = 1` gives `n = δ + 1 < 2δ + 1 = d`):

- For `(q, δ) ∈ {(4, 2), (3, 2), (2, 2)}`, no optimal disjoint `(n, k, 5; 2, 2)` LRC exists, so
  `maxOptimalDisjointLRCLength q 5 2 2 = 0 ≠ q + 1` (`erratum2_q4_delta2`, `erratum2_q3_delta2`,
  `erratum2_q2_delta2`, `erratum2_disproof`, and `erratum2_disproof_of_dvd` in
  [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean); note `q = 2, δ = 2` satisfies `3 ∣ 3`).

**Repair**: [`GeneralUpperBounds.lean`](Papers/arxiv_2202_03301/GeneralUpperBounds.lean) proves `corollary1_part1_achievable`
and `corollary1_part1_max_eq` under the sharp hypotheses `(δ + 1) ∣ (q + 1)` and
`2 * (δ + 1) ≤ q + 1`.

### 3. Theorems 2 and 2' (`main.tex:393-397`, `424-426`): Missing `3(δ + 1) ≤ n` in Sufficiency

Necessity holds for all code lengths `n` (`theorem2_necessity`, `theorem2_prime_necessity`).
Sufficiency fails when `ℓ = n / (δ + 1) ≤ 2`:

- At `ℓ = 1` (`n = δ + 1`), a single line or `2`-subspace has `0` intersection points, while
  `n = δ + 1 < 2δ + 2 = d` rules out any nonzero code (`erratum3_ell_one_subspace_counterexample`,
  `erratum3_ell_one_line_counterexample`).
- At `ℓ = 2` (`n = 2(δ + 1)`), two distinct lines or `2`-subspaces intersect in `1 ≤ q - δ` point
  for any `q ≥ δ + 1`, yet disjoint `(2, δ)` MDS repair groups force `dim C ≥ 2`, so the Singleton
  bound gives `d ≤ 2(δ + 1) - 2 + 1 = 2δ + 1 < 2δ + 2` (`no_optimal_r_two_disjoint_of_ell_le_two`,
  `erratum3_ell_two_subspace_counterexample`, `erratum3_ell_two_line_counterexample`,
  `erratum3_theorem2_disproof`, and `erratum3_theorem2_prime_disproof` in
  [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean)).

**Repair**: [`SubspaceCharacterization.lean`](Papers/arxiv_2202_03301/SubspaceCharacterization.lean) (`theorem2_sufficiency`,
`theorem2_iff`) and [`SunflowerConstruction.lean`](Papers/arxiv_2202_03301/SunflowerConstruction.lean)
(`theorem2_prime_sufficiency`, `theorem2_prime_iff`) include `3 ≤ ℓ` / `3 * (δ + 1) ≤ n` for
sufficiency and generalize the source's `δ > 2` note (`main.tex:381`) to all `2 ≤ δ`.

### 4. Typographical Notes

- **Line 188 (`main.tex:188`)**: The prose states $\mathbf{V}_i \in \mathbb{F}_q^{u \times (\delta - 1)}$,
  whereas Eq. (3) (`main.tex:184`) and Eq. (15) (`main.tex:356`) use the dimension
  $u \times r$. `standardPCM` in [`StandardPCM.lean`](Papers/arxiv_2202_03301/StandardPCM.lean) uses the exact `u × r` shape.
- **Line 224 (`main.tex:224`, Lemma 3, Eq. (8))**: The display writes `(q^u - 1)/(q - 1) · C(r + δ - 1, δ)`
  without outer parentheses around the denominator `(q - 1) · C(r + δ - 1, δ)` that appear in
  Theorem 1 (`main.tex:245, 253, 261`). `lemma3_card_le` and `lemma3_floor_le` in
  [`GeneralUpperBounds.lean`](Papers/arxiv_2202_03301/GeneralUpperBounds.lean) formalize division by the full product
  `(q - 1) * Nat.choose (r + δ - 1) δ`.

## Source & Attribution

- **Title**: *Some Results on the Improved Bound and Construction of Optimal $(r,\delta)$ LRCs*
- **Author(s)**: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao Xia, Fang-Wei Fu, Xiangyu Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.03301 (`arXiv:2202.03301v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
theorems, corollaries, and remarks in `main.tex` (lines 1–533,
excluding commented-out `\iffalse...\fi` material on lines 281–310 and the summary timeline chart
`fig1.pdf` in Section IV). Every declaration is formalized inside namespace
`Papers.arxiv_2202_03301` using canonical linear-code, LRC, Johnson-bound, and projective-plane
carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms.

Several compiled statements in `arXiv:2202.03301v1` contain minor local discrepancies (an
off-parameter `u` formula in Theorem 1, missing divisibility/length hypotheses in Corollary 1(i)
tightness, and an omitted `3 * (δ + 1) ≤ n` condition for sufficiency in Theorems 2 and 2'). In
each case, both concrete counterexamples to the literal statements and the amended theorems are
proved under standard Lean axioms (see `## Formalization Notes`). Moreover, Theorems 2 and 2' are
proved for all `2 ≤ δ`, removing the unnecessary `δ > 2` restriction noted in the source text.

## Module Inventory

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2202_03301/Defs.lean) | Sec. I–II (Lemmas 1–2, Eqs. (4)–(7)), $PG(2,q)$ dictionary | `HasDisjointMdsRepairGroups`, `lowerRowsParam`, `nat_sub_eq_of_eq_localityBound`, `johnson_unrestricted_mul_le`, `johnson_restricted_mul_le`, `lineEquivTwoSubspace`, `lineInterCount`, `subspaceInterCount`, `IsSunflower` |
| [`StandardPCM.lean`](Papers/arxiv_2202_03301/StandardPCM.lean) | Sec. II (Eq. (3)) | `standardPCM`, `localCheckBlock`, `exists_standardPCM_of_hasDisjointMdsRepairGroups`, `all_entries_ne_zero_of_isMDS_localCheckBlock` |
| [`GeneralUpperBounds.lean`](Papers/arxiv_2202_03301/GeneralUpperBounds.lean) | Sec. III.A (Lemma 3, Theorem 1, Remark 1 / Eq. (12), Corollary 1 / Eqs. (13)–(14)) | `IsAchievableOptimalDisjointLRCLength`, `maxOptimalDisjointLRCLength`, `lemma3_card_le`, `theorem1_part1`..`part3`, `theorem1_le_cai_bound`, `corollary1_part1_upper`, `corollary1_part1_max_eq`, `corollary1_part2_upper` |
| [`SubspaceCharacterization.lean`](Papers/arxiv_2202_03301/SubspaceCharacterization.lean) | Sec. III.B (Eq. (15), Lemma 4, Claim 1, Theorem 2) | `specialPCM`, `blockSpan`, `exists_specialPCM_of_optimal_r_two`, `lemma4_finrank_eq_two`, `lemma4_not_mem_other_blockSpan`, `claim1_distinct_one_subspaces`, `theorem2_necessity`, `theorem2_sufficiency`, `theorem2_iff` |
| [`SunflowerConstruction.lean`](Papers/arxiv_2202_03301/SunflowerConstruction.lean) | Sec. III.B–C (Theorem 2', Theorem 3, Remark 2, Lemma 5, Theorem 4) | `theorem2_prime_iff`, `theorem3_sunflower_construction`, `corollary1_part2_max_4_8_2_3`, `exists_disjoint_private_points`, `lemma5_non_sunflower_bound`, `theorem4_upper_bound` |
| [`JohnsonUpperBounds.lean`](Papers/arxiv_2202_03301/JohnsonUpperBounds.lean) | Sec. III.C (Theorem 5, Eqs. (19)–(20)) | `johnsonGamma`, `theorem5_johnson1`, `theorem5_johnson1_isBigO`, `theorem5_johnson2`, `theorem5_johnson2_isBigO` |
| [`Counterexamples.lean`](Papers/arxiv_2202_03301/Counterexamples.lean) | Literal formalization notes counterexamples and disproofs | `isMDS_puncture_of_isMDS`, `erratum1_part1_disproof`..`erratum1_part3_disproof`, `erratum2_disproof`, `erratum3_theorem2_disproof`, `erratum3_theorem2_prime_disproof` |
