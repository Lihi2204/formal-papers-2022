# *On Flattened Parking Functions* (`arXiv:2210.14206`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jennifer Elder, Pamela E. Harris, Zoe Markman, Izah Tahir, and Amanda Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`; *Journal of Integer Sequences*, Vol. 26 (2023), Article 23.5.8).

## Formalization Notes

Formalization notes for Elder, Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`; *Journal of Integer Sequences*, Vol. 26 (2023), Article 23.5.8). Every item below refers to compiled lines in `main.tex` and is paired with a compiling counterexample and amended theorem in `namespace Papers.arxiv_2210_14206`.

---

### 1. Boundary hypothesis `3 ≤ n` omitted in Theorem 9

- **Source location**: `main.tex`, Theorem 9, lines 338–341 (Section 3).
- **Source claim**: Let $\mathcal{S}$ be a multiset with elements in $[n - 2]$. Then $\mathrm{flat}(\mathcal{PF}_n(\mathcal{S} \cup \{n\}))$ and $\mathrm{flat}(\mathcal{PF}_n(\mathcal{S} \cup \{n - 1\}))$ are in bijection.
- **Note**: At $n = 2$ and $\mathcal{S} = \emptyset$, the condition $\mathcal{S} \subseteq [2 - 2] = \emptyset$ holds vacuously, yet $|\mathrm{flat}(\mathcal{PF}_2(\{2\}))| = 1$ (consisting only of `122`), whereas $|\mathrm{flat}(\mathcal{PF}_2(\{1\}))| = 2$ (`112` and `121`). The proof's multiplicity count (lines 344 and 358) assumes $n - 1$ occurs once in $[n]$ separately from $1$, which requires $3 \le n$.
- **Counterexamples** (`Papers/arxiv_2210_14206/SInsertion.lean`):
  - `flatInsCount_two_singleton_two_and_one` (`flatInsCount {2} 2 = 1 ∧ flatInsCount {1} 2 = 2`)
  - `flatInsCount_two_singleton_two_ne_one` (`flatInsCount {2} 2 ≠ flatInsCount {1} 2`)
  - `not_nonempty_flatInsertionPF_two_zero_equiv`
- **Amended statements** (`Papers/arxiv_2210_14206/SInsertion.lean`, assuming `hn : 3 ≤ n`):
  - `flatInsertionPFMaxSwapEquiv`, `flatInsertionPFOfRunsMaxSwapEquiv`, `flatInsCount_add_max_swap`, `flatInsCountRuns_add_max_swap`.

---

### 2. Lower bound `ℓ = 2` fails in Theorem 10

- **Source location**: `main.tex`, Theorem 10, lines 378–380 (Section 3).
- **Source claim**: If $2 \le \ell \le n$, then $\mathrm{flat}_2(\mathcal{PF}_n(\{\ell - 1\}))$ and $\mathrm{flat}_2(\mathcal{PF}_n(\{\ell\}))$ are in bijection.
- **Note**: When $\ell = 2$, $\ell - 1 = 1$, and words in $\mathrm{flat}_2(\mathcal{PF}_n(\{1\}))$ have a second copy of $1$ that can serve as a run-initial letter, breaking the $(2, 1)$ vs. $(1, 2)$ multiplicity invariant assumed in the proof (lines 383 and 421). Specifically:
  - At $n = 3, \ell = 2$: $|\mathrm{flat}_2(\mathcal{PF}_3(\{1\}))| = 4$ (`1132`, `1231`, `1312`, `1321`), whereas $|\mathrm{flat}_2(\mathcal{PF}_3(\{2\}))| = 2$ (`1232`, `1322`).
  - At $n = 2, \ell = 2$: $|\mathrm{flat}_2(\mathcal{PF}_2(\{1\}))| = 1$ (`121`), whereas $|\mathrm{flat}_2(\mathcal{PF}_2(\{2\}))| = 0$.
- **Counterexamples** (`Papers/arxiv_2210_14206/TwoRunInsertion.lean`):
  - `flatInsCountRuns_three_singleton_one_two`, `flatInsCountRuns_three_singleton_two_two`, `flatInsCountRuns_three_two_ne`, `not_nonempty_flatInsertionPFOfRuns_three_two_equiv` ($n = 3, \ell = 2$)
  - `flatInsCountRuns_two_singleton_one_and_two`, `not_nonempty_flatInsertionPFOfRuns_two_two_equiv` ($n = 2, \ell = 2$)
- **Amended statements** (`Papers/arxiv_2210_14206/TwoRunInsertion.lean`, assuming `3 ≤ ℓ` and `ℓ ≤ n`):
  - `flatInsertionPFOfRunsTwoSwapEquiv`, `flatInsCountRuns_singleton_two_swap`.

---

### 3. Upper bound `ℓ ≤ n` omitted in Theorem 11

- **Source location**: `main.tex`, Theorem 11, lines 454–456 (Section 3).
- **Source claim**: If $n \ge 3$ and $\ell \ge 2$, then $|\mathrm{flat}_2(\mathcal{PF}_n(\{\ell\}))| = \sum_{i = 0}^{n - 3} 2^i (n - 1 - i)$.
- **Note**: Under Definition 4 (lines 283–286), an insertion multiset $\mathcal{S}$ has elements in $[n + 1]$, so $\ell = n + 1$ satisfies $\ell \ge 2$. However, for $n = 3$ and $\ell = 4$, $|\mathrm{flat}_2(\mathcal{PF}_3(\{4\}))| = 4$ (`1243`, `1324`, `1342`, `1423`), while the stated formula gives $\sum_{i = 0}^{0} 2^i (3 - 1 - i) = 2$. The statement relies on Theorem 10 (`ℓ ≤ n`).
- **Counterexamples** (`Papers/arxiv_2210_14206/TwoRunInsertion.lean`):
  - `flatInsCountRuns_three_singleton_four_two` (`flatInsCountRuns {4} 3 2 = 4`)
  - `flatInsCountRuns_three_singleton_four_ne_sum`
- **Amended statements** (`Papers/arxiv_2210_14206/TwoRunInsertion.lean`, assuming `3 ≤ n`, `2 ≤ ℓ`, `ℓ ≤ n`):
  - `flatInsCountRuns_singleton_two_runs`, `flatInsCountRuns_singleton_two_runs_eq_hookPartitions`.

---

### 4. Index shift typo in Theorem 29

- **Source location**: `main.tex`, Theorem 29 / Equation (2), lines 805–810 (Section 4.2).
- **Source claim**: For $2 \le k < n + r$,
  $$f(\mathbf{1}_r; n, k) = \sum_{m=1}^{n-1} \sum_{i=1}^{r} \binom{n-1}{m-1} f(\mathbf{1}_{r-i}; m, k-1) + \sum_{m=1}^{n-1} \left(\binom{n-1}{m-1} - 1\right) f_{m, k-1}.$$
- **Note**: In the second sum, $f_{m, k-1}$ should be $f_{m-1, k-1}$ (as derived in the proof at lines 834–841 and printed in the $r = 1$ case, Theorem 15, at line 532). At $(n, r, k) = (4, 2, 3)$, $f(\mathbf{1}_2; 4, 3) = 18$, whereas the printed right-hand side evaluates to $20$.
- **Counterexamples** (`Papers/arxiv_2210_14206/ManyOnesRecurrence.lean`):
  - `flatInsCountRuns_oneMultiset_two_four_three` (`flatInsCountRuns (oneMultiset 2) 4 3 = 18`)
  - `flatInsCountRuns_oneMultiset_ne_paper_rOnesRecurs_rhs` (`18 ≠ 20`)
- **Amended statement** (`Papers/arxiv_2210_14206/ManyOnesRecurrence.lean`):
  - `flatInsCountRuns_oneMultiset_rec_firstRun` (with `flattenedPermCount (m - 1) (k - 1)` in the second sum).

---

### 5. Containment vs. prefix condition in Proposition 31

- **Source location**: `main.tex`, Proposition 31, lines 866–877 (Section 4.2).
- **Source claim**: The set $\mathrm{flat}_k(\mathcal{PF}_{n+1}(\mathbf{1}_r))$ partitions into four subsets, where case (2) consists of "elements beginning with the subword $1(n + 1)1$."
- **Note**: While $r = 1$ provides only two $1$'s (forcing any occurrence of $1(n + 1)1$ to start at position $1$), for $r \ge 2$ there are $r + 1 \ge 3$ ones, so $1(n + 1)1$ can occur strictly inside the leading block of ones. At $(n, r, k) = (2, 2, 2)$, the word `11312` lies in $\mathrm{flat}_2(\mathcal{PF}_3(\mathbf{1}_2))$, contains the contiguous subword `131` at indices $(1, 2, 3)$ (0-indexed), and falls into none of the four listed sets as printed.
- **Counterexamples** (`Papers/arxiv_2210_14206/ManyOnesInsertion.lean`):
  - `mem_flatInsertionPFOfRuns_11312`
  - `containsSubword3_11312`
  - `not_paper_Rdisjointunion_11312`
- **Amended statements** (`Papers/arxiv_2210_14206/ManyOnesInsertion.lean`, replacing `BeginsWith3 w 1 (n + 1) 1` with `ContainsSubword3 w 1 (n + 1) 1` in `maxBetweenOnesSubset`):
  - `disjoint_maxSubsets`, `union_maxSubsets_eq_flatInsertionPFOfRuns`, `card_maxBetweenOnesSubset`, `flatInsCountRuns_oneMultiset_succ_rec`.

---

### 6. Validity of Theorem 39 and Remark 40 (`main.tex` lines 1107–1170)

- **Source location**: `main.tex`, Theorem 39 (lines 1107–1113), line 1114, and Remark 40 (lines 1115–1170), Section 5.
- **Discrepancy (Part A — Theorem 39 holds)**: Following line 1114 ("Theorem 39 does not hold"), Remark 40 correctly notes at lines 1134 and 1155 that $\partial_y F$ and $\partial_y^2 F$ carry constant-in-$y$ terms $+x$, so lines 1119 and 1140 fail at $x^1 y^0$. However, Theorem 39 itself is **true**: from the flattened-permutation recurrence (`flattenedPermCount_succ_succ`), $\partial_y F$ satisfies $\partial_y^2 F = \partial_y F + (\partial_y F) x (\exp(y) - 1)$ (`pderiv_one_pderiv_one_flatOneEgf_eq`), with initial condition $(\partial_y F)(x, 0) = x$, uniquely yielding $\partial_y F(x, y) = x \exp\bigl(x(\exp(y) - 1) + y(1 - x)\bigr)$.
- **Discrepancy (Part B — lines 1163 and 1167)**: Lines 1163 and 1167 substitute $\partial_y F - x$ for $\partial_y F$ on the right-hand side of Nabawanda et al.'s differential equation (`main.tex` line 1159), omitting the $i = n$ ($m = 0$) boundary contribution from $f_{1, 1} = 1$. Both printed formulas fail at $[x^2 y^1]$, where $[x^2 y^1] \partial_y^2 F = f_{3, 2} = 1$ whereas both printed right-hand sides have coefficient $0$.
- **Verified results and counterexamples** (`Papers/arxiv_2210_14206/GeneratingFunctions.lean`):
  - Truth of Theorem 39: `pderiv_one_flatOneEgf_eq`, `not_paper_claim_thm_old_gen_fun_fails`, `pderiv_one_pderiv_one_flatOneEgf_eq`.
  - Disproofs of lines 1119 and 1140: `pderiv_one_flatOneEgf_ne_shifted`, `pderiv_one_pderiv_one_flatOneEgf_ne_shifted`.
  - Disproofs of lines 1163 and 1167 (`1 ≠ 0` at $x^2 y^1$): `coeff_x2_y1_pderiv_one_pderiv_one_flatOneEgf`, `coeff_x2_y1_paper_rmk_eq1`, `coeff_x2_y1_paper_rmk_eq2`, `pderiv_one_flatOneEgf_ne_paper_rmk_eq1`, `pderiv_one_flatOneEgf_ne_paper_rmk_eq2`.

---

### 7. Trivariate generating-function discrepancies in Remark 41

- **Source location**: `main.tex`, Remark 41, lines 1199–1268 (Section 5).
- **Discrepancy (Part 1 — `x exp(z)` vs. `x(exp(z) - 1)`)**: Line 1199 evaluates $\sum_{r \ge 1} x \frac{z^r}{r!}$ as $x \exp(z)$ rather than $x(\exp(z) - 1)$. This propagates into lines 1203–1205, 1209, 1214–1215, 1227, 1237, and 1267, creating a spurious $+x$ term at $[x^1 y^0 z^0]$ (since $F(x, y, z)$ has no $z^0$ terms) and a spurious $-x z$ term at $[x^1 y^0 z^1]$ in line 1237 (`0 ≠ -1`).
- **Discrepancy (Part 2 — omitted boundary term in `C`)**: Line 1262 writes $C = x \cdot B \cdot (\exp(y) - 1)$, omitting the $i = n$ ($m = n - i = 0$) boundary contribution $x^2 (\exp(y) - 1)(\exp(z) - 1)$ in the sum at line 1257, because $B$ is indexed by $f(\mathbf{1}_{r-1}; n + 1, k)$ with $n \ge 1$ while $C$ uses $f(\mathbf{1}_{r-1}; 1, 1) = 1$ when $n = i$. At $[x^2 y^1 z^1]$, $[x^2 y^1 z^1] C = 1$ whereas $[x^2 y^1 z^1]\bigl(x B (\exp(y) - 1)\bigr) = 0$.
- **Counterexamples** (`Papers/arxiv_2210_14206/TrivariateGenFun.lean`):
  - `subst_y_zero_pderiv_one_flatOneMultisetEgf_ne_paper` (`0 ≠ 1` at $x^1 y^0 z^0$)
  - `pderiv_one_flatOneMultisetEgf_ne_paper` (`0 ≠ 1` at $x^1 y^0 z^0$)
  - `seriesB_ne_paper` (`0 ≠ -1` at $x^1 y^0 z^1$)
  - `seriesC_ne_paper` (`1 ≠ 0` at $x^2 y^1 z^1$)
  - `pderiv_one_flatOneMultisetEgf_ne_paper_pide` (`0 ≠ 1` at $x^1 y^0 z^0$)
- **Amended statements** (`Papers/arxiv_2210_14206/TrivariateGenFun.lean`):
  - `pderiv_one_flatOneMultisetEgf_eq`, `pderiv_one_flatOneMultisetEgf_at_y_zero`
  - `seriesB_eq`: $B = z(\partial_y F(x, y) - x) + \int_0^z (\partial_y F(x, y, t) - x(\exp(t) - 1))\,dt$
  - `seriesC_eq`: $C = x(\exp(y) - 1)\bigl(B + x(\exp(z) - 1)\bigr)$
  - `pderiv_one_flatOneMultisetEgf_eq_add`, `pderiv_one_flatOneMultisetEgf_pide`, `pderiv_one_flatOneMultisetEgf_pide_intZ`.

---

### 8. Table 2 caption index shift

- **Source location**: `main.tex`, Table 2, lines 1052–1094 (Section 4.2), relative to Definition 36 (lines 991–997).
- **Source claim**: Each of the four subtables of Table 2 is captioned `"Table of values for B_k(n, r)"` (`2 ≤ r ≤ 5`) with row indices `n = 1, 2, 3, 4, 5` and column indices `k = 1, 2, 3, 4, 5` (printing e.g. `1` at `(n, k) = (1, 1)` and `7` at `(n, k) = (3, 2)` for `r = 2`).
- **Note**: Under Definition 36 (`rkBellCount`) and Theorem 37, $B_k(n, r)$ enumerates $\mathrm{flat}_{k + 1}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$, so row $n$, column $k$ of Table 2 actually tabulates $f(\mathbf{1}_r; n, k) = B_{k - 1}(n - 1, r)$ rather than $B_k(n, r)$. Directly evaluating `rkBellCount` at the printed $(n, k)$ coordinates gives different values, e.g., $B_1(1, 2) = 2 \neq 1$, $B_2(3, 2) = 18 \neq 7$, $B_2(2, 3) = 6 \neq 3$, and $B_1(1, 4) = 4 \neq 1$.
- **Counterexamples** (`Papers/arxiv_2210_14206/RBellBijection.lean`):
  - `rkBellCount_one_one_two_ne_one` (`rkBellCount 1 1 2 ≠ 1`, printed `1`)
  - `rkBellCount_two_three_two_ne_seven` (`rkBellCount 2 3 2 ≠ 7`, printed `7`)
  - `rkBellCount_two_two_three_ne_three` (`rkBellCount 2 2 3 ≠ 3`, printed `3`)
  - `rkBellCount_one_one_four_ne_one` (`rkBellCount 1 1 4 ≠ 1`, printed `1`)
- **Repaired indexing & verified values** (`Papers/arxiv_2210_14206/RBellBijection.lean`):
  - `flatInsCountRuns_oneMultiset_eq_rkBellCount` ($f(\mathbf{1}_r; n + 1, k + 1) = B_k(n, r)$)
  - Small-entry checks matching the shifted $(n - 1, k - 1)$ coordinates for $r = 2, 3, 4, 5$: `rkBellCount_zero_zero_two` through `rkBellCount_zero_zero_five`.

---

### 9. Lower-index mismatch for $F(x, y, z)$ between Section 1 and Section 5

- **Source location**: `main.tex`, line 221 (Section 1) vs. lines 1100, 1177, and 1271 (Section 5).
- **Source claim**: Line 221 writes $F(x, y, z) = \sum_{n \ge 0} \sum_{k \ge 0} \sum_{r \ge 1} f(\mathbf{1}_r; n, k) x^k \frac{y^n}{n!} \frac{z^r}{r!}$, whereas lines 1100, 1177, and 1271 (consistent with $\mathbb{N} \coloneqq \{1, 2, 3, \ldots\}$ at line 124 and the $y$-derivative formula in Remark 41) start the outer sums at $n \ge 1, k \ge 1$.
- **Note**: When $n = 0$ and $r \ge 1$, the singleton all-ones word $1^r$ belongs to $\mathrm{flat}_1(\mathcal{PF}_0(\mathbf{1}_r))$, giving $f(\mathbf{1}_r; 0, 1) = 1$ (and $f(\mathbf{1}_r; 0, k) = 0$ for $k \ne 1$). Hence the $n \ge 0$ expression from line 221 equals $F_{\ge 1}(x, y, z) + x(\exp(z) - 1)$, differing at $[x^1 y^0 z^1]$ (`0 ≠ 1`), although both have the exact same $y$-derivative $\partial_y F$.
- **Counterexamples** (`Papers/arxiv_2210_14206/GeneratingFunctions.lean`):
  - `flatInsCountRuns_oneMultiset_zero_one` ($f(\mathbf{1}_r; 0, 1) = 1$ for $1 \le r$)
  - `flatOneMultisetEgf_ne_zero_indexed` (`flatOneMultisetEgf ≠ flatOneMultisetEgfZero`, `0 ≠ 1` at $[x^1 y^0 z^1]$)
- **Reconciled statements** (`Papers/arxiv_2210_14206/GeneratingFunctions.lean`):
  - `flatOneMultisetEgfZero`, `flatOneMultisetEgf_zero_indexed_eq`, `pderiv_one_flatOneMultisetEgf_zero_indexed_eq`.

## Source & Attribution

- **Title**: *On Flattened Parking Functions*
- **Author(s)**: Jennifer Elder, Pamela E. Harris, Zoe Markman, Izah Tahir, Amanda Verga
- **Copyright**: Copyright © 2022 Jennifer Elder, Pamela E. Harris, Zoe Markman, Izah Tahir, Amanda Verga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14206 (`arXiv:2210.14206v2`); Journal of Integer Sequences, Vol. 26 (2023), Article 23.5.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, corollary, and proof from Sections 1–6 of `main.tex` (up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2210_14206` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no megatheorems.
- **Discrepancies & repairs**: Nine statement discrepancies identified in the source text—covering missing boundary hypotheses in Theorems 9, 10, and 11, a subscript typo in Theorem 29, a prefix-vs.-containment condition in Proposition 31, generating-function computations in Remarks 40 and 41, the `(n - 1, k - 1)` caption shift in Table 2, and the `n ≥ 0` vs. `n ≥ 1` lower-index mismatch for $F(x, y, z)$ between Section 1 (`main.tex:221`) and Section 5 (`main.tex:1100`)—are documented with compiling counterexamples and proved repairs in `## Formalization Notes`. In particular, Theorem 39 holds as stated (`pderiv_one_flatOneEgf_eq`), refuting the remark at `main.tex` line 1114.
- **Tables & open problems**:
  - Table 1 (`main.tex` lines 168–183) reports numerical counts for $|\mathrm{flat}(\mathcal{PF}_n)|$ and $|\mathrm{flat}_k(\mathcal{PF}_n)|$ over $1 \le n \le 8, 1 \le k \le 4$; `FlattenedPF.lean` formally proves the $n = 1, 2, 3$ entries, while general enumeration for $\mathrm{flat}(\mathcal{PF}_n)$ is explicitly stated as an open problem in Sections 1 and 7.
  - Table 2 (`main.tex` lines 1054–1093) captions its four subtables as $B_k(n, r)$ ($2 \le r \le 5$, $1 \le n, k \le 5$), while row $n$, column $k$ actually tabulates $f(\mathbf{1}_r; n, k) = B_{k - 1}(n - 1, r)$; `RBellBijection.lean` proves the general bijection $f(\mathbf{1}_r; n + 1, k + 1) = B_k(n, r)$ (`flatInsCountRuns_oneMultiset_eq_rkBellCount`), verifies small shifted entries across $2 \le r \le 5$, and proves compiling counterexamples (`rkBellCount_one_one_two_ne_one`, etc.) against the unshifted caption.
  - Remark 41 and the Section 6 generating-function remark (and Section 7) pose closed-form generating-function problems as open questions; `GeneratingFunctions.lean` and `TrivariateGenFun.lean` prove the exact corrected bivariate/trivariate EGF identities, PIDE, and Section 6 EGF formulas.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_14206.lean` | Umbrella | Publicly re-exports all 15 modules in `Papers.arxiv_2210_14206` |
| [`Defs.lean`](Papers/arxiv_2210_14206/Defs.lean) | Sec. 1, 2 | `IsRunStart`, `runCount`, `runIndex`, `IsFlattened`, `ContainsSubword3`, `BeginsWith3`, `EndsWith`, `flatParkingFunctions`, `flatParkingFunctionsOfRuns`, `flattenedPerms`, `flattenedPermCount` |
| [`InsertionDefs.lean`](Papers/arxiv_2210_14206/InsertionDefs.lean) | Sec. 1, 3, 4 | `insertionWords`, `insertionParkingFunctions`, `flatInsertionPF`, `flatInsertionPFOfRuns`, `oneMultiset`, `toZeroIndexed`, `setPartitionGeTwoCount`, `rBellPartitions`, `rkBellPartitions`, `rBellCount`, `rkBellCount` |
| [`FlattenedPF.lean`](Papers/arxiv_2210_14206/FlattenedPF.lean) | Sec. 1, 2 | `flatParkingFunctionsOfRunsOneEquivDyckWord`, `card_flatParkingFunctionsOfRuns_one` (Theorem 2), `max_runCount_flatParkingFunctions_ceil` (Theorem 3), Section 2 examples and Table 1 ($n \le 3$) |
| [`WordOps.lean`](Papers/arxiv_2210_14206/WordOps.lean) | Sec. 3–6 | `standardizeWord`, `standardizePerm`, `insertAt`, `removeAt`, `shiftAbove`, `unshiftAbove`, run-splitting under `Fin.append` |
| [`FlattenedPerms.lean`](Papers/arxiv_2210_14206/FlattenedPerms.lean) | Sec. 4, 5 | Nabawanda et al. flattened-permutation recurrences `flattenedPermCount_rec_firstRun` (Theorem 14), `flattenedPermCount_succ_succ`, `flattenedPermCount_rec_binom` (Theorem 23) |
| [`SInsertion.lean`](Papers/arxiv_2210_14206/SInsertion.lean) | Sec. 3 | `not_mem_insertionParkingFunctions_pf111111119`, `isParkingFunction_toZeroIndexed_of_mem_insertionParkingFunctions` (Theorem 6), `flatInsertionPFShiftEquiv` (Theorem 8), three-occurrence swap machinery, Note #1 (`not_nonempty_flatInsertionPF_two_zero_equiv`) and repair `flatInsertionPFMaxSwapEquiv` (Theorem 9) |
| [`TwoRunInsertion.lean`](Papers/arxiv_2210_14206/TwoRunInsertion.lean) | Sec. 3 | Note #2 (`not_nonempty_flatInsertionPFOfRuns_three_two_equiv`) and repair `flatInsertionPFOfRunsTwoSwapEquiv` (Theorem 10), `IsHookPartition`, `sum_prod_succ_hookPartitions` (Lemma 12), `flatInsCountRuns_singleton_two_eq_sum` (Lemma 13), Note #3 (`flatInsCountRuns_three_singleton_four_ne_sum`) and repair `flatInsCountRuns_singleton_two_runs` (Theorem 11) |
| [`RBellBijection.lean`](Papers/arxiv_2210_14206/RBellBijection.lean) | Sec. 4.1, 4.2 | `rBellPartitionsEquiv` (Theorem 37), `flatInsCountRuns_oneMultiset_eq_rkBellCount`, `flatInsCount_oneMultiset_eq_rBellCount` (Corollary 38), `flatInsCountRuns_singleton_one_succ_eq_setPartitionGeTwoCount` (Proposition 28), `flatInsCount_singleton_one_eq_bell` (Corollary 25), `flatInsCountRuns_singleton_one_two_eq_eulerianNumber` (Corollary 26), Table 2 shifted evaluations and Note #8 counterexamples |
| [`ManyOnesRecurrence.lean`](Papers/arxiv_2210_14206/ManyOnesRecurrence.lean) | Sec. 4.2 | Binomial recurrence `flatInsCountRuns_oneMultiset_rec_binom` (Theorem 35), Note #4 (`flatInsCountRuns_oneMultiset_ne_paper_rOnesRecurs_rhs`) and repair `flatInsCountRuns_oneMultiset_rec_firstRun` (Theorem 29) |
| [`ManyOnesInsertion.lean`](Papers/arxiv_2210_14206/ManyOnesInsertion.lean) | Sec. 4.2 | Note #5 (`not_paper_Rdisjointunion_11312`), repaired 4-way partition `disjoint_maxSubsets`/`union_maxSubsets_eq_flatInsertionPFOfRuns` (Proposition 31), subset counts (Propositions 32–34), three-term recurrence `flatInsCountRuns_oneMultiset_succ_rec` (Theorem 30) |
| [`OneInsertion.lean`](Papers/arxiv_2210_14206/OneInsertion.lean) | Sec. 4.1 | Specialized $r = 1$ partition (Proposition 18), subset counts (Propositions 20–22), recurrences (Theorems 15, 16, 17, 24), and the `n + 1 = 4, k = 3` explicit enumeration (`flatInsertionPFOfRuns_four_singleton_one_three`) |
| [`PermSeparateRuns.lean`](Papers/arxiv_2210_14206/PermSeparateRuns.lean) | Sec. 6 | `fallingMultinomial`, `posTuplesLe`, `flattenedPermsSepRuns`, `flatInsSepRuns`, `flatInsSepRunsSameOne`, `flatInsSepRunsDistinctOnes`, `flattenedPermSepCount_rec` (Theorem 42) |
| [`SeparateRuns.lean`](Papers/arxiv_2210_14206/SeparateRuns.lean) | Sec. 6 | `flatInsSepSameOneCount_rec` (Theorem 43), `flatInsSepDistinctOnesCount_rec` (Theorem 44), `flatInsSepCount_rec` (Theorem 45), and small-parameter checks |
| [`GeneratingFunctions.lean`](Papers/arxiv_2210_14206/GeneratingFunctions.lean) | Sec. 1, 5 | Bivariate EGF `flatOneEgf`, proof of `pderiv_one_flatOneEgf_eq` (Theorem 39), Note #6 disproofs of Remark 40, trivariate EGF `flatOneMultisetEgf`, formal $z$-integration `intZ`, Note #9 Sec. 1 vs. Sec. 5 reconciliation |
| [`TrivariateGenFun.lean`](Papers/arxiv_2210_14206/TrivariateGenFun.lean) | Sec. 5, 6 | `liftXY`, `seriesB_eq`, `seriesC_eq`, repaired PIDE `pderiv_one_flatOneMultisetEgf_pide` (Remark 41), Note #7 disproofs, and Section 6 EGFs `permSepEgf`, `sepDistinctOnesEgf`, `sepSameOneEgf`, `sepAllWaysEgf` (Section 6 EGF remark) |

## Shared Carriers & Library Reuse

All parking-function, permutation, partition, composition, Eulerian-number, Dyck-word, and multivariate power-series results are built on shared canonical types from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.Combinatorics.ParkingFunction.Basic` (`IsParkingFunction` and rearrangement/equivalence lemmas)
- `PaperLib.Combinatorics.Derangements.Excedance` (`Nat.eulerianNumber`, `Equiv.Perm.descentCount`, `Equiv.Perm.card_filter_descentCount_eq_eulerianNumber`)
- `PaperLib.Combinatorics.Enumerative.Composition` (`Composition` and length-counting lemmas)
- `PaperLib.Combinatorics.Analytic.ImplicitTreeSeries` (`PowerSeries.card_finpartition_univ_fin`)
- `PaperLib.RingTheory.MvPowerSeries.ExpLog` (`MvPowerSeries.formalExp` and differentiation/substitution API)
- `TauCeti.RingTheory.MvPowerSeries.Rename` (`MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero`)
- `Mathlib.Combinatorics.Enumerative.{Catalan.Basic,DyckWord,Partition.Basic,Bell}`, `Mathlib.Order.Partition.Finpartition`, `Mathlib.Data.Nat.Choose.Multinomial`, and `Mathlib.RingTheory.MvPowerSeries.{Basic,Derivative,Substitution,Rename}`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2210_14206
lake exe axioms --module Papers.arxiv_2210_14206
```
