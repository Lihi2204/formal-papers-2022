# List-Decodable Codes for Single-Deletion Single-Substitution with List-Size Two (`arXiv:2201.02013v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of `arXiv:2201.02013v2` (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`).

### 1. Initial Cutpoint $p_0 = 1$ in Lemma 2 (Section IV, lines 403–412)

- **Compiled source statement**: Lemma 2 (Section IV, lines 403–412; applied with $m = 1$ and $p_0 = 1$ in Claims 1, 2, 4, and 5 at lines 543, 669, 967, and 1071) states that if $\bigl(f_1(\bm{x}), \ldots, f_{m+1}(\bm{x})\bigr) = \bigl(f_1(\bm{x}'), \ldots, f_{m+1}(\bm{x}')\bigr)$ and there exist cutpoints $1 \le p_1 < p_2 < \cdots < p_m \le n$ such that for each $j \in [m + 1]$, $u_i$ has constant sign on $[p_{j-1} + 1, p_j]$ with $p_0 = 1$ and $p_{m+1} = n$, then $u_i = 0$ for all $i \in [n]$ and hence $\bm{x} = \bm{x}'$.
- **Note**: Because $p_0 = 1$ in $1$-based indexing, the first interval $[p_0 + 1, p_1] = [2, p_1]$ omits the first tail-weight difference $u_1 = \sum_{\ell=1}^n x_\ell - \sum_{\ell=1}^n x'_\ell = \mathrm{wt}(\bm{x}) - \mathrm{wt}(\bm{x}')$. Without constraining $u_1$, two non-constant words of distinct weights can match $(f_1, f_2)$ while $u_i$ has constant sign on $[2, p_1]$ and on $[p_1 + 1, n]$.
- **Compiling Lean counterexample**: `Papers.arxiv_2201_02013.lemma2_p0_one_counterexample` in `Papers/arxiv_2201_02013/Errata.lean` (backed by `TauCeti.signBlocks_p0_zero_sharpness_witness` in `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean`) exhibits the non-constant length-$6$ words $\bm{x} = (1, 1, 0, 0, 0, 1)$ and $\bm{x}' = (0, 0, 0, 1, 1, 0)$ (in $0$-based Lean indexing: `![1, 1, 0, 0, 0, 1]` and `![0, 0, 0, 1, 1, 0]`). They satisfy $f_1(\bm{x}) = f_1(\bm{x}') = 9$ and $f_2(\bm{x}) = f_2(\bm{x}') = 25$, and with $p_1 = 4$ ($1$-based) have $u_i \le 0$ for $i \in [2, 4]$ and $u_i \ge 0$ for $i \in [5, 6]$, yet $u_1 = 1 \neq 0$ and $\bm{x} \neq \bm{x}'$.
- **Formalized statement**: Setting $p_0 = 0$ (so the first constant-sign block is $[1, p_1]$, or equivalently using $\mathrm{wt}(\bm{x}) = \mathrm{wt}(\bm{x}') \implies u_1 = 0$ in Cases (i)–(vi)) makes the implication valid (`Papers.arxiv_2201_02013.lemma2_repaired` in `Papers/arxiv_2201_02013/Errata.lean`, generalizing to arbitrary $m$ via `TauCeti.eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks` in `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean`).

### 2. Strict Syndrome-Difference Bound at $j = 1$ (Section IV-A–E, lines 567, 719, 869, 1016, 1096)

- **Compiled source statement**: In the syndrome-equality step for each of Cases (i), (ii), (iii), (v), and (vi) (Equation (10) in Section IV-A and the corresponding displays at lines 719, 869, 1016, and 1096), the source writes for $j \in \{1, 2\}$:
  $$\lvert f_j(\bm{x}) - f_j(\bm{x}') \rvert = \left\lvert \sum_{i=1}^n u_i i^{j-1} \right\rvert \le \sum_{i=1}^n M i^{j-1} < M n^j \qquad (M \in \{1, 2\}).$$
- **Note**: At $j = 1$, $i^{1 - 1} = 1$ for every $i \in [n]$, so the intermediate upper bound evaluates to $\sum_{i=1}^n M \cdot 1 = M n = M n^1$, which equals $M n^1$ rather than being strictly less than $M n^1$ whenever $M \ge 1$ and $n \ge 1$.
- **Compiling Lean counterexample and repair**: `Papers.arxiv_2201_02013.sum_bound_j_one_counterexample` in `Papers/arxiv_2201_02013/Errata.lean` proves $\sum_{i=0}^{n-1} M (i + 1)^{1 - 1} = M n^1$ for all $n, M \in \mathbb{N}$. Because Remark 3 (Section IV) gives $\mathrm{wt}(\bm{x}) = \mathrm{wt}(\bm{x}')$, the first tail-weight difference vanishes ($u_1 = 0$ in $1$-based indexing, $u_0 = 0$ in $0$-based indexing). Omitting the $i = 1$ term yields $\sum_{i=2}^n M i^{j-1} = \bigl(\sum_{i=1}^n M i^{j-1}\bigr) - M \le M n^j - M < M n^j$ for every $n \ge 1$, $j \ge 1$, and $M \ge 1$, formalized in `Papers.arxiv_2201_02013.sum_bound_repaired_of_u0_zero` (`Papers/arxiv_2201_02013/Errata.lean`).

## Source & Attribution

- **Title**: *List-decodable Codes for Single-deletion Single-substitution with List-size Two*
- **Authors**: Wentu Song, Kui Cai, and Tuan Thanh Nguyen
- **Copyright**: Copyright © 2022 the author(s) (no separate copyright line supplied in the compiled LaTeX preprint; retained by the author(s) under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2201.02013> (`arXiv:2201.02013v2`, submitted 2022-01-06, revised 2022-01-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2201_02013/`), `Papers/arxiv_2201_02013.lean`, and `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean` are an AI-generated Lean 4 formalization adapting the mathematical definitions, lemmas, and theorems of `arXiv:2201.02013v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This formalization covers all definitions, remarks, claims, lemmas, theorems, and worked numerical examples of `arXiv:2201.02013v2` in Lean 4 (`v4.36.0`, `module` system), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In particular:
- Every block length $n \ge 2$ admits parameters $(c_0, c_1, c_2) \in \mathbb{Z}_4 \times \mathbb{Z}_{2n} \times \mathbb{Z}_{2n^2}$ such that the code $\mathscr{C}_n(c_0, c_1, c_2)$ of non-constant binary words satisfies $\lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert \ge 2^n / (16n^3)$ (hence is nonempty with exact redundancy $n - \log_2 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert \le 3\log_2 n + 4$) and is list-decodable for single-deletion and single-substitution with list size $2$.
- Two minor statement discrepancies in `arXiv:2201.02013v2` (the initial cutpoint $p_0 = 1$ in Lemma 2 and the strict sum inequality `< M n^j` at $j = 1$) are documented with compiling counterexamples on genuine binary word carriers and repaired in `## Formalization Notes` and `Papers/arxiv_2201_02013/Errata.lean`.

## Module Mapping

| Source Location (`arXiv:2201.02013v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Remark 1 (Table 1) | `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean`, `Papers/arxiv_2201_02013/Defs.lean` | `TauCeti.delSub`, `TauCeti.delSubBall`, `TauCeti.decodeDelSubBits`, `Papers.arxiv_2201_02013.remark1_delSub_of_mem_delSubBall` |
| Section III, Equations (1)–(2) | `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean`, `Papers/arxiv_2201_02013/Defs.lean` | `TauCeti.vtSyndrome`, `Papers.arxiv_2201_02013.vtSyndrome_eq_sum_tail`, `TauCeti.vtSyndrome_sub_vtSyndrome_eq` |
| Section III, Definition 1 | `Papers/arxiv_2201_02013/Defs.lean` | `Papers.arxiv_2201_02013.songCaiNguyenCode`, `Papers.arxiv_2201_02013.mem_songCaiNguyenCode_iff` |
| Section III, Theorem 1 | `Papers/arxiv_2201_02013/MainTheorem.lean` | `Papers.arxiv_2201_02013.songCaiNguyenCode_listDecodable`, `Papers.arxiv_2201_02013.exists_songCaiNguyenCode_card_lower_bound`, `Papers.arxiv_2201_02013.songCaiNguyen_mainTheorem` |
| Section III, Lemma 1 | `Papers/arxiv_2201_02013/Cases56.lean` | `Papers.arxiv_2201_02013.songCaiNguyen_mainLemma` |
| Section IV, Remark 2 | `Papers/arxiv_2201_02013/Defs.lean` | `Papers.arxiv_2201_02013.remark2_six_cases` |
| Section IV, Equation (5), Lemma 2 | `PaperLib/InformationTheory/Coding/VarshamovTenengolts.lean`, `Papers/arxiv_2201_02013/Errata.lean` | `TauCeti.tailWeightDiff`, `TauCeti.eq_of_vtSyndrome_eq_of_two_signBlocks`, `Papers.arxiv_2201_02013.lemma2_p0_one_counterexample`, `Papers.arxiv_2201_02013.lemma2_repaired` |
| Section IV, Remark 3 | `Papers/arxiv_2201_02013/Defs.lean` | `Papers.arxiv_2201_02013.remark3_wt_and_deleted_bits` |
| Section IV-A, Case (i) (Equation (9), Claim 1, Example 1) | `Papers/arxiv_2201_02013/Defs.lean`, `Papers/arxiv_2201_02013/Cases123.lean` | `Papers.arxiv_2201_02013.case1_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim1_case1`, `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case1`, `Papers.arxiv_2201_02013.example1_case1` |
| Section IV-B, Case (ii) (Equation (12), Claim 2, Example 2) | `Papers/arxiv_2201_02013/Defs.lean`, `Papers/arxiv_2201_02013/Cases123.lean` | `Papers.arxiv_2201_02013.case2_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim2_case2`, `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case2`, `Papers.arxiv_2201_02013.example2_case2` |
| Section IV-C, Case (iii) (Equation (14), Claim 3, Example 3) | `Papers/arxiv_2201_02013/Defs.lean`, `Papers/arxiv_2201_02013/Cases123.lean` | `Papers.arxiv_2201_02013.case3_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim3_case3`, `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case3`, `Papers.arxiv_2201_02013.example3_case3` |
| Section IV-D, Case (v) (Equation (16), Claim 4) | `Papers/arxiv_2201_02013/Cases56.lean` | `Papers.arxiv_2201_02013.case5_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim4_case5`, `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case5` |
| Section IV-E, Case (vi) (Equation (18), Claim 5) | `Papers/arxiv_2201_02013/Cases56.lean` | `Papers.arxiv_2201_02013.case6_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim5_case6`, `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case6` |
| Case (iv) collision witness ($n = 7$) | `Papers/arxiv_2201_02013/MainTheorem.lean` | `Papers.arxiv_2201_02013.case4_collision_witness` |
