# *t*-Deletion-*s*-Insertion-Burst Correcting Codes (`arXiv:2201.10259`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ziyang Lu and Yiwei Zhang, *t-Deletion-s-Insertion-Burst Correcting Codes* (`arXiv:2201.10259`, preprint 2022; published in *IEEE Transactions on Information Theory*, DOI `10.1109/tit.2023.3289055`, 2023), verified **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *t-Deletion-s-Insertion-Burst Correcting Codes*
- **Author(s)**: Ziyang Lu, Yiwei Zhang
- **Copyright**: Copyright © 2022–2023 Ziyang Lu, Yiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10259 (`arXiv:2201.10259v2`, preprint 2022); published in *IEEE Transactions on Information Theory* (2023), DOI: https://doi.org/10.1109/tit.2023.3289055
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, construction, lemma, theorem, example, and remark in the paper is formalized in `namespace Papers.arxiv_2201_10259` on canonical `Fin n → ZMod 2` carriers, building on shared coding-theory and combinatorics modules in `PaperLib.InformationTheory.Coding` (`VarshamovTenengolts`, `RunSyndrome`, `BurstDeletion`).

One localized off-by-1 discrepancy in Construction 3 (`P = log₂(n/(t-s)) + 4` when `s ≥ 2`) is documented with an explicit machine-checked counterexample (`constr2s_not_burstCorrecting_counterexample` at `(n, t, s) = (32, 4, 2)`) and its sharp repair (`P = ⌊log₂(n/(t-s))⌋ + 5`, preserving the paper's `log₂ n + (t - s - 1) log₂ log₂ n + O(1)` redundancy bound) in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Main Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2201_10259.lean](Papers/arxiv_2201_10259/) | Umbrella | Exports all paper modules |
| [Defs.lean](Papers/arxiv_2201_10259/Defs.lean) | §§2–3 | Redundancy, `exactBurstBall`, Example 1, Theorem 1 (`(t,s)` ↔ `(s,t)`), Remark 1 |
| [SpherePacking.lean](Papers/arxiv_2201_10259/SpherePacking.lean) | §4 | Lemmas 1–4, Theorem 2 (`|B_{t,s}(x)| = (n - t + 2)·2^{s-1}`), Example 2, Theorem 3 |
| [GeneralConstructionAux.lean](Papers/arxiv_2201_10259/GeneralConstructionAux.lean) | §5.1–5.2 | Construction 1 (`c21RllCode`) & Theorem 4, Construction 2 (`svt21BurstCode`) & Theorem 5, array maps |
| [GeneralConstruction.lean](Papers/arxiv_2201_10259/GeneralConstruction.lean) | §5.2–5.3 | Example 3, Construction 3 + counterexample + repair, Theorem 6 (correctness & asymptotic redundancy) |
| [ThreeOneTypes.lean](Papers/arxiv_2201_10259/ThreeOneTypes.lean) | §6 | Construction 4 (`c31Code`), `(Δ_odd, Δ_even)` classifier (Lemma 5), `Rsyn(0x)` splicing |
| [ThreeOneZeroPatterns.lean](Papers/arxiv_2201_10259/ThreeOneZeroPatterns.lean) | §6 | Lemma 6 (`000 → 1`) and Lemma 7 (`010 → 1`), all 5 cases |
| [OptimalThreeOne.lean](Papers/arxiv_2201_10259/OptimalThreeOne.lean) | §6 | `111 → 0`, `101 → 0`, full `(3, 1)` correction, Theorem 7 (`redundancy < log₂ n + 9`), witness |

## Shared Prerequisites in `PaperLib`

- `PaperLib.InformationTheory.Coding.RunSyndrome`: `0`-indexed run-index sequences `runIndexList`, run syndromes `runSyndrome`, modulo-`m` residue-class array rows `arrayRow`, Levenshtein's (1970) `k`-burst-deletion ball formula `card_burstDeletionBall`, and Levenshtein's 2-burst-deletion code `levenshteinTwoBurstCode`.
- `PaperLib.InformationTheory.Coding.BurstDeletion`: `(t, s)`-burst edit operator `burstEdit`, burst error ball `burstBall`, `IsBurstCorrecting`, interval-localized `(2, 1)`-burst / single-deletion uniqueness, Schoeny et al.'s (2017) `(2, 1)`-burst code `schoenyTwoOneBurstCode`, and binary RLL codes `rllCode` with `2^(n - 1) ≤ (rllCode n (⌊log₂ n⌋ + 3)).card`.

## Formalization Notes

All references below are to Lu and Zhang (`arXiv:2201.10259`).

### 1. Interval Width Parameter `P` in Construction 3 when `s ≥ 2`

- **Location**: Section 5.1–5.2, Construction 3 and Theorem 6 (together with the decoding proof sketch in Section 5.1).
- **Source statement**: For `t ≥ 2s`, row 1 of the `(t - s) × n / (t - s)` array `A_{t-s}(x)` is placed in `C_{2,1}^{RLL}(n/(t-s); a, b, log(n/(t-s)) + 3)` (run-length bound `R = log₂(n/(t-s)) + 3`), and rows `2, ..., t - s` are placed in `SVT_{2,1}^{burst}(n/(t-s); c_i, d_i, P)` with `P = log₂(n/(t-s)) + 4 = R + 1`.
- **Discrepancy**: The Section 5.1 proof sketch states that when row 1 exhibits a single deletion inside a maximal constant run `[c₁, c₂]` (of length at most `R`), the starting column of the error in rows `2, ..., t - s` lies in `[c₁ - 1, c₂]` (an interval of length `c₂ - c₁ + 2 ≤ R + 1`). When `s ≥ 2`, however, a `(2, 1)`-burst on row 1 of type `01 → 0` or `10 → 1` at columns `(j', j' + 1)` appears in row 1 as a single deletion at column `j = j' + 1 ∈ [c₁, c₂]`, while the burst in subsequent rows can begin at column `j' - 1 = j - 2 ≥ c₁ - 2`. Consequently, the starting coordinate in rows `2, ..., t - s` spans `[c₁ - 2, c₂]`, which has length `c₂ - c₁ + 3 ≤ R + 2 = log₂(n/(t-s)) + 5`.
- **Counterexample**: At `(n, t, s) = (32, 4, 2)` (`n / (t - s) = 16`, `R = log₂ 16 + 3 = 7`, `P = log₂ 16 + 4 = 8`), `Papers.arxiv_2201_10259.constr2s_not_burstCorrecting_counterexample` constructs two distinct words `x ≠ y` in the literal code `constr2sCode 32 4 2 ...` (sharing row 1 `0001111111000000` with run length `7 ≤ 7`, and having row 2 `0111000000000000` vs `0010000001100000`, both with `VT₁ ≡ 9 (mod 15)` and weight `3 ≡ 3 (mod 4)`) that map to the same length-30 sequence under `(4, 2)`-bursts at 1-based positions `i = 4` and `i = 19` inserting `00`.
- **Repair**: Setting `P = ⌊log₂(n / (t - s))⌋ + 5` (i.e. `R + 2`) in `Papers.arxiv_2201_10259.constr2sRepairedCode` restores `(t, s)`-burst correction (`Papers.arxiv_2201_10259.constr2sRepaired_isBurstCorrecting`) while preserving the asymptotic redundancy bound `log₂ n + (t - s - 1) log₂ log₂ n + O(1)` (`Papers.arxiv_2201_10259.exists_constr2sRepaired_redundancy_asymptotic`). When `s = 1`, the inserted symbol forces row 1's `(2, 1)`-burst to coincide with the global starting column, so `P = ⌊log₂(n / (t - 1))⌋ + 4` suffices (`Papers.arxiv_2201_10259.constr2sCode_isBurstCorrecting_of_s_eq_one`).

### 2. Formalization Notes on Boundary Conditions

- **Theorem 5 (Section 5.2)**: Implicitly requires `2 ≤ P` (as in Example 3 where `P = 3` and Construction 3 where `P ≥ 4`); at `P = 1`, `2P - 1 = 1` trivializes the VT congruence, as recorded in `Papers.arxiv_2201_10259.svt21BurstCode_one_not_unique` (`n = 3`, `x = 010`, `y = 100`).
- **Theorems 1, 2, 3 (Sections 3–4)**: Implicitly carry the burst-feasibility bounds `1 ≤ t ≤ n` and `1 ≤ s` from the `(t, s)`-burst definition (`1 ≤ i ≤ n - t + 1` in Section 2.1), since `burstBall x t s` is empty when `n < t`. Similarly, Lemma 2 and Theorem 2 hold cleanly for all `1 ≤ t ≤ n`, `1 ≤ s` without assuming `(t - s) ∣ n` by defining residue-class rows `arrayRow` across arbitrary block lengths.
