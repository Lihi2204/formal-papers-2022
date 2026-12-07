# The Appearance Function for Paper-Folding Words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 4 (`Paperfolding.tex`, line 307; `arXiv:2210.14719v1`, dated `2022-10-22`): Unconditional claim `$S_f(7) = 48$` and strictness of `$S_f$` monotonicity**

   - **Compiled source text**: To justify restricting the Section 4 search for $1 \le n \le 6$ to $k < 50$, Section 4 states: *"We can restrict the search to $k < 50$ because we know that, for each $f$, $S_f(n)$ is an increasing sequence and $S_f(7) = 48$."*
   - **Note**: By Theorem 3.4 (Section 3, specialized at $n = 7$ where $\phi(7) = 8 = 2^3$), $S_f(7) = 32$ whenever $f_4 \ne f_5$ and $S_f(7) = 48$ only when $f_4 = f_5$. Thus $S_f(7) = 48$ does not hold for every folding instruction sequence $f$; rather, the uniform upper bound $S_f(7) \le 48$ (equivalently $\max_f S_f(7) = 6\phi(7) = 48$) holds for all $f$. Note also that $S_f$ is monotone non-decreasing ($S_f(m) \le S_f(n)$ for $m \le n$) rather than strictly increasing (for instance $S_f(3) = S_f(4)$ for every $f$). Monotonicity together with $S_f(7) \le 48$ still yields $S_f(n) \le 48 < 50$ for all $n \le 7$, so the search restriction $k < 50$ remains valid.
   - **Lean counterexample**: `Papers.arxiv_2210_14719.pfStartApp_seven_counterexample` in `Papers/arxiv-2210.14719/ValueSets.lean` constructs the valid folding sequence `f s := if s = 5 then -1 else 1` (satisfying `∀ s, f s = 1 ∨ f s = -1`) and proves `pfStartApp f 7 = 32` and `pfStartApp f 7 ≠ 48`. Non-strictness of monotonicity ($S_f(4) = S_f(3)$ for all valid $f$) is witnessed by `Papers.arxiv_2210_14719.pfStartApp_four_eq_three` in `Papers/arxiv-2210.14719/SmallLengths.lean`.
   - **Formalized sharp statements**:
     - `Papers.arxiv_2210_14719.pfStartApp_seven` (`Papers/arxiv-2210.14719/MainTheorem.lean`): `pfStartApp f 7 = if f 4 ≠ f 5 then 32 else 48`.
     - `Papers.arxiv_2210_14719.pfStartApp_seven_le_forty_eight` (`Papers/arxiv-2210.14719/MainTheorem.lean`): `pfStartApp f 7 ≤ 48`.
     - `Papers.arxiv_2210_14719.pfStartApp_le_forty_eight_of_le_seven` (`Papers/arxiv-2210.14719/ValueSets.lean`): `n ≤ 7 → pfStartApp f n ≤ 48` (via `Papers.arxiv_2210_14719.pfStartApp_mono` and `Papers.arxiv_2210_14719.pfStartApp_seven_le_forty_eight`).

## Source & Attribution

- **Title**: *The appearance function for paper-folding words*
- **Author**: Rob Burns
- **Copyright**: Copyright © 2022 Rob Burns (retained by the author under CC BY 4.0)
- **Source**: [arXiv:2210.14719](https://arxiv.org/abs/2210.14719) (`arXiv:2210.14719v1`, dated `2022-10-22`, `arXiv math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This formalization and the adapted source material are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2210.14719.lean`, `Papers/arxiv-2210.14719/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from Rob Burns's preprint, translating its definitions, theorems, and `Walnut`-assisted arguments into constructive arithmetic and finite-window Lean 4 proofs. No endorsement by, or affiliation with, Rob Burns or any copyright holder is implied.

## Overview & Scope

This formalization covers all definitions, theorems, lemmas, corollaries, and small-length computations in Sections 1–4 of Rob Burns, *The appearance function for paper-folding words* (`arXiv:2210.14719v1`, `2022-10-22`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Rather than invoking the external `Walnut` decision procedure, each `Walnut`-based step in Sections 3 and 4 is proved directly in Lean 4:
- Section 3's structural lemmas and main theorems ($n \ge 7$) are proved uniformly for arbitrary folding instructions $f : \mathbb{N} \to \{-1, 1\}$ using 2-adic factorization, dyadic quasi-periodicity, and congruence invariants.
- Section 4's small-length values ($1 \le n \le 6$) are proved via a formally verified reduction from the global $6\phi(n)$ upper bound to a finite Boolean factor-window check verified by `decide` over the initial 6 folding bits.

A minor statement discrepancy in Section 4 (`S_f(7) = 48` stated unconditionally for all $f$ when justifying $k < 50$, whereas `S_f(7) = 32` when $f_4 \ne f_5$ and `S_f(7) \le 48` holds universally) is documented with a counterexample and the amended bound in [Formalization Notes](#formalization-notes).

## Module Structure & Source Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2210_14719`.

- [`PaperLib.Combinatorics.Words.Appearance`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/Appearance.lean): General one-sided infinite-word theory of `startAppearance` ($S_w$), `appearance` ($A_w$), `firstOccurrence`, and `IsLastFactorAt`, including finiteness for finite-range words, the shift identity $A_w(n) = S_w(n) + n - 1$, monotonicity of $S_w$, strict monotonicity of $A_w$ for $n \ge 1$, subword-complexity lower bounds, and relabelling invariance.
- [`Defs.lean`](Papers/arxiv_2210_14719/Defs.lean) (Sections 1–3 preliminaries):
  - Dyadic ceiling `pfPhi` ($\phi(n) = 2^{\lceil \log_2 n \rceil}$), `isLeast_pfPhi`, and the interval characterization `pfPhi_char` (`pfphi`).
  - General paper-folding sequence `paperfoldingSeq` (Equation (1)), `paperfoldingWord`, dyadic quasi-periodicity `paperfoldingSeq_congr_of_not_dvd`, bridge `paperfoldingWord_one_eq` to `TauCeti.paperfolding`, and `regularPaperfolding_prefix_eight` (Section 1).
  - Appearance functions `pfStartApp`, `pfApp`, `pfApp_eq_pfStartApp_add_sub_one`, and factor comparison `paperfoldingFactor_four_mul_eq_six_mul_iff`.
- [`UpperBounds.lean`](Papers/arxiv_2210_14719/UpperBounds.lean) (Section 2 upper bound and Section 3 Lemma 3.1):
  - Global bounds `pfStartApp_le_six_mul_pfPhi` ($S_f(n) \le 6\phi(n)$ for all $n \ge 1$) and `pfStartApp_le_four_mul_pfPhi_of_ne`.
  - `eq_four_mul_pfPhi_of_paperfoldingFactor_eq`, `paperfoldingFactor_six_mul_pfPhi_first_occ`, and `paperfoldingFactor_six_mul_pfPhi_unique_prefix` (Lemma 3.1).
- [`MainTheorem.lean`](Papers/arxiv_2210_14719/MainTheorem.lean) (Section 2 Equation (3) and Section 3 main results):
  - `paperfoldingFactor_six_mul_pfPhi_isLastFactorAt` (Lemma 3.2), `firstOccurrence_six_mul_eq_two_pow` (Lemma 3.3).
  - `pfStartApp_eq_of_seven_le`, `pfStartApp_eq_of_pfPhi_eq`, and `pfStartApp_eq_of_pow_lt_le` (Theorem 3.4).
  - `pfApp_eq_of_seven_le` and `pfApp_eq_of_pow_lt_le` (Corollary 3.5).
  - `isLeast_pfStartApp_of_seven_le` (Equation (3)), `isGreatest_pfStartApp_of_seven_le`, `pfStartApp_seven`, and `pfStartApp_seven_le_forty_eight`.
  - `pfApp_forall_seven_le_eq_four_mul_iff` and `pfApp_forall_seven_le_eq_six_mul_iff` (Corollary 3.6).
- [`SmallLengths.lean`](Papers/arxiv_2210_14719/SmallLengths.lean) (Section 4 exact small-length formulas):
  - Exact formulas `pfStartApp_one`–`pfStartApp_six`, `pfApp_one`–`pfApp_six`, the Section 4 `(f 0, f 1, f 2)` triple-set characterizations (`pfStartApp_two_eq_four_iff`, `pfStartApp_two_eq_five_iff`, `pfStartApp_two_eq_six_iff`), `pfStartApp_four_eq_three`, and exact coordinate-dependence lemmas (`pfStartApp_three_congr`–`pfStartApp_six_congr`).
- [`ValueSets.lean`](Papers/arxiv_2210_14719/ValueSets.lean) (Section 4 value sets, complete Equation (2), and sharpness):
  - Complete value-set characterizations `pfStartApp_one_set`–`pfStartApp_six_set` and `pfApp_one_set`–`pfApp_six_set`.
  - Complete Schaeffer maximum `isGreatest_pfStartApp_of_three_le` (Equation (2) for all $n \ge 3$), sharpness counterexamples `pfStartApp_lt_six_mul_pfPhi_of_one_or_two` ($n \in \{1, 2\}$) and `exists_pfStartApp_lt_four_mul_pfPhi_of_le_six` ($1 \le n \le 6$), and Section 4 bound/formalization note declarations `pfStartApp_seven_counterexample` and `pfStartApp_le_forty_eight_of_le_seven`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2210_14719'
```
