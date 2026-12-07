# Arithmetic Autocorrelation Distribution of Binary $m$-Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Arithmetic autocorrelation distribution of binary $m$-sequences*
- **Authors**: Xiaoyan Jing, Aixian Zhang, Keqin Feng
- **Venue**: *IEEE Transactions on Information Theory* (2023-09-01), DOI [`10.1109/tit.2023.3282229`](https://doi.org/10.1109/tit.2023.3282229)
- **Source**: `arXiv:2211.16766v1` (staged CC-BY-4.0 TeX source in `main.tex`)

## Source & Attribution

- **Title**: *Arithmetic autocorrelation distribution of binary $m$-sequences*
- **Author(s)**: Xiaoyan Jing, Aixian Zhang, Keqin Feng
- **Copyright**: Copyright © 2022 Xiaoyan Jing, Aixian Zhang, Keqin Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16766 (`arXiv:2211.16766v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical content in Sections 1–3 of `main.tex`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and exported from `Papers.arxiv_2211_16766` (`Papers/arxiv_2211_16766.lean`), including direct proofs of the Chen–Niu–Sang–Wu conjecture (`InformationTheory.MSequenceArithmeticAutocorrelationConjectureAt` and `InformationTheory.MSequenceArithmeticAutocorrelationConjecture`) on canonical `InformationTheory.IsBinaryMSequence` carriers.

Four sign, hypothesis, and index-range discrepancies in the source text are repaired in the formalized statements, with explicit counterexamples on genuine finite-field $m$-sequences documented in [Formalization Notes](#formalization-notes).

## Modules

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`PrimitiveBasis.lean`](Papers/arxiv_2211_16766/PrimitiveBasis.lean) | Sec. 1 (`L144–L170`), Sec. 3 (`L641–L644`, `L767–L781`) | `basisPrimitivePow`, `traceEvalMap`, `natCard_fiber_traceEvalMap_eq`, `invOneAddTauEquiv`, `invOneAddExp`, `invOneAddConst`, `card_filter_invOneAddExp_and_const` |
| [`BinarySeq.lean`](Papers/arxiv_2211_16766/BinarySeq.lean) | Sec. 1 (`L158–L208`), Sec. 2 (`L224–L249`) | `seqShift`, `HasMinimalPeriod`, `binaryEval`, `pairArithCorr`, `arithAutocorr`, `arithAutocorrDef1Literal`, `arithAutocorrDist`, `classicalAutocorr`, `patternCount`, `IsTypeBlock`, `blockTypeCount`, `pairG`, `periodicExtend`, `arithAutocorr_eq_arithmeticAutocorrelation` |
| [`ShiftFormula.lean`](Papers/arxiv_2211_16766/ShiftFormula.lean) | Sec. 2 | `pairArithCorr_seqShift`, `arithAutocorr_seqShift`, `blockTypeCount_eq_zero_of_ge`, `popcount_sub_binaryEval_eq_pairG`, `pairArithCorr_eq_sub_two_mul_pairG`, `arithAutocorr_eq_sub_two_mul_pairG_of_hasMinimalPeriod` |
| [`MSequence.lean`](Papers/arxiv_2211_16766/MSequence.lean) | Sec. 1, Sec. 3 (`L545–L640`) | `mSeq`, `span_mSeq_shiftSpace_eq_cyclicEvalCode`, `finrank_mSeq_shiftSpace`, `patternCount_mSeq`, `classicalAutocorr_mSeq`, `hasMinimalPeriod_mSeq`, `blockTypeCount_mSeq_eq_zero_of_le`, `sum_blockTypeCount_mSeq`, `pairG_mSeq_eq`, `exists_col_one_zero_mSeq_shift`, `isBinaryMSequence_periodicExtend_mSeq` |
| [`Distribution.lean`](Papers/arxiv_2211_16766/Distribution.lean) | Sec. 1 (`L212–L218`), Sec. 3 (`\label{le4}`, Remark) | `blockTypeCount_mSeq_zero_add_of_*`, `blockTypeCount_mSeq_zero_add_sub_one`, `sum_mul_blockTypeCount_mSeq_zero_add`, `arithAutocorr_mSeq_eq`, `arithAutocorr_mSeq_mem`, `card_filter_arithAutocorr_mSeq_eq`, `count_arithAutocorrDist_mSeq_eq`, `card_filter_abs_arithAutocorr_mSeq_eq`, `mSequenceArithmeticAutocorrelationConjectureAt_holds`, `mSequenceArithmeticAutocorrelationConjecture_holds` |
| [`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) | Finite-field non-vacuity and errata counterexamples | `gfFour_distribution_witness`, `gfFour_canonical_mSequence_witness`, `gfEight_lemma4_and_thm2_witness`, `gfSixteen_lemma4_case_I1_and_thm2_witness`, `erratum_*` |

## Concrete Finite-Field Witnesses

[`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) constructs explicit irreducible polynomials `X^2 + X + 1`, `X^3 + X + 1`, and `X^4 + X + 1` over `ZMod 2`, certifies primitive elements of order $2^m - 1$ in the corresponding quotient fields `AdjoinRoot`, computes their binary $m$-sequences explicitly, and inhabits all cases of Lemma 4, Theorem 2, the Remark, and the repaired Chen–Niu–Sang–Wu conjecture across $\mathbb{F}_4$, $\mathbb{F}_8$, and $\mathbb{F}_{16}$.

## Formalization Notes

All citations refer to the staged TeX source `main.tex` of Xiaoyan Jing, Aixian Zhang, and Keqin Feng, *Arithmetic autocorrelation distribution of binary $m$-sequences* (`arXiv:2211.16766v1`, *IEEE Transactions on Information Theory*, 2023-09-01).

### 1. Sign Convention in Definition 1 vs. Section 2 and Section 3

- **Source location**: Definition 1 (`\label{def1}`, `L188–L204`, specifically `L193–L203`) vs. Eq. `(1)` (`\label{1}`, `L243–L249`), Theorem 1 (`\label{th1}`, `L371`), Eq. `(3)` (`L566`), Theorem 2 (`\label{th2}`, `L732`, `L764`), and Remark `(II)` (`L789`).
- **Discrepancy**: Definition 1 writes $A_a(\tau) = 2w_2(\lvert\sigma(a, \tau)\rvert) - n$ for $\varepsilon = 1$ ($\sigma(a) > \sigma(a^{(\tau)})$) and $n - 2w_2(\lvert\sigma(a, \tau)\rvert)$ for $\varepsilon = -1$ ($\sigma(a) < \sigma(a^{(\tau)})$). Equation `(1)` defines $A(M^{(t)})$ with the opposite signs: $n - 2w_2(\lvert\sigma(a^{(t)}) - \sigma(b^{(t)})\rvert)$ when $\sigma(a^{(t)}) > \sigma(b^{(t)})$, and $2w_2(\lvert\sigma(a^{(t)}) - \sigma(b^{(t)})\rvert) - n$ when $\sigma(a^{(t)}) < \sigma(b^{(t)})$. Every theorem in Sections 2–3 uses Eq. `(1)` (for instance, Theorem 1 sets $A(M) = n - 2g(M)$ after shifting a $(1, 0)$ column to position $n - 1$, where $\sigma(a) > \sigma(b)$).
- **Lean counterexamples**: [`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) proves `Papers.arxiv_2211_16766.erratum_def1_literal_ne_arithAutocorr_gf4` and `Papers.arxiv_2211_16766.erratum_def1_literal_violates_remark_pos_gf4` on the genuine $\mathbb{F}_4$ $m$-sequence $(0, 1, 1)$ at shift $\tau = 1$: `binaryEval (seqShift s 1) < binaryEval s`, literal Definition 1 gives $1 = 2^1 - 1$ despite $b_0 = 0$, whereas Eq. `(1)` and Theorem 2 give $-1$.
- **Repaired formalization**: `Papers.arxiv_2211_16766.pairArithCorr` and `Papers.arxiv_2211_16766.arithAutocorr` in [`BinarySeq.lean`](Papers/arxiv_2211_16766/BinarySeq.lean) follow Eq. `(1)` and Sections 2–3, while `Papers.arxiv_2211_16766.arithAutocorrDef1Literal` and `Papers.arxiv_2211_16766.arithAutocorrDef1Literal_eq_neg_arithAutocorr` record the exact negation relating the two conventions.

### 2. Hypothesis Expression $(1 + \pi^e)^{-1}$ in Lemma 4

- **Source location**: Lemma 4 (`\label{le4}`, `L647`), alongside the coefficient index $b_{s-1}$ for $b_{e-1}$ (`L643`, `L647`).
- **Discrepancy**: Line `647` prints $(1 + \pi^e)^{-1} = b_0 + b_1\pi + \cdots + b_{s-1}\pi^{e-1} + \pi^e$ instead of expanding $(1 + \pi^\tau)^{-1}$ as in `L643` and Eq. `(8)` (`L679`). Under the literal hypothesis $(1 + \pi^e)^{-1} = b_0 + \cdots + \pi^e$, the parameters $e$ and $b_0$ become independent of $\tau$, falsifying Lemma 4.
- **Lean counterexample**: `Papers.arxiv_2211_16766.erratum_lemma4_literal_hyp_counterexample_gf4` in [`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) constructs the $\mathbb{F}_4$ ($m = 2$, $n = 3$) $m$-sequence with $\tau = 2$, $e = 1$, and $b_0 = 0$. All literal hypotheses $1 \le \tau \le n - 1$, $1 \le e \le m - 1$, and $(1 + \pi^e)^{-1} = b_0 + \pi^e$ hold, yet Lemma 4 `(II)` predicts $(1 + (-1)^0)/2 = 1$ whereas $N^{(2)}(0, 0; 1) + N^{(2)}(0, 1; 1) = 0$.
- **Repaired formalization**: `Papers.arxiv_2211_16766.invOneAddExp` and `Papers.arxiv_2211_16766.invOneAddConst` in [`PrimitiveBasis.lean`](Papers/arxiv_2211_16766/PrimitiveBasis.lean) extract $e$ and $b_0$ directly from $(1 + \pi^\tau)^{-1}$, and all parts of Lemma 4 (`Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_*`) are proved in [`Distribution.lean`](Papers/arxiv_2211_16766/Distribution.lean).

### 3. Sign and Index Ranges in Theorem 2 `(II)` and Intermediate Proof Sign

- **Source location**: Theorem 2 `(II)` (`\label{th2}`, `L732`) and proof of Theorem 2 `(I.2)` (`L756`).
- **Discrepancy**: Line `732` writes "for each $\varepsilon \in \{0, 1\}$ and $0 \le k \le n - 1$, the number of $\tau$ ($1 \le \tau \le n - 1$) such that $A_s(\tau) = \varepsilon(2^k - 1)$ is $2^{m - k - 1}$." From the value set $\{\pm(2^k - 1) \mid 1 \le k \le m - 1\}$ and the proof (`L765–L781`), the parameters are $\varepsilon \in \{-1, 1\}$ and $1 \le k \le m - 1$. In addition, the intermediate step on `L756` for $b_0 = 1$, $e \ge 3$ writes $2^{m-3}[2 - 2^{-(e-2)}] = 2^{m-2} + 2^{m-e-1}$ instead of $2^{m-2} - 2^{m-e-1}$ (matching `L728`).
- **Lean counterexamples**: [`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) proves `Papers.arxiv_2211_16766.erratum_thm2_part2_eps_zero_gf4`, `Papers.arxiv_2211_16766.erratum_thm2_part2_k_zero_gf4`, and `Papers.arxiv_2211_16766.erratum_thm2_part2_k_ge_m_gf4` over $\mathbb{F}_4$ ($m = 2$, $n = 3$) and $\mathbb{Q}$, showing multiplicity $0 \ne 2^{2 - k - 1}$ at $\varepsilon = 0$, at $k = 0$, and at $k = 2 \le n - 1$, together with `Papers.arxiv_2211_16766.erratum_thm2_proof_sign_discrepancy` over $\mathbb{Q}$ for all $m, e \in \mathbb{N}$.
- **Repaired formalization**: `Papers.arxiv_2211_16766.card_filter_arithAutocorr_mSeq_eq`, `Papers.arxiv_2211_16766.count_arithAutocorrDist_mSeq_eq`, and `Papers.arxiv_2211_16766.sum_mul_blockTypeCount_mSeq_zero_add` in [`Distribution.lean`](Papers/arxiv_2211_16766/Distribution.lean).

### 4. Exponent $2^{n - k}$ vs. $2^{m - k}$ in Conjecture Part 2

- **Source location**: Section 1, Conjecture Part 2 (`L217`, citing `[1C1]`).
- **Discrepancy**: Line `217` states that for each $1 \le k \le m - 1$, the number of shifts $\tau$ ($1 \le \tau \le n - 1$) with $\lvert A_s(\tau)\rvert = 2^k - 1$ is $2^{n - k}$ instead of $2^{m - k}$ (Remark `(III)`, `L791`, sums the two multiplicities $2^{m - k - 1} + 2^{m - k - 1} = 2^{m - k}$; moreover $2^{n - k} > n - 1$ whenever $m \ge 3$).
- **Lean counterexample**: `Papers.arxiv_2211_16766.erratum_conj_part2_two_pow_n_sub_k_gf4` in [`Witnesses.lean`](Papers/arxiv_2211_16766/Witnesses.lean) evaluates the $\mathbb{F}_4$ ($m = 2$, $n = 3$) $m$-sequence at $k = 1$, where the count is $2 = 2^{m - k}$ rather than $4 = 2^{n - k}$.
- **Repaired formalization**: `Papers.arxiv_2211_16766.card_filter_abs_arithAutocorr_mSeq_eq` and `Papers.arxiv_2211_16766.count_abs_arithAutocorrDist_mSeq_eq` in [`Distribution.lean`](Papers/arxiv_2211_16766/Distribution.lean).
