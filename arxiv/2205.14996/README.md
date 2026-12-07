# Recurrence and Transience of Rademacher Series (`arXiv:2205.14996`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satyaki Bhattacharya and Stanislav Volkov, *Recurrence and transience of Rademacher series*, `arXiv:2205.14996`.

## Source & Attribution

- **Title**: *Recurrence and transience of Rademacher series*
- **Author(s)**: Satyaki Bhattacharya, Stanislav Volkov
- **Copyright**: Copyright © 2022 Satyaki Bhattacharya, Stanislav Volkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14996 (`arXiv:2205.14996v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–5 and Appendices 1–2 of `arXiv:2205.14996`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations are isolated inside `namespace Papers.arxiv_2205_14996` and are stated for arbitrary probability spaces `(Ω, mΩ, P)` carrying an i.i.d. symmetric `±1` Rademacher sequence `X : ℕ → Ω → ℝ` (`IsRademacherSeq X P`, characterized by `P.map (X k) = TauCeti.Probability.rademacherMeasure` and `ProbabilityTheory.iIndepFun X P`), indexed over `0`-based `ℕ` (`aWalk a X n ω = ∑ k ∈ Finset.range n, a k * X k ω`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module(s) | Key Lean Declarations (`Papers.arxiv_2205_14996.*`) |
|:--- |:--- |:--- |
| **Section 1** — Definition 1 (`def1`): Rademacher sequence, $\mathbf{a}$-walk, $C$-recurrence, recurrence, transience | `Papers/arxiv_2205_14996/Basic.lean` | `IsRademacherSeq`, `isRademacherSeq_eval`, `aWalk`, `IsCRecurrentAt`, `IsRecurrentAt`, `IsTransientAt`, `ae_isCRecurrentAt_succ_iff`, `ae_isRecurrentAt_succ_iff` |
| **Section 1** — Lemma 1 (`lem:AH`): Azuma–Hoeffding concentration inequality | `Papers/arxiv_2205_14996/Basic.lean` | `azuma_hoeffding_rademacher`, `azuma_hoeffding_aWalk` |
| **Appendix 1** — Lemma 5 (`lem:likeBC`): Modified conditional Borel–Cantelli lemma | `Papers/arxiv_2205_14996/Basic.lean` | `prob_limsup_eq_one_of_cond_ge_of_summable`, `prob_limsup_eq_one_of_condExp_ge_of_summable` |
| **Section 1** — Theorem 1: Invariance of positive-probability $C$-recurrence across $C > 0$ when $a_n \to \infty$ and $\lvert a_n - a_{n-1}\rvert \to 0$ | `Papers/arxiv_2205_14996/GeneralWalks.lean` | `cRecurrent_two_thirds_pos_of_pos`, `cRecurrent_pos_of_pos` |
| **Section 1** — Proposition 1 (`prop:Saty`), Theorem 2 (`th:saty`), Lemma 2 (`lem:CLT`): Infinitely many sign changes for monotone positive step sizes ($a_k > 0$, $a_{k+1} \ge a_k$) and SRW running-maximum CLT tail | `Papers/arxiv_2205_14996/SignChanges.lean` | `prob_hittingNonposTime_gt_le`, `ae_frequently_aWalk_pos_and_neg`, `tendsto_prob_max_srw_ge` |
| **Section 2** — Proposition 2 (`prop:fourier`), Corollary 1: Fourier inversion formula and cosine-product summability criterion for integer-valued $\mathbf{a}$-walks | `Papers/arxiv_2205_14996/IntegerWalks.lean` | `prob_aWalk_eq_int_integral_cos`, `ae_eventually_aWalk_ne_of_summable_integral_cos`, `ae_isTransientAt_of_summable_integral_abs_prod_cos` |
| **Section 2** — Theorem 3 (`thm:puzzle`), Theorem 4 (`thm:SAR`), Remark 2(a), Remark 2(b): Almost sure transience for $a_k = k$, for distinct (or eventually distinct) integer step sizes, and for $a_k = \lfloor k^\beta \rfloor$ with $\beta \ge 1$ | `Papers/arxiv_2205_14996/IntegerWalks.lean`, `Papers/arxiv_2205_14996/SublinearHelpers.lean`, `Papers/arxiv_2205_14996/SublinearWalks.lean` | `ae_isTransientAt_nat_succ`, `integral_abs_prod_cos_le_of_injOn`, `ae_isTransientAt_of_injective_int`, `ae_isTransientAt_of_eventually_injective_int`, `floorRpowSeq_strictMono`, `ae_isTransientAt_floor_rpow_of_one_le` |
| **Section 3** — Lemma 3 (`lemLD`), Corollary 2 (`cordiv`), Theorem 5 (`th:logint`): Local limit and modular residue bounds, and almost sure recurrence of block-constant walks ($a_i = k$ on block $B_k$ of length $L_k \ge 1$ satisfying $L_k / \sum_{j=1}^{k'} L_j \ge (2 + \varepsilon)\ln k$, $L_k / \sum_{j=k'+1}^{k-1} L_j \ge 2r$, and $L_k \ge k^4$ whenever $k - k' \ge k / \ln k - 2$ and $k, k' \ge k_0$) | `Papers/arxiv_2205_14996/LocalLimit.lean`, `Papers/arxiv_2205_14996/RecurrentBlocks.lean` | `exists_const_prob_srw_eq_ge`, `prob_srw_sub_modEq_ge`, `exists_log_div_three_bounds_of_div_log_sub_two`, `blockWalkSeq`, `ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three`, `ae_isRecurrentAt_blockWalk_of_log_div_three`, `ae_isRecurrentAt_int_eventually_blockWalk`, `ae_isRecurrentAt_blockWalk` |
| **Abstract & Section 3** — Remark 3 & integer ceiling-logarithm walk: Almost sure recurrence for $a_k = \lfloor (\log_\gamma k)^\beta \rfloor$ ($\gamma > 1$, $0 < \beta \le 1$) and $a_k = \lceil \log_\gamma k \rceil$ ($\gamma > 1$) | `Papers/arxiv_2205_14996/LogPowerWalk.lean` | `ae_isRecurrentAt_floor_log_rpow`, `ae_isRecurrentAt_floor_log_rpow_succ`, `ae_isRecurrentAt_ceil_log` |
| **Section 4** — Lemma 4 (`lem:dense`), Corollary 3 (`cor:dense`), Theorem 6 (`th:contlog`): Two-scale Rademacher lattice density and almost sure $C$-recurrence for $a_k = c \ln k$ and $a_k = \log_\gamma k$ ($c > 0$, $\gamma > 1$, $C > 0$) | `Papers/arxiv_2205_14996/LocalLimit.lean`, `Papers/arxiv_2205_14996/ContinuousLogHelpers.lean`, `Papers/arxiv_2205_14996/ContinuousLogWalk.lean` | `prob_twoScaleRademacher_eq_ge`, `prob_logBoundaryBlock_mem_Icc_ge`, `logWalkSeq`, `ae_isCRecurrentAt_three_const_mul_log`, `ae_isCRecurrentAt_const_mul_log`, `ae_isCRecurrentAt_const_mul_log_succ`, `ae_isCRecurrentAt_log_base_succ` |
| **Appendix 2** — Lemma 6 (`lemSUL`): Exact asymptotic $\int_{-\pi}^\pi \prod_{k=1}^n \lvert\cos(t \lfloor k^\beta \rfloor)\rvert\,dt = \frac{\sqrt{8\pi(1 + 2\beta)} + o(1)}{n^{\beta + 1/2}}$ as $n \to \infty$ for $0 < \beta < 1$ | `Papers/arxiv_2205_14996/SublinearHelpers.lean`, `Papers/arxiv_2205_14996/SublinearIntegral.lean` | `floorRpowSeq`, `tendsto_integral_abs_prod_cos_floor_rpow` |
| **Abstract & Section 5** — Proposition 3 (`prop:SUL`), Theorem 7 (`thm:beta`), full $\beta > 0$ classification, Remark 4: Uniform point-mass and interval bounds, almost sure transience for $0 < \beta < 1$ and all $\beta > 0$, and almost sure eventual lower bound $\lvert S(n)\rvert > n^{\beta/2 - \delta}$ ($\delta > 0$) for $a_k = \lfloor k^\beta \rfloor$ | `Papers/arxiv_2205_14996/SublinearWalks.lean` | `prob_aWalk_floor_rpow_eq_le`, `prob_abs_aWalk_floor_rpow_eq_le`, `ae_isTransientAt_floor_rpow`, `ae_isTransientAt_floor_rpow_of_pos`, `ae_eventually_rpow_lt_abs_aWalk_floor_rpow` |
