# Integrality and some evaluations of odd multiple harmonic sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhonghua Li and Zhenlu Wang, *Integrality and some evaluations of odd multiple harmonic sums* (`arXiv:2204.01347v1`).

## Formalization Notes

One repairable discrepancy was identified in an intermediate step inside the proof of Lemma 2.4 (`main.tex:231-237`); the statement of Lemma 2.4 and all theorems in the paper remain true.

Source: Zhonghua Li and Zhenlu Wang, *Integrality and some evaluations of odd multiple harmonic sums* (`arXiv:2204.01347v1`, `main.tex`).

### 1. Intermediate $p$-adic valuation claim in the proof of Lemma 2.4 (`main.tex:231-237`)

### Source Claim

In the proof of Lemma 2.4 (`main.tex:224-238`), given positive integers $r \le n$ and a prime $p > r + 1$ with
$$\frac{2n}{r + 1} \le p < \frac{2n}{r},$$
lines 231–237 assert that the chain $0 < p < \cdots < r p < 2n \le (r + 1) p < p^2$ yields
$$\sum_{\substack{0 \le k_1 < \cdots < k_r \le n - 1 \\ \forall j,\, p \mid 2 k_j + 1}} \prod_{j=1}^r \frac{1}{(2 k_j + 1)^{s_j}} = \frac{1}{c p^{\mathrm{wt}(\mathbf{s})}}$$
with $(c, p) = 1$, and concludes $v_p(\overline{H}_n(s_1, \dots, s_r)) = -\mathrm{wt}(\mathbf{s}) < 0$.

### Discrepancy and Counterexamples

Because the denominators $2 k_j + 1$ in $\overline{H}_n(s_1, \dots, s_r)$ are odd integers in $\{1, 3, \dots, 2n - 1\}$, only the odd multiples $p, 3p, 5p, \dots$ occur as denominators, not the even multiples $2p, 4p, \dots$. Under the stated condition $\frac{2n}{r + 1} \le p < \frac{2n}{r}$ with $r \ge 2$, the set $\{1, 3, \dots, 2n - 1\}$ can contain fewer than $r$ odd multiples of $p$, making the sum over tuples with $\forall j, p \mid 2 k_j + 1$ empty so that $v_p(\overline{H}_n(\mathbf{s})) = -\mathrm{wt}(\mathbf{s})$ (and in some cases even $v_p(\overline{H}_n(\mathbf{s})) < 0$) need not hold.

Both counterexamples are formally proved under standard Lean axioms in `Papers/arxiv_2204_01347/BasicIntegrality.lean`:

- **`Papers.arxiv_2204_01347.lemma_p_condition_proof_counterexample`**:
  For $r = 2$, $n = 6$, $p = 5 > 3 = r + 1$, and $\mathbf{s} = (1, 1)$, all hypotheses hold ($\frac{12}{3} = 4 \le 5 < 6 = \frac{12}{2}$), yet the only odd multiple of $5$ in $\{1, 3, 5, 7, 9, 11\}$ is $5$, and
  $$v_5(\overline{H}_6(1, 1)) = -1 \ne -2 = -\mathrm{wt}(1, 1).$$
- **`Papers.arxiv_2204_01347.lemma_p_condition_proof_nonneg_val_counterexample`**:
  For $r = 2$, $n = 15$, $p = 11 > 3 = r + 1$, and $\mathbf{s} = (1, 1)$, all hypotheses hold ($\frac{30}{3} = 10 \le 11 < 15 = \frac{30}{2}$), yet $v_{11}(\overline{H}_{15}(1, 1)) \ge 0$, so $p = 11$ does not witness non-integrality at all.

### Repair and Impact on Downstream Results

The sharp $p$-adic valuation criterion for odd denominators requires an odd prime $p > 2r - 1$ satisfying
$$(2r - 1) p \le 2n - 1 < (2r + 1) p,$$
so that the odd multiples of $p$ in $\{1, 3, \dots, 2n - 1\}$ are precisely $p, 3p, \dots, (2r - 1) p$ and no denominator is divisible by $p^2$. This amended criterion is proved under standard Lean axioms in `Papers.arxiv_2204_01347.padicValRat_oddMHS_of_odd_prime` and `Papers.arxiv_2204_01347.not_isInt_of_odd_prime`.

Using this amended criterion together with Dusart's prime-interval bound (`Papers.arxiv_2204_01347.exists_odd_mult_prime_of_large_n`), finite prime ladders, and single-prime `ZMod p` checks, **Theorem 1.2** (`Papers.arxiv_2204_01347.theorem_integrality`) is proved in full. Consequently, the literal statement of **Lemma 2.4** (`Papers.arxiv_2204_01347.lemma_p_condition`), **Lemma 2.6** (`Papers.arxiv_2204_01347.lemma_n_ge_30000`), and **Remark 2.7** (`Papers.arxiv_2204_01347.remark_n_r`) all remain true as stated and are formally proved in `Papers/arxiv_2204_01347/MainIntegrality.lean`.

## Source & Attribution

- **Title**: *Integrality and some evaluations of odd multiple harmonic sums*
- **Author(s)**: Zhonghua Li, Zhenlu Wang
- **Copyright**: Copyright © 2022 Zhonghua Li, Zhenlu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01347v1 (`arXiv:2204.01347v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every compiled definition, theorem, lemma, proposition, corollary, and remark in `main.tex` is formalized inside `namespace Papers.arxiv_2204_01347` across the submodules under `Papers/arxiv_2204_01347/` (including concrete counterexamples and repair for the intermediate $p$-adic claim in the proof of Lemma 2.4; see `## Formalization Notes`).

All numerical checks described in the paper as performed in MATLAB (Section 2 small-$n$ bounds, the $n_r$ prime-interval table for $1 \le r \le 20$, and finite-range $p$-adic checks) are replaced by machine-verified Lean proofs.

## Axioms

- **`Defs.lean`, `BasicIntegrality.lean`, and `Evaluations.lean`** (Theorem 1.1, Lemmas 2.2–2.3, Lemma 2.8, the repaired odd-prime criterion, the two counterexamples to Lemma 2.4's intermediate proof step, and all Section 3 hypergeometric evaluations) depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`DusartBridge.lean` and `MainIntegrality.lean`** (Lemma 2.5, Lemma 2.6, Remark 2.7, Lemma 2.4, and Theorem 1.2) additionally depend on a single `PaperLib` megatheorem: `PaperLib.Nat.dusart_exists_prime_Icc` (Dusart's explicit short-interval prime bound for $x \ge 396738$, invoked via its half-open corollary `PaperLib.Nat.dusart_exists_prime_Ioc`), tracked in `formalization.yaml` under `status.axioms`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2204_01347/Defs.lean` | Core definitions (`mhs`, `mshs`, `oddMHS`, `oddMsHS`, `weight`, `oddAltMHS` on `MultipleZeta.SignedIndex`, `TupleGE`, `setB`, `setA`, `nTable`, `oddRisingSum`, `altHarmonic`) and basic API |
| `Papers/arxiv_2204_01347/BasicIntegrality.lean` | Theorem 1.1, Lemma 2.2, Lemma 2.3, Lemma 2.8, repaired odd-multiple $p$-adic criterion, and counterexamples to the intermediate proof claim of Lemma 2.4 |
| `Papers/arxiv_2204_01347/DusartBridge.lean` | Lemma 2.5 (Dusart's prime-interval bound for $x \ge 3275$), Lemma 2.6 analytic inequalities, and large-$n$ prime-existence lemmas |
| `Papers/arxiv_2204_01347/MainIntegrality.lean` | Finite prime ladders, analytic tail bounds, `ZMod p` elementary symmetric DP criterion, Theorem 1.2, Lemma 2.4, Lemma 2.6, and Remark 2.7 |
| `Papers/arxiv_2204_01347/Evaluations.lean` | Section 3 hypergeometric evaluations via `Hypergeometric.generalized` and `ordinaryHypergeometric` |

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2204_01347`.

| Source (`main.tex`) | Lean Declaration | Module |
|---|---|---|
| Eq. (1.1)–(1.4), weight, odd alternating MHS (L105–145) | `mhs`, `mshs`, `oddMHS`, `oddMsHS`, `weight`, `oddAltMHS` | `Defs.lean` |
| Theorem 1.1 (`star-Theorem integrity`, L133–135) | `theorem_star_integrality` | `BasicIntegrality.lean` |
| Theorem 1.2 (`Theorem integrity`, L138–140) | `theorem_integrality` | `MainIntegrality.lean` |
| Definition 2.1 (L183–185) | `TupleGE` | `Defs.lean` |
| Lemma 2.2 (`order of s,t`, L187–189) | `lemma_order_of_s_t` | `BasicIntegrality.lean` |
| Lemma 2.3 (`Lemma 2<=r<`, L206–210) | `lemma_large_depth` | `BasicIntegrality.lean` |
| Lemma 2.4 (`p condition`, L224–228) | `lemma_p_condition` | `MainIntegrality.lean` |
| Lemma 2.4 proof repair & counterexamples (L231–237; see `## Formalization Notes`) | `padicValRat_oddMHS_of_odd_prime`, `not_isInt_of_odd_prime`, `lemma_p_condition_proof_counterexample`, `lemma_p_condition_proof_nonneg_val_counterexample` | `BasicIntegrality.lean` |
| Lemma 2.5 (`P. Dusart theorem`, L242–244) | `lemma_dusart` | `DusartBridge.lean` |
| Lemma 2.6 (`Lemma n>=30000`, L248–250, L267–293) | `lemma_n_ge_30000`, `lemma_2_6_x_ge_3275`, `lemma_2_6_sqrt_gt_r_add_one`, `lemma_2_6_log_sq_gt_r` | `MainIntegrality.lean`, `DusartBridge.lean` |
| Sets $B_r, A_r$, table $n_r$, Remark 2.7 (`Remark-N-r`, L297–321) | `setB`, `setA`, `succ_mem_setB_iff`, `nTable`, `table_n_r_mem_setB`, `table_two_mul_n_r_gt`, `remark_n_r` | `Defs.lean`, `MainIntegrality.lean` |
| Lemma 2.8 (`Lemma M`, L325–327) | `lemma_upper_bound_s1` | `BasicIntegrality.lean` |
| Lemma 3.1 (`lemma 3-1`, L422–427) | `lemma_3_1` | `Evaluations.lean` |
| Corollary 3.2 (L458–463) & $s = 1$ Chu–Vandermonde (L465–468) | `cor_oddHarmonic_eval`, `oddHarmonic_one_eval` | `Evaluations.lean` |
| Lemma 3.3 (`lemma 3-2`, L472–477) | `lemma_3_2` | `Evaluations.lean` |
| Corollary 3.4 (L483–488) | `cor_oddAltHarmonic_eval` | `Evaluations.lean` |
| Definition of $G_{m,n}$ & Proposition 3.5 (L490–499) | `oddRisingSum`, `prop_oddRisingSum_eval` | `Defs.lean`, `Evaluations.lean` |
| Binomial inversion & Corollary 3.6 (L522–535) | `binomial_inversion`, `cor_hypergeom_one_eval`, `cor_hypergeom_neg_one_eval`, `cor_ordinaryHypergeom_neg_one_eval` | `Evaluations.lean` |
| Remark 3.7 (L537–550) | `altHarmonic`, `remark_harmonic_eval`, `remark_altHarmonic_eval`, `remark_hypergeom_harmonic_one`, `remark_hypergeom_harmonic_neg_one` | `Defs.lean`, `Evaluations.lean` |
