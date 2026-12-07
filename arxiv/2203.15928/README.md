# Formalization of `arXiv:2203.15928`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric Hallman and Ilse C. F. Ipsen, *Precision-aware Deterministic and
Probabilistic Error Bounds for Floating Point Summation*.

## Source & Attribution

- **Title**: *Precision-aware Deterministic and Probabilistic Error Bounds for Floating Point Summation*
- **Author(s)**: Eric Hallman, Ilse C. F. Ipsen
- **Copyright**: Copyright © 2022–2023 Eric Hallman, Ilse C. F. Ipsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15928 (`arXiv:2203.15928v1`; arXiv `math.NA`; published in
  *Numerische Mathematik* 155, 2023, DOI: https://doi.org/10.1007/s00211-023-01370-y)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All compiled definitions, algorithms, lemmas, theorems, corollaries,
  examples, and Appendix A across Sections 1–5 (`main.tex`, `Centering.tex`, `Compensated.tex`,
  `mixedPrec.tex`, `appendix2.tex`) are formalized inside `namespace Papers.arxiv_2203_15928`.
- **Empirical section note**: Section 6 (`experiments_new.tex`) presents IEEE 754 half-precision
  numerical experiments and empirical plots (`rec.png`, `pair.png`, `shift.png`, `shiftpair.png`,
  `comp.png`, `FABext.png`) with no theorem statements; those empirical simulations are outside the
  deductive proof scope.
- **Formalization notes**: Five minor repairable discrepancies in `arXiv:2203.15928v1` (predictability in
  Lemma 1.3, missing absolute value on $s_n$ in Theorem 4.5, $u(1+u)^2 < 1$ in Lemma 4.6 /
  Theorem 4.7 / Appendix A, stray unbound scalar $u$ in Eq. (5.3), and leaf inclusion in
  $\tilde{h}$ in Theorem 5.2) are documented in [Formalization Notes](#formalization-notes), with formal counterexamples
  under standard Lean axioms for the four mathematical discrepancies (Items 1, 2, 3, and 5), sharp
  repairs for all five, and complete proofs of all downstream results.

## Module Map

- [Papers/arxiv_2203_15928.lean](Papers/arxiv_2203_15928/): Top-level umbrella re-exporting all 11
  modules below.
- [MartingaleBounds.lean](Papers/arxiv_2203_15928/MartingaleBounds.lean): Section 1.2–1.3 roundoff models
  (`IsMixedPrecisionRoundoffSeq`, `IsMeanIndepRoundoffSeq`), sequential martingales
  (`IsSeqMartingale`), Azuma–Hoeffding (`azuma_hoeffding_seq`), predictable relaxed Azuma–Hoeffding
  (`relaxed_azuma_hoeffding_seq`) with counterexample
  `exists_counterexample_relaxed_azuma_without_predictable`, concentration parameters
  (`azumaFactor`, `lambdaParam`, `phiTree`, `phiWeighted`), and Cauchy–Schwarz / binomial
  exponential inequalities.
- [TreeSummation.lean](Papers/arxiv_2203_15928/TreeSummation.lean): Section 2.1 Algorithm 2.1, computational trees
  (`TreeVertex`, `CompTree`), descendant/ancestor relations, node height and tree height, leaf-pair
  counts (`numLeafPairNodes`, `numNonLeafParentNodes`), exact and computed sums (`exactPartialSum`,
  `computedSum`, `forwardError`), sequential trees (`CompTree.sequential`), and power-of-two
  pairwise trees (`CompTree.pairwisePow2`).
- [TreeSummationBounds.lean](Papers/arxiv_2203_15928/TreeSummationBounds.lean): Section 2.1–2.2 partial-sum/input bounds
  (Lemma 2.2), weighted depth and weighted height (`weightedDepth`, `weightedHeight`), explicit
  forward-error expressions (Lemmas 2.3 and 2.6), deterministic forward-error bounds (Theorem 2.4),
  and the `n = 8` pairwise summation example (`pairwisePow2_three_forwardError`).
- [TreeGrafting.lean](Papers/arxiv_2203_15928/TreeGrafting.lean): Binary tree joining (`CompTree.join`), balanced pairwise
  summation trees for arbitrary $n \ge 1$ (`CompTree.pairwise`), and uniform tree grafting
  (`CompTree.graftUniform`) used for shifted summation and `FABsum`.
- [TreeMartingale.lean](Papers/arxiv_2203_15928/TreeMartingale.lean): Section 2.2 recursive child-error envelopes
  (`CompTree.childErrorBound`), martingale constructions, Lemma 2.8, Theorem 2.9, Corollary 2.10
  (with $O(u^2)$ remainder), Theorem 2.12, Corollary 2.14, and joint non-vacuity witness
  (`exists_pairwisePow2_two_tree_martingale_bounds`).
- [ShiftedSummation.lean](Papers/arxiv_2203_15928/ShiftedSummation.lean): Section 3 Algorithm 3.1 (Shifted General
  Summation), the `(4n + 3)`-vertex shifted computational tree (`shiftedTree` with height
  `T_in.height + 2` and $\tilde{n} = n$), Theorem 3.1 (`measureReal_abs_shiftedForwardError_le_*`),
  and the `n = 2` verification (`exists_shiftedSummation_two_bounds`).
- [CompensatedDeterministic.lean](Papers/arxiv_2203_15928/CompensatedDeterministic.lean): Section 4 Algorithm 4.1
  (Compensated Sequential Summation), single-dot and double-dot error recurrences (Theorem 4.1),
  and second-order forward-error expansion with $O(u^3)$ remainder (Corollary 4.2).
- [CompensatedBounds.lean](Papers/arxiv_2203_15928/CompensatedBounds.lean): Section 4.2 backward-error representation
  (`compRho`), deterministic partial-sum and $\ell_1$ bounds, Kahan's $2u + O(u^2)$ pair bound
  (`exists_isBigO_abs_compKahanRho_le`), and $3u$ sharpness (`exists_compRho_eq_one_add_cube_sub_one`,
  Remark 4.3).
- [CompensatedAlpha.lean](Papers/arxiv_2203_15928/CompensatedAlpha.lean): Section 4.3 and Appendix A deterministic
  envelopes (`compYBound`, `compSBound`, `compZBound`, `compCBound`, `compRBound`), constants
  `compBeta`, `compAlpha`, `compGamma` with asymptotics, Lemma 4.6 (`comp_alphaBound` under
  $u(1+u)^2 < 1$ plus `exists_counterexample_alphaBound_at_half`), and unrolled binomial / $\ell_1$
  upper-bound reductions.
- [CompensatedProbabilistic.lean](Papers/arxiv_2203_15928/CompensatedProbabilistic.lean): Section 4.3 chronological
  roundoff sequence (`compActiveRoundoffSeq`) and martingales, Lemma 4.4
  (`measureReal_forall_compChildError_le`), Theorem 4.5
  (`measureReal_abs_compForwardError_le_childBound` plus
  `exists_counterexample_compProbErr_signed_sn`), Theorem 4.7
  (`measureReal_abs_compForwardError_le_gamma_partialSums`,
  `measureReal_abs_compForwardError_le_gamma_chain`,
  `exists_isBigO_measureReal_abs_compForwardError_le_sum_abs`), and non-vacuity
  (`exists_compensated_probabilistic_bounds`).
- [MixedPrecision.lean](Papers/arxiv_2203_15928/MixedPrecision.lean): Section 5 mixed-precision summation, Theorem 5.1
  (`CompTree.measureReal_abs_forwardError_le_mixedChildErrorBound*`), Theorem 5.2
  (`CompTree.measureReal_abs_forwardError_le_phiWeighted_*` plus
  `exists_counterexample_mixPrec_internalWeightedHeight`), Algorithm 5.1 (`fabsumComputedSum`,
  `fabsumForwardError`), Corollary 5.3 (`measureReal_abs_fabsumForwardError_le*`), and non-vacuity
  (`exists_fabsum_mixedPrecision_bounds`).

## Main Result Correspondence

| Paper Result | Source Location | Primary Lean Declaration(s) (in `Papers.arxiv_2203_15928`) |
|---|---|---|
| Model 1.2 (mean-independent roundoffs) | `main.tex:312-315` | `IsMeanIndepRoundoffSeq`, `IsMixedPrecisionRoundoffSeq` |
| Definition 1.1 (martingale) | `main.tex:327-333` | `IsSeqMartingale` |
| Lemma 1.2 (Azuma–Hoeffding) | `main.tex:335-345` | `azuma_hoeffding_seq` |
| Lemma 1.3 (Relaxed Azuma–Hoeffding) | `main.tex:352-366` | `relaxed_azuma_hoeffding_seq`, `exists_counterexample_relaxed_azuma_without_predictable` |
| Algorithm 2.1 & Definition 2.1 | `main.tex:378-419` | `CompTree`, `CompTree.computedSum`, `CompTree.sequential`, `CompTree.pairwisePow2`, `CompTree.pairwise` |
| Lemma 2.2 (partial sums vs inputs) | `main.tex:474-481` | `CompTree.sum_abs_exactPartialSum_le`, `CompTree.sqrt_sum_sq_exactPartialSum_le` |
| Lemma 2.3 (first error expression) | `main.tex:504-509` | `CompTree.forwardError_eq_sum_prod`, `CompTree.isBigO_forwardError_sub_firstOrder` |
| Theorem 2.4 (deterministic tree bound) | `main.tex:518-527` | `CompTree.abs_forwardError_le_sum_prod`, `CompTree.sum_prod_le_pow_height_mul_sum_abs`, `CompTree.abs_forwardError_le_pow_height` |
| Lemma 2.6 (child-error recurrence) | `main.tex:554-565` | `CompTree.childError_eq_sum_descendants`, `CompTree.forwardError_eq_sum_childError` |
| Example 2.7 ($n = 8$ pairwise tree) | `main.tex:594-643` | `pairwisePow2_three_forwardError` |
| Lemma 2.8 (child-error tail bound) | `main.tex:658-674` | `CompTree.measureReal_forall_abs_childError_le` |
| Theorem 2.9 & Corollary 2.10 | `main.tex:723-757` | `CompTree.measureReal_abs_forwardError_le_childErrorBound`, `CompTree.isBigO_childErrorBound_rhs_sub_firstOrder` |
| Theorem 2.12 & Corollary 2.14 | `main.tex:780-875` | `CompTree.measureReal_abs_forwardError_le_binomialSum`, `CompTree.measureReal_abs_forwardError_le_phiTree_chain`, `CompTree.measureReal_abs_forwardError_le_phiTree_univ_chain` |
| Algorithm 3.1 & Theorem 3.1 | `Centering.tex:27-91` | `shiftedComputedSum`, `shiftedTree`, `measureReal_abs_shiftedForwardError_le_chain` |
| Algorithm 4.1 & Theorem 4.1 | `Compensated.tex:10-76` | `compSHat`, `compYDDot_rec`, `compSDDot_rec`, `compZDDot_rec`, `compCDDot_rec` |
| Corollary 4.2 & Remark 4.3 | `Compensated.tex:112-146` | `isBigO_compForwardError_sub_secondOrderApprox`, `exists_isBigO_abs_compForwardError_le_partialSums`, `exists_isBigO_abs_compForwardError_le_sum_abs`, `exists_isBigO_abs_compKahanRho_le`, `exists_compRho_eq_one_add_cube_sub_one` |
| Lemma 4.4 (compensated child bounds) | `Compensated.tex:169-193` | `measureReal_forall_compChildError_le` |
| Theorem 4.5 (compensated prob. error) | `Compensated.tex:224-236` | `measureReal_abs_compForwardError_le_childBound`, `exists_counterexample_compProbErr_signed_sn` |
| Lemma 4.6 & Appendix A ($\alpha$ bound) | `Compensated.tex:254-258`, `appendix2.tex:6-51` | `comp_alphaBound`, `isBigO_compAlpha_sub_sqrt_six`, `exists_counterexample_alphaBound_at_half` |
| Theorem 4.7 (all-orders & $O(u^3)$) | `Compensated.tex:266-288` | `measureReal_abs_compForwardError_le_gamma_chain`, `exists_isBigO_measureReal_abs_compForwardError_le_sum_abs` |
| Theorem 5.1 (mixed-precision recurrence) | `mixedPrec.tex:28-39` | `CompTree.measureReal_abs_forwardError_le_mixedChildErrorBound` |
| Theorem 5.2 (mixed-precision closed form) | `mixedPrec.tex:44-57` | `CompTree.measureReal_abs_forwardError_le_phiWeighted_chain`, `exists_counterexample_mixPrec_internalWeightedHeight` |
| Algorithm 5.1 & Corollary 5.3 (`FABsum`) | `mixedPrec.tex:95-117` | `fabsumComputedSum`, `measureReal_abs_fabsumForwardError_le`, `measureReal_abs_fabsumForwardError_le_maxBlockHeight` |

## Formalization Notes

Source version pinned: `arXiv:2203.15928v1` (*Precision-aware Deterministic and Probabilistic Error
Bounds for Floating Point Summation*, Eric Hallman and Ilse C. F. Ipsen, *Numerische Mathematik*
155, 2023, DOI `10.1007/s00211-023-01370-y`, compiled sources in `arXiv:2203.15928`).

All five items below are minor, repairable discrepancies in the compiled source text. For Items 1,
2, 3, and 5 we provide formal counterexamples (under standard Lean axioms) to the literal printed
statements, while Item 4 documents a typographical stray unbound scalar $u$ in Eq. (5.3); all
five items include sharp repaired statements and complete downstream proofs.

---

### 1. Relaxed Azuma–Hoeffding inequality omits predictability of the increment-bound event

- **Source location**: Lemma 1.3 (`main.tex:352-366`, `arXiv:2203.15928v1`).
- **Discrepancy**: The printed lemma states that if $Z_1, \ldots, Z_n$ is a martingale with respect
  to $X_1, \ldots, X_n$ and the bounds $|Z_k - Z_{k-1}| \le c_k$ ($2 \le k \le n$) hold
  simultaneously with probability at least $1 - \eta$, then
  $|Z_n - Z_1| \le (\sum_{k=2}^n c_k^2)^{1/2} \sqrt{2\ln(2/\delta)}$ with probability at least
  $1 - (\delta + \eta)$. Because $|Z_k - Z_{k-1}|$ is $\mathcal{F}_k$-measurable rather than
  predictable ($\mathcal{F}_{k-1}$-measurable), conditioning on the event that all increments stay
  bounded need not preserve the martingale zero-mean increment property.
- **Formal counterexample**:
  `Papers.arxiv_2203_15928.exists_counterexample_relaxed_azuma_without_predictable`
  (`Papers/arxiv_2203_15928/MartingaleBounds.lean`) constructs an i.i.d. centered martingale on the
  finite probability space `Fin 6 → Bool` with $\eta = \delta = 1/4$ satisfying every literal
  hypothesis of Lemma 1.3 for which the stated tail probability bound fails strictly.
- **Repair**: Require a predictable ($\mathcal{F}_{k-1}$-measurable) good-event / envelope
  condition on the increments, as in the paper's actual applications (Theorems 2.9, 4.5, and 5.1,
  where $|Z_k - Z_{k-1}| = |A_k \delta_k|$ with $A_k$ predictable and $|\delta_k| \le u_k$). Proved
  in `Papers.arxiv_2203_15928.relaxed_azuma_hoeffding_seq` and
  `Papers.arxiv_2203_15928.IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good`.

---

### 2. Missing absolute value on $s_n$ in Theorem 4.5

- **Source location**: Theorem 4.5 (`Compensated.tex:224-236`,
  specifically line 232, `arXiv:2203.15928v1`).
- **Discrepancy**: The leading term inside the square root is printed as $(s_n + S_n)^2$ rather
  than $(|s_n| + S_n)^2$. When $s_n < 0$, the sum $s_n + S_n$ can suffer cancellation (and even
  vanish) while $|s_n + \ddot{s}_n|$ remains positive, violating the stated probability bound.
- **Formal counterexample**:
  `Papers.arxiv_2203_15928.exists_counterexample_compProbErr_signed_sn`
  (`Papers/arxiv_2203_15928/CompensatedProbabilistic.lean`) exhibits a concrete $n = 3$ input
  vector with negative $s_3$ and symmetric Bernoulli roundoff errors satisfying every hypothesis of
  Theorem 4.5 for which the printed $(s_n + S_n)^2$ bound fails.
- **Repair**: Replace $(s_n + S_n)^2$ with $(|s_n| + S_n)^2$ (which the paper itself uses
  immediately afterward in Theorem 4.7). Proved in
  `Papers.arxiv_2203_15928.measureReal_abs_compForwardError_le_childBound`.

---

### 3. Implicit smallness condition $u(1 + u)^2 < 1$ in Lemma 4.6, Theorem 4.7, and Appendix A

- **Source location**: Lemma 4.6 (`Compensated.tex:254-258`),
  Theorem 4.7 (`Compensated.tex:266-288`), and Appendix A
  (`appendix2.tex:6-51`, `arXiv:2203.15928v1`).
- **Discrepancy**: The explicit constant
  $\alpha = \sqrt{1 + 3(1+u)^2 + 2(1+u)^4} / (1 - u(1+u)^2)$ and the Neumann-series estimate
  $\|(I - \beta U)^{-1}\|_2 \le (1 - \beta)^{-1}$ with $\beta = u(1+u)^2$ (`appendix2.tex:35, 50`)
  require $\beta = u(1+u)^2 < 1$ (approximately $u < 0.46557$). Under only the standing assumption
  $0 < u < 1$, values such as $u = 1/2$ yield $\beta = 9/8 > 1$ and $\alpha(1/2) < 0$, making the
  inequality of Lemma 4.6 false.
- **Formal counterexample**:
  `Papers.arxiv_2203_15928.exists_counterexample_alphaBound_at_half`
  (`Papers/arxiv_2203_15928/CompensatedAlpha.lean`) shows $\alpha(1/2) < 0$ and refutes the
  inequality of Lemma 4.6 at $u = 1/2 \in (0, 1)$ for $n = 3$, $x = (1, 0, 0)$, and $k = 3$.
- **Repair**: Add the sharp explicit hypothesis $u(1 + u)^2 < 1$ (which holds for all practical
  floating-point precisions, e.g. $u \le 1/4$). Proved in
  `Papers.arxiv_2203_15928.comp_alphaBound`,
  `Papers.arxiv_2203_15928.measureReal_abs_compForwardError_le_gamma_partialSums`, and
  `Papers.arxiv_2203_15928.measureReal_abs_compForwardError_le_gamma_chain`.

---

### 4. Stray scalar $u$ in Eq. (5.3) of Theorem 5.2

- **Source location**: Theorem 5.2, Eq. (5.3) (`mixedPrec.tex:51-56`, `arXiv:2203.15928v1`).
- **Discrepancy**: Eq. (5.3) prints
  $\phi_{n,\tilde{h},\eta} \equiv \lambda_{n,\eta}\sqrt{2\tilde{h}}\,u\,\exp(\lambda_{n,\eta}^2\tilde{h}u^2)$
  with an unbound scalar $u$ carried over from the mono-precision definition in Eq. (2.7)
  (Theorem 2.12). In mixed precision the individual unit roundoffs $u_\ell^2$ are already absorbed
  into the weighted height $\tilde{h}$, and the paper's own proof (`mixedPrec.tex:88`) derives and
  uses $\lambda_{n,\eta}\sqrt{2\tilde{h}}\exp(\lambda_{n,\eta}^2\tilde{h})$. (Inside the same
  proof, `mixedPrec.tex:66` also prints a minor index typo $u_{\ell_n}$ for $u_{\ell_j}$.)
- **Repair**: Define `Papers.arxiv_2203_15928.phiWeighted` as
  $\lambda_{m,\eta}\sqrt{2\tilde{h}}\exp(\lambda_{m,\eta}^2\tilde{h})$ matching `mixedPrec.tex:88`,
  with `Papers.arxiv_2203_15928.phiTree_eq_phiWeighted` recovering the mono-precision expression
  when $u_\ell \equiv u$ (so $\tilde{h} = h u^2$).

---

### 5. Weighted height $\tilde{h}$ in Theorem 5.2 must maximize over all vertices including leaves

- **Source location**: Theorem 5.2 (`mixedPrec.tex:44-57`, specifically line 50, compared with
  `mixedPrec.tex:76`, `arXiv:2203.15928v1`).
- **Discrepancy**: Line 50 defines the weighted height $\tilde{h} \equiv \max_k \sum_{k \prec \ell \preceq n} u_\ell^2$
  without specifying the range of $k$, while line 76 indexes $\tilde{h}_k$ only over internal nodes
  $2 \le k \le n$. If the maximum in $\tilde{h}$ is restricted to internal nodes only
  (`CompTree.internalWeightedHeight`), then for $n = 2$ (a single internal root node with no strict
  ancestors) $\tilde{h}_{\mathrm{int}} = 0$, causing the second inequality
  $|e_n| \le \sqrt{\tilde{h}}\sqrt{2\ln(2/\delta)}(1 + \phi_{n,\tilde{h},\eta})\sum_{k=1}^n |x_k|$
  to assert $|e_2| \le 0$.
- **Formal counterexample**:
  `Papers.arxiv_2203_15928.exists_counterexample_mixPrec_internalWeightedHeight`
  (`Papers/arxiv_2203_15928/MixedPrecision.lean`) constructs an $n = 4$ pairwise-tree
  (`CompTree.pairwisePow2 2`) Rademacher roundoff instance with $x = (1, 1, 1, 1)$,
  $u = (1/2, 1/100, 1/100)$, $\eta = 1/8$, and $\delta = 1/2$ satisfying every hypothesis of
  Theorem 5.2 and having strictly positive
  $\tilde{h}_{\mathrm{int}} = (1/100)^2 < \tilde{h}$ for which the internal-only second inequality
  fails with probability $1$.
- **Repair**: Maximize over all vertices of the computational tree including the $n$ leaves
  (`Papers.arxiv_2203_15928.CompTree.weightedHeight`), which satisfies
  $\sum_{k} u_k^2 s_k^2 \le \tilde{h}(\sum_{i=1}^n |x_i|)^2$
  (`CompTree.sqrt_sum_sq_mul_exactPartialSum_le`) and yields both inequalities of Theorem 5.2 in
  `CompTree.measureReal_abs_forwardError_le_phiWeighted_chain` and Corollary 5.3 (`FABsum`).
