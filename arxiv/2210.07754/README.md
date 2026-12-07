# Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery (`arXiv:2210.07754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries of Nicolas Resch, Chen Yuan, and Yihan Zhang, *Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery* (`arXiv:2210.07754`, DOI `10.1109/tit.2024.3430842`), strictly inside `namespace Papers.arxiv_2210_07754` and under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery*
- **Author(s)**: Nicolas Resch, Chen Yuan, Yihan Zhang
- **Copyright**: Copyright © 2022 Nicolas Resch, Chen Yuan, Yihan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07754 (`arXiv:2210.07754v1`); DOI: https://doi.org/10.1109/tit.2024.3430842; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical statement in `arXiv:2210.07754` (`list-dec-qary-and-list-rec.tex` through `\end{document}` and its `\input` children `sec-list-dec-qary-ub.tex`, `sec-list-rec-ub.tex`, `sec-list-rec-lb.tex`, and `app-aux-lem.tex`; `fig.tex` contains only `pgfplots` comparative rate-radius plots loaded from `code-and-data/*.txt` illustrating the main capacity theorems, with no theorem statements or proofs depending on diagrams) is formalized:

- **$q$-ary list-decoding**: Schur convexity of $f_{q,L}$ (`isSchurConvexOn_fQL`), convexity of $g_{q,L}$ on $[0, (q-1)/q]$ (`convexOn_gQL`), monotonicity (`antitoneOn_gPoly`, `monotoneOn_gPoly`), finite-blocklength and asymptotic Plotkin bounds (`plotkin_list_dec_qary`, `plotkin_list_dec_qary_const_wt`, `plotkin_list_dec_qary_unconstr`, `plotkin_qary_list_dec_main`), Blinovsky's random-coding with expurgation lower bound (`listDecCapacity_ge_blinovsky`), Elias–Bassalygo upper bounds (`eb_qary_list_dec`, `eb_qary_list_dec_main`, `eb_qary_list_dec_main_unique`), and the exact zero-rate threshold (`listDecZeroRateThreshold_eq`).
- **List-recovery**: Schur convexity of $f_{q,L,\ell}$ (`isSchurConvexOn_fPoly`), exact monotonicity of $g_{q,L,\ell}$, unconditional weight-unconstrained and asymptotic Plotkin bounds (`plotkin_list_rec_unconstr`, `plotkin_list_rec_main`), random-coding with expurgation capacity lower bound and $(q, \ell + 1)$-hashing lower bounds (`listRecCapacity_ge_expurg`, `listRecCapacity_zero_hashing_lb`, `listRecCapacity_zero_q_hashing_lb`), unconditional $(q, \ell + 1)$-hashing and Körner–Marton Elias–Bassalygo upper bounds (`eb_hashing_bound`, `eb_q_hashing_bound`), and the exact list-recovery zero-rate threshold (`listRecZeroRateThreshold_eq`).
- **Envelope and conditional formulations**: Because $g_{q,L,\ell}$ can fail convexity for $\ell \ge 2$ (`not_convexOn_gPoly_tern3`, `not_convexOn_Icc_threshold_gPoly_7_4_3`) and the constant-weight list-recovery Plotkin bound fails at $(3, 2, 3, 5/6)$ (`plotkin_list_rec_counterexample`, `plotkin_list_rec_counterexample_witness`), the unconditional lower convex envelope `gPolyLowerEnv` / `thresholdUpperFun` supplies unconditional repaired bounds (`plotkin_list_rec_upper`, `eb_list_rec_upper`, `eb_list_rec_main_upper`, `eb_list_rec_main_upper_unique`), alongside the conditional statements under convexity (`convexOn_gPoly_of_gEllCoeff_nonneg`, `plotkin_list_rec_of_convexOn`, `eb_list_rec_main_of_convexOn`, `eb_list_rec_main_of_convexOn_unique`, witnessed non-vacuous at $(4, 2, 3)$ by `convexOn_gPoly_4_3_2` and `eb_list_rec_main_4_3_2`).

## Formalization Notes

All items below compare the formalization under standard Lean axioms against the compiled TeX sources of `arXiv:2210.07754`:

### 1. Convexity of $g_{q,L,\ell}$ for $\ell \ge 2$ (Theorem 8)

- **Source location**: `list-dec-qary-and-list-rec.tex:696–703` (Theorem 8) and `list-dec-qary-and-list-rec.tex:1264–1321` (proof of Theorem 8).
- **Note**: Claims that for all integers $q \ge 2$, $L \ge 2$, and $2 \le \ell \le q - 1$, $g_{q,L,\ell}$ is convex on $[0, 1]$ via $G_\ell(\mathbf{a}) \ge 0$ for every $\mathbf{a} \in \mathcal{A}_{q, L - 2}$. In `gEllCoeff`, coordinates tied at the $\ell$-th largest value can enter and leave an $\ell$-plurality set simultaneously, so the lower bound at `list-dec-qary-and-list-rec.tex:1306` overcounts when $|S| > \ell$ and $G_\ell(\mathbf{a})$ can be negative; consequently $g_{q,L,\ell}$ can fail convexity both on $[0, 1]$ and on $[0, (q - \ell)/q]$.
- **Counterexamples**:
  - `Papers.arxiv_2210_07754.not_convexOn_gPoly_tern3` (`SchurConvexity.lean`): proves `¬ ConvexOn ℝ (Set.Icc 0 1) (gPoly 3 3 2)`, where $g_{3,3,2}(w) = 3 - \frac{3}{2} w(1 - w)^2$ violates midpoint convexity at $w_1 = 2/3, w_2 = 1$.
  - `Papers.arxiv_2210_07754.not_convexOn_Icc_threshold_gPoly_7_4_3` (`SchurConvexity.lean`): proves `¬ ConvexOn ℝ (Set.Icc 0 (((7 - 3 : ℕ) : ℝ) / 7)) (gPoly 7 4 3)` at $(q, L, \ell) = (7, 4, 3)$, witnessed at $w_1 = 0, w_2 = 1/10$.
- **Repairs**:
  - `Papers.arxiv_2210_07754.convexOn_gPoly_of_gEllCoeff_nonneg` proves convexity on $[0, 1]$ whenever `0 ≤ gEllCoeff q ℓ a` for all `a ∈ countTupleSet q (L - 2)`, witnessed non-vacuous at $(q, L, \ell) = (4, 3, 2)$ by `convexOn_gPoly_4_3_2`.
  - `Papers.arxiv_2210_07754.gPolyLowerEnv` (`SchurConvexity.lean`) defines the lower convex envelope on $[0, 1]$ via `Convex.convexEnvelopeOf`, proving `convexOn_gPolyLowerEnv`, `gPolyLowerEnv_threshold_eq`, `antitoneOn_gPolyLowerEnv`, `monotoneOn_gPolyLowerEnv`, `abs_gPolyLowerEnv_sub_le_lipConstG`, and `thresholdUpperFun`.

### 2. Constant-Weight List-Recovery Plotkin Bound (Theorem 19)

- **Source location**: `sec-list-rec-ub.tex:3–29`, Remark at `sec-list-rec-ub.tex:31–35`, and the convexity step in the proof of Theorem 19 at `sec-list-rec-ub.tex:106, 114–116` (`arXiv:2210.07754`).
- **Note**: Invokes global convexity of $g_{q,L,\ell}$ on $[0, 1]$ (Theorem 8). When $g_{q,L,\ell}(w)$ lies strictly above its lower convex envelope, column-weight Jensen's inequality fails. At $(q, \ell, L, w) = (3, 2, 3, 5/6)$, $p_*(3, 2, 3, 5/6) = 5/432$, whereas a random code of length $n = 3m$ with alphabet map `![0, 0, 1, 2]` on the first $m$ coordinates and `0` on the remaining $2m$ coordinates has normalized list-recovery weights near $5/6$ and pairwise average radius $3/16 + o(1) > 5/432$.
- **Counterexamples**: `Papers.arxiv_2210_07754.plotkin_list_rec_counterexample` and unconditional non-vacuity witness `plotkin_list_rec_counterexample_witness` (`PlotkinBounds.lean`) construct, for $\tau \in (0, 1/144)$ and $0 < \varepsilon_1 < 3\tau / (8 \operatorname{lip}(g_{3,3,2}))$, a $(p_*(3,2,3,5/6) + \tau, 2, 3)_3$-list-recoverable code of weights in $[n(5/6 - \varepsilon_1), n(5/6 + \varepsilon_1)]$ with cardinality at least $N(c, 3, M_0)$.
- **Repairs**: `plotkin_list_rec_upper` (`PlotkinBounds.lean`) proves the unconditional bound via `thresholdUpperFun` and `plotkinApproxUpperM0`, while `plotkin_list_rec_of_convexOn` gives the exact conditional bound under `ConvexOn ℝ (Set.Icc 0 1) (gPoly q L ℓ)`. Because `thresholdUpperFun` matches `thresholdVal` at $(q - \ell)/q$ and achieves its maximum there (`thresholdUpperVal_eq`, `thresholdUpperFun_le_thresholdVal`), `plotkin_list_rec_unconstr`, `plotkin_list_rec_main`, and `listRecZeroRateThreshold_eq` hold unconditionally.

### 3. List-Recovery and $q$-ary Elias–Bassalygo Bounds (Theorems 18, 21, and 12)

- **Source locations**: `sec-list-dec-qary-ub.tex:408–420`, `sec-list-rec-ub.tex:177–190`, and `list-dec-qary-and-list-rec.tex:767–775` (`arXiv:2210.07754`).
- **Notes & Repairs**:
  1. Theorems 18 and 21 apply integer-radius covering bounds (Lemmas 28 and 29) to $n w_\tau$ without assuming $n w_\tau \in \mathbb{N}$ and $1 \le n w_\tau \le n - 1$; `eb_qary_list_dec` and `eb_list_rec_upper` (`EliasBassalygo.lean`) prove the bounds using the rounded radius $w' = \lfloor n w_\tau \rfloor / n$ for $1 \le \lfloor n w_\tau \rfloor$, while `eb_qary_list_dec_of_mul_eq_nat` and `eb_list_rec_upper_of_mul_eq_nat` recover $w_\tau$ directly when $n w_\tau \in \mathbb{N}$.
  2. In Theorem 21 (`sec-list-rec-ub.tex:187`), the prefactor `(4 * lip(g_{q,L,\ell}) / (L * τ))^2` omits `+ 1` inside the square (present in `sec-list-rec-ub.tex:138` and `sec-list-dec-qary-ub.tex:417`) and relies on convexity of $g_{q,L,\ell}$ (`not_convexOn_Icc_threshold_gPoly_7_4_3`); `eb_list_rec_upper`, `eb_list_rec_main_upper`, and `eb_list_rec_main_upper_unique` prove the unconditional `+ 1` and `thresholdUpperFun` bounds, while `eb_list_rec_main_of_convexOn` and `eb_list_rec_main_of_convexOn_unique` formalize the conditional statement (witnessed non-vacuous at $(4, 2, 3)$, $p = 1/16$ by `eb_list_rec_main_4_3_2`), and `eb_hashing_bound` / `eb_q_hashing_bound` hold unconditionally at $p = 0$.

### 4. Chebyshev Code Radius (Definitions 3 and 5)

- **Source locations**: `list-dec-qary-and-list-rec.tex:383` (Definition 3) and `list-dec-qary-and-list-rec.tex:415` (Definition 5, `arXiv:2210.07754`).
- **Note & Repair**: Both displays write `max` instead of `min` over $L$-subsets (`Defs.lean`). `codeListDecRadiusMax_counterexample` and `codeListRecRadiusMax_counterexample` witness failure on `{(0,0,0), (0,0,1), (1,1,1)} ⊆ Fin 3 → Fin 2` at $p = 1/3$, while `codeListDecRadius` and `codeListRecRadius` use `Finset.inf'` and prove the equivalences `isListDecodable_iff_lt_codeListDecRadius` and `isListRecoverable_iff_lt_codeListRecRadius`.

### 5. First Partial Derivative Index Set of $f_{q,L,\ell}$ (Lemma 13)

- **Source locations**: `list-dec-qary-and-list-rec.tex:803` (Lemma 13), `862`, and `1507–1508` (`arXiv:2210.07754`, vs. line `1506`).
- **Note & Repair**: Sums over $\mathcal{A}_{q,L}$ (`803`) or with $\binom{L-1}{\mathbf{a}}$ (`862, 1507–1508`) rather than $\mathbf{a} \in \mathcal{A}_{q,L-1}$ with $\binom{L-1}{\mathbf{a}}$. `coordDeriv_fPoly_literal_counterexample` (`DerivativeCalculus.lean`) verifies at `(2, 2, 1, 0, ![1, 0])` that the true derivative is `4` while the $\mathcal{A}_{2,2}$ sum gives `6`, and `coordDeriv_fPoly` proves the repaired formula over `countTupleSet q (L - 1)`.

### 6. Lipschitz Definitions and Range Inequality in Theorem 2

- **Source locations**: `sec-list-dec-qary-ub.tex:262` (Theorem 15), `sec-list-rec-ub.tex:12` (Theorem 19), and `list-dec-qary-and-list-rec.tex:989` (proof of Theorem 2, `arXiv:2210.07754`).
- **Notes & Repairs**:
  1. Both Lipschitz displays omit absolute values around $g'$. `lipConstG_bin2_counterexample` (`PluralityCalculus.lean`) proves `lipConstG 2 2 1 = 2` whereas $\sup_{[0, 1/2]} g'_{2,2}(w) = 0$, and `lipConstG_ternary_counterexample` proves `lipConstG 3 3 2 = 3/2` whereas $\sup_{[0,1]} g'_{3,3,2}(w) = 1/2$; `lipConstG` takes `|deriv (gPoly q L ℓ) w|`.
  2. At `list-dec-qary-and-list-rec.tex:989`, $w \in [0, (q-1)/q]$ yields $1 \le (q - 1)\frac{1 - w}{w}$ rather than $\le 1$; `convexOn_gQL` (`SchurConvexity.lean`) carries out the corrected power inequality.

### 7. Ball-Volume Upper Bound and Covering Lemma Hypotheses (Lemmas 27, 28, and 29)

- **Source locations**: `app-aux-lem.tex:50–65` (Lemma 27), `app-aux-lem.tex:67–98` (Lemma 28), and `app-aux-lem.tex:100–140` (Lemma 29, `arXiv:2210.07754`).
- **Notes & Repairs**:
  1. Lemma 27 omits $w \le (q - \ell)/q$; `vol_bound_counterexample_gt_threshold` (`CoveringAndSymmetry.lean`) witnesses failure at `(2, 1, 10, 9)`, and `listRecBallVolume_upper_bound` / `hammingBallVolume_upper_bound` restore $w \le (q - \ell)/q$.
  2. Lemmas 28 and 29 omit $nw \in \mathbb{N}$ and $1 \le nw \le n - 1$; `cov_listRec_noninteger_counterexample` (`CoveringAndSymmetry.lean`) exhibits `n = 2, q = 2, ℓ = 1, w = 49/100`, while `exists_listRecCovering`, `exists_hammingCovering`, `exists_listRecCovering_real`, and `exists_hammingCovering_real` formalize both cases.

### 8. Minor Presentation Notes in Text and Constants

- **`sec-list-dec-qary-ub.tex:258`**: Upper endpoint for $\overline{w}$ writes $\max\{w + \varepsilon_1, (q - 1)/q\}$ instead of $\min\{w + \varepsilon_1, (q - 1)/q\}$ (`double_count_avgListRecRad_le` in `PlotkinCore.lean` proves the sharp bound).
- **`sec-list-dec-qary-ub.tex:355, 444`**: The net $\mathcal{W} = 2\varepsilon_1\mathbb{Z} \cap [0, a]$ leaves points near $a$ uncovered when $(a - 2k\varepsilon_1) > \varepsilon_1$; our slicing uses shifted centers $\min((2k + 1)\varepsilon_1, a)$ (`plotkin_list_dec_qary_unconstr`, `eb_qary_list_dec`, `plotkin_list_rec_unconstr`, `eb_list_rec_upper`).
- **`sec-list-dec-qary-ub.tex:417, 464`**: Line `464` invokes Corollary 17 inside Theorem 18 instead of Theorem 15, introducing an extra $q(4\operatorname{lip}(g_{q,L})/(L\tau)+1)$ factor; `eb_qary_list_dec` establishes the stated bound directly.
- **`sec-list-rec-ub.tex:143`**: In Corollary 20, $M_0$ writes $p_*(q,\ell,L,w)$ instead of $p_*(q,\ell,L)$ (`plotkinUnconstrM0` uses `thresholdVal q ℓ L`).
- **`list-dec-qary-and-list-rec.tex:641, 644` and `720`**: Minor slips writing $p_*(q,\ell,L)$ for $p_*(q,L)$ (lines `641, 644`) and omitting $L$ from $M_*(q,\ell,L,\tau)$ (line `720`).
- **`sec-list-rec-lb.tex:114`**: Writes $-p + \mathsf{M}'(-\lambda_*)/\mathsf{M}(-\lambda_*) = 0$ instead of $-p \ln q + \mathsf{M}'(-\lambda_*)/\mathsf{M}(-\lambda_*) = 0$ (since $\mathsf{M}'(\lambda)$ in line `105` omits $\ln q$); `RandomCodingLowerBound.lean` uses the exact saddlepoint equation `randExpurgMean q ℓ L lam = p`.

## Module Map

### Shared Library Extension

- `PaperLib/Analysis/Convex/SchurOstrowskiExt.lean`: Subset-averaging majorization, standard-simplex majorization inequalities, and the Schur–Ostrowski first-order criterion (`Convex.isSchurConvexOn_iff_schurOstrowski`) built on `PaperLib.Analysis.Convex.SchurConcave`, `PaperLib.Data.Fin.MonomialCalculus`, and `TauCeti.Analysis.Convex.StdSimplex`.

### Paper Modules (`Papers.arxiv_2210_07754`)

- `Papers/arxiv_2210_07754.lean`: Root export re-exporting all modules below.
- `Papers/arxiv_2210_07754/Defs.lean`: Distinguished-$q$ Hamming weight, real-radius balls/spheres, list-recovery distance and metric, $(p, L)_q$-list-decodability, $(p, \ell, L)_q$-list-recoverability, $(q, \ell + 1)$-hashing equivalences, and Chebyshev radii (`isListDecodable_iff_lt_codeListDecRadius`, `isListRecoverable_iff_lt_codeListRecRadius`, plus `codeListDecRadiusMax_counterexample` and `codeListRecRadiusMax_counterexample`).
- `Papers/arxiv_2210_07754/TypesAndEntropy.lean`: Code rate, list-decoding and list-recovery capacities and zero-rate thresholds, empirical joint/marginal/column types on `stdSimplexSet`, and normalized list-recovery entropy $H_{q,\ell}$.
- `Papers/arxiv_2210_07754/CramerAndRamsey.lean`: Base-$q$ Chernoff/Cramér large deviation bounds under finite base-$q$ MGF (`prob_sum_ge_le_rpow_mgf`, `prob_sum_le_le_rpow_mgf`, `tendsto_neg_logb_prob_sum_ge_cramer`, `tendsto_neg_logb_prob_sum_le_cramer`, `tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt`, `limsup_neg_logb_prob_sum_ge_le_cramer`, wrapping `ProbabilityTheory.cramerRate`) and multicolor uniform hypergraph Ramsey numbers (`hypergraphRamseyNum`, wrapping `Finset.hypergraphRamsey`).
- `Papers/arxiv_2210_07754/AuxiliaryLemmas.lean`: Non-asymptotic Stirling binary-entropy bounds for $\binom{n}{m}$ (`choose_le_rpow_binEntropy`, `rpow_binEntropy_div_sqrt_le_choose`).
- `Papers/arxiv_2210_07754/KomlosSymmetry.lean`: Blinovsky / Bondaschi–Dalai / Komlós approximate marginal symmetry theorem (`komlos_approx_marginal_symmetry`, `approx_marginal_symmetry_fin`).
- `Papers/arxiv_2210_07754/PluralityCalculus.lean`: Plurality, $\ell$-plurality, average radii, centroid relaxations, multinomial expectations $f_{q,L,\ell}$ and profiles $g_{q,L,\ell}$, threshold functions `thresholdFun` and `thresholdVal`, and Lipschitz constant `lipConstG` (`lipConstG_bin2_counterexample`, `lipConstG_ternary_counterexample`, `gPoly_3_3_2_eq`).
- `Papers/arxiv_2210_07754/DerivativeCalculus.lean`: First and second partial derivatives of $f_{q,L,\ell}$ (`coordDeriv_fPoly`, `coordDeriv_fPoly_literal_counterexample`, `coordDeriv_coordDeriv_fPoly`), `gEllCoeff`, second derivative formula for $g_{q,L,\ell}$, and binary closed form (`thresholdFun_bin2_formula`).
- `Papers/arxiv_2210_07754/CoveringAndSymmetry.lean`: Non-asymptotic Hamming and list-recovery ball volume bounds (`listRecBallVolume_lower_bound`, `listRecBallVolume_upper_bound`, `vol_bound_counterexample_gt_threshold`), probabilistic covering lemmas (`exists_listRecCovering`, `exists_hammingCovering`, real-radius forms, `cov_listRec_noninteger_counterexample`), and simplex $\ell_\infty$-nets (`exists_stdSimplex_linf_net`).
- `Papers/arxiv_2210_07754/SchurConvexity.lean`: Schur–Ostrowski criterion on $\mathbb{R}^d$ and $\Delta([q])$, Schur convexity of $f_{q,L,\ell}$, monotonicity of $g_{q,L,\ell}$, convexity of $g_{q,L}$ on $[0, (q-1)/q]$, counterexamples to $\ell \ge 2$ convexity (`not_convexOn_gPoly_tern3`, `not_convexOn_Icc_threshold_gPoly_7_4_3`), conditional convexity (`convexOn_gPoly_of_gEllCoeff_nonneg`, `convexOn_gPoly_4_3_2`), and lower convex envelope `gPolyLowerEnv` / `thresholdUpperFun`.
- `Papers/arxiv_2210_07754/ThresholdInversion.lean`: Polynomial root-counting strict monotonicity (`strictAntiOn_gPoly`, `strictMonoOn_gPoly`, `strictAntiOn_gPolyLowerEnv`, `strictMonoOn_thresholdFun`, `strictMonoOn_thresholdUpperFun`), boundary values at $w = 0$, continuity, and unique threshold inversion (`existsUnique_thresholdFun_eq`, `existsUnique_thresholdUpperFun_eq`).
- `Papers/arxiv_2210_07754/PlotkinCore.lean`: Plotkin parameters, Ramsey equicoupled symmetric subcode extraction (`exists_equicoupled_symm_subcode`), double-counting upper/lower bounds, and unified Plotkin contradiction kernel (`plotkin_kernel_of_thresholdUpperFun`).
- `Papers/arxiv_2210_07754/PlotkinBounds.lean`: Finite-blocklength and asymptotic Plotkin bounds for list-decoding and list-recovery (`plotkin_list_dec_qary`, `plotkin_list_dec_qary_const_wt`, `plotkin_list_dec_qary_unconstr`, `plotkin_qary_list_dec_main`, `plotkin_list_rec_upper`, `plotkin_list_rec_of_convexOn`, `plotkin_list_rec_counterexample`, `plotkin_list_rec_counterexample_witness`, `plotkin_list_rec_unconstr`, `plotkin_list_rec_main`).
- `Papers/arxiv_2210_07754/RandomCodingLowerBound.lean`: Tilted MGF/saddlepoint analysis, random-coding with expurgation capacity lower bounds (`listRecCapacity_ge_expurg`, `listDecCapacity_ge_blinovsky`), zero-rate threshold lower bounds, and $(q, \ell + 1)$-hashing lower bounds (`listRecCapacity_zero_hashing_lb`, `listRecCapacity_zero_q_hashing_lb`).
- `Papers/arxiv_2210_07754/EliasBassalygo.lean`: Elias–Bassalygo finite-blocklength and capacity upper bounds (`eb_qary_list_dec`, `eb_qary_list_dec_main`, `eb_qary_list_dec_main_unique`, `eb_list_rec_upper`, `eb_list_rec_main_upper`, `eb_list_rec_main_upper_unique`, `eb_list_rec_main_of_convexOn`, `eb_list_rec_main_of_convexOn_unique`, `eb_list_rec_main_4_3_2`), unconditional hashing upper bounds (`eb_hashing_bound`, `eb_q_hashing_bound`), and exact zero-rate thresholds (`listDecZeroRateThreshold_eq`, `listRecZeroRateThreshold_eq`).

## Building and Checking

From the repository root:

```bash
lake build PaperLib.Analysis.Convex.SchurOstrowskiExt
lake exe runLinter --no-build PaperLib.Analysis.Convex.SchurOstrowskiExt
```
