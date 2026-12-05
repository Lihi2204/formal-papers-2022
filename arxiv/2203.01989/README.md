# Lean 4 Formalization of `arXiv:2203.01989`

This directory contains the Lean 4 formalization of Xh. Z. Krasniqi, P. Kórus, and B. Szal, *Approximation by double second type delayed arithmetic mean of periodic functions in $H_{p}^{(\omega, \omega)}$ space* (`arXiv:2203.01989`, `main.tex`). All definitions, sound theorems, isotropic/unweighted repairs, and counterexamples live in `namespace Papers.arxiv_2203_01989` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or megatheorems. **Refutation notice**: three key claims in the source preprint—anisotropic Corollary 4.1 (`main.tex:1859–1872`), anisotropic Corollary 4.2 (`main.tex:1876–1889`), and weighted Theorem 5.1 (`main.tex:1938–1951`) for positive weights $\beta_1, \beta_2 > 0$—are false as stated under their standing hypotheses and are formally refuted alongside proved isotropic and unweighted repairs (see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes), which also documents the `main.tex:1895` outer-exponent typo).

## Source & Attribution

- **Title**: *Approximation by double second type delayed arithmetic mean of periodic functions in $H_{p}^{(\omega, \omega)}$ space*
- **Author(s)**: Xh. Z. Krasniqi, P. Kórus, B. Szal
- **Copyright**: Copyright © 2022 Xh. Z. Krasniqi, P. Kórus, B. Szal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01989 (`arXiv:2203.01989`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The formalization covers all definitions, algebraic/integral kernel identities, auxiliary lemmas, and main approximation theorems of `arXiv:2203.01989`:

- **Section 2 (Spaces, means, kernels)**: $L^p(\mathbb{T}^2)$ with normalized Haar probability measure `haarT2`, moduli of continuity, generalized Hölder spaces $H_p^{(\omega_1, \omega_2)}$, Lipschitz/Hölder classes $\mathrm{Lip}(\omega_1, \omega_2, p)$, $\mathrm{Lip}(\alpha, \beta, p)$, $\mathrm{H}_{(\alpha, \beta)}$, weighted spaces $H_{p; \beta_1, \beta_2}^{(\omega_1, \omega_2)}$ (with the `main.tex:1895` outer-exponent typo corrected from `p` to `1 / p`), space inclusions, regularity of the double delayed arithmetic mean, and integral representations for $\sigma_{m,n}$, $\sigma_{m,2m;n,2n}$, and $\sigma_{m,rm;n,qn}$ (equations (2.1)–(2.6), (4.1)–(4.2)).
- **Sections 3–4 (Auxiliary results & Theorem 4.1)**: Generalized Minkowski inequality on $\mathbb{T}^2$ (Lemma 3.1), second-order difference and shifted-difference bounds (Lemma 3.2 (i)–(iv)), the full $J_1$–$J_4$ and $36$-rectangle decomposition, and Theorem 4.1 proved unconditionally in sharp explicit-constant and asymptotic forms (`holderModulusNorm_approxErr_le`, `the01`, with non-vacuity `the01_nonvacuous`).
- **Corollaries 4.1 & 4.2 (Refuted & Repaired, Section 4)**: The stated anisotropic Corollaries 4.1 and 4.2 ($0 \le \beta < \alpha \le 1$) are false as stated and are formally refuted (`not_corollary1`, `not_corollary2`, `not_corollary2_literal`, `not_corollary2_iso`); their sharp isotropic versions ($0 < \gamma \le \alpha \le 1$) are proved (`corollary1_repaired`, `corollary2_repaired`).
- **Section 5 (Weighted Theorem 5.1, Refuted for $\beta_1, \beta_2 > 0$, Proved for $\beta_1 = \beta_2 = 0$)**: The weighted generalization Theorem 5.1 is proved unconditionally when $\beta_1 = \beta_2 = 0$ uniformly over all positive even $r, q \in \{2, 4, 6, \dots\}$ (`the05_unweighted_uniform`, `the05_unweighted`, and `remark_the05_eq_the01`), and is formally refuted for positive weights $\beta_1, \beta_2 > 0$ (`weightedLpNorm2D_not_shift_invariant`, `not_the05_weighted_pos`, `not_the05_weighted`).

## Refuted Key Results

Three key claims in `arXiv:2203.01989` are false as stated under their full standing hypotheses (plus one outer-exponent typo at `main.tex:1895`, refuted in `Papers.arxiv_2203_01989.weightedLpNorm_literal_not_homogeneous` and repaired in `Papers.arxiv_2203_01989.weightedLpNorm2D`); see [Formalization Notes](#formalization-notes) for full details:

1. **Corollary 4.1** (`main.tex:1859–1872`, `arXiv:2203.01989`): Refuted in `Papers.arxiv_2203_01989.exists_counterexample_corollary1` and `Papers.arxiv_2203_01989.not_corollary1` (joint non-vacuity: `Papers.arxiv_2203_01989.corollary_counterexamples_nonvacuous`); isotropic repair proved in `Papers.arxiv_2203_01989.corollary1_repaired`.
2. **Corollary 4.2** (`main.tex:1876–1889`, `arXiv:2203.01989`): Refuted in `Papers.arxiv_2203_01989.exists_counterexample_corollary2`, `Papers.arxiv_2203_01989.not_corollary2`, `Papers.arxiv_2203_01989.not_corollary2_literal`, and `Papers.arxiv_2203_01989.not_corollary2_iso` (joint non-vacuity: `Papers.arxiv_2203_01989.corollary_counterexamples_nonvacuous`); isotropic repair proved in `Papers.arxiv_2203_01989.corollary2_repaired`.
3. **Weighted Theorem 5.1** (`main.tex:1938–1951`, `arXiv:2203.01989`): Refuted for $\beta_1, \beta_2 > 0$ (and $\beta_1, \beta_2 \ge 0$) in `Papers.arxiv_2203_01989.weightedLpNorm2D_not_shift_invariant`, `Papers.arxiv_2203_01989.the05_counterexample_witness`, `Papers.arxiv_2203_01989.not_the05_weighted_pos`, and `Papers.arxiv_2203_01989.not_the05_weighted` (joint non-vacuity: `Papers.arxiv_2203_01989.the05_counterexample_nonvacuous`); unweighted case ($\beta_1 = \beta_2 = 0$) and Remark 5.1 proved in `Papers.arxiv_2203_01989.the05_unweighted_uniform`, `Papers.arxiv_2203_01989.the05_unweighted`, and `Papers.arxiv_2203_01989.remark_the05_eq_the01`.

Downstream results not formalized (depend on refuted Corollary 4.1, Corollary 4.2, or weighted Theorem 5.1): None — no further theorems in `arXiv:2203.01989` depend on the refuted anisotropic Corollaries 4.1–4.2 or weighted Theorem 5.1 with positive weights, and Remark 5.1 (`main.tex:1957–1959`) specializes Theorem 5.1 to $\beta_1 = \beta_2 = 0, r = q = 2$, which is proved unconditionally in `Papers.arxiv_2203_01989.remark_the05_eq_the01`.

## Module Map

| File | Role | Key Declarations |
| --- | --- | --- |
| [`../arxiv_2203_01989.lean`](Papers/arxiv_2203_01989/) | Root export module | Re-exports all formalization leaves |
| [`Defs.lean`](Papers/arxiv_2203_01989/Defs.lean) | Function spaces, means, kernels | `T2`, `haarT2`, `ModulusOfContinuity`, `MemGeneralizedHolder`, `InLipExp`, `InHolderClass`, `weightedLpNorm2D`, `MemWeightedGeneralizedHolder`, `seqDelayedMean`, `doubleDelayedKernel` defs, `approxErr`, `evenApproxErr` |
| [`PrelimIdentities.lean`](Papers/arxiv_2203_01989/PrelimIdentities.lean) | Minkowski inequalities (Lemma 3.1) & norm comparisons | `minkowski_intervalIntegral_T2`, `minkowski_integral_T2`, `holderModulusNorm_le_of_ratio_bdd`, `inLipExp_mono` |
| [`FourierIdentities.lean`](Papers/arxiv_2203_01989/FourierIdentities.lean) | Algebraic & integral kernel identities | `seqDelayedMean_{one_one,zero_zero,first_type,second_type,even_type}`, `doubleFourierCesaroMean_eq_integral`, `doubleFourierDelayedMean_{even,second}_eq_integral`, `integral_secondDelayedKernel_eq_pi_sq_div_four`, `approxErr_eq_integral` |
| [`AuxEstimates.lean`](Papers/arxiv_2203_01989/AuxEstimates.lean) | Difference estimates (Lemma 3.2) & modulus helpers | `le2_i`, `le2_ii_t`, `le2_ii_z`, `le2_iii`, `le2_iv_*`, `holderModulusSeminorm_eq_of_bdd` |
| [`MainEstimates.lean`](Papers/arxiv_2203_01989/MainEstimates.lean) | 1D kernel bounds & 5-segment integral estimates | `N1D`, `K1D`, `halfStep_integral_eq`, `seg_weight_integral_le` |
| [`SegmentDecomposition.lean`](Papers/arxiv_2203_01989/SegmentDecomposition.lean) | 6-segment & 36-rectangle decomposition | `fullSegA`, `fullSegB`, `segGrowthBound`, `double_kernel_integral_eq` |
| [`KernelBounds.lean`](Papers/arxiv_2203_01989/KernelBounds.lean) | Uniform segment bounds & `a`-uniform constants | `evenSegConst`, kernel majorant bounds across $(0, \pi)^2$ |
| [`ApproxBounds.lean`](Papers/arxiv_2203_01989/ApproxBounds.lean) | $L^p(\mathbb{T}^2)$ approximation error estimate | `lpNorm2D_evenApproxErr_le` |
| [`ShiftApproxBounds.lean`](Papers/arxiv_2203_01989/ShiftApproxBounds.lean) | Shifted $L^p$ estimates & `H_p^{(v,v)}` norm bound | `lpNorm2D_shiftDiff2D_evenApproxErr_le`, `holderModulusNorm_evenApproxErr_le`, `inHolderClass_iff_memGeneralizedHolder_top` |
| [`MainResults.lean`](Papers/arxiv_2203_01989/MainResults.lean) | Theorem 4.1 (`the01`), repaired corollaries, unweighted Theorem 5.1 | `the01`, `corollary1_repaired`, `corollary2_repaired`, `the05_unweighted_uniform`, `the05_unweighted`, `remark_the05_eq_the01`, `the01_nonvacuous`, `the05_standing_hypotheses_nonvacuous` |
| [`LacunaryCounterexamples.lean`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) | Outer-exponent typo & Corollary 4.1–4.2 refutations | `weightedLpNorm_literal_not_homogeneous`, `not_corollary1`, `not_corollary2`, `not_corollary2_literal`, `not_corollary2_iso`, `corollary_counterexamples_nonvacuous` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2203_01989/ErrataCounterexamples.lean) | Singular profile `f₀` & non-shift-invariance | `memWeightedGeneralizedHolder_f₀`, `weightedLpNorm2D_not_shift_invariant` |
| [`WeightedTheoremCounterexample.lean`](Papers/arxiv_2203_01989/WeightedTheoremCounterexample.lean) | Refutation of weighted Theorem 5.1 (`the05`) | `the05_counterexample_witness`, `not_the05_weighted_pos`, `not_the05_weighted`, `the05_counterexample_nonvacuous` |
| [Formalization Notes](#formalization-notes) | Detailed errata & counterexample notes | Source discrepancies and counterexamples |

## Formalization Notes

Source: Xh. Z. Krasniqi, P. Kórus, B. Szal, *Approximation by double second type delayed arithmetic mean of periodic functions in $H_{p}^{(\omega, \omega)}$ space*, `arXiv:2203.01989` (`main.tex`).

All refutation and non-vacuity theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2203_01989`.

### 1. Weighted $L^p$ Norm Outer-Exponent Typo (`main.tex:1895`)

* **Source statement**: For $1 \le p < \infty$, Section 5 (`main.tex:1895`) writes
  $$\|f\|_{p;\beta_1,\beta_2}:=\left(\frac{1}{(2\pi)^2}\int_{-\pi}^{\pi}\int_{-\pi}^{\pi}|f(x,y)|^p\left|\sin\left(\frac{x}{2}\right)\right|^{\beta_1 p}\left|\sin\left(\frac{y}{2}\right)\right|^{\beta_2 p}dxdy\right)^p$$
  with outer exponent $p$ instead of $1/p$.
* **Discrepancy**: For $p \neq 1$, raising the integral to power $p$ rather than $1/p$ violates positive homogeneity $\|c f\| = |c|\,\|f\|$.
* **Formal disproof**: [`Papers.arxiv_2203_01989.weightedLpNorm_literal_not_homogeneous`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) evaluates the literal expression from `main.tex:1895` at $p = 2$, $\beta_1 = \beta_2 = 0$, $f \equiv 1$, and $c = 2$, obtaining $16$ on the left-hand side and $2$ on the right-hand side ($16 \neq 2$).
* **Repair**: Replacing the outer exponent with $1/p$ (matching the paper's remark for $\beta_1 = 0, \beta_2 = 0$ at `main.tex:1898`) yields [`Papers.arxiv_2203_01989.weightedLpNorm2D`](Papers/arxiv_2203_01989/Defs.lean), which satisfies positive homogeneity in [`Papers.arxiv_2203_01989.weightedLpNorm2D_const_mul`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean).

### 2. Corollary 4.1 Fails for $0 \le \beta < \alpha \le 1$ (`main.tex:1859–1872`)

* **Source statement**: Corollary 4.1 (Section 4, `main.tex:1859–1872`) states that if $f \in \mathrm{Lip}(\alpha, \beta, p)$ with $p \ge 1$ and $0 \le \beta < \alpha \le 1$, then
  $$\|\sigma_{m,2m;n,2n}(f) - f\|_p^{(v,v)} = \mathcal{O}\left(\frac{1}{m^{\alpha-\beta}} + \frac{1}{n^{\alpha-\beta}}\right), \qquad v(t) = t^\beta.$$
* **Why the literal claim fails**: Theorem 4.1 (`main.tex:623–637`) assumes $f \in H_p^{(\omega, \omega)}$ with the *same* modulus $\omega$ in both coordinates, whereas $\mathrm{Lip}(\alpha, \beta, p)$ only gives $t_1^\alpha + t_2^\beta$ shift control—so $f$ need only have $t_2^\beta$-regularity in the second coordinate. Taking the one-variable lacunary Weierstrass cosine lift
  $$f(x, y) = \sum_{k=0}^{\infty} 4^{-\beta k} \cos(4^k y)$$
  places $f$ in $\mathrm{Lip}(\alpha, \beta, p)$ for every $1 \le p \le \infty$ and keeps $\sigma_{m,2m;n,2n}(f) - f \in H_p^{(t^\beta, t^\beta)}$, yet evaluating the $H_p^{(t^\beta, t^\beta)}$ seminorm at $m = n = 4^K$ with nonzero shift $(\pi / 4^{K+1}, \pi / 4^{K+1})$ leaves a strictly positive constant lower bound independent of $K$, contradicting decay $\mathcal{O}(4^{-(\alpha-\beta)K}) \to 0$.
* **Formal disproof and non-vacuity**:
  * [`Papers.arxiv_2203_01989.exists_counterexample_corollary1`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (for all $1 \le p \le \infty$ and $0 < \beta < \alpha \le 1$, proving $\mathrm{Lip}(\alpha, \beta, p)$ membership, `MemGeneralizedHolder` membership of every approximation error so no supremum is totalized, and failure of the $\mathcal{O}(m^{-(\alpha-\beta)} + n^{-(\alpha-\beta)})$ bound).
  * [`Papers.arxiv_2203_01989.not_corollary1`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (literal universal refutation under all standing hypotheses).
  * [`Papers.arxiv_2203_01989.corollary_counterexamples_nonvacuous`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (non-constant witness satisfying all standing hypotheses).
* **Sharp repaired result**: When the smoothness is isotropic ($\omega(t) = t^\alpha$ in both variables, $f \in \mathrm{Lip}(\alpha, \alpha, p)$, $0 < \gamma \le \alpha \le 1$), Theorem 4.1 applies cleanly; formalized as [`Papers.arxiv_2203_01989.corollary1_repaired`](Papers/arxiv_2203_01989/MainResults.lean).

### 3. Corollary 4.2 Fails for $0 \le \beta < \alpha \le 1$ (`main.tex:1876–1889`)

* **Source statement**: Corollary 4.2 (Section 4, `main.tex:1876–1889`) states that if $f \in \mathrm{H}_{(\alpha, \beta)}$ with $0 \le \beta < \alpha \le 1$, then
  $$\|\sigma_{m,2m;n,2n}(f) - f\|_{\alpha,\beta} = \mathcal{O}\left(\frac{1}{m^{\alpha-\beta}} + \frac{1}{n^{\alpha-\beta}}\right).$$
* **Why the literal claim fails**: Applying the same lacunary cosine lift $f(x, y) = \sum_{k=0}^{\infty} 4^{-\beta k} \cos(4^k y)$ gives $f \in \mathrm{H}_{(\alpha, \beta)}$ and $\sigma_{m,2m;n,2n}(f) - f \in \mathrm{H}_{(\alpha, \beta)}$ for all $m, n \ge 1$ (since trigonometric polynomials are $C^1$), while both the literal $\|\cdot\|_{\alpha, \beta}$ norm and the isotropic $\|\cdot\|_{\beta, \beta}$ norm fail to decay to $0$ along $m = n = 4^K$.
* **Formal disproof and non-vacuity**:
  * [`Papers.arxiv_2203_01989.exists_counterexample_corollary2`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (for all $0 < \beta < \alpha \le 1$).
  * [`Papers.arxiv_2203_01989.not_corollary2`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean), [`Papers.arxiv_2203_01989.not_corollary2_literal`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) ($0 \le \beta < \alpha \le 1$), and [`Papers.arxiv_2203_01989.not_corollary2_iso`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (isotropic norm $\|\cdot\|_{\beta, \beta}$).
  * [`Papers.arxiv_2203_01989.corollary_counterexamples_nonvacuous`](Papers/arxiv_2203_01989/LacunaryCounterexamples.lean) (joint non-vacuity witness).
* **Sharp repaired result**: For isotropic Hölder class $f \in \mathrm{H}_{(\alpha, \alpha)}$ with $0 < \gamma \le \alpha \le 1$, formalized as [`Papers.arxiv_2203_01989.corollary2_repaired`](Papers/arxiv_2203_01989/MainResults.lean).

### 4. Weighted Theorem 5.1 Fails for $\beta_1, \beta_2 > 0$ (`main.tex:1938–1951`)

* **Source statement**: Theorem 5.1 (Section 5, `main.tex:1938–1951`) states that for $\beta_1, \beta_2 \ge 0$, $p \ge 1$, $\omega / v$ non-decreasing, $r, q \in \{2, 4, 6, \dots\}$, and $f \in H_{p;\beta_1,\beta_2}^{(\omega, \omega)}$,
  $$\|\sigma_{m,rm;n,qn}(f) - f\|_{p;\beta_1,\beta_2}^{(v,v)} = \mathcal{O}\left(r\frac{\omega(\pi/m)}{v(\pi/m)} + q\frac{\omega(\pi/n)}{v(\pi/n)}\right),$$
  with proof omitted ("The proof can be done in the same lines as the proof of Theorem 4.1").
* **Why the literal claim fails**: Unlike the unweighted $L^p(\mathbb{T}^2)$ norm, the weighted norm $\|\cdot\|_{p;\beta_1,\beta_2}$ is **not translation-invariant** when $\beta_1 > 0$ or $\beta_2 > 0$: shifting by $(\pi, 0)$ moves the zero locus of $|\sin(x/2)|^{\beta_1 p}$ to $x = \pi$, allowing singularities at $x = 0$ to escape the weight. Specifically, for the $1\mathrm{D}$ singular profile $f_0(x, y) = |\sin(x/2)|^{-1/2}$ (set to $0$ when $\sin(x/2) = 0$) at $p = 1$, $\beta_1 = \beta_2 = 2$, $\omega(t) = t$, $v(t) = t^{1/4}$, and $r = q = 2$:
  1. $f_0 \in H_{1; 2, 2}^{(\omega, \omega)}$, and translation by $(\pi, 0)$ doubles its weighted $L^1$ norm (`weightedLpNorm2D_not_shift_invariant`);
  2. every approximation error `evenApproxErr f₀ m 2 n 2` remains in $H_{1; 2, 2}^{(v, v)}$ (finite supremum);
  3. near $x = \pi$, the $(\pi, 1)$-shifted difference picks up the unattenuated singularity $g_0(x + \pi) = |\cos(x/2)|^{-1/2}$, forcing $\|\sigma_{m,2m;m,2m}(f_0) - f_0\|_{1;2,2}^{(v,v)} \ge c m^{-1/2}$ ($c > 0$), which exceeds the claimed rate $\mathcal{O}(m^{-3/4})$.
* **Formal disproof and non-vacuity**:
  * [`Papers.arxiv_2203_01989.weightedLpNorm2D_not_shift_invariant`](Papers/arxiv_2203_01989/ErrataCounterexamples.lean) (explicit violation of translation invariance of $\|\cdot\|_{1;2,2}$).
  * [`Papers.arxiv_2203_01989.the05_counterexample_witness`](Papers/arxiv_2203_01989/WeightedTheoremCounterexample.lean) (full witness and lower bound).
  * [`Papers.arxiv_2203_01989.not_the05_weighted_pos`](Papers/arxiv_2203_01989/WeightedTheoremCounterexample.lean) and [`Papers.arxiv_2203_01989.not_the05_weighted`](Papers/arxiv_2203_01989/WeightedTheoremCounterexample.lean) (literal refutations under $\beta_1, \beta_2 > 0$ and $\beta_1, \beta_2 \ge 0$).
  * [`Papers.arxiv_2203_01989.the05_counterexample_nonvacuous`](Papers/arxiv_2203_01989/WeightedTheoremCounterexample.lean) (non-constant witness satisfying all standing hypotheses).
* **Sound unweighted case ($\beta_1 = \beta_2 = 0$)**: When $\beta_1 = \beta_2 = 0$, the weight is identically $1$, so translation invariance holds and Theorem 5.1 (including uniformity over all positive even $r, q$ and Remark 5.1 reducing to Theorem 4.1 at $r = q = 2$) is formally proved in [`Papers.arxiv_2203_01989.the05_unweighted_uniform`](Papers/arxiv_2203_01989/MainResults.lean), [`Papers.arxiv_2203_01989.the05_unweighted`](Papers/arxiv_2203_01989/MainResults.lean), and [`Papers.arxiv_2203_01989.remark_the05_eq_the01`](Papers/arxiv_2203_01989/MainResults.lean).
