# Formalization of `arXiv:2203.08647`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Cutoff in the Bernoulli-Laplace model with $O(n)$ swaps*
(`arXiv:2203.08647`, submitted 2022-03-16, compiled source
`mixing_penultimate.tex`).

## Formalization Notes

Source: Joseph S. Alameda, Caroline Bang, Zachary Brennan, David P. Herzog, Jürgen Kritschgau, and
Elizabeth Sprangel, *Cutoff in the Bernoulli-Laplace model with $O(n)$ swaps*, `arXiv:2203.08647`
(2022-03-16, `mixing_penultimate.tex`).

Two minor typographical discrepancies in the compiled preprint become false when taken literally
under the paper's stated assumptions. Both leave the paper's proof strategy and main cutoff result
(Theorem 1.2) unaffected once adjusted.

### 1. Linear-Term Denominators in Lemma 3.2 (Equations (3.7) and (3.8))

* **Source location**: `mixing_penultimate.tex`, Section 3.1, Lemma 3.2 (lines 454–455; see also
  Section 6, lines 1194–1206).
* **Note**: Using $f_2(k) = 1 - 2h_1(k)$, $(1 - 2\lambda)^2 = 1 - 2h_2(\lambda)$,
  $\Delta_n' = h_1(k) - h_2(\lambda)$, and $\Delta_n'' = k(n - k)/n^2 - (\lambda - \lambda^2)$,
  the printed Equations (3.7) and (3.8) write $1 - 2\lambda$ in the denominators of the linear
  perturbation terms:
  $$f_2(k)^t = (1 - 2\lambda)^{2t}\left(1 - \frac{2t \Delta_n'}{1 - 2\lambda} + O(t^2 (\Delta_n')^2)\right),$$
  $$f_3(k)^t = (1 - 2\lambda + 2\lambda^2)^t\left(1 - \frac{2t \Delta_n''}{1 - 2\lambda} + O(t^2 (\Delta_n'')^2)\right).$$
  Because $\log(1 - 2x)$ has derivative $-2 / (1 - 2x)$ evaluated at $x = h_2(\lambda)$ (where
  $1 - 2h_2(\lambda) = (1 - 2\lambda)^2$) and at $x = \lambda - \lambda^2$ (where
  $1 - 2(\lambda - \lambda^2) = 1 - 2\lambda + 2\lambda^2$), the exact first-order denominators are
  $(1 - 2\lambda)^2$ and $1 - 2\lambda + 2\lambda^2$, respectively. Whenever $t \Delta_n \not\to 0$
  (for example, $\Delta_n \sim (\log n)^{-2}$ with $t_n \asymp \log n$, which still satisfies
  Assumption 1), the discrepancy between $1 - 2\lambda$ and the true denominators exceeds
  $O(t^2 (\Delta_n')^2)$ and $O(t^2 (\Delta_n'')^2)$.
* **Counterexample in Lean**: `Papers.arxiv_2203_08647.not_as_id2_printed` and
  `Papers.arxiv_2203_08647.not_as_id3_printed` (`Papers/arxiv_2203_08647/Errata.lean`), using
  `errataSwapSeq` at $\lambda = 1/4$ (witnessed to satisfy Assumption 1 by
  `blSwapAssump_errataSwapSeq`) and $t(n) = \lfloor t_n \rfloor$.
* **Formalized statement**: `Papers.arxiv_2203_08647.blEigen2_pow_taylor` and
  `Papers.arxiv_2203_08647.blEigen3_pow_taylor` (`Papers/arxiv_2203_08647/EigenAsymptotics.lean`),
  with denominators $(1 - 2\lambda)^2$ and $1 - 2\lambda + 2\lambda^2$.

### 2. Upper Summation Limit in Lemma 5.3

* **Source location**: `mixing_penultimate.tex`, Section 5.1, Lemma 5.3 (lines 837–842).
* **Note**: For $x \in [-\delta\sigma, 0]$, the lemma writes the upper summation endpoint as
  $J_x = \lfloor kp - x\sigma \rfloor$ (line 839) while bounding the tail sum from
  $L = \inf\{j \in \mathbb{Z}_+ : \tilde{x}_j \ge -\delta\sigma\}$ to $J_x$ by
  $\frac{C}{\sigma(1 - f)}(1 + x^2)\exp(-0.07 x^2)$. Since $x \le 0$, $-x\sigma \ge 0$, so
  $J_x = \lfloor kp - x\sigma \rfloor$ places the central mode $j = \lfloor kp \rfloor$ inside
  $[L, J_x]$ and leaves the central term of order $n^{-2}$ uncancelled while the right-hand bound
  at $x = -\delta\sigma$ decays exponentially in $n$.
* **Counterexample in Lean**: `Papers.arxiv_2203_08647.not_statLemma_printed`
  (`Papers/arxiv_2203_08647/Errata.lean`), taking $n = 4r$, $k = 2r$, $\ell = 2r$, $\delta = 1/2$,
  and $x = -\delta\sigma$ as $r \to \infty$.
* **Formalized statement**: `Papers.arxiv_2203_08647.hypergeometric_sub_gaussian_sum_le`
  (`Papers/arxiv_2203_08647/DiscreteNormalHyper.lean`) formalizes the lower-tail endpoint
  $J_x = \lfloor kp + x\sigma \rfloor$ (where $kp + x\sigma \le kp$), matching the upper bound
  used in Proposition 5.4.

## Source & Attribution

- **Title**: *Cutoff in the Bernoulli-Laplace model with $O(n)$ swaps*
- **Author(s)**: Joseph S. Alameda, Caroline Bang, Zachary Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel
- **Copyright**: Copyright © 2022 Joseph S. Alameda, Caroline Bang, Zachary Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08647 (`arXiv:2203.08647v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, custom axioms,
or external axiom pillars.

Every compiled definition, assumption, coupling construction, intermediate lemma, proposition, and
theorem in `mixing_penultimate.tex` is formalized inside `namespace Papers.arxiv_2203_08647`. Two
minor typographical discrepancies in the auxiliary statements of the preprint (Section 3.1,
Lemma 3.2, Equations (3.7)–(3.8); and Section 5.1, Lemma 5.3) are documented with compiling
counterexamples and amended formulations in `Papers/arxiv_2203_08647/Errata.lean` and
`## Formalization Notes`; neither affects the lower bound (Theorem 3.4), the upper bound
(Theorem 5.6), or the main cutoff theorem (Theorem 1.2).

## Module Map

- `Papers/arxiv_2203_08647.lean`: Umbrella module re-exporting all formalization modules below.
- `Papers/arxiv_2203_08647/Defs.lean`: Transition probabilities `blStepProb`, Markov matrix
  `blMatrix`, hypergeometric stationary distribution `blStationary`, detailed balance and
  stationarity, total variation profile `blTvDist`, mixing time `blMixingTime`, swap-rate
  assumption `BLSwapAssump` (with explicit witness `blSwapAssump_witness`), window/cutoff scales
  `blWindowScale` and `blCutoffTime`, and dual Hahn polynomials `blEigen1`, `blEigen2`, `blEigen3`.
- `Papers/arxiv_2203_08647/EigenAsymptotics.lean`: Multi-step eigenfunction moment identities
  (Lemma 3.1), stationary orthogonality, quadratic near-center bounds (`blEigen2_isBigO`), and
  Taylor expansions for powers of $f_1(k), f_2(k), f_3(k)$ (Lemma 3.2, with repaired first-order
  denominators in `blEigen2_pow_taylor` and `blEigen3_pow_taylor`).
- `Papers/arxiv_2203_08647/LowerBound.lean`: Stationary and time-$t$ mean/variance estimates for
  $f(x) = \sqrt{n - 1} f_1(x)$, Chebyshev separation, total variation lower bound
  `blTvDist_ge_one_sub_of_le` (Theorem 3.4), and mixing-time lower bound
  `blMixingTime_ge_sub_const`.
- `Papers/arxiv_2203_08647/Coupling.lean`: Subset-labeling coupling `blCoupledStep` and Markov
  kernel `blCoupledMatrix` (Coupling 1 / Figure 1), marginal consistency, monotone distance
  contraction `blCoupledStep_dist_le`, path-coupling tail bound `blCoupled_prob_tauCouple_gt_le`
  (Proposition 2.1), and finite-horizon path measures `blPathMeasure` and coordinate filtrations
  `blPathFiltration`.
- `Papers/arxiv_2203_08647/CouplingAndPath.lean`: Normalized eigenfunction martingale
  `blChainMartingale`, Doob maximal inequality window bound `blChain_prob_sup_window_gt_le`
  (Proposition 4.2), and hitting-time estimates `blCoupled_prob_tau1_gt_le` (Lemma 4.1),
  `blCoupled_prob_tau3_gt_le` (Lemma 4.3), and `blCoupled_prob_tau4_gt_le` (Proposition 4.4).
- `Papers/arxiv_2203_08647/DiscreteNormalHyper.lean`: Standard normal density `stdNormalPDF`,
  discrete normal distribution `discreteNormalPMF` (Definition 5.1), normalization asymptotics
  `discreteNormalNormConst_sub_one_le` (Lemma 5.2), hypergeometric Hoeffding tail bound
  `hypergeometricMeasure_abs_sub_ge_le`, local normal approximation
  `hypergeometric_sub_gaussian_sum_le` (amended Lemma 5.3), and $O(n^{-1/2})$
  hypergeometric-to-discrete-normal total variation comparison
  `hypergeometric_tv_discreteNormal_le` (Proposition 5.4).
- `Papers/arxiv_2203_08647/DiscreteNormalShift.lean`: Parameter stability
  `discreteNormal_params_eventual` and shifted discrete normal total variation continuity
  `discreteNormal_shift_tv_tendsto_zero` used in Lemma 5.5.
- `Papers/arxiv_2203_08647/DiscreteNormalTV.lean`: Difference-convolution decomposition
  `blMatrix_eq_blShiftedConv`, shifted discrete normal pair convergence
  `discreteNormal_pair_tv_tendsto_zero` (Lemma 5.5), and one-step total variation contraction
  `blStep_tvDist_tendsto_zero` / `exists_blStep_tvDist_le` (Equation (5.1)).
- `Papers/arxiv_2203_08647/UpperBoundAndCutoff.lean`: Finite-horizon hitting-time composition and
  upper bound `blTvDist_le_of_ge_cutoff_add_window` / `blMixingTime_le_cutoff_add_window`
  (Theorem 5.6), two-sided mixing-time bounds `blMixingTime_bounds` (Theorem 1.2 / Equation
  (1.12)), and cutoff/window theorems `hasCutoff_blTvDist`,
  `tendsto_blMixingTime_div_cutoffTime`, `tendsto_blMixingTime_div_one_sub` (Equation (1.6)),
  and `blWindowScale_isCutoffWindow`.
- `Papers/arxiv_2203_08647/Errata.lean` and `## Formalization Notes`: Compiling
  counterexamples (`not_as_id2_printed`, `not_as_id3_printed`, `not_statLemma_printed`) and
  documentation of the two minor typographical discrepancies in the preprint.
