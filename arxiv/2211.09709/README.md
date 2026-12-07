# Toy Model of Particle Scattering Theory (`arXiv:2211.09709v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kyeong Min Kim**, *"Toy model of particle scattering theory"*,
`arXiv:2211.09709v1` (`math.GM`, 2022).

## Scope

Every mathematical definition, intermediate lemma, derivation, benchmark example, Figure 1
characterization, and main result of `arXiv:2211.09709v1` (Sections 1–7) is formalized in
`namespace Papers.arxiv_2211_09709` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero
unproved conjecture hypotheses. Seven typographical or algebraic discrepancies in the compiled
preprint are documented with compiling counterexamples and repaired statements in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2211_09709/Model.lean` | Sections 1–2, 7 | Pairwise survival probabilities (`surviveProbA`, `surviveProbB`), expected momentum conservation (`expectedMomentumAfter_eq`), discrete collision `PMF` (`scatteringOutcomePMF`), `scatteringWinProb`, arbitrary collision-schedule & permutation invariance (`scatteringWinProbAt_eq`, `scatteringWinProb_perm`), 1D kinematic configuration invariance (`kinematicWinProb_eq_scatteringWinProb`, `kinematicWinProb_pos_invariant`), elementary formulas (`1`-vs-`1`, `1`-vs-`n`, `m`-vs-`1`, `2`-vs-`2`), `(30, 20)` vs `(15, 36)` benchmark (`270 / 539`), and repaired recurrence. |
| `Papers/arxiv_2211_09709/Hypercube.lean` | Section 3 | Unit-hypercube winning region `hypercubeWinRegion` (`∏ x_i^{a_i} < ∏ y_j^{b_j}`), Lebesgue measure `hypercubeWinVolume`, Lemma 3.1 square change-of-variables formula (`lemma_3_1_square_volume`), hypercube recurrence (`hypercubeWinVolume_rec`), boundary values, and permutation invariance (`hypercubeWinVolume_perm`). |
| `Papers/arxiv_2211_09709/FourierTransform.lean` | Sections 3, 4.1 | Inductive equality `scatteringWinProb_ofFn_eq_hypercubeWinVolume` (Eq. 3.7), logarithmic and rescaled integral changes of variables (`hypercubeWinVolume_eq_expWinIntegral`, `expWinIntegral_eq_rescaledExpWinIntegral`), physics Fourier transform `fourierTransform`, and the $n$-fold convolution theorem `fourierTransform_iteratedConv` (Eqs. 4.2–4.3). |
| `Papers/arxiv_2211_09709/FourierRegularized.lean` | Section 4.1 | Piecewise kernels `piecewisePosExp`, `piecewiseNegExp`, `heavisideNeg`, and `heavisideNegReg`, $L^1$ integrability and Fourier transforms, $(m + n + 1)$-fold convolution identity `rescaledExpWinIntegral_eq_iteratedConv` (Eq. 4.9), and regularized inverse Fourier integral `regularizedConv_eq_realIntegral` (Eq. 4.14). |
| `Papers/arxiv_2211_09709/FourierContour.lean` | Section 4.1 | Rectangular contour closure `regularizedConv_eq_rectBoundary` (Eq. 4.15), $\epsilon \to 0^+$ limit, residue-sum identities (`scatteringWinProb_eq_neg_sum_residueT`, `scatteringWinProb_eq_neg_sum_residueW`), and general contour-cycle and circle representations (`scatteringWinProb_eq_cycleIntegralT`, `scatteringWinProb_eq_contourIntegralT`, `scatteringWinProb_eq_contourIntegralW`, Eqs. 4.16–4.18). |
| `Papers/arxiv_2211_09709/ContourDirect.lean` | Section 4.2 | Lemma 4.2.1 full-plane contour vanishing (`lemma_4_2_1_circleIntegral_eq_zero`, `lemma_4_2_1_cycleIntegral_eq_zero`), partial-fraction recurrence (`contourIntegralT_rec`), Lemma 4.2.2 sum of $S$- and $T$-contours (`lemma_4_2_2_sum_a_b_contours_eq_one`), direct inductive proof (`contourIntegralT_eq_scatteringWinProb`), and reflection symmetry (`contourIntegralT_b_poles_eq_swap`, `scatteringWinProb_add_swap_via_contours`). |
| `Papers/arxiv_2211_09709/ResidueApplications.lean` | Sections 5.1–5.2 | Simple-pole residue evaluation for distinct $A$-speeds (`scatteringWinProb_distinct`), repaired unified signed-speed product (`scatteringWinProb_distinct_unified`), Cauchy higher-derivative and binomial-sum formulas for uniform speed groups (`twoSpeedWinProb_eq_sum_choose`, `sameSpeedWinProb_eq_sum_choose`), and semicircular contour limit (`tendsto_semicircle_sameSpeed_diag`). |
| `Papers/arxiv_2211_09709/MatchingBeating.lean` | Section 5.3, Fig. 1 | `ParticlesMatched` and `ParticlesBeat`, single-particle vs two-particle locus curve `matchingCurveY` (`(1 + x)⁻¹ * (1 + y)⁻¹ = 1 / 2`) from Figure 1 (`beating.pdf`), and explicit intransitivity theorems (`not_transitive_particlesMatched`, `beating_cycle_paper_triple`, `not_transitive_particlesBeat`). |
| `Papers/arxiv_2211_09709/PerturbationApprox.lean` | Section 6.1 | Multiplicity-expanded speed lists (`multiplicitySpeedList`), contour representations (`multiplicityContourIntegralT`, `multiplicityContourIntegralW`), linear speed perturbations (`perturbedSpeedA`, `perturbedSpeedB`), distinct-speed approximation (`perturbedWinProb_eq_distinct`), and $\epsilon \to 0$ convergence (`tendsto_perturbedWinProb`, `tendsto_perturbedContourIntegralW`). |
| `Papers/arxiv_2211_09709/LimitSolution.lean` | Section 6.2.1 | Signed-multiplicity combinatorics (`combinedSignedMult`, `signedMultRange`, `HSet`), exact $\epsilon \to 0^+$ limit formula `limitSolutionRHS` (Eq. 6.3), main theorem `limitSolution_eq_scatteringWinProb`, and specialization `limitSolutionRHS_of_distinct` to Eq. (5.3). |
| `Papers/arxiv_2211_09709/ParamDerivSolution.lean` | Section 6.2.2 | Iterated partial-derivative operators (`partialIteratedDeriv`, `multiIteratedDeriv`), simple-pole kernel `kernelPhi`, residue evaluation `contourIntegral_kernelPhi_eq_multiplicityKernelSum`, and exact parameter-differentiation theorem `scatteringWinProb_eq_paramDeriv` (repaired Eq. 6.4). |

## Source & Attribution

- **Title**: *Toy model of particle scattering theory*
- **Author(s)**: Kyeong Min Kim
- **Copyright**: Copyright © 2022 Kyeong Min Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09709 (`arXiv:2211.09709v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source paper: Kyeong Min Kim, *"Toy model of particle scattering theory"*, `arXiv:2211.09709v1`
(`math.GM`, 2022), compiled from `toymodel.tex`.

All items below concern mathematical discrepancies in compiled formulas or statements of
`arXiv:2211.09709v1` under the paper's standing assumptions (positive particle speeds and positive
particle counts). Each item is accompanied by a compiling counterexample theorem on positive-speed
configurations and the corresponding repaired statement proved under standard Lean axioms in
`namespace Papers.arxiv_2211_09709`.

1. **Section 2 (`toymodel.tex`, lines 90–92) — Exponent in the `1`-vs-`n` formula**:
   For $m = 1$ type-$A$ particle of speed $a_1 > 0$ colliding with $n$ type-$B$ particles of
   speeds $b_1, \dots, b_n > 0$, the displayed equation prints numerator ${a_1}^2$ instead of
   ${a_1}^n$ (and repeats $B_1$ in each factor on line 90):
   $$P(\text{A wins}) = \frac{{a_1}^2}{(a_1 + b_1)(a_1 + b_2)\dotsb(a_1 + b_n)}.$$
   For $n = 3$ with $a_1 = 2$ and $(b_1, b_2, b_3) = (1, 1, 1)$, the printed expression equals
   $4 / 27$, whereas the true survival probability is $2^3 / 3^3 = 8 / 27$ (consistent with
   Section 3, line 256 and Section 4.2, line 490).
   - Counterexample: `Papers.arxiv_2211_09709.erratum_one_left_sq_counterexample` (`Model.lean`).
   - Repaired theorem: `Papers.arxiv_2211_09709.scatteringWinProb_one_left` (`Model.lean`).

2. **Section 2 (`toymodel.tex`, lines 99–102) — Missing term in the `2`-vs-`2` numerator**:
   In the expanded $m = n = 2$ win probability, the displayed numerator contains 7 terms and omits
   $a_1 {a_2}^2 b_2$ (breaking symmetry between $a_1$ and $a_2$, alongside swapped $B_1$/$B_2$
   labels in lines 99–100). On the paper's benchmark $(a_1, a_2) = (30, 20)$ and
   $(b_1, b_2) = (15, 36)$ (line 106), the 7-term formula evaluates to $230 / 539 < 1 / 2$,
   whereas the full 8-term numerator gives $270 / 539 > 1 / 2$ as reported on line 106.
   - Counterexample: `Papers.arxiv_2211_09709.erratum_two_two_seven_terms_counterexample`
     (`Model.lean`).
   - Repaired theorems: `Papers.arxiv_2211_09709.scatteringWinProb_two_two` and
     `Papers.arxiv_2211_09709.scatteringWinProb_example_30_20_15_36` (`Model.lean`).

3. **Section 2, Eq. (2.1) (`toymodel.tex`, lines 134–135) — Swapped recursive terms and index**:
   Conditioning on the first collision between $A_1$ and $B_1$ (lines 108–129), Eq. (2.1) writes
   prefactors $a_m / (a_m + b_1)$ and $b_1 / (a_m + b_1)$ (instead of $a_1$) and swaps the two
   post-collision particle counts, pairing $A_1$ annihilating $B_1$ with $(m - 1 \text{ vs } n)$
   and $B_1$ annihilating $A_1$ with $(m \text{ vs } n - 1)$. For $m = n = 2$ with speeds
   $(a_1, a_2) = (2, 1)$ and $(b_1, b_2) = (1, 3)$ ($m - 1 = n - 1 = 1 \ge 1$ and $a_2 \neq a_1$),
   $P(\text{A wins}) = 49 / 120$, whereas the printed right-hand side evaluates to $27 / 80$ (and
   replacing $a_m$ by $a_1$ while keeping the swapped continuations evaluates to $4 / 15$).
   - Counterexample: `Papers.arxiv_2211_09709.erratum_rec_swapped_counterexample` (`Model.lean`).
   - Repaired theorem: `Papers.arxiv_2211_09709.scatteringWinProb_rec_repaired` (`Model.lean`,
     matching Eq. 3.6).

4. **Section 5.1, Eq. (5.3) (`toymodel.tex`, line 538) — Swapped sum and product upper bounds**:
   Setting $a_{m+r} = -b_r$, the second line of Eq. (5.3) writes
   $\sum_{i=1}^{m+n} \prod_{k=1, k \neq i}^{m} \frac{a_i}{a_i - a_k}$ instead of summing over
   $1 \le i \le m$ and taking the product over $1 \le k \le m + n$ ($k \neq i$). For $m = n = 1$
   with $a_1 = 2$ and $b_1 = 1$ ($a_2 = -1$), $P(\text{A wins}) = 2 / 3$, whereas summing over
   $1 \le i \le m + n$ gives $4 / 3$ (when the product runs to $m$) or $1$ (when the product runs
   to $m + n$).
   - Counterexample: `Papers.arxiv_2211_09709.erratum_distinct_unified_counterexample`
     (`ResidueApplications.lean`).
   - Repaired theorem: `Papers.arxiv_2211_09709.scatteringWinProb_distinct_unified`
     (`ResidueApplications.lean`).

5. **Section 5.2.1 (`toymodel.tex`, line 568) — Omitted Jacobian on the semicircular contour**:
   Parametrizing the clockwise upper semicircle $t(\theta) = r e^{i\theta}$ from $\theta = \pi$
   to $\theta = 0$ in $-\frac{1}{2\pi i} \oint_S \frac{1}{t} (\frac{1}{1 + t^2})^n dt$, the
   displayed limit omits the Jacobian factor $dt = i r e^{i\theta} d\theta$:
   $$\lim_{r \to 0} -\frac{1}{2\pi i} \int_{\pi}^{0} \frac{d\theta}{r e^{i\theta} (1 + r^2 e^{2i\theta})^n} = \frac{1}{2}.$$
   Without $i r e^{i\theta}$, multiplying the printed integral by $r$ converges to $-1 / \pi$ as
   $r \to 0^+$, so the printed expression diverges like $-1 / (\pi r)$ and has no finite complex
   limit.
   - Counterexample: `Papers.arxiv_2211_09709.erratum_semicircle_missing_jacobian_counterexample`
     (`ResidueApplications.lean`).
   - Repaired theorem: `Papers.arxiv_2211_09709.tendsto_semicircle_sameSpeed_diag`
     (`ResidueApplications.lean`).

6. **Section 5.3 (`toymodel.tex`, line 593) — Typographical target in beating intransitivity**:
   Stating that beating on average is not transitive, the prose writes *"on average $P$ beats $Q$,
   $Q$ beats $R$, but $R$ beats $Q$"* instead of *"but $R$ beats $P$"*. For nonempty positive-speed
   groups, $P(Q \text{ wins vs } R) + P(R \text{ wins vs } Q) = 1$, so $Q$ beating $R$ and $R$
   beating $Q$ cannot hold simultaneously, whereas the paper's triple $P = (0.9, 0.0526317)$,
   $Q = (1)$, $R = (0.414213, 0.414212)$ satisfies $P$ beats $Q$, $Q$ beats $R$, and $R$ beats $P$.
   - Counterexample: `Papers.arxiv_2211_09709.erratum_beating_prose_not_R_beats_Q`
     (`MatchingBeating.lean`).
   - Repaired theorems: `Papers.arxiv_2211_09709.beating_cycle_paper_triple` and
     `Papers.arxiv_2211_09709.not_transitive_particlesBeat` (`MatchingBeating.lean`).

7. **Section 6.2.2, Eq. (6.4) (`toymodel.tex`, line 676) — Missing multiplicity exponent $y_j$**:
   Evaluating the simple-pole residue of
   $\Phi(t) = t^{m - 1 - \sum x_i} \prod_{i=1}^m \frac{1}{1 - a_i t} \prod_{j=1}^n \frac{1}{(1 + b_j t)^{y_j}}$
   at $t = 1 / a_i$, line 5 of Eq. (6.4) prints $\prod_{j=1}^n \frac{a_i}{a_i + b_j}$ instead of
   $\prod_{j=1}^n \left(\frac{a_i}{a_i + b_j}\right)^{y_j}$ (in addition to omitting subscripts on
   $\partial a^{x_l - 1}$). For $m = n = 1$ with speeds $a_1 = b_1 = 1$ and multiplicities
   $x_1 = y_1 = 2$, $P(\text{A wins}) = 1 / 2$, whereas omitting the exponent $y_1 = 2$ yields
   $3 / 4$.
   - Counterexample: `Papers.arxiv_2211_09709.erratum_eq_6_4_missing_y_pow_counterexample`
     (`ParamDerivSolution.lean`).
   - Repaired theorem: `Papers.arxiv_2211_09709.scatteringWinProb_eq_paramDeriv`
     (`ParamDerivSolution.lean`).
