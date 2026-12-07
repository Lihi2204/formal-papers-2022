# Limit Theorems for Patterns in Ranked Tree-Child Networks (`arXiv:2204.07676v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Fuchs, Hexuan Liu, and Tsan-Cheng Yu, *Limit theorems for patterns in ranked tree‐child networks* (`arXiv:2204.07676v1`, DOI `10.1002/rsa.21177`, *Random Structures & Algorithms*).

## Source & Attribution

- **Title**: *Limit theorems for patterns in ranked tree‐child networks*
- **Author(s)**: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu
- **Copyright**: Copyright © 2023 Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07676 (`arXiv:2204.07676v1`); DOI: https://doi.org/10.1002/rsa.21177; Random Structures & Algorithms
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** **Conjecture 1** (`PhylogeneticTree.FringePatternLimitConjecture` in `PaperLib/Combinatorics/PhylogeneticTree/FringePattern.lean`) for arbitrary fringe patterns of general height is passed explicitly as a `Prop` hypothesis in `Papers.arxiv_2204_07676.conjectureCase_of_conjecture1` and `Papers.arxiv_2204_07676.conjecture1_implies_verified_patterns`.

## Scope

- **Target source pinned**: `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`).
- **Mathematical scope**: Every definition, enumeration, Markov-chain and expectation recurrence, exact closed-form mean, asymptotic moment-pumping theorem, and distributional limit law of `arXiv:2204.07676v1` is formalized on the canonical uniform ranked tree-child network probability spaces `(RankedTreeChildNetwork n, rtcMeasure n)` via graph-theoretic occurrence counts `RankedTreeChildNetwork.fringeOccurrenceCount`:
  - **Height-1 patterns**: Bienvenu–Lambert–Steel cherry Poisson limit (`Poisson(1/4)`), trident WLLN (`T_n / n → 1/7` in probability), **Theorem 1** (trident CLT with variance `(24 / 637) n`), and **Proposition 1** (all trident central moments and raw moments).
  - **Height-2 patterns (`Theorem 2`)**: part `(A)` (`L¹`, in-probability, and distributional convergence to `0` for `(a-i)` and `(a-ii)`), part `(B)` (Poisson limits with parameters `1/8, 1/28, 1/56, 1/14, 1/28` for `(b-i)`–`(b-v)`), and part `(C)` (normal CLTs for `(c-i)` and `(c-ii)`).
  - **Joint, height-3, and open conjecture results**: **Proposition 2** (`L¹` vanishing of the overlapping height-`3` pattern of `(b-i)` and joint `(X_n, C_n)` convergence to `Poisson(1/8) ⊗ Poisson(1/4)`), **Proposition 3** (trivariate Gaussian CLTs for `(c-i)` and `(c-ii)` under the repaired `1 / √n` scaling), marginal CLTs for the overlapping height-`3` patterns `overlapC1Pattern` and `overlapC2Pattern`, and unconditional verification of **Conjecture 1** (`FringePatternLimitConjecture`) across all `14` concrete patterns of heights `1`, `2`, and `3`.
  - **Computer algebra computations**: The paper uses Maple for several polynomial and moment-recurrence expansions (`Lemma 3`, `Lemma 6`, `Lemma 7`, `Lemma 8`, `Lemma 9`, `Proposition 3`); every such algebraic identity is proved directly and completely inside Lean 4 without external computer algebra trust.

## Formalization Notes

During formalization of `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`), two printed statement discrepancies were identified, formally disproved under all standing hypotheses using standard Lean axioms, and repaired so that every downstream theorem holds cleanly:

1. **Lemma 8, Eq. (18) (`pattern-RTCN-sub.tex:603-606`, `arXiv:2204.07676v1`)**:
   - *Printed statement*: For $n \ge 7$,
     $$\tau_n = \frac{2(4290 n^7 - 125730 n^6 + 1509970 n^5 - 9550275 n^4 + 33968326 n^3 - 66128140 n - 24510098) n}{1576575 (n - 1)(n - 2)(n - 3)(n - 4)(n - 5)(n - 6)(n - 7)}.$$
   - *Discrepancy*: At $n = 7$ the denominator factor $(n - 7)$ vanishes, whereas a ranked tree-child network with $7$ leaves can contain an overlapping height-$3$ `(c-i)` pattern and the true expectation on `RankedTreeChildNetwork 7` is $\mathbb{E}[Y_7] = 19 / 1350$. For $n \ge 8$, the numerator omits the quadratic term $-66905671 n^2$ and prints $-66128140 n$ with the opposite sign in place of $+66128140 n$.
   - *Formal disproofs (`Papers/arxiv_2204_07676/ErrataCounterexamples.lean`)*:
     - `Papers.arxiv_2204_07676.printedTau_seven_ne_rtcExpectation`: disproves the printed formula at $n = 7$ (true expectation `19 / 1350`).
     - `Papers.arxiv_2204_07676.printedTau_eight_ne_rtcExpectation`: disproves the printed formula at $n = 8$ (true expectation `278 / 11025`).
     - `Papers.arxiv_2204_07676.printedTau_ge_eight_ne_rtcExpectation`: disproves the printed formula strictly for every $n \ge 8$.
   - *Repaired formalization (`Papers/arxiv_2204_07676/FrequentMeans.lean`)*: `Papers.arxiv_2204_07676.meanOverlapC1_seven` proves $\mathbb{E}[Y_7] = 19 / 1350$, and `Papers.arxiv_2204_07676.meanOverlapC1_eq_closedForm` proves the exact rational closed form for all $n \ge 8$:
     $$\mathbb{E}[Y_n] = \frac{2(4290 n^7 - 125730 n^6 + 1509970 n^5 - 9550275 n^4 + 33968326 n^3 - 66905671 n^2 + 66128140 n - 24510098) n}{1576575 \prod_{j=1}^{7}(n - j)}.$$

2. **Proposition 3 (`pattern-RTCN-sub.tex:753`, `arXiv:2204.07676v1`)**:
   - *Printed statement*:
     $$\frac{1}{n}(Y_n - \mathbb{E}(Y_n),\, X_n - \mathbb{E}(X_n),\, T_n - \mathbb{E}(T_n)) \xrightarrow{d} N(\mathbf{0}, \Sigma).$$
   - *Discrepancy*: The scaling prefactor is printed as $1 / n$ instead of $1 / \sqrt{n}$. Because the second central moments grow linearly in $n$ (as proved on line 764 of `pattern-RTCN-sub.tex`), scaling by $1 / n$ forces weak convergence to the Dirac mass $\delta_{\mathbf{0}}$, which is strictly distinct from the non-degenerate Gaussian $N(\mathbf{0}, \Sigma)$ ($\Sigma_{3,3} = 24 / 637 > 0$).
   - *Formal disproofs (`Papers/arxiv_2204_07676/ErrataCounterexamples.lean`)*:
     - `Papers.arxiv_2204_07676.proposition3_invN_scaling_tendsto_dirac_zero`: proves the $1 / n$-scaled centered vector converges in distribution to `Measure.dirac 0`.
     - `Papers.arxiv_2204_07676.multivariateGaussian_sigmaC1_ne_dirac_zero`: proves `multivariateGaussian 0 sigmaC1 ≠ Measure.dirac 0`.
     - `Papers.arxiv_2204_07676.proposition3_invN_scaling_not_tendsto_gaussian`: disproves weak convergence to `multivariateGaussian 0 sigmaC1` under $1 / n$ scaling.
   - *Repaired formalization (`Papers/arxiv_2204_07676/FrequentCLT.lean`, `Papers/arxiv_2204_07676/LimitTheorems.lean`)*: `Papers.arxiv_2204_07676.tendstoInDistribution_c1_trivariate_forward` and `Papers.arxiv_2204_07676.proposition3_c1_trivariate_clt` prove the trivariate CLT $N(\mathbf{0}, \Sigma)$ with the repaired scaling factor $1 / \sqrt{n}$.

Additionally, four intermediate display typos in proofs and tables of `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`) do not affect the theorem statements and are formalized using the mathematically intended expressions from the surrounding proofs:

- **Proof of Lemma 4, Eq. (7) (`pattern-RTCN-sub.tex:242`)**: prints $\psi_{\kappa+1}$ in place of the initial condition $\phi_{\kappa+1}$ from line 228 (`Papers.arxiv_2204_07676.recurrence_solution_eq`).
- **Table 6 transition probability (`pattern-RTCN-sub.tex:508`)**: prints $20 a n^2$ in place of $20 a / n^2$ in the type-$A$ reticulation row (`Papers.arxiv_2204_07676.sum_step_offDiag_b1Counts`).
- **Proof of Lemma 8 block count (`pattern-RTCN-sub.tex:615`)**: prints $f + e - d$ in place of $f - e + d$ for the number of type-$C$ patterns when $Y_n = d$, $X_n = e$, $T_n = f$ (`Papers.arxiv_2204_07676.cCount_eq_sub_add`).
- **Proof of Proposition 3 Isserlis expansion (`pattern-RTCN-sub.tex:784`)**: prints $(s - 1)\Sigma_{3,2} c_{r-1, s-1, t} + r \Sigma_{3,2} c_{r-2, s, t}$ in place of $s \Sigma_{3,2} c_{r-1, s-1, t} + (r - 1)\Sigma_{3,1} c_{r-2, s, t}$ (`Papers.arxiv_2204_07676.trivariateGaussianMoment_succ_third`, `Papers.arxiv_2204_07676.isserlis_eigen_sigmaC1`).

## Canonical Shared Foundation (`PaperLib`)

Reusable, paper-independent phylogenetic network carriers and probabilistic tools live in `PaperLib/`:

- `PaperLib/Combinatorics/PhylogeneticTree/RankedTreeChild.lean`: directed acyclic graph carriers `PhylogeneticNetwork`, `IsTreeChild`, `IsRankable`, forward construction `ForwardHistory`, orientation-flip group action and quotient `RankedTreeChildNetwork n`, enumeration `card_rankedTreeChildNetwork`, and uniform measures `forwardMeasure` and `rtcMeasure`.
- `PaperLib/Combinatorics/PhylogeneticTree/FringePattern.lean`: rooted fringe pattern type `FringePattern`, `PhylogeneticNetwork.fringeOccurrenceCount`, quotient-invariant `RankedTreeChildNetwork.fringeOccurrenceCount`, recursive `predictedRegime`, and canonical open conjecture `FringePatternLimitConjecture`.
- `PaperLib/Probability/Distributions/{PoissonFactorialLimit,PoissonGaussianLimit}.lean` and `PaperLib/Probability/Moments/Isserlis.lean`: Poisson factorial-moment limit law, Cramér–Wold / moment-pumping helpers, and multivariate Gaussian Isserlis identities.

## Module Map (`Papers/arxiv_2204_07676/`)

All paper-specific declarations reside inside `namespace Papers.arxiv_2204_07676`, exported via `Papers/arxiv_2204_07676.lean`:

- `Asymptotics.lean`: `AsymptoticSim`, `HasCompleteAsymptoticExpansion`, exact recurrence solution `recurrence_solution_eq`, and recurrence asymptotic transfer (`asymptoticSim_of_recurrence`, Lemma 4).
- `MomentLimits.lean`: `NatGe2`, `L¹`/`L²` convergence in probability, `L¹` Slutsky lemma, standard and trivariate Gaussian moments, method-of-moments CLT and Poisson convergence bridges on varying probability spaces.
- `Defs.lean`: forward-history height-`1`, height-`2`, and overlapping height-`3` pattern counters, step-expectation tower formula (`integral_forwardMeasure_step`), and external-lineage survival API.
- `TridentCherry.lean`: Bienvenu–Lambert–Steel trident Markov transition kernel, closed-form mean and second moment (Lemma 2), central-moment recurrence (Lemma 3), Proposition 1, Theorem 1 CLT, trident WLLN, raw-moment asymptotics, and cherry Poisson limit.
- `DegeneratePatterns.lean`: step transitions, mean recurrences (Lemma 5), and `L¹`/probability/distributional vanishing for `(a-i)` and `(a-ii)` (Theorem 2(A)).
- `SporadicPatterns.lean`: joint step partition and lexicographic moment pumping for sporadic patterns `(b-ii)` and `(b-iii)` (`Poisson(1/28)`, `Poisson(1/56)`).
- `SporadicFamilyB45.lean`: joint step partition, Lemma 6 recurrence, and moment pumping for `(b-iv)` and `(b-v)` (`Poisson(1/14)`, `Poisson(1/28)`).
- `OverlappingPoisson.lean`: 5-block transition tables (`Tables 5–6`), Lemma 7 mixed falling-factorial recurrence, Proposition 2 joint `(X_n, C_n)` Poisson limit, overlapping height-`3` `L¹` vanishing, and marginal `(b-i)` `Poisson(1/8)` limit.
- `FrequentPartition.lean`: disjoint `A`/`B`/`C`/`D` lineage block partition (`7a + 5b + 3c + d = n`), `MacroClass` classification, and `deltaABC_eq_sum`.
- `FrequentStepDelta.lean`: step-delta case analysis for all diagonal and off-diagonal block selections in `(c-i)` and `(c-ii)`.
- `FrequentTransitions.lean`: 4-variable polynomial transition kernel over the `28` reachable triples (`Tables 7–9`), `(a, b, c, d) ↔ (Y, X, T, n)` change of variables, and exact mean step sums.
- `FrequentMeans.lean`: exact recurrences, closed-form rational expressions (Lemma 8, repaired Eq. (18)), and complete inverse-power asymptotic expansions for `meanC1`, `meanOverlapC1`, `meanC2`, `meanOverlapC2`.
- `FrequentBuckets.lean`: centered `Quad3` polynomials, `(ΔY, ΔT)`/`ΔT` bucket vanishing cancellations, and `wPoly` low-order tables.
- `FrequentRecurrence.lean`: Lemma 9 shifted-mean trivariate central-moment recurrence in lexicographic order `(s, r, t)`.
- `FrequentTollLimits.lean`: complete asymptotic expansions and leading coefficients for all toll sequences `tollC1` and `tollC2`.
- `FrequentCLT.lean`: covariance matrices `sigmaC1`, `sigmaC2`, Isserlis eigenvalue verification, trivariate moment pumping, Proposition 3 trivariate CLTs (repaired `1 / √n` scaling), and Theorem 2(C) univariate CLTs.
- `PatternOccurrences.lean`, `PatternOccurrences2.lean`, `PatternOccurrences3.lean`, `PatternOccurrences4.lean`, `PatternOccurrences5.lean`, `PatternOccurrences6.lean`, `PatternOccurrences6b.lean`, `PatternOccurrences7.lean`, `PatternOccurrences8.lean`, `PatternOccurrences9.lean`, `PatternOccurrences9b.lean`: explicit graph-theoretic `FringePattern` constructions and exact occurrence bridges identifying `ForwardHistory.toPhylogeneticNetwork.fringeOccurrenceCount` with the paper's forward-history counters for all `14` concrete patterns (`cherryPattern`, `tridentPattern`, `patternA1`, `patternA2`, `patternB1`–`patternB5`, `patternC1`, `patternC2`, `overlapB1Pattern`, `overlapC1Pattern`, `overlapC2Pattern`), plus orientation-flip invariance.
- `LimitTheorems.lean`: equidistribution transfer (`map_rtcMeasure_of_eq_forward`, `integral_rtcMeasure_of_eq_forward`), Markov-chain and moment/expectation bridges (`tridentMarkov_eq_map_rtc`, `integral_rtcMeasure_tridentPattern`, `integral_rtcMeasure_tridentCentralMoment`, `integral_rtcMeasure_patternA1`, `integral_rtcMeasure_mixedB4`, `integral_rtcMeasure_mixedB1`, `integral_rtcMeasure_patternC1`, `integral_rtcMeasure_overlapC1Pattern`, `integral_rtcMeasure_centralC1`), and all headline limit theorems on `(RankedTreeChildNetwork n, rtcMeasure n)` (`bienvenuLambertSteel_cherry_poisson`, `bienvenuLambertSteel_trident_wlln`, `theorem1_trident_clt`, `proposition_tridentCentralMoment_rtc`, `proposition_tridentRawMoment_rtc`, `theorem2_height2_limits`, `proposition2a_overlapB1_l1`, `proposition2b_b1_cherry_joint`, `proposition3_c1_trivariate_clt`, `proposition3_c2_trivariate_clt`, `overlapC1_clt_rtc`, `overlapC2_clt_rtc`, `conjecture1_verified_patterns`, `conjecture1_implies_verified_patterns`).
- `ErrataCounterexamples.lean`: explicit non-vacuity witnesses on `RankedTreeChildNetwork` across all `14` patterns and compiling Lean counterexamples disproving the two printed statement discrepancies in `arXiv:2204.07676v1`.
