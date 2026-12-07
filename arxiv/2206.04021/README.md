# Arithmetic Functions and Fixed Points of Powers of Permutations

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Melvyn B. Nathanson
- **Title**: *Arithmetic functions and fixed points of powers of permutations*
- **Publication**: *Archiv der Mathematik* 120 (2023), 565–575 (`DOI: 10.1007/s00013-023-01855-0`)
- **arXiv Identifier**: `arXiv:2206.04021v5` (staged from `main.tex`, header date March 6, 2023; arXiv updated 2023-03-07)

## Source & Attribution

- **Title**: *Arithmetic functions and fixed points of powers of permutations*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04021v5 (`arXiv:2206.04021v5`, updated 2023-03-07); DOI: https://doi.org/10.1007/s00013-023-01855-0; *Archiv der Mathematik* 120 (2023), 565–575
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

- **Compiled TeX coverage**: Covers all formalizable definitions, lemmas, theorems, examples, and prose characterizations in the compiled text of `main.tex` (`lines 183–890`, ending strictly at `\end{document}`). Uncompiled draft text following `\end{document}` (`lines 891–2417`) is excluded.
- **Namespace isolation**: Every paper-specific declaration in `Papers/arxiv_2206_04021/` lives strictly inside `namespace Papers.arxiv_2206_04021`, built over reusable `Equiv.Perm` carriers and theorems in `PaperLib.GroupTheory.Perm.CycleCount.{Basic,Conjugacy,FixedPoint}`.
- **Statement refinements**: Four statements in the compiled manuscript omit necessary hypotheses or contain indexing/multiplicity discrepancies (nonvanishing in Section 2, termination index $r - 1$ vs. $r$ in Section 3, countably infinite carrier and $C_\sigma(\ell_j) = q_j$ in the non-terminating branch of Section 3, and `HasFiniteMultiplicity` in the periodicity converse of Section 4). Each is documented below under `## Formalization Notes` with a Lean counterexample and repaired counterpart in [`Errata.lean`](Papers/arxiv_2206_04021/Errata.lean).

## Module Map

| Module | Mathematical Role |
| :--- | :--- |
| [`PaperLib.GroupTheory.Perm.CycleCount.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/CycleCount/Basic.lean) | Reusable cycle counting (`cycleEncard`, `cardinalCycleCount`), fixed-point counts (`fixedPointEncard`, `zpowFixedPointEncard`), disjoint unions, finite/infinite parts, and finiteness/finite-order characterizations |
| [`PaperLib.GroupTheory.Perm.CycleCount.Conjugacy`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/CycleCount/Conjugacy.lean) | Conjugacy classification by cycle counts and canonical permutation realization on `Fin n` and `ℕ+` |
| [`PaperLib.GroupTheory.Perm.CycleCount.FixedPoint`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/CycleCount/FixedPoint.lean) | Divisor-sum and Möbius inversion formulas, arithmetic-function realization, cycle-length deletion (`omitCycleLength`), and fixed-point periodicity |
| [`Papers.arxiv_2206_04021.ConcreteCycles`](Papers/arxiv_2206_04021/ConcreteCycles.lean) | Concrete finite and infinite cycles on `ℕ+` (`natFinCycle`, `natInfCycleSeq`, `natInfCycle`) and invariant-orbit API |
| [`Papers.arxiv_2206_04021.Sigmas`](Papers/arxiv_2206_04021/Sigmas.lean) | Triangular block decomposition (`triangularNumber`, `triBlockIndex`, `triBlockOffset`) and Nathanson's test permutations `nathansonSigma0`–`nathansonSigma4` |
| [`Papers.arxiv_2206_04021.PeelingDefs`](Papers/arxiv_2206_04021/PeelingDefs.lean) | Section 3 peeling definitions (`algoActive`, `algoEll`, `algoPeelReady`, `algoMult`, `algoStep`, `algoSeq`) and single-step API |
| [`Papers.arxiv_2206_04021.Examples`](Papers/arxiv_2206_04021/Examples.lean) | Section 1 global finiteness, conjugacy, and finite-order characterizations, cycle counts and fixed-point counts of $\Gamma_{3,3}$ and $\sigma_0$–$\sigma_4$, $(7,9)$ in $\sigma_0^2$, pairwise non-conjugacy, and Section 2 sum-of-divisors identities |
| [`Papers.arxiv_2206_04021.Inversion`](Papers/arxiv_2206_04021/Inversion.lean) | Section 2 disjoint-union addition formulas (`Lemma 1`), partition into finite and infinite parts (`Theorem 1`), divisor-sum and Möbius inversion formulas (`Theorem 2`), conjugacy determination (`countable` and finite folklore), and repaired characterization (`Theorem 3`) |
| [`Papers.arxiv_2206_04021.AlgorithmInvariants`](Papers/arxiv_2206_04021/AlgorithmInvariants.lean) | Section 3 peeling observations, bridge to `Equiv.Perm.omitCycleLength`, strict monotonicity, and telescoping invariants |
| [`Papers.arxiv_2206_04021.Algorithm`](Papers/arxiv_2206_04021/Algorithm.lean) | Section 3 non-realizability on `-1`, repaired finite termination (`Fin ((r : ℕ) - 1)`), repaired infinite continuation on `ℕ+`, full realizability iff, and evaluation on `ArithmeticFunction.sigma 1` |
| [`Papers.arxiv_2206_04021.Periodic`](Papers/arxiv_2206_04021/Periodic.lean) | Section 4 periodicity for finite-order, finite-set, and cycle-bounded permutations, periodicity-boundedness equivalence under `HasFiniteMultiplicity` (`Theorem 4`), and non-periodicity of `nathansonSigma0` |
| [`Papers.arxiv_2206_04021.Errata`](Papers/arxiv_2206_04021/Errata.lean) | Formal Lean counterexamples and repaired contrasts for the four compiled-source statement refinements |
| [`Papers.arxiv_2206_04021`](Papers/arxiv_2206_04021/) | Root umbrella module re-exporting all formalization submodules |

## Key Formalized Results

All paper-specific declarations below are in `namespace Papers.arxiv_2206_04021`:

- **Section 1 (Characterizations & Concrete Examples)**:
  - `isConj_iff_cycleEncard_eq_countable`, `isConj_iff_cardinalCycleCount_eq_general`, `finite_iff_forall_perm_properties`, `isOfFinOrder_iff_isFiniteType_and_bounded`, `exists_unique_isFiniteType_of_nonzero_cycleCount`.
  - `isFixedPt_iff_minimalPeriod_eq_one`, `forall_fixed_iff_eq_one`, `fixedPointEncard_cycleAtom_some`, `fixedPointEncard_natFinCycle_block`, `fixedPointEncard_mul_le`, `fixedPointEncard_eq_top_iff_dvd`, `hasFiniteMultiplicity_iff_fixedPointEncard_lt_top`, `fixedPointEncard_eq_zero_forall_iff_infiniteType`, `exists_fixedPointEncard_ne_zero_iff_exists_finite_cycle`.
  - `natInfCycle_three_three_values`, `triangularNumber_eq_sum_Icc`, `sigma0_sq_seven_nine`, pairwise `not_isConj_sigma*`, `exists_not_isConj_fixedPointEncard_eq_pnat`.
- **Section 2 (Addition, Finite/Infinite Parts, Inversion & Characterization)**:
  - `disjointUnion_fixedPointEncard`, `partition_fixedPointEncard_eq_tsum` (Lemma 1).
  - `partition_finitePart_infinitePart`, `cycleEncard_finitePart_eq` (Theorem 1).
  - `fixedPointEncard_eq_sum_divisors_general`, `int_mul_cycleNatCount_eq_sum_moebius`, `cycleNatCount_eq_rat_sum_moebius`, `isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult`, `isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult_left`, `finite_isConj_iff_fixedPointEncard_eq`, `moebiusCycleSum_divisorSum_eq` (Theorem 2).
  - `arithFunction_fixedPoint_characterization`, `arithFunction_fixedPoint_fin_or_pnat_iff`, `not_realizable_zero_arithFunction` (Theorem 3, Section 2 characterization).
- **Section 3 (Peeling Algorithm)**:
  - `shortest_cycle_peeling_summary`, `algoStep_fixedPointNatCount_eq_omitCycleLength`.
  - `algoSeq_strictMono_ell`, `algoSeq_telescope`, `not_realizable_of_algoSeq_eq_neg_one`.
  - `algoSeq_finite_termination`, `exists_algoSeq_eq_zero_of_finite`, `algoSeq_infinite_continuation`, `algoSeq_never_neg_one_iff_realizable`.
  - `algoSeq_sigma_one_eq`, `algoSeq_sigma_one_ne_zero_ne_neg_one`, `nathansonSigma0_fixedPointEncard`.
- **Section 4 (Periodicity)**:
  - `zpowFixedPointEncard_periodic_of_isOfFinOrder`, `fixedPointEncard_periodic_of_isOfFinOrder`, `fixedPointEncard_periodic_of_finite` (Equation (4), Section 4).
  - `fixedPointEncard_periodic_lcm_of_isCycleBounded`, `fixedPointEncard_periodic_of_isCycleBounded_general`, `periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`, `not_periodic_fixedPointEncard_sigma0` (Theorem 4).

## Formalization Notes

Four compiled statements in `main.tex` (`arXiv:2206.04021v5`, compiled lines 183–890) require minor hypothesis or indexing refinements relative to the manuscript's standing assumptions (in addition to two minor variable-name slips: `main.tex:606` writes $s(k)$ for $s(\ell)$ in the $\sigma_0$ example, and `main.tex:729` writes $f(\ell_j) = q_j \ell_j$ for $f_j(\ell_j) = q_j \ell_j$ in the peeling step). Each note below pairs the source location with a formal Lean counterexample under standard Lean axioms (`Errata.lean`) and the sharp repaired theorem proved together with all downstream results:

1. **Nonvanishing condition in the Section 2 arithmetic-function characterization (Theorem 3, `main.tex:622–634`, standing nonempty-carrier convention at `main.tex:203`)**:
   - The compiled theorem states that an arithmetic function $f : \mathbb{N}_+ \to \mathbb{N}_0$ is the fixed-point counting function of a permutation of finite type and finite multiplicity if and only if $\sum_{k \mid \ell} \mu(\ell/k) f(k) \ge 0$ and $\sum_{k \mid \ell} \mu(\ell/k) f(k) \equiv 0 \pmod{\ell}$ for every $\ell \in \mathbb{N}_+$. Under the standing assumption that $X$ is nonempty (`main.tex:203`), any finite-type permutation has at least one finite cycle of length $\ell \ge 1$, giving $F_X(\sigma^\ell) \ge \ell > 0$, so $f \equiv 0$ satisfies both Möbius conditions identically yet has no nonempty finite-type realization.
   - **Counterexample**: [`Papers.arxiv_2206_04021.erratum_theorem3_zero_counterexample`](Papers/arxiv_2206_04021/Errata.lean) (and [`Papers.arxiv_2206_04021.not_realizable_zero_arithFunction`](Papers/arxiv_2206_04021/Inversion.lean)).
   - **Repaired theorem**: [`Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization`](Papers/arxiv_2206_04021/Inversion.lean) and [`Papers.arxiv_2206_04021.arithFunction_fixedPoint_fin_or_pnat_iff`](Papers/arxiv_2206_04021/Inversion.lean) add the necessary and sufficient nonvanishing condition `∃ k₀ : ℕ+, 0 < f k₀`, contrasted in [`Papers.arxiv_2206_04021.erratum_theorem3_repaired_contrast`](Papers/arxiv_2206_04021/Errata.lean).

2. **Upper index in Section 3 finite termination (`main.tex:761–769`, standing assumption $f = f_1 \neq 0$ at `main.tex:706`)**:
   - The compiled text indexes the finite-termination sequences $(\ell_j)$ and $(q_j)$ over $1 \le j \le r$, where $r$ is the smallest positive integer with $f_r \equiv 0$. Because $f_1 = f \neq 0$, we have $r \ge 2$, and only steps $1 \le j \le r - 1$ peel cycles; $f_r \equiv 0$ produces no pair $(\ell_r, q_r)$. For example, $f \equiv 1$ terminates at $r = 2$ and is realized by a single $1$-cycle on a $1$-element set.
   - **Counterexample**: [`Papers.arxiv_2206_04021.erratum_algo_finite_termination_index_counterexample`](Papers/arxiv_2206_04021/Errata.lean).
   - **Repaired theorem**: [`Papers.arxiv_2206_04021.algoSeq_finite_termination`](Papers/arxiv_2206_04021/Algorithm.lean) indexes over `Fin ((r : ℕ) - 1)` (proving `2 ≤ r`), verified on $f \equiv 1$ in [`Papers.arxiv_2206_04021.erratum_algo_finite_termination_repaired_const_one`](Papers/arxiv_2206_04021/Errata.lean).

3. **Carrier finiteness and cycle multiplicity in the Section 3 non-terminating branch (`main.tex:771–784`)**:
   - When $f_j$ is neither identically $0$ nor identically $-1$ for any $j \in \mathbb{N}_+$, `main.tex:777` states that $\sigma$ acts on a nonempty finite set $X$ (whereas strictly increasing $(\ell_j)_{j=1}^\infty$ with $q_j \ge 1$ requires a countably infinite carrier), and `main.tex:779` writes $C_\sigma(\ell_j) = q_j \ell_j$ instead of $C_\sigma(\ell_j) = q_j$ (the number of cycles of length $\ell_j$, rather than the number of elements in those cycles).
   - **Counterexamples** (via the sum-of-divisors function $s(m) = \sum_{d \mid m} d$): [`Papers.arxiv_2206_04021.erratum_algo_infinite_not_finite_counterexample`](Papers/arxiv_2206_04021/Errata.lean) and [`Papers.arxiv_2206_04021.erratum_algo_infinite_cycleCount_counterexample`](Papers/arxiv_2206_04021/Errata.lean).
   - **Repaired theorem**: [`Papers.arxiv_2206_04021.algoSeq_infinite_continuation`](Papers/arxiv_2206_04021/Algorithm.lean) constructs a finite-type, finite-multiplicity permutation on `ℕ+` with $C_\sigma(\ell_j) = q_j$, witnessed on $s$ by `Papers.arxiv_2206_04021.nathansonSigma0` in [`Papers.arxiv_2206_04021.erratum_algo_infinite_repaired_sigma_one`](Papers/arxiv_2206_04021/Errata.lean).

4. **Finite-multiplicity hypothesis in the Section 4 periodicity converse (Theorem 4, `main.tex:806–810, 835–859`)**:
   - While bounded cycle lengths unconditionally imply periodicity of $F_X(\sigma^k)$, the converse argument (`main.tex:835–859`) relies on $\sum_{j=1}^r \ell_{i_j} \to \infty$ contradicting periodicity, which can fail in $\mathbb{N}_0 \cup \{\infty\}$ when some cycle length has infinite multiplicity (e.g., $C_\sigma(1) = \infty$ or $C_\sigma(2) = \infty$).
   - **Counterexamples**: [`Papers.arxiv_2206_04021.erratum_theorem4_const_top_counterexample`](Papers/arxiv_2206_04021/Errata.lean) (unbounded, constantly $\infty$, $1$-periodic) and [`Papers.arxiv_2206_04021.erratum_theorem4_period_two_counterexample`](Papers/arxiv_2206_04021/Errata.lean) (unbounded, $0$ on odd $k$ and $\infty$ on even $k$, strictly $2$-periodic).
   - **Repaired theorem**: [`Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`](Papers/arxiv_2206_04021/Periodic.lean) adds `σ.HasFiniteMultiplicity`, while [`Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isCycleBounded_general`](Papers/arxiv_2206_04021/Periodic.lean) records the unconditional forward direction and [`Papers.arxiv_2206_04021.erratum_theorem4_repaired_contrast`](Papers/arxiv_2206_04021/Errata.lean) contrasts both with `Papers.arxiv_2206_04021.nathansonSigma0`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2206_04021
```
