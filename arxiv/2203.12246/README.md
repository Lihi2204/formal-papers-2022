# New Distinguishers for Negation-Limited Weak Pseudorandom Functions

Lean 4 (`v4.36.0`) formalization of **arXiv:2203.12246**: *New Distinguishers for Negation-Limited Weak Pseudorandom Functions* by Zhihuai Chen, Siyao Guo, Qian Li, Chengyu Lin, and Xiaoming Sun.

All definitions, algorithms, circuit-complexity bounds, and proofs are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2203_12246`, reusing canonical Boolean-function, De Morgan circuit-synthesis, Hoeffding-inequality, and uniform-learning infrastructure from `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *New Distinguishers for Negation-Limited Weak Pseudorandom Functions*
- **Author(s)**: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu Lin, Xiaoming Sun
- **Copyright**: Copyright © 2022 Zhihuai Chen, Siyao Guo, Qian Li, Chengyu Lin, Xiaoming Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12246 (`arXiv:2203.12246`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [AlternatingNegation.lean](Papers/arxiv_2203_12246/AlternatingNegation.lean) | Alternating number, `k`-alternating & `k`-monotone functions, Markov's theorem (Thm. 2.1), Blais et al. decomposition (Thm. 2.2) |
| [SliceBasis.lean](Papers/arxiv_2203_12246/SliceBasis.lean) | Boolean slice `Slice n r`, shadows, inner product, top sets `TopSet n d`, Filmus basis `χ_B` / `χ_{B̄}` & exact norm formula |
| [SliceFourier.lean](Papers/arxiv_2203_12246/SliceFourier.lean) | Filmus norm & sup-norm bounds, orthogonal basis theorems (Thm. 2.7, Cor. 2.8), Young Fourier weights & Parseval |
| [SliceInfluence.lean](Papers/arxiv_2203_12246/SliceInfluence.lean) | Slice total influence, Laplacian eigendecomposition (Thm. 2.12), O'Donnell–Wimmer shadow-influence inequality (Lem. 2.11) |
| [BasicInequalities.lean](Papers/arxiv_2203_12246/BasicInequalities.lean) | Hoeffding bounds (Thm. 2.13, Cor. 2.14), middle-slice binomial bounds (Prop. 2.15), `(t, d, ε)`-concentration (Def. 3.1, Prop. 3.3, Lem. 3.2) |
| [CircuitArith.lean](Papers/arxiv_2203_12246/CircuitArith.lean) | Constructive De Morgan circuit synthesis for `BitVec` arithmetic, keyed argmin, Hamming-weight test & `χ_{A, B}` flags |
| [SliceEstimator.lean](Papers/arxiv_2203_12246/SliceEstimator.lean) | Fixed-point slice Fourier estimator, Algorithm 1 circuit synthesis & uniform random-function soundness tail bounds |
| [Distinguisher.lean](Papers/arxiv_2203_12246/Distinguisher.lean) | Weak PRF security (Def. 1.1), Proposition 4.1, Theorem 1.3 (`not_weakPRF_kMonotone`), boundary counterexample & witness |
| [SliceRounding.lean](Papers/arxiv_2203_12246/SliceRounding.lean) | Slice `L¹` norm, Claim 5.2 (`randomized_threshold_rounding_le`), discrete threshold rounding & Algorithm 2 circuit synthesis |
| [LookupLearner.lean](Papers/arxiv_2203_12246/LookupLearner.lean) | Exact empirical lookup learner on `4 * 2^n` examples for the small-`n` / high-`k` regime of Theorem 1.4 |
| [WeakLearnerAux.lean](Papers/arxiv_2203_12246/WeakLearnerAux.lean) | Fixed-point no-overflow invariants, slice approximation accuracy, keyed-minimum selection, validation & gate bounds for Algorithm 2 |
| [WeakLearner.lean](Papers/arxiv_2203_12246/WeakLearner.lean) | Weak learnability (Def. 1.2), Proposition 5.1, Theorem 1.4 (`weakLearner_kMonotone`), Conjectures 6.1 & 6.2 & witnesses |

## Claim-by-Claim Mapping

| Paper Item | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1.1 (`def:wprf`) | `paper.tex:149-153` | `IsWeakPRF` | `Distinguisher.lean` | Faithful | Standard | Explicit De Morgan circuit & uniform queries |
| Definition 1.2 (`def:learner`) | `paper.tex:155-159` | `WeaklyLearns` | `WeakLearner.lean` | Faithful | Standard | Built on `UniformLearning.Learns` + De Morgan circuit |
| Theorem 1.3 (`thm:distinguisher`) | `paper.tex:167-172` | `not_weakPRF_kMonotone` | `Distinguisher.lean` | Faithful (sub-linear regime) | Standard | Explicit `k log₂ n ≤ n / 2048` regime; see Formalization Notes |
| Theorem 1.4 (`thm:learner`) | `paper.tex:180-182` | `weakLearner_kMonotone` | `WeakLearner.lean` | Faithful | Standard | Unconditional for all `n ≥ 2`, `k ≥ 1` |
| Theorem 2.1 (Markov) | `paper.tex:220-222` | `markov_theorem` | `AlternatingNegation.lean` | Faithful | Standard | Exact negation complexity `⌈log₂(a(f) + 1)⌉` |
| Theorem 2.2 (Blais et al.) | `paper.tex:228-235` | `blais_kAlternating_iff` | `AlternatingNegation.lean` | Faithful | Standard | Parity-of-monotone characterization |
| Definitions 2.5–2.6 (`TopSet`, `χ_B`) | `paper.tex:259-268` | `TopSet`, `chiBasis`, `chiBasisDual` | `SliceBasis.lean` | Faithful | Standard | Canonical top-set basis and dual basis |
| Theorem 2.7 (`thm:orthogonal_basis`) | `paper.tex:277-284` | `filmus_orthogonal_basis` | `SliceFourier.lean` | Faithful | Standard | Orthogonality, spanning, norm & sup-norm bounds |
| Corollary 2.8 (`cor:dual_basis`) | `paper.tex:286-288` | `filmus_dual_orthogonal_basis` | `SliceFourier.lean` | Faithful | Standard | Dual basis for `r > n / 2` |
| Definitions 2.9–2.10 (Influence & shadows) | `paper.tex:293-303` | `sliceTotalInfluence`, `upperShadow`, `lowerShadow` | `SliceBasis.lean`, `SliceInfluence.lean` | Faithful | Standard | Exact slice influence and Kruskal–Katona shadows |
| Lemma 2.11 (`lem:ow`) | `paper.tex:304-306` | `odonnell_wimmer_shadow_influence` | `SliceInfluence.lean` | Faithful | Standard | O'Donnell–Wimmer shadow-influence inequality |
| Theorem 2.12 (`thm:filmus_influence`) | `paper.tex:308-311` | `filmus_slice_influence_formula`, `filmus_slice_parseval` | `SliceInfluence.lean` | Faithful | Standard | Slice Laplacian eigenvalues & Parseval |
| Theorem 2.13 (`thm:hoeffding`) | `paper.tex:315-318` | `hoeffding_bound` | `BasicInequalities.lean` | Faithful | Standard | Reuses `CslibFrontier` Hoeffding inequality |
| Corollary 2.14 (`cor:hoeffding`) | `paper.tex:320-324` | `hoeffding_iid_samples`, `hoeffding_iid_samples_logb2` | `BasicInequalities.lean` | Faithful | Standard | Sample complexity for bounded i.i.d. averages |
| Proposition 2.15 (`prop:binomial`) | `paper.tex:326-331` | `binomial_middle_slice_lower`, `binomial_middle_slice_upper` | `BasicInequalities.lean` | Faithful | Standard | Explicit two-sided Gaussian middle-slice bounds |
| Definition 3.1 (`def:concentrated`) | `paper.tex:353-357` | `IsConcentrated` | `BasicInequalities.lean` | Faithful | Standard | `(t, d, ε)`-slice Fourier concentration |
| Lemma 3.2 (`lm:main`) | `paper.tex:359-362` | `kMonotone_isConcentrated` | `BasicInequalities.lean` | Faithful | Standard | Slice concentration of `k`-monotone functions |
| Proposition 3.3 (`prop:influence`) | `paper.tex:365-367` | `sum_sliceTotalInfluence_le` | `BasicInequalities.lean` | Faithful | Standard | `∑_r I(f\|_r) ≤ k · n` for `k`-monotone `f` |
| Proposition 4.1 (`prop:distinguisher`) | `paper.tex:415-418` | `distinguisher_concentrated` | `Distinguisher.lean` | Faithful | Standard | Explicit `exp(40((d+1)log₂ n + t²/n))` distinguisher |
| Algorithm 1 (`alg:distinguisher`) | `paper.tex:430-452` | `sliceDistinguisherFn`, `exists_circuit_sliceDistinguisher` | `SliceEstimator.lean` | Faithful | Standard | Fixed-point `BitVec` De Morgan circuit |
| Proposition 5.1 (`prop:learner`) | `paper.tex:487-489` | `weakLearner_concentrated` | `WeakLearner.lean` | Faithful | Standard | Explicit `exp(50((d+1)log₂ n + t²/n))` weak learner |
| Algorithm 2 (`alg:learner`) | `paper.tex:495-539` | `sliceWeakLearner`, `exists_circuit_sliceWeakLearner` | `SliceRounding.lean` | Faithful | Standard | Fixed-point De Morgan circuit with validation argmin |
| Claim 5.2 (`lem:learn`) | `paper.tex:548-559` | `randomized_threshold_rounding_le`, `grid_threshold_rounding_le` | `SliceRounding.lean` | Faithful | Standard | Exact Lebesgue integral & discrete `K`-point grid |
| Conjecture 6.1 (`conj:fourier_spectrum`) | `paper.tex:579-581` | `FourierSpectrumConjecture` | `WeakLearner.lean` | Faithful (`Prop`) | Standard | Open conjecture stated as `Prop` (no axiom) |
| Conjecture 6.2 (`conj:fourier_spectrum2`) | `paper.tex:583-585` | `TwoMonotoneFourierConjecture`, `fourierSpectrumConjecture_implies_twoMonotone` | `WeakLearner.lean` | Faithful (`Prop`) | Standard | Open conjecture stated as `Prop` + implication |

## Formalization Notes

- **Sub-linear regime in Theorem 1.3 (`paper.tex:167-172`, `arXiv:2203.12246`)**: Theorem 1.3 is proved in Section 4 (`paper.tex:409-418`) by instantiating Proposition 4.1 (`d = o(n / log n)`) with $t = (k n^2 \log n)^{1/3}$ and $d = 4 (k^2 n / \log n)^{1/3}$, which requires $k \log n = o(n)$ (and in particular fails when $k \ge n + 1$). Indeed, every Boolean function on $\{0, 1\}^n$ has alternating number at most $n$ and is therefore $(n + 1)$-monotone (`Papers.arxiv_2203_12246.all_boolean_isKMonotone_succ`), so the uniform distribution over all Boolean functions is itself a $k$-monotone function family whenever $k \ge n + 1$, and no distinguisher of any query or circuit complexity can achieve positive distinguishing advantage against it (`Papers.arxiv_2203_12246.uniformRandom_kMonotone_succ_secure`). Accordingly, `Papers.arxiv_2203_12246.not_weakPRF_kMonotone` makes the explicit sub-linear regime hypothesis `(k : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 2048` (matching `d log₂ n ≤ n / 32` in Proposition 4.1), and `Papers.arxiv_2203_12246.witness_not_weakPRF_twoMonotone` exhibits a concrete non-degenerate `2`-monotone family on `n = 65536` bits satisfying all hypotheses simultaneously.
- **Unconditional coverage of Theorem 1.4 (`paper.tex:180-182`)**: Unlike weak-PRF distinguishing, weak learning remains valid for all $k \ge 1$ and $n \ge 2$ because when $4 k \sqrt{n / \log_2 n} > n / (32 \log_2 n)$ (or $n < 1024$), the target budget $\exp(O(k \sqrt{n \log_2 n}))$ dominates $O(n 2^n)$, allowing the empirical lookup learner `Papers.arxiv_2203_12246.lookupLearner` to learn all Boolean functions on $\{0, 1\}^n$. Thus `Papers.arxiv_2203_12246.weakLearner_kMonotone` holds for every `n ≥ 2` and `k ≥ 1`.
- **Open conjectures (`paper.tex:579-585`)**: Conjectures 6.1 and 6.2 are formalized strictly as `Prop` definitions (`FourierSpectrumConjecture`, `TwoMonotoneFourierConjecture`) without introducing any conjecture axioms, along with the implication `fourierSpectrumConjecture_implies_twoMonotone`.
