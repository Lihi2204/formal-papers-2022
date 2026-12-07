# Formalization of *Comments on "Testing Conditional Independence of Discrete Distributions"* (`arXiv:2207.02819v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Comments on "Testing Conditional Independence of Discrete Distributions"*
- **Author(s)**: Ilmun Kim
- **Copyright**: Copyright © 2022 Ilmun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02819 (`arXiv:2207.02819v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes, **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), all definitions, counterexamples, auxiliary moment estimates, main lemmas, and proofs in `main.tex` (`arXiv:2207.02819v1`):

1. **Discrete Conditional Independence Hypotheses & Refutation of Claim 2.2** (`Papers/arxiv_2207_02819/ConditionalIndependenceSet.lean`, `Papers/arxiv_2207_02819/TruncatedPoissonMoments.lean`):
   - Null set $\mathcal{P}_0$ of probability distributions on $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times \mathrm{Fin}\,n$ satisfying $X \perp\!\!\!\perp Y \mid Z$ (`condIndepNullSet`), slice conditional distributions $p_z$ (`sliceCondDist`), marginal-product distributions $q_z$ (`sliceMargProdDist`), and equivalence characterizations (`mem_condIndepNullSet_iff_forall_sliceCondDist_eq`, `mem_condIndepNullSet_iff_pmf`).
   - Total-variation distance gap to $\mathcal{P}_0$ (`condIndepTvGap`), slice total-variation defect $\varepsilon_z = \sup_{A \subseteq [\ell_1] \times [\ell_2]} |p_z(A) - q_z(A)|$ (`sliceTvDefect`, `sliceTvDefect_eq_iSup_set`; `main.tex:171` prints the index set as $A \subseteq [n]$ by a notational slip, whereas $p_z, q_z$ live on $[\ell_1] \times [\ell_2]$), and $\varepsilon$-separated alternative set $\mathcal{P}_1(\varepsilon)$ (`condIndepAltSet`), with an explicit non-null separated witness on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ (`exists_mem_condIndepAltSet_fin_two`).
   - Explicit refutation of the uncorrected Claim 2.2 of Canonne, Diakonikolas, Kane, and Stewart (2018): no absolute constant $C > 0$ satisfies $\mathrm{Var}[X_{a,b}] \le C \, \mathbb{E}[X_{a,b}]$ uniformly over all Poisson rates $\lambda \ge 0$ and caps $a, b \ge 0$ (`not_exists_const_variance_poissonTruncWeight_le_expectation`, `not_exists_const_variance_poissonTruncWeight_hasLaw_le`).

2. **Auxiliary Moment Claims & Variance Symmetrization** (`Papers/arxiv_2207_02819/TruncatedPoissonMoments.lean`):
   - Unconditional proof of Claim 2.1 of Canonne et al. (2018): $\mathrm{Var}[X \mathbf{1}(X \ge 4)] \le 7 \, \mathbb{E}[X \mathbf{1}(X \ge 4)]$ (`variance_poissonTruncId_poissonMeasure_le`, `exists_const_variance_poissonTruncId_le`).
   - Unconditional proof of Claim 2.3 of Canonne et al. (2018): $\mathbb{E}[X_{a,b}] \ge \frac{e^{-16}}{4} \min\{\lambda \sqrt{(\lambda \wedge a)(\lambda \wedge b)}, \lambda^4\}$ proved for all real $a, b \ge 2$ and $\lambda \ge 0$ (`expectation_poissonTruncWeight_ge`, `exists_const_expectation_poissonTruncWeight_ge`), matching both the integer-parameter statement (`main.tex:211`, specialized in `expectation_poissonTruncWeight_natCast_ge`) and the real-parameter application in Section 3.1 (`main.tex:254`).
   - Independent-copy variance symmetrization $2\mathrm{Var}[X_{a,b}] = (\mathrm{I}) + (\mathrm{II}) + (\mathrm{III})$ (`two_mul_variance_poissonTruncWeight_eq_add_terms`), the exact fourth raw Poisson moment (`integral_pow_four_poissonMeasure`), and upper bounds on the boundary cross terms $(\mathrm{II})$ and $(\mathrm{III})$ (`poissonVarTermII_le`, `poissonVarTermIII_le`).

3. **Lemma 1 (Correction of Claim 2.2)** (`Papers/arxiv_2207_02819/PoissonWeightVariance.lean`):
   - Complete nine-region increment analysis for $b \ge a \ge 4$ (`poissonTruncWeight_sub_sq_le_of_four_le`), together with the regimes $2 \le a, b < 4$ and $2 \le a < 4 \le b$ (`poissonTruncWeight_sub_sq_le`), yielding $\mathrm{Var}[X_{a,b}] \lesssim a b \, \mathbb{E}[X_{a,b}]$ for $a, b \ge 2$ (`variance_poissonTruncWeight_le_of_two_le`).
   - Reductions for $0 \le a < 2 \le b$ (`variance_poissonTruncWeight_le_of_lt_two_ge_two`) and $0 \le a, b < 2$ (`variance_poissonTruncWeight_le_of_lt_two_lt_two`), establishing the full corrected bound $\mathrm{Var}[X_{a,b}] \le C \max\{ab, \sqrt{a}b, \sqrt{ab}\} \, \mathbb{E}[X_{a,b}]$ for $b \ge a \ge 0$ (`variance_poissonTruncWeight_poissonMeasure_le`, `variance_poissonTruncWeight_of_hasLaw_le`, `exists_const_variance_poissonTruncWeight_le`, `exists_const_variance_poissonTruncWeight_hasLaw_le`).

4. **Lemma 2 (Lemma 5.3 of Canonne et al., 2018)** (`Papers/arxiv_2207_02819/ConditionalIndependenceTest.lean`):
   - Proof that the Poissonized conditional-independence test statistic $D = \sum_{z \in [n]} \sigma_z \omega_z \varepsilon_z'^2 \mathbf{1}(\sigma_z \ge 4)$ satisfies $\mathrm{Var}[D] \le C \, \mathbb{E}[D]$ for an absolute constant $C > 0$ (`variance_condIndepTestStat_le`, `exists_const_variance_condIndepTestStat_le`), together with a concrete joint non-vacuity instantiation on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ (`exists_condIndepTestStat_witness_fin_two`).
   - Note: Theorem 1.3 of Canonne et al. (2018) (the overarching sample complexity bound cited in Section 1 of the note as motivation) is external context rather than proved in `arXiv:2207.02819v1`; as noted in Section 2 of the paper, Lemma 5.3 is the sole component of Theorem 1.3 affected by Claim 2.2.

## Formalization Notes

- **Section 3.2 scaling identity (`main.tex:458`, `arXiv:2207.02819v1`)**: In the case $0 \le a < 2 \le b$, the proof displays the intermediate equality $ab \, \mathbb{E}[X_{2,b}] = \sqrt{a}b \, \mathbb{E}[X_{a,b}]$. Because $X_{a,b} = (\sqrt{a}/\sqrt{2}) \, X_{2,b}$ (`Papers.arxiv_2207_02819.poissonTruncWeight_eq_div_sqrt_two_mul`), the two sides differ by an exact factor of $\sqrt{2}$, so the literal equality without $\sqrt{2}$ does not hold under the standing hypotheses $0 < \lambda$ and $0 < a < 2 \le b$ (verified under standard Lean axioms in `Papers.arxiv_2207_02819.mul_integral_poissonTruncWeight_two_ne_of_pos` and concretely at $(\lambda, a, b) = (1, 1, 2)$ in `Papers.arxiv_2207_02819.exists_counterexample_section32_scaling_identity`). Using the exact scaling identity $ab \, \mathbb{E}[X_{2,b}] = \sqrt{2} \sqrt{a}b \, \mathbb{E}[X_{a,b}]$ (`Papers.arxiv_2207_02819.mul_integral_poissonTruncWeight_two_eq`) and absorbing $\sqrt{2} \le 2$ into the absolute constant preserves `Papers.arxiv_2207_02819.variance_poissonTruncWeight_le_of_lt_two_ge_two`, Lemma 1, and Lemma 2 in full.

## Module Layout

- `Papers/arxiv_2207_02819.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2207_02819/TruncatedPoissonMoments.lean`: Truncated Poisson observables, refutation of Claim 2.2, Claims 2.1 and 2.3, variance symmetrization, and boundary cross-term bounds.
- `Papers/arxiv_2207_02819/ConditionalIndependenceSet.lean`: Discrete conditional independence null set $\mathcal{P}_0$, alternative set $\mathcal{P}_1(\varepsilon)$, slice distributions $p_z, q_z$, and slice total-variation defects $\varepsilon_z, \varepsilon_z'$.
- `Papers/arxiv_2207_02819/PoissonWeightVariance.lean`: Case-by-case increment analysis, exact Section 3.2 scaling identity and counterexample, and full proof of Lemma 1.
- `Papers/arxiv_2207_02819/ConditionalIndependenceTest.lean`: Poissonized test statistic $D$, proof of Lemma 2, and joint non-vacuity witness.
