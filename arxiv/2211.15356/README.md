# Formalization of `arXiv:2211.15356`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of C. A. Jothishwaran, Abhishek Chakraborty, Vishvendra Singh
Poonia, Pantelimon Stanica, and Sugata Gangopadhyay, *A quantum algorithm to estimate the
closeness to the Strict Avalanche criterion in Boolean functions* (`arXiv:2211.15356`).

All definitions, proofs, counterexamples, and repairs are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The formalization establishes all Boolean-spectrum
characterizations of the Strict Avalanche Criterion (SAC), concrete `(n + 1)`-qubit quantum
circuits and unitary state evolutions for the QSAC, Direct (Deutsch–Jozsa), and 3-fold
Forrelation algorithms, and the unconditional sample-complexity bound of Theorem 2. It also
provides sharp repaired versions of Eq. (13), Hoeffding's inequality (Proposition 1), and
Eq. (15) together with compiling counterexamples to their literal statements, as well as public
disproofs of the literal statement of Theorem 1 (Eq. (7)).

## Source & Attribution

- **Title**: *A quantum algorithm to estimate the closeness to the Strict Avalanche criterion in Boolean functions*
- **Author(s)**: C. A. Jothishwaran, Abhishek Chakraborty, Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay
- **Copyright**: Copyright © 2022 C. A. Jothishwaran, Abhishek Chakraborty, Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15356 (`arXiv:2211.15356`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Theorem 1 (Eq. (7), `main.tex:299-319`, `arXiv:2211.15356`)**:
   The statement claims that if the derivative bias `B[f(x)f(x + a)] = f̆(a)` equals `ε_a` for all
   weight-1 vectors `a ∈ 𝔽₂ⁿ`, then `f` lies at Hamming distance at most
   `ε = (1/2) ∑_{wt(a)=1} ε_a` from a SAC function. Because `ε_a = f̆(a)` is signed, this bound
   fails unconditionally, and the literal statement is negated in
   `Papers.arxiv_2211_15356.theorem1_refuted`,
   `Papers.arxiv_2211_15356.theorem1_refuted_two_le_nonneg`,
   `Papers.arxiv_2211_15356.theorem1_refuted_parity`,
   `Papers.arxiv_2211_15356.theorem1_refuted_nonneg_eps`, and
   `Papers.arxiv_2211_15356.not_exists_satisfiesSAC_one` (with standing-hypothesis non-vacuity
   witnessed by `Papers.arxiv_2211_15356.exists_satisfiesSAC`):
   - At `n = 1`, no SAC Boolean function exists (`not_exists_satisfiesSAC_one`).
   - For every `n ≥ 1`, the parity function `F(x) = ⊕_i x_i` has `ε_a = -2ⁿ`, giving
     `ε = -n · 2^{n-1} < 0` (`theorem1_refuted_parity`, `theorem1_refuted`).
   - Even restricting to `n ≥ 2` and `ε ≥ 0`, for every even dimension `n = 2k ≥ 2`, the
     half-parity function `halfParity k` has positive and negative unit-weight biases cancelling to
     `ε = 0`, while every SAC function lies at Hamming distance at least `2^{2k - 2} > 0`
     (`theorem1_refuted_nonneg_eps`, `theorem1_refuted_two_le_nonneg`).
   - In addition, the proof sketch (`main.tex:311`) counts `ε_a / 2` flips per direction (whereas
     flipping a single point changes `f̆(e_i)` by `±4`, so the exact single-direction flip distance
     is `|f̆(e_i)| / 4`, proved in `single_direction_exact_distance`) and assumes independent
     simultaneous cancellation across all `n` directions. Alongside the disproofs, the
     formalization proves the unconditional Lipschitz lower bound
     `|f̆(a)| ≤ 4 · hammingDist F G` (`abs_autocorr_le_four_mul_hammingDist_of_sac`), existence of
     SAC functions for all `n ≥ 2` (`exists_satisfiesSAC`), and the universal upper bound
     `dist(F, SAC) ≤ 2^{n-1}` (`exists_satisfiesSAC_hammingDist_le_half`).
   - Downstream results not formalized (depend on Theorem 1): Only the distance-bound
     interpretation in Algorithm 1 Step 6 (`main.tex:290-292`) and Algorithm 2 Step 5
     (`main.tex:436-437`) interprets the sum `ε` via Theorem 1; no numbered theorem or proposition in
     Sections 4–7 formally depends on Theorem 1 (all circuit evolutions, measurement probabilities,
     SAC characterizations, Hoeffding bounds, and Theorem 2 depend only on the autocorrelation
     coefficients `f̆(a)` and target-qubit probabilities `p_i`).

2. **Eq. (13) (`main.tex:415-422`) and Algorithm 2 Step 5 (`main.tex:436`, `arXiv:2211.15356`)**:
   From Eq. (12) (`main.tex:407-408`), `Pr[ε_i = 0] = ∑_{w_i = 1} f̂(w)²` and
   `Pr[ε_i = 1] = ∑_{w_i = 0} f̂(w)²`. Since `(-1)^{w_i}` is `+1` when `w_i = 0` and `-1` when
   `w_i = 1`, the Wiener–Khinchin formula gives
   `f̆(e_i) = 2ⁿ (Pr[ε_i = 1] - Pr[ε_i = 0]) = 2ⁿ (2 ⟨ε_i⟩ - 1)` (`autocorr_eq_qsac_repaired`),
   with the opposite sign from the printed `2ⁿ (Pr[ε_i = 0] - Pr[ε_i = 1]) = 2ⁿ (1 - 2 ⟨ε_i⟩)`.
   The constant-zero function `F ≡ 0` witnesses this sign discrepancy for every `n ≥ 1`
   (`eq_class_quant_literal_refuted`). Furthermore, Algorithm 2 Step 5 omits the factor of `2`
   multiplying `⟨ε_i⟩`, so `∑_{i ∈ [n]} 2^{n-1} (1 - ⟨ε_i⟩)` evaluates to `2 ≠ 0` on a 2-variable
   SAC function (`algo2_step5_literal_refuted`). Neither discrepancy affects SAC verification
   (`⟨ε_i⟩ = 1/2`) or Theorem 2.

3. **Proposition 1 (`main.tex:538-540`) and Eq. (15) (`main.tex:546-550`, `arXiv:2211.15356`)**:
   Proposition 1 states Hoeffding's inequality with `(b - a)` rather than `(b - a)²` in the
   denominator of the exponent, and Eq. (15) carries this unsquared denominator `2^{n+1}` into the
   classical algorithm's concentration bound and sample complexity `m = (2ⁿ / t²) log(2 / δ)`.
   Both literal inequalities are false whenever `b - a > 1`: `hoeffding_literal_refuted` disproves
   literal Proposition 1 (uniform `{0, 10}`, `m = 1`, `t = 4`), and
   `classical_hoeffding_literal_refuted` disproves literal Eq. (15) (`n = 2`, `sacExample`,
   `m = 1`, `t = 3`). The formalization proves the sharp repaired bounds with `(b - a)²`
   (`hoeffding_repaired`, `hoeffding_pmf_repaired`) and `(2^{n+1})² = 2^{2n+2}`, giving
   `exp(-m t² / 2^{2n+1})` and `m ≥ (2^{2n+1} / t²) log(2 / δ)` (`classical_hoeffding_repaired`,
   `classical_sample_complexity_repaired`). Because `ε^{(i)} ∈ {0, 1}` has
   `b - a = 1 = (b - a)²`, Theorem 2 holds verbatim without modification.

4. **Section 6.2 (Autocorrelation algorithm, `main.tex:472-488`)**:
   Figure 3 (`Figures/autosac.png`, sourced from Bera et al. [2]) is absent from the arXiv source
   archive, and `main.tex` does not provide a gate-level state derivation for that circuit. The
   formalization models the three circuits explicitly specified in `main.tex` (QSAC, Direct, and
   Forrelation) as genuine `Cslib.Quantum.Circuit (n + 1)` objects without fabricating an
   unverified gate wiring for Figure 3.

## Module Overview

- `Papers/arxiv_2211_15356.lean`: top-level module re-exporting all submodules.
- `Papers/arxiv_2211_15356/Defs.lean`: core definitions (`charForm`, `funcWeight`, `unitVec`,
  `fourierF`, `derivBool`, `derivChar`, `IsBalanced`, `SatisfiesSAC`, `autocorr`, `bias`,
  `literalEpsilon`, `TimeComplexity`, `IsSampleComplexity`) built on `Cslib.BitString`,
  `Cslib.BooleanFunction`, `Cslib.BitString.signVal`, `Cslib.BitString.fourierCoeff`,
  `Cslib.BitString.weight`, `Cslib.BitString.supportEquiv`, and `hammingDist`.
- `Papers/arxiv_2211_15356/StrictAvalanche.lean`: Sections 1–3 (`parseval_identity`,
  `fourier_inversion`, `autocorr_eq_fourier_sum`, SAC equivalences, bias identities, Theorem 1
  refutations, Lipschitz lower bound, SAC existence, and exact single-direction distance).
- `Papers/arxiv_2211_15356/QuantumSAC.lean`: Sections 4–5 (`hadamardGate`, `notGate`,
  `pauliZGate`, `ctrlZGate`, `bitOracle`, `hadamardInputLayer`, `hadamardMat`, `qsacCircuit`,
  `qsacCircuitZH`, `qsacCircuit_run_eq`, `qsacProbZero_eq`, `qsacProbOne_eq`,
  `satisfiesSAC_iff_qsacProbOne_eq_half`, `autocorr_eq_qsac_repaired`,
  `eq_class_quant_literal_refuted`, `algo2_step5_literal_refuted`) built on `Cslib.Quantum.*`.
- `Papers/arxiv_2211_15356/AlternativeQuantum.lean`: Sections 6.1 & 6.3 (`derivOracleCircuit`,
  `directCircuit`, `directZeroProb_eq`, `satisfiesSAC_iff_directZeroProb_eq_zero`, `forrelation`,
  `forrelation_three_eq_sum_fourierCoeff_sq`, `forrelation3_eq_one_of_resilient`,
  `forrelationCircuit`, `forrelationZeroProb_eq`, `forrelationZeroProb_eq_one_of_sac`).
- `Papers/arxiv_2211_15356/Complexity.lean`: Section 7 (`hoeffding_literal_refuted`,
  `hoeffding_repaired`, `hoeffding_pmf_repaired`, `classicalBiasEstimator`,
  `classical_hoeffding_literal_refuted`, `classical_hoeffding_repaired`,
  `classical_sample_complexity_repaired`, `theorem2_sample_complexity_measure`,
  `theorem2_qsac_sample_complexity`, `qsac_sample_complexity_bound`, `qsac_isSampleComplexity`,
  `qsac_query_comparison`, `qsac_nonvacuity_witness`).

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. 1: Parseval & Fourier inversion (`L221-225, L255`) | `parseval_identity`, `fourier_inversion` | Proved |
| Sec. 2: Eqs. (1)–(5) SAC & Wiener–Khinchin (`L232-261`) | `autocorr_eq_fourier_sum`, `satisfiesSAC_iff_autocorr_eq_zero`, `satisfiesSAC_iff_fourier_eq_zero`, `satisfiesSAC_iff_coord_fourier_eq_zero`, `satisfiesSAC_iff_half_split` | Proved |
| Sec. 3: Eq. (6) Bias identities (`L267-274, L309`) | `bias_eq_two_pow_mul_expect`, `bias_eq_two_pow_sub_two_mul_weight`, `bias_eq_two_pow_mul_prob_sub`, `bias_bounds`, `isBalanced_iff_bias_eq_zero`, `bias_derivBool_eq_autocorr` | Proved |
| Sec. 3: Theorem 1 / Eq. (7) (`L299-319`) | `theorem1_refuted`, `theorem1_refuted_two_le_nonneg`, `theorem1_refuted_parity`, `theorem1_refuted_nonneg_eps`, `not_exists_satisfiesSAC_one` | Refuted (see Formalization Notes) |
| Sec. 4: Eqs. (8)–(10) Bit oracle, phase kickback, `CZ^i`, `H_n` (`L342-367`) | `bitOracle_eval_ket`, `bitOracle_phase_kickback`, `ctrlZGate_eval_minus`, `hadamardInputLayer_eval_ket`, `hadamardMat_apply` | Proved |
| Sec. 5: Eqs. (11)–(12) & Fig. 1 QSAC circuit (`L374-412`) | `qsacCircuit`, `qsacCircuitZH`, `qsacCircuit_run_eq`, `qsacCircuitZH_run_eq`, `qsacProbZero_eq`, `qsacProbOne_eq`, `qsacExpect_eq_qsacProbOne`, `satisfiesSAC_iff_qsacProbOne_eq_half` | Proved |
| Sec. 5: Eq. (13) & Alg. 2 Step 5 (`L415-437`) | `autocorr_eq_qsac_repaired`, `eq_class_quant_literal_refuted`, `algo2_step5_literal_refuted` | Repaired + counterexamples |
| Sec. 6.1: Direct algorithm, Fig. 2 (`L450-470`) | `directCircuit`, `directCircuit_run_eq`, `directZeroProb_eq`, `satisfiesSAC_iff_directZeroProb_eq_zero` | Proved |
| Sec. 6.3: Forrelation Eq. (14) & Fig. 4 (`L489-517`) | `forrelation`, `forrelation_three_eq_sum_fourierCoeff_sq`, `forrelation3_eq_one_of_resilient`, `forrelationCircuit`, `forrelationZeroProb_eq`, `forrelationZeroProb_eq_one_of_sac` | Proved |
| Sec. 7: Definitions 1 & 2 (`L526-532`) | `TimeComplexity`, `IsSampleComplexity` | Defined |
| Sec. 7: Proposition 1 (`L538-540`) | `hoeffding_literal_refuted`, `hoeffding_repaired`, `hoeffding_pmf_repaired` | Repaired + counterexample |
| Sec. 7.1: Eq. (15) (`L546-552`) | `classicalBiasEstimator`, `classical_hoeffding_literal_refuted`, `classical_hoeffding_repaired`, `classical_sample_complexity_repaired` | Repaired + counterexample |
| Sec. 7.2: Theorem 2 / Eq. (16) & complexity (`L556-579`) | `theorem2_sample_complexity_measure`, `theorem2_qsac_sample_complexity`, `qsac_sample_complexity_bound`, `qsac_isSampleComplexity`, `qsacCircuit_length` | Proved |
| Sec. 7.3: Algorithm comparison, Table 1 (`L581-607`) | `directCircuit_length`, `forrelationCircuit_length`, `qsac_query_comparison`, `qsac_nonvacuity_witness` | Proved |
