# Well-Conditioned Multi-Product Formulas for Hardware-Friendly Hamiltonian Simulation

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, error-cancellation theorems,
condition-number bounds, sampling-variance analysis, spin–boson asymptotic depth scaling,
physical Hamiltonian models, and hardware-transpilation identities from `arXiv:2207.11268v2`.

## Source & Attribution

- **Title**: *Well-conditioned multi-product formulas for hardware-friendly Hamiltonian simulation*
- **Author(s)**: Almudena Carrera Vazquez, Daniel J. Egger, David Ochsner, Stefan Woerner
- **Copyright**: Copyright © 2022–2023 Almudena Carrera Vazquez, Daniel J. Egger, David Ochsner, Stefan Woerner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11268v2 (`arXiv:2207.11268v2`); DOI: https://doi.org/10.22331/q-2023-07-25-1067
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

Entry point: [Papers/arxiv_2207_11268.lean](Papers/arxiv_2207_11268/) (umbrella re-exporting all
seven submodules under `namespace Papers.arxiv_2207_11268`).

| Module | Coverage |
| --- | --- |
| [`ExtrapolationWeights.lean`](Papers/arxiv_2207_11268/ExtrapolationWeights.lean) | Definition 2.2 weight constraints (Eq. (6)), generalized Vandermonde existence/uniqueness, scale invariance, exponential condition-number lower bounds $\|\vec{a}\|_1 = e^{\Omega(l)}$ on shifted harmonic sequences, uniform bound $\|\vec{a}\|_1 < 2$ on dyadic geometric $S_2$ sequences, Appendix E $\ell_1$-LP optimality, Table 3 (Appendix E) exact rows, and disproof/repair of the literal Eq. (6) & Table 3 typos |
| [`ProductFormula.lean`](Papers/arxiv_2207_11268/ProductFormula.lean) | Section 2 Lie–Trotter (`S₁`, Eq. (2)) and recursive symmetric Lie–Trotter–Suzuki (`S_{2χ}`, Definition 2.1) formulas, time-reversal symmetry, local analytic error orders $O(t^2)$ and $O(t^{2\chi+1})$, convergent $1/k$-power series via the logarithmic effective generator, matrix unitarity, and Eq. (4) $k$-step Trotter bounds |
| [`MultiProductError.lean`](Papers/arxiv_2207_11268/MultiProductError.lean) | Definition 2.2 operator MPFs (Eq. (5)), Appendix A operator error cancellation (Eq. (A2)), Section 2.1 (repaired Eq. (7)) and Appendix C (Eqs. (C1)–(C2)) cross-term-free classical expectation-value extrapolation through orders $O((\alpha k_1)^{-l})$ ($S_1$) and $O((\alpha k_1)^{-2(\chi+l-1)})$ ($S_{2\chi}$), including quadratic $E_j^\dagger O E_j$ cancellation via exponent semigroup closure |
| [`NoiseAndSampling.lean`](Papers/arxiv_2207_11268/NoiseAndSampling.lean) | Section 2.2 non-algorithmic noise amplification bound (Eqs. (8)–(10)) and exact tightness, plus Appendix D (Eqs. (D1)–(D2)) Bernoulli sampling estimator mean, exact variance, condition-number upper/lower bounds, and uniform-weight recovery |
| [`SpinBosonScaling.lean`](Papers/arxiv_2207_11268/SpinBosonScaling.lean) | Section 3 (Eq. (12)) and Appendix F (Eqs. (F2)–(F5)) Lambert-$W$ / Hoorfar–Hassani asymptotic circuit-depth scaling $O(t \log^2(N_q/\varepsilon_t) / \log^2 \log(N_q/\varepsilon_t)) = o(\sqrt{t^3 N_q^2/\varepsilon_t})$ |
| [`ModelsAndHardware.lean`](Papers/arxiv_2207_11268/ModelsAndHardware.lean) | Transverse-field Ising chain (Eq. (1)), truncated $M$-mode spin–boson Hamiltonian (Section 3, Eq. (11)), 8-element Pauli twirling group $\mathbb{G}_{ZZ}$ (Section 4.1), ZNE scaled cross-resonance identity (Section 4.3), Appendix B LCU vs. classical CNOT count comparison (Table 2), and an unconditional non-degenerate joint physical witness |
| [`SourceCounterexamples.lean`](Papers/arxiv_2207_11268/SourceCounterexamples.lean) | Concrete $SU(2)$ disproofs on the 1-qubit Ising Hamiltonian $H = X + Z$ for the Appendix A $t$-independence remark and the off-by-one exponent in Eq. (7), Eq. (10), Appendix D, and Table 1 |

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers and theorems across `Mathlib`,
`TauCeti`, `CslibFrontier`, and `PaperLib`:

- `Mathlib`: `NormedSpace.exp`, `NormedSpace.log`, `Matrix.Norms.L2Operator` (`CStarAlgebra`),
  `Matrix.exp_conjTranspose`, `Matrix.exp_transpose`, `Matrix.exp_add_of_commute`,
  `Matrix.exp_units_conj`, `dslope` / `AnalyticAt.dslope`, `Stirling.le_factorial_stirling`,
  `ProbabilityTheory.variance_sum_pi`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`,
  and `sq_sum_le_card_mul_sum_sq`.
- `TauCeti`: `NormedSpace.analyticAt_log_one`, `NormedSpace.eventually_log_exp`,
  `NormedSpace.eventually_exp_log`, and `Matrix.inner_toEuclideanLin_toEuclideanLin`.
- `CslibFrontier`: `Cslib.Quantum.pauliX`, `pauliZ`, `pauliXPow`, `pauliZPow`, `pauliString`,
  `pauliZPow_mul_pauliXPow`, `sum_pauliTwirl`, and `Cslib.BitString.signVal`.
- `PaperLib`: `PaperLib.NumericalAnalysis.RichardsonExtrapolation.richardsonWeight` (bridged 1:1
  to `mpfWeightSecondOrder (geometricSeq l)` with step-ratio parameter $r = 1/4$).

## Source-to-Lean Correspondence

| Paper Location | Mathematical Content | Lean Declaration(s) (`Papers.arxiv_2207_11268.*`) |
| --- | --- | --- |
| Sec. 1, Eq. (1) & Sec. 2.2 | $n$-spin transverse-field Ising model $H = H_1 + H_2$, Hermiticity, commuting layers, non-commutation | `isingH1`, `isingH2`, `isingHamiltonian`, `isingH1_isHermitian`, `isingH2_isHermitian`, `exp_isingH1_eq_list_prod`, `exp_isingH2_eq_list_prod`, `isingH1_not_commute_isingH2_two` |
| Sec. 1, Table 1 | Harmonic vs. well-conditioned sequences & $S_2$ error scaling (repaired $2l$ vs. literal $2l+1$) | `harmonicSeq`, `geometricSeq`, `conditionNumber_harmonic_secondOrder_ge_exp`, `conditionNumber_geometric_secondOrder_lt_two`, `classicalMPFExpectation_suzuki_error_isBigO`, `suzukiSecondOrder_ising1_refutes_multiExpectation_and_table1` |
| Sec. 2, Eq. (2) & Def. 2.1 | Lie–Trotter $S_1(t)$ and recursive symmetric Suzuki $S_{2\chi}(t)$, symmetry, local orders $O(t^2), O(t^{2\chi+1})$ | `lieTrotter`, `suzukiCoeff`, `suzukiSecondOrder`, `suzukiFormula`, `suzukiCoeff_moment_eq_zero`, `suzukiFormula_mul_neg`, `lieTrotter_sub_exp_isBigO`, `suzukiFormula_sub_exp_isBigO` |
| Sec. 2, Eq. (4) | Unitarity and $k$-step Trotter error bounds $O(t(t/k)^\chi)$ | `lieTrotter_mem_unitaryGroup`, `suzukiFormula_mem_unitaryGroup`, `trotter_pow_sub_exp_norm_le`, `lieTrotter_pow_sub_exp_bound`, `suzukiFormula_pow_sub_exp_bound` |
| Sec. 2, Def. 2.2 (Eqs. (5)–(6)) | Multi-product formula $M_{l,\chi}(t)$ (Eq. (5)), repaired weight constraints (Eq. (6)), generalized Vandermonde uniqueness | `multiProductFormula`, `mpfExponent`, `IsMPFWeights`, `existsUnique_isMPFWeights`, `isMPFWeights_scale`, `isMPFWeights_mpfWeightFirstOrder`, `isMPFWeights_mpfWeightSecondOrder` |
| Sec. 2.1, Eq. (7) | Classical expectation-value combination without cross-terms (repaired exponent $2(\chi+l-1)$) | `expectationValue`, `classicalMPFExpectation`, `classicalMPFExpectation_suzuki_error_bound`, `classicalMPFExpectation_suzuki_error_isBigO` |
| Sec. 2.2, Eqs. (8)–(10) | Condition number $\|\vec{a}\|_1$, harmonic $e^{\Omega(l)}$ blowup, noise amplification bound & tightness | `conditionNumber`, `conditionNumber_harmonic_firstOrder_ge_pow_two`, `conditionNumber_harmonic_secondOrder_ge_exp`, `mpf_noisy_error_bound`, `mpf_noisy_error_tight` |
| Sec. 3, Eq. (11) | Truncated $M$-mode spin–boson Hamiltonian & Hermiticity | `bosonAnnihilation`, `bosonCreation`, `bosonNumber`, `bosonNumber_apply`, `spinBosonHamiltonian`, `spinBosonHamiltonian_isHermitian` |
| Sec. 3, Eq. (12) & App. F (Eqs. (F2)–(F5)) | Lambert-$W$ / Hoorfar–Hassani derivation of $O(t\log^2(N_q/\varepsilon_t)/\log^2\log(N_q/\varepsilon_t))$ depth scaling vs. $S_2$ | `lambertW`, `hoorfar_hassani_bounds`, `stirling_factorial_gt_of_pow_ge`, `stirling_eq_iff_lambertW`, `spinBosonExtrapPoints_satisfies_bound`, `spinBosonExtrapPoints_isBigO`, `spinBosonCircuitDepth_isBigO`, `spinBosonCircuitDepth_isLittleO_s2` |
| Sec. 4.1 | Pauli twirling set $\mathbb{G}_{ZZ}$ of 8 commuting strings, conjugation invariance, two-qubit depolarizing twirl | `zzOp`, `rzzGate`, `pauliTwirlGZZ`, `card_pauliTwirlGZZ`, `pauliString_commute_zz_iff`, `mem_pauliTwirlGZZ_commute_rzz`, `mem_pauliTwirlGZZ_conj_rzz`, `pauliTwirl_twoQubit_depolarizes` |
| Sec. 4.3 | ZNE scaled cross-resonance identity $R_{ZX}(-\theta_c) R_{ZX}(\theta_c) = I$ | `zxOp`, `rzxGate`, `rzxGate_neg_mul_self` |
| App. A (Eqs. (A1)–(A2)) | Convergent $1/k$-power series & operator MPF error cancellation $O((\alpha k_1)^{-l})$ | `effectiveGenerator_spec`, `lieTrotter_pow_hasSum_series`, `suzukiFormula_pow_hasSum_series`, `mpf_firstOrder_operator_error_bound`, `mpf_firstOrder_operator_error_isBigO`, `mpf_suzuki_operator_error_isBigO` |
| App. B, Table 2 | Recursive 3-term LCU & 5-spin Ising CNOT count comparison ($108(k_1+k_2)+40k_3+4$ vs. $4k_3$) | `lcu_three_term_recursive`, `lcuFiveSpinCNOTs`, `classicalFiveSpinCNOTs`, `lcuFiveSpinCNOTs_eq`, `lcu_vs_classical_ratio_1_2_7` |
| App. C (Eqs. (C1)–(C2)) | Cross-term-free expectation-value extrapolation proof (linear + quadratic $E_j^\dagger O E_j$ cancellation) | `expectationValue_split`, `mpfExponent_semigroup`, `expectationValue_pow_hasSum_series`, `classicalMPFExpectation_firstOrder_error_isBigO`, `classicalMPFExpectation_suzuki_error_isBigO` |
| App. D (Eqs. (D1)–(D2)) | Bernoulli sampling noise model: unbiasedness, exact variance, upper/lower bounds, uniform-weight limit | `bernoulliMeasure`, `bernoulliMPFEstimator`, `bernoulliMPFEstimator_expectation`, `bernoulliMPFEstimator_variance`, `bernoulliMPFEstimator_variance_le`, `bernoulliMPFEstimator_variance_ge`, `bernoulliMPFEstimator_uniform_eq` |
| App. E, Table 3 | $\ell_1$-minimization linear program optimality & exact Table 3 sequences/weights/condition numbers | `IsL1LPFeasible`, `l1_lp_lower_bound`, `l1_lp_unique_minimizer`, `table3_row_*` (all 9 rows) |
| Joint Physical Witness | Non-commuting 2-spin Ising instantiation of all main MPF & expectation-extrapolation theorems | `ising2_mpf_joint_witness` |

*Scope note*: Empirical numerical simulations, IBM Quantum hardware experiments, Qiskit transpiler
pulse-calibration curves, and empirical comparisons against Mitiq (Sections 2.2, 3, 4.2, 4.4 and
Appendices G–I) are experimental observations rather than mathematical theorems and are outside the
scope of formal proof.

## Formalization Notes

During formalization of `arXiv:2207.11268v2`, four localized discrepancies were identified in the
compiled TeX source and verified via unconditional Lean 4 disproofs under standard Lean axioms,
alongside their corresponding sharp repairs:

1. **Upper summation limit in Eq. (6) (within Definition 2.2) and Appendix A**:
   The printed cancellation constraint in Eq. (6) reads $\sum_{j=1}^{l-1} a_j / k_j^{\eta} = 0$
   (summing to $l - 1$ rather than $l$). Because the resulting $(l-1) \times (l-1)$ generalized
   Vandermonde matrix on distinct positive exponents $k_1, \dots, k_{l-1}$ is invertible, the
   literal equation uniquely forces the trivial solution $a_1 = \dots = a_{l-1} = 0$ and $a_l = 1$,
   which does not cancel the leading error term and contradicts Appendix C, the Appendix E LP code,
   and Table 3.
   - Disproofs: `Papers.arxiv_2207_11268.literal_condition_forces_trivial_weights` and
     `Papers.arxiv_2207_11268.literal_condition_fails_cancel_leading_error`.
   - Repair: summing over all $j = 1, \dots, l$ in `IsMPFWeights`, proved unique in
     `existsUnique_isMPFWeights` and used throughout `MultiProductError.lean`.

2. **Two numerical transcription typos in Table 3 (Appendix E)**:
   - For $\vec{k} = [2, 5]$, Table 3 prints $\vec{a} = [2/3, 5/3]$, whose entries sum to
     $7/3 \neq 1$; the true weights are $[-2/3, 5/3]$ (matching the printed condition number
     $\|\vec{a}\|_1 = 7/3 \approx 2.33$). Disproved in `table3_row_2_5_literal_invalid` and
     repaired in `table3_row_2_5_repaired`.
   - For $\vec{k} = [3, 4, 5, 6, 7]$, Table 3 prints $a_3 = 375/4$ instead of
     $5^4 / 4 = 625/4$ (making the printed entries sum to $-123/2 \neq 1$); with $a_3 = 625/4$, the
     weights satisfy `IsMPFWeights false 1` and match the paper's printed condition number
     $\|\vec{a}\|_1 = 1555/3 \approx 518.33$. Disproved in `table3_row_3_to_7_literal_invalid` and
     repaired in `table3_row_3_to_7_repaired`.

3. **$t$-independence remark for error coefficients $A_n$ in Appendix A**:
   Appendix A writes $S_1^{k_j}(t/k_j) = e^{-iHt} + \sum_{n=1}^\infty A_n t^{n+1}/k_j^n$ (Eq. (A1))
   and remarks that the matrices $A_n$ are independent of both $k_j$ and $t$. On the 1-qubit Ising
   Hamiltonian $H = X + Z$, exact $SU(2)$ computation gives
   $\lim_{k\to\infty} k [(S_1(t/k)^k - e^{-i(X+Z)t})_{01} - (S_1(t/k)^k - e^{-i(X+Z)t})_{10}] =
   \sqrt{2}\, t \sin(\sqrt{2}\, t)$, which vanishes at $t = \pi/\sqrt{2}$ and equals $\pi/2$ at
   $t = \pi/(2\sqrt{2})$, showing that no $t$-independent matrix $A_1$ can satisfy the expansion
   for all $t > 0$. Importantly, the coefficients $E_n(t)$ *are* $k$-independent for every fixed
   $t$, which is all that MPF error cancellation requires.
   - Disproof: `Papers.arxiv_2207_11268.lieTrotter_ising1_first_coeff_not_t_independent`.
   - Repair: $k$-independent convergent $1/k$-power series for fixed $t$ in
     `lieTrotter_pow_hasSum_series` and `suzukiFormula_pow_hasSum_series`.

4. **Off-by-one exponent in Eq. (7) (Section 2.1), Eq. (10) (Section 2.2), Appendix D, and Table 1**:
   Combining $l$ extrapolation points of a symmetric $2\chi$-order Suzuki formula $S_{2\chi}$
   eliminates $l - 1$ even error orders ($2\chi, 2\chi+2, \dots, 2\chi + 2(l-2)$), leaving leading
   error $O(k_1^{-2(\chi+l-1)})$ (for $S_2$, i.e., $\chi = 1$, this is $O(k_1^{-2l})$) rather than
   the printed $O(k_1^{-2(\chi+l)})$ in Eq. (7), Eq. (10), and Appendix D, or $O(k_1^{-(2l+1)})$
   in Table 1. At $\chi = 1, l = 1$ on $H = X + Z, O = Z, \psi = |0\rangle, t = \pi/(2\sqrt{2})$,
   the exact expectation value is $E = 0$, whereas every $k \ge 1$ satisfies the unconditional
   lower bound $\operatorname{Re} \langle 0 | (S_2(t/k)^k)^\dagger Z S_2(t/k)^k | 0 \rangle \ge
   1/(4k^2)$, refuting $O(k^{-p})$ for all $p \ge 3$ (both Table 1's $O(k^{-3})$ and Eq. (7)'s
   $O(k^{-4})$).
   - Disproofs: `Papers.arxiv_2207_11268.ising1_exact_expectation_eq_zero`,
     `Papers.arxiv_2207_11268.suzukiSecondOrder_ising1_expectation_ge`, and
     `Papers.arxiv_2207_11268.suzukiSecondOrder_ising1_refutes_multiExpectation_and_table1`.
   - Repair: sharp orders $2(\chi + l - 1)$ proved in `mpf_suzuki_operator_error_isBigO` and
     `classicalMPFExpectation_suzuki_error_isBigO`.
   - Minor notational note: Appendix D writes $E_j + \varepsilon(k_j) + \varepsilon'$ where
     $E + \varepsilon(k_j) + \varepsilon'$ (as in Section 2.2, Eq. (8)) is intended.
