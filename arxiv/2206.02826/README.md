# Fourier-based Quantum Signal Processing (`arXiv:2206.02826v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Thais de Lima Silva, Lucas Borges, and Leandro Aolita**,
*"Fourier-based quantum signal processing"* (`arXiv:2206.02826v1`), proving all definitions, lemmas,
theorems, algorithms, analytic-extension bounds, and Appendix A constructions unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fourier-based quantum signal processing*
- **Author(s)**: Thais de Lima Silva, Lucas Borges, Leandro Aolita
- **Copyright**: Copyright © 2022 Thais de Lima Silva, Lucas Borges, Leandro Aolita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02826 (`arXiv:2206.02826v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2206_02826` and are re-exported by
`Papers/arxiv_2206_02826.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2206_02826/Defs.lean` | Pauli gates (`TauCeti.pauli`), matrix exponentials, $SU(2)$ parameterization, Definition 1 (`realTimeOracle`), Definition 2 (`IsBlockEncodingAt`, `IsBlockEncoding`, `IsPerfectAlphaBlockEncodingAt`, `IsPerfectBlockEncodingAt`), Fourier series, and QSP pulse sequences |
| `Papers/arxiv_2206_02826/FejerRiesz.lean` | Complex and real-even Fejér–Riesz trigonometric factorization and Lemma 4 (`complementary_fourier_series`) |
| `Papers/arxiv_2206_02826/SingleQubitQSP.lean` | Explicit ZYZ decomposition, frequency-span bound, degree-reducing peeling (`peelPulses`, $O(q^2)$ operation bound `peelPulsesOpCount_le`), and Theorem 1 (`singleQubit_fourier_synthesis_schedule`, `singleQubit_fourier_synthesis_iff`, `singleQubit_fourier_synthesis_altFreq`, `renormalized_fourier_approx`) |
| `Papers/arxiv_2206_02826/OperatorQSP.lean` | Algorithm 1 (`operatorQSPUnit`), Theorem 2 (`operator_fourier_synthesis`, `operator_approx_blockEncoding`), and shifted eigenvalue mapping (`shifted_eigenvalue_mapping`) |
| `Papers/arxiv_2206_02826/BoundedErrorFourier.lean` | Maclaurin expansion of $\frac{2}{\pi}\arcsin(y)$, Lemma 3 (`boundedError_fourier_series`; van Apeldoorn et al. Lemma 37), and sub-normalization block-encoding bound (`operator_boundedError_blockEncoding`) |
| `Papers/arxiv_2206_02826/AnalyticExtension.lean` | Section 3.4 `erf`-filtered periodic extension (`erfFilter`, Komatsu bound `erfc_lt_komatsu`, `analyticExtension_filter_bound`, `analyticExtension_fourier_approx`) and counterexample `eq_L_bound_intermediate_counterexample` |
| `Papers/arxiv_2206_02826/StandardQSP.lean` | Appendix A.1 alternating standard QSP sequence, gauge equivalence to canonical $W_X$-QSP (`stdQSPSeq_wxToStdAngles`), polynomial matrix form (`stdQSPSeq_poly_form`), and Low–Yoder–Chuang polynomial QSP achievability (`wxQSP_poly_achievable`) |
| `Papers/arxiv_2206_02826/StandardQSPApproach.lean` | Appendix A.1 real-target QSP achievability (`stdQSP_achievability_real`), two-ancilla circuit (`stdOperatorQSPUnit`, `blockAt_stdOperatorQSPUnit`), and Lemma 5 (`operator_fourier_second_approach`) |
| `Papers/arxiv_2206_02826/Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses for all headline theorems on the non-scalar Hermitian Hamiltonian $H = \frac{1}{2} Z$ |

## Source-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2206_02826` |
| :--- | :--- |
| Definition 1 (`def:real_t_or`, L136): Real-time evolution oracle $O$ | `realTimeOracle`, `realTimeOracle_mem_unitaryGroup`, `realTimeOracle_spectral_pauliZ` |
| Definition 2 (`def:block_enc`, L146): $(\varepsilon, \alpha)$-block-encoding | `blockAt`, `IsBlockEncodingAt`, `IsBlockEncoding`, `IsPerfectAlphaBlockEncodingAt`, `IsPerfectBlockEncodingAt` |
| Theorem 1 (`lem:qsp2`, L170–175): Single-qubit Fourier series synthesis & renormalization | `singleQubit_fourier_synthesis_schedule`, `singleQubit_fourier_synthesis_iff`, `singleQubit_fourier_synthesis_altFreq`, `renormalized_fourier_approx`, `peelPulses`, `peelPulsesOpCount_le` |
| Algorithm 1 (`alg:frealtime`, Eqs. (2a)–(3), L207–249) | `wIn`, `vBlock`, `vBarBlock`, `operatorQSPUnit`, `operatorQSPUnit_mem_unitaryGroup`, `operatorQSPUnit_spectral`, `blockAt_operatorQSPUnit` |
| Theorem 2 (`fourier`, Eq. (4), L257–263) & approximation (L185–189, L564–565) | `operator_fourier_synthesis`, `operator_approx_blockEncoding`, `shiftedRealTimeOracle`, `shifted_eigenvalue_mapping` |
| Lemma 3 (`tayfou`, Eqs. (7)–(8), L300–315) | `boundedFourierOrder`, `boundedError_fourier_series` |
| Sub-normalization bound (Eq. (10), L326–327) | `operator_boundedError_blockEncoding` |
| Section 3.4 filter & bounds (Eqs. (11)–(14), (16), L340–385) | `erfFilter`, `one_sub_erfFilter`, `erfc_lt_komatsu`, `analyticExtension_filter_bound`, `analyticExtension_fourier_approx`, `eq_L_bound_intermediate_counterexample` |
| Lemma 4 (`lem:complementary`, Eqs. (17)–(20), L399–456) | `fejer_riesz_factorization`, `complementary_fourier_series` |
| Appendix A.1 standard QSP & achievability (L604–635) | `stdQSPSeq`, `stdQSPSeq_wxToStdAngles`, `stdQSPSeq_poly_form`, `wxQSP_poly_achievable`, `stdQSP_achievability_real` |
| Appendix A.2 two-ancilla circuit & Lemma 5 (`fourier2`, L642–718) | `stdOperatorQSPUnit`, `stdOperatorQSPUnit_mem_unitaryGroup`, `blockAt_stdOperatorQSPUnit`, `operator_fourier_second_approach` |
| Non-degenerate joint-hypothesis witnesses | `witness_main_qsp_theorems`, `witness_boundedError_theorems`, `witness_analyticExtension_theorems`, `witness_appendixA_lemma5` |

## Upstream Libraries Reused

- **TauCeti**: `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, `isHermitian_pauli`,
  `pauli_mul_self`), `TauCeti.Analysis.Matrix.L2OpNorm` &
  `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, and
  `TauCeti.Analysis.SpecialFunctions.Erf.Basic` (`TauCeti.Real.erf`, `TauCeti.Real.erfc`,
  `hasDerivAt_erfc`, `strictMono_erf`, `erfc_pos`, `tendsto_erfc_atTop`).
- **Mathlib**: Hermitian spectral theorem (`Mathlib.Analysis.Matrix.Spectrum`), $C^*$-algebra /
  L2 operator norm (`Mathlib.Analysis.CStarAlgebra.Matrix`), matrix exponentials
  (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), Kronecker products
  (`Mathlib.LinearAlgebra.Matrix.Kronecker`), unitary groups
  (`Mathlib.LinearAlgebra.UnitaryGroup`), Chebyshev polynomials
  (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`), binomial series
  (`Mathlib.Analysis.Analytic.Binomial`), and inverse trigonometric derivatives
  (`Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv`).

## Formalization Notes

1. **Intermediate lines of Eq. (12) (`main.tex:347-348`, `arXiv:2206.02826v1`)**: In Section 3.4,
   when bounding $|f(\lambda) - g(\lambda)| = |f(\lambda)| \cdot (1 - b(\lambda, L, \chi))$ for
   $\lambda \in [-1, 1]$ and $\chi > 1$, the source derivation writes two intermediate bounds:
   - Line 347: $|f(\lambda) - g(\lambda)| < \frac{1}{2}(\mathrm{erf}[L(\lambda + \chi)] - 1)$
     (whose right-hand side is strictly negative since $\mathrm{erf}(u) < 1$ for all $u \in \mathbb{R}$),
   - Line 348: $|f(\lambda) - g(\lambda)| < \frac{1}{2}\mathrm{erfc}[L(\chi - 1)]$
     (which omits the second positive tail term $\frac{1}{2}\mathrm{erfc}[L(\chi + 1)]$, so the
     inequality reverses at $f \equiv 1$ and $\lambda = 1$).

   Both intermediate inequalities are refuted on concrete inputs satisfying all standing hypotheses
   ($L > 0$, $\chi > 1$, $|f(\lambda)| \le 1$ on $[-1, 1]$) by the public theorem
   `Papers.arxiv_2206_02826.eq_L_bound_intermediate_counterexample` under standard Lean axioms.
   Importantly, the final inequality of Eq. (12) (`main.tex:349`, $|f(\lambda) - g(\lambda)| <
   \frac{1}{2} e^{-L^2(\chi - 1)^2}$) and all downstream claims—Eq. (13) (`main.tex:355`), Eq. (14)
   (`main.tex:360`), and Eq. (16) (`main.tex:383`)—are completely valid: using the Komatsu upper
   bound `erfc_lt_komatsu`, `erfc_boundary_sum_lt_exp` bounds the two boundary terms separately for
   $u = L(\chi - 1) \ge \sqrt{\ln(3/(2\varepsilon))} > \sqrt{\ln(3/2)}$ (so $u^2 > 1/3$) and
   $v = L(\chi + 1) > \frac{5}{3} u$ (which holds for $1 < \chi < \pi$ since $\chi + 1 >
   \frac{5}{3}(\chi - 1)$), giving $\mathrm{erfc}(u) < \frac{2}{3} e^{-u^2}$ and $\mathrm{erfc}(v)
   < \frac{1}{3} e^{-u^2}$, which average to $\frac{1}{2}(\mathrm{erfc}(u) + \mathrm{erfc}(v)) <
   \frac{1}{2} e^{-u^2} = \frac{1}{2} e^{-L^2(\chi - 1)^2} \le \frac{\varepsilon}{3}$. This is
   proved unconditionally in `analyticExtension_filter_bound` and
   `analyticExtension_fourier_approx`.

2. **Classical runtime remarks in Theorems 1–2 and Lemmas 3–5**: The source paper remarks that
   the classical computation of pulse parameters or series coefficients takes time
   $\mathcal{O}(\mathrm{poly}(q))$ (Theorems 1–2, Lemmas 4–5) or
   $\mathrm{poly}(L, q, \log(1/\varepsilon))$ (Lemma 3). The Lean formalization operates over
   exact real and complex numbers (`ℝ`, `ℂ`), proving exact existence of the pulse sequences and
   all matrix/approximation identities unconditionally; for the peeling recursion of Theorem 1
   (`main.tex:525`), `peelPulses` implements the explicit peeling step and `peelPulsesOpCount_le`
   proves an $\mathcal{O}(q^2)$ arithmetic operation bound on the standalone operation-count model
   `peelPulsesOpCount` (rather than a formally verified cost semantics), while finite-precision
   bit-complexity bounds for numerical root-finding in Fejér–Riesz factorization (Lemma 4) are
   outside the exact-real model.
