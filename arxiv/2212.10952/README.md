# Formalization of `arXiv:2212.10952v2`: On W-operators and superintegrability for dessins d'enfant

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On W-operators and superintegrability for dessins d'enfant*
- **Author(s)**: Alexander Alexandrov
- **Copyright**: Copyright © 2022 Alexander Alexandrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10952 (`arXiv:2212.10952v2`); DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1; Eur. Phys. J. C 83, 147 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical statements and proofs of `arXiv:2212.10952v2` (`MM.tex`, Eqs. (1)–(20) and the accompanying $\mathfrak{gl}(\infty)$, Sato Grassmannian / Kac–Schwarz, dessin d'enfant / strictly monotone Hurwitz, and higher-Airy discussions).

- **Errata repairs & formalized counterexamples**: Eqs. (11)–(16) and Eqs. (19)–(20) in `arXiv:2212.10952v2` contain contour/sign/normalization and matrix-size-range discrepancies (including a `(-det Λ)^N` sign discrepancy and an unnormalized divergent range claim `N < M`). Rather than weakening or omitting those matrix-model results, `TwoMatrixModel.lean` and `LaguerreMatrixModel.lean` prove explicit standard-Lean-axiom counterexamples together with the sharp repaired theorems and all downstream derivations; see [Formalization Notes](#formalization-notes).
- **Formalization scope notes**:
  - Formal power-series generating identities with analytic matrix integrals (Eqs. (11), (12), (17), (19)) are proved coefficient-by-coefficient at every multi-index `[t^α]` / `[t^α s^β]`.
  - The remark after Eq. (17) (`MM.tex:433`) on $n > 2$ higher-Airy reductions is formalized concretely at $n = 3$ for the $N = 1$ and diagonal $N$-fold cubic Fourier Airy integrals (`tendsto_twoMatrix_n_three_airy_one`, `airyContour_one_mul_two_pi`, `tendsto_twoMatrix_n_three_diagonal_prod`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`SymmetricTime.lean`](Papers/arxiv_2212_10952/SymmetricTime.lean) | Sec. 2–3, Eqs. (8)–(10) | `timeToSymmEquiv`, `timeSchur`, `evalDelta`, `evalOnes`, `evalOnes_div_evalDelta_one`, `zPartFun`, `zTwoComponent`, `evalRightDelta_zTwoComponent` |
| [`TimeDiffOps.lean`](Papers/arxiv_2212_10952/TimeDiffOps.lean) | Sec. 2, Eqs. (1)–(3) | `timeDeriv`, `timeMul`, `timePsumMul`, `eulerOp`, `shiftDerivOp`, `cutJoinA`, `cutJoinB`, `OpWeightedDeg` |
| [`WOperators.lean`](Papers/arxiv_2212_10952/WOperators.lean) | Sec. 2, Eqs. (1)–(5) | `wZero`, `eOne`, `wNegOne`, `wNegTwo`, `wNeg`, `eOne_eq_lie_wZero_timeMul`, `wNegOne_apply_eq_sum`, `opWeightedDeg_wNeg` |
| [`PermCutJoin.lean`](Papers/arxiv_2212_10952/PermCutJoin.lean) | Sec. 2, Eq. (1) | `permTimePsum`, `PermOrbit`, `permTimePsum_mul_swap_of_not_sameCycle_rat`, `permTimePsum_mul_swap_of_sameCycle_rat` |
| [`CutJoinEigenvalue.lean`](Papers/arxiv_2212_10952/CutJoinEigenvalue.lean) | Sec. 2, Eq. (1) | `eulerOp_apply_of_isWeightedHomogeneous`, `cutJoin_permTimePsum`, `cutJoin_timeSchur`, `wZero_timeSchur` |
| [`FermionWRepresentation.lean`](Papers/arxiv_2212_10952/FermionWRepresentation.lean) | Sec. 2, Eqs. (1)–(5) | `eOne_timeSchur`, `bosonToFermion`, `fermionChargeZeroToBoson`, `fermWZero`, `fermWZero_bosonToFermion`, `fermEOne_bosonToFermion`, `fermWNeg_bosonToFermion` |
| [`WRepresentation.lean`](Papers/arxiv_2212_10952/WRepresentation.lean) | Sec. 2, Eqs. (6)–(7) | `phiContent`, `wNegOne_comp_phiContent`, `wNeg_comp_phiContent`, `wNeg_timeSchur`, `expOpSeries`, `wNegExpSeries_eq_zPartFun` |
| [`HurwitzDessins.lean`](Papers/arxiv_2212_10952/HurwitzDessins.lean) | Sec. 3, Eqs. (9)–(10) | `strictlyMonotoneTupleSet`, `strictlyMonotoneFactorCount`, `jucysMurphyEval_esymm_eq_sum_strictlyMonotoneFactorCount`, `jucysMurphyProd_add_eq_sum_orbitCount`, `pow_orbitCount_eq_sum_strictlyMonotoneFactorCount` |
| [`DessinHurwitz.lean`](Papers/arxiv_2212_10952/DessinHurwitz.lean) | Sec. 3, Eqs. (9)–(10) | `dessinTripleSet`, `dessinTripleGeneratingSum`, `strictlyMonotoneDoubleSet`, `dessinTripleGeneratingSum_eq_sum_strictlyMonotone`, `doubleMonotoneHurwitz`, `coeff_zTwoComponent_eq_doubleMonotoneHurwitz`, `orbifoldMonotoneHurwitz`, `coeff_zPartFun_eq_orbifoldMonotoneHurwitz` |
| [`SatoGrassmannianKS.lean`](Papers/arxiv_2212_10952/SatoGrassmannianKS.lean) | Sec. 3, $\mathfrak{gl}(\infty)$ & KS | `fermWNegExpTerm`, `fermWNegExpTerm_eq_bosonToFermion`, `IsKacSchwarzOp`, `kacSchwarz_basePoint_mul_nonneg`, `kacSchwarz_mulShift_conj`, `kacSchwarz_comm` |
| [`GaussianWick.lean`](Papers/arxiv_2212_10952/GaussianWick.lean) | Sec. 3, Eq. (17) | `FPFI`, `fpfiEquivIsPairing`, `integral_prod_pi_gaussianReal`, `integral_prod_gueMat`, `integral_prod_mul_prod_star_stdComplexGaussianMatrix` |
| [`GaussianMatrixModel.lean`](Papers/arxiv_2212_10952/GaussianMatrixModel.lean) | Sec. 3, Eq. (17) | `cycleTrace`, `integral_cycleTrace_gueMat`, `integral_schurPoly_gueMat`, `gaussianMatrixMeasure_eq_withDensity_trace`, `integral_schurPoly_exp_neg_half_trace_sq`, `sum_integral_schurPoly_mul_coeff_eq_coeff_zPartFun` |
| [`TwoMatrixModel.lean`](Papers/arxiv_2212_10952/TwoMatrixModel.lean) | Sec. 3, Eqs. (11)–(17) & Erratum 1 | `twoMatrixSchurExpectation`, `twoMatrixGenerating_eq_coeff_zTwoComponent`, `twoMatrixDeltaExpectation`, `sum_twoMatrixDeltaExpectation_mul_coeff_eq_coeff_zPartFun`, `twoMatrix_n_two_gaussian_reduction`, `tendsto_twoMatrix_n_three_diagonal_prod`, `not_integrable_exp_mul_prod_volume`, `not_integrable_naive_twoMatrix_n_two`, `twoMatrix_opposite_sign_counterexample` |
| [`HermitianConeMeasure.lean`](Papers/arxiv_2212_10952/HermitianConeMeasure.lean) | Sec. 3, Eqs. (19)–(20) | `HermitianMat`, `hermitianLebesgue`, `posDefHermitianSet`, `hermTriGram`, `choleskyLower`, `map_cholesky_hermitianLebesgue`, `integral_posDef_hermitianLebesgue` |
| [`ComplexWishartBartlett.lean`](Papers/arxiv_2212_10952/ComplexWishartBartlett.lean) | Sec. 3, Eqs. (19)–(20) | `bartlettDiagCoord`, `bartlettCoordMeasure`, `laguerreConeMeasure`, `laguerreConeMeasure_eq_smul_map_bartlett`, `map_conjTranspose_mul_stdComplexGaussianMatrix`, `map_val_laguerreConeMeasure_eq_smul_map_wishart` |
| [`LaguerreMatrixModel.lean`](Papers/arxiv_2212_10952/LaguerreMatrixModel.lean) | Sec. 3, Eqs. (18)–(20) & Erratum 2 | `evalMiwa`, `evalMiwa_timeSchur_eq_schurPoly`, `integral_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix`, `laguerreNormConst`, `integral_laguerreConeWeight`, `integral_laguerreCone_schurPoly`, `integral_laguerreCone_expTimeCoeff_eq_coeff_zMiwaDeg`, `laguerre_nonvacuity_witness_two_three`, `laguerre_sign_error_counterexample`, `not_integrableOn_laguerreCone_of_lt` |

Root aggregator: [`Papers/arxiv_2212_10952.lean`](Papers/arxiv_2212_10952/).

## Formalization Notes

Source: Alexander Alexandrov, *"On W-operators and superintegrability for dessins d'enfant"*, `arXiv:2212.10952v2` (`MM.tex`).

Every counterexample theorem below is formally proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside the sharp repaired statements and downstream derivations.

---

### Erratum 1: Two-Matrix Model Contour, Coupling Sign, and Convergence (Eqs. (11)–(16), `MM.tex:397–427`)

### Statement discrepancy

Equations (11)–(16) in `MM.tex` (`MM.tex:397`, `MM.tex:403`, `MM.tex:411`, `MM.tex:426`) write the two-matrix integral over $\mathcal{H}_N$ with exponent
$$
\operatorname{Tr}\Bigl(\Phi_1 \Phi_2 + \sum_{k=1}^{\infty} t_k \Phi_1^k + \sum_{k=1}^{\infty} s_k \Phi_2^k\Bigr)
$$
(and `s_k = \delta_{k,n}/n`, i.e., $+\Phi_2^n/n$, in Eqs. (12) and (16)), while the accompanying text at `MM.tex:399` notes that integration is over Hermitian/normal matrices with properly chosen contours and normalized flat measures. Taken literally over real Hermitian matrices $\mathcal{H}_N \times \mathcal{H}_N$ (and even at $n = 2$ with $+\Phi_2^2/2$):

1. On $\mathcal{H}_1 \times \mathcal{H}_1 \cong \mathbb{R}^2$, the unregularized integrand $\exp(x y)$ is not Lebesgue integrable (`not_integrable_exp_mul_prod_volume`).
2. At $n = 2$, the naive real integrand $\exp(x y + y^2/2)$ is not Lebesgue integrable on $\mathbb{R}^2$ (`not_integrable_naive_twoMatrix_n_two`).
3. On the convergent anti-Hermitian contour $\Phi_2 = i\Psi$ ($\Psi \in \mathcal{H}_N$) with Ginibre variables $Z = (\Phi_1 + i\Psi)/\sqrt{2}$ and $Z^{\mathsf{H}} = (\Phi_1 - i\Psi)/\sqrt{2}$ (having weight $\exp(-\operatorname{Tr}(Z Z^{\mathsf{H}})) = \exp(-\frac{1}{2}\operatorname{Tr}(\Phi_1^2 + \Psi^2))$), matching the sign of $\operatorname{Tr}(Z Z^{\mathsf{H}})$ requires $-\operatorname{Tr}(\Phi_1 \Phi_2)$ (or the contour $\Phi_2 = -i\Psi$ with $s_k = \delta_{k,n}/n$ shifted by $i^n$); flipping the sign inside $s_\lambda(-Z^{\mathsf{H}})$ produces $(-1)^{|\lambda|}$ (e.g. $-1 \neq +1$ at $N = 1$, $\lambda = (1)$).

### Formalized counterexamples and sharp repair

- **Counterexamples** (`Papers/arxiv_2212_10952/TwoMatrixModel.lean`):
  - `Papers.arxiv_2212_10952.not_integrable_exp_mul_prod_volume` ($N = 1$: $\exp(x y)$ is not Lebesgue integrable on $\mathbb{R} \times \mathbb{R}$).
  - `Papers.arxiv_2212_10952.not_integrable_naive_twoMatrix_n_two` ($N = 1, n = 2$: $\exp(x y + y^2 / 2)$ is not Lebesgue integrable on $\mathbb{R} \times \mathbb{R}$).
  - `Papers.arxiv_2212_10952.twoMatrix_opposite_sign_counterexample` ($N = 1, \lambda = (1)$: the opposite-sign pairing yields $-1 \neq [1]^{(1)} = +1$).
- **Sharp repair and downstream results** (`Papers/arxiv_2212_10952/TwoMatrixModel.lean`):
  - On the convergent contour $\mathcal{H}_N \times i\mathcal{H}_N$ modeled via `ginibreFromHermitianPair N` and `(gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)`, proves `twoMatrixSchurExpectation`, `twoMatrixGenerating_eq_coeff_zTwoComponent`, `twoMatrixDeltaExpectation`, `sum_twoMatrixDeltaExpectation_mul_coeff_eq_coeff_zPartFun`, `twoMatrix_n_two_gaussian_reduction` (Eq. (17)), and the $n = 3$ improper cubic Fourier Airy reductions `tendsto_twoMatrix_n_three_airy_one`, `airyContour_one_mul_two_pi`, `tendsto_twoMatrix_n_three_diagonal_prod`.

---

### Erratum 2: Ambjørn–Chekhov Laguerre Model Normalization Sign, Missing Gamma Factor, and `M ≤ N` Condition (Eqs. (19)–(20), `MM.tex:441–447`)

### Statement discrepancy

Equations (19)–(20) and `MM.tex:443` in `MM.tex` state:
$$
Z({\bf t}, [\Lambda^{-1}]) = (-\det \Lambda)^N \int_{\mathcal{H}_M^+} [d\Phi] \exp\Bigl(\mathrm{Tr}\bigl((N - M)\log \Phi - \Lambda \Phi + \sum_{k \ge 1} t_k \Phi^k\bigr)\Bigr)
$$
(with normalized $[d\Phi]$ absorbing constants) and assert at `MM.tex:443`: *"Here the size of the integration matrix M is independent of the parameter N"*. There are two discrepancies relative to the unnormalized flat Hermitian Lebesgue measure `[d\Phi]` (`hermitianLebesgue M`) and standard positive-definite matrix integration:

1. **Prefactor sign and missing multivariate Gamma factor**: Under the flat Lebesgue measure `hermitianLebesgue M` on $\mathcal{H}_M^+$, for $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_M)$ with $\lambda_i > 0$ and $M \le N$,
   $$
   \int_{\mathcal{H}_M^+} (\det \Phi)^{N - M} \exp(-\mathrm{Tr}(\Lambda \Phi)) \, [d\Phi]
   = \Gamma_M^{\mathbb{C}}(N)\, (\det \Lambda)^{-N},
   \qquad \Gamma_M^{\mathbb{C}}(N) = \prod_{j=1}^M \pi^{j-1} \Gamma(N - M + j).
   $$
   Thus the normalized prefactor is $+(\det \Lambda)^N / \Gamma_M^{\mathbb{C}}(N)$ (`laguerreNormConst N M lamDiag`). Carrying the literal factor $(-\det \Lambda)^N$ omits $\Gamma_M^{\mathbb{C}}(N)^{-1}$ and introduces a $(-1)^{M N}$ sign discrepancy (at $M = N = 1$, $\Lambda = (1)$, $\lambda = \bot$, $(-\det \Lambda)^1 \cdot 1 = -1 \neq +1$).
2. **Convergence range `M ≤ N`**: Contrary to `MM.tex:443`, the integral of $(\det \Phi)^{N - M} \exp(-\mathrm{Tr}(\Lambda \Phi))$ over $\mathcal{H}_M^+$ with $\lambda_i > 0$ is Lebesgue integrable if and only if $M \le N$. When $N < M$, the boundary exponent $N - M \le -1$ causes the integral to diverge near the rank-deficient boundary $\partial \mathcal{H}_M^+$.

### Formalized counterexamples, non-vacuity witness, and sharp repair

- **Counterexamples and witness** (`Papers/arxiv_2212_10952/LaguerreMatrixModel.lean`):
  - `Papers.arxiv_2212_10952.laguerre_sign_error_counterexample` ($M = N = 1, \Lambda = \operatorname{diag}(1), \lambda = \bot$: $(-\det \Lambda)^N \int_{\mathcal{H}_1^+} \exp(-\Phi)\, d\Phi = -1 \neq +1$).
  - `Papers.arxiv_2212_10952.not_integrableOn_laguerreCone_of_lt`: proves $\neg\,\mathrm{IntegrableOn}$ of `laguerreConeWeight N M lamDiag` on `posDefHermitianSet M` whenever `N < M` and `∀ i, 0 < lamDiag i`, with explicit witnesses `not_integrableOn_laguerreCone_one_zero` ($M = 1, N = 0$) and `not_integrableOn_laguerreCone_two_one` ($M = 2, N = 1$).
  - `Papers.arxiv_2212_10952.laguerre_nonvacuity_witness_two_three`: non-vacuity check at $M = 2 \le N = 3$, $\Lambda = \operatorname{diag}(2, 3)$ verifying `laguerreNormConst 3 2 ![2, 3] = 216 / (2 * π)` and `𝔼[s_{(1)}(Φ)] = 5 / 2`.
- **Sharp repair and downstream results** (`Papers/arxiv_2212_10952/LaguerreMatrixModel.lean`):
  - Under `hMN : M ≤ N` and `hlam : ∀ i, 0 < lamDiag i`, proves `integrableOn_laguerreConeWeight`, `integral_laguerreConeWeight`, `laguerreNormConst_mul_integral_laguerreConeWeight`, `integrableOn_laguerreCone_schurPoly`, `integral_laguerreCone_schurPoly` (repaired Eq. (20)), `integral_laguerreCone_schurPoly_div`, `integrableOn_laguerreCone_expTimeCoeff`, and `integral_laguerreCone_expTimeCoeff_eq_coeff_zMiwaDeg` (repaired Eq. (19)).

---

### Minor Typographical & Indexing Notes

- **`MM.tex:359`**: The text writes *"because $\widehat{W}_0$ and $\widehat{E}_0$ obviously do"*; $\widehat{E}_0$ is a typographical slip for $\widehat{E}_1$ defined in Eq. (2) (`MM.tex:342`). The formalization uses `eOne` ($\widehat{E}_1$).
- **`MM.tex:372`**: The content product in Eq. (8) is written $\prod_{i,j \in \lambda}(N + i - j)$ using column-first coordinates $(i, j)$. In Lean's `YoungDiagram` convention (0-indexed row $i$, column $j$), the same cell content is $j - i$ (`YoungDiagram.diagramRisingFactorial`), proved equal in `evalOnes_div_evalDelta_one`.
- **`MM.tex:429`**: Prose reads *"description of $Z_2$"* for the partition function $Z_{-2}$ of Eq. (6)/(17) (`MM.tex:431`).
