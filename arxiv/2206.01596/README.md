# Formalization of arXiv:2206.01596 — *On the value of the fifth maximal projection constant*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the value of the fifth maximal projection constant*
- **Author(s)**: Beata Derȩgowska, Matthew Fickus, Simon Foucart, Barbara Lewandowska
- **Copyright**: Copyright © 2022 Beata Derȩgowska, Matthew Fickus, Simon Foucart, Barbara Lewandowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01596v2 (`arXiv:2206.01596v2`); DOI: https://doi.org/10.1016/j.jfa.2022.109634; Journal of Functional Analysis vol. 283(10) (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Root umbrella**: `Papers/arxiv-2206.01596.lean` (`Papers.arxiv_2206_01596`)
- **Reusable `PaperLib` modules**:
  - `PaperLib.Analysis.BanachLocalTheory.MaximalProjection`
  - `PaperLib.Analysis.BanachLocalTheory.ChalmersLewicki`
  - `PaperLib.Analysis.BanachLocalTheory.DeregowskaLewandowska`
  - `PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Highlights

1. **Maximal Projection Constants & Chalmers–Lewicki Variational Theory (`ChalmersLewicki.lean`)**:
   - Bridges the row-orthonormal ($U U^\top = I_m$) Chalmers–Lewicki variational objective (`Papers.arxiv_2206_01596.chalmersLewickiObjective`) to `NormedSpace.maxRelProjConst` ($\lambda(m, n)$) and `NormedSpace.maxProjConst` ($\lambda(m)$), proving Theorem 1.1 (`isGreatest_chalmersLewickiSet`, `maxRelProjConst_eq_sSup_chalmersLewickiSet`, `exists_chalmersLewicki_maximizer`) and the first-order eigenvector and Ky Fan optimality conditions (`chalmersLewicki_maximizer_abs_gram_mulVec`, `exists_orthogonal_chalmersLewicki_maximizer_eigen`, `chalmersLewicki_maximizer_diag_eq`).
2. **Mutually Unbiased ETFs, Section 3 Examples & Hyperbolic-Symplectic Family (`HyperbolicPaired.lean`, `Construction.lean`)**:
   - Formalizes `Matrix.IsMutuallyUnbiased`, cross-coherence rigidity ($c = 1/\sqrt{m}$), Hadamard and flat-ETF MUETF constructions (`exists_unit_muetf_of_hadamard`, `isMutuallyUnbiased_one_of_flat_etf`, explicit `6 × 16` flat ETF `explicitSixSixteenFlatMatrix` / `exists_flat_unit_muetf_six_sixteen`), `Matrix.IsPairedBiEquiangularSignMatrix`, the two-way spectral equivalence to real unit-norm MUETFs and parameter integrality, the explicit $6 \times 10$ rank-$5$ sign matrix (`explicitSixTenSignMatrix`), and the infinite hyperbolic-symplectic paired difference-set family on `Fin (2 * s) → ZMod 2` (`exists_hyperbolic_unit_muetf`, `exists_muetf_hyperbolic_family`) via symplectic character orthogonality and hyperbolic Gauss sums.
3. **Self-Contained ETF Upper Bound & MUETF Lower Bound (`ETFUpperBound.lean`, `LowerBound.lean`)**:
   - Proves the ETF upper bound $\lambda(m, n) \le \delta_{m, n} < \sqrt{m}$ (`1 < m ≤ n`) and the full Appendix equality characterization (Theorem 1.2 and Appendix Proposition 4.1), establishing all strict-positivity steps ($t_i > 0$, $(U^\top U)_{ii} > 0$, constancy of $\mu_h$) explicitly.
   - Proves the MUETF lower bound $\lambda(m, k + l) \ge \gamma_{m, k, l}$ (Theorem 2.1), both spectral optimality equations (4) and (5), and full leading-eigenvector and Ky Fan top-$m$-eigenvalue maximality (`muetfTest_abs_gram_le`, `muetfTest_sign_quad_le`, `muetfTest_sign_trace_le`) uniformly across all $1 < m \le k, l$ (including square cases $k = m$ or $l = m$).
4. **Fifth Maximal Projection Constant, Section 3 Lower Bounds & Unconditional `s = 3` Separation (`FifthProjectionConstant.lean`)**:
   - Derives the closed form (10) for all $s \ge 2$, proves that the hyperbolic MUETF test pair satisfies both necessary maximizing optimality conditions (a)–(b) (`hyperbolic_muetfTest_satisfies_necessary_conditions`), and derives the Section 3 Hadamard, flat-ETF, and `(6, 16)` lower bounds (`hadamard_lowerBound_le_maxProjConst`, `flat_etf_lowerBound_le_maxRelProjConst`, `sixth_flat_etf_maxProjConst_ge`, `sixth_flat_etf_lowerBound_approx` showing $\lambda(6) \ge \lambda(6, 22) \ge 15 / (8\sqrt{6} - 13) > 2.2741$).
   - Proves the headline theorem $5(11 + 6\sqrt{5})/59 \le \lambda(5, 16) \le \lambda(5)$ (`fifth_maxProjConst_ge`) with decimal enclosure $(2.069185, 2.069195)$ alongside the open conjecture predicate `FifthMaximalProjectionConstantConjecture` (`fifthMaximalProjectionConstantConjecture_iff_le`).
   - Constructs an explicit real `(21, 126)` unit-norm ETF (`exists_unit_isETF_21_126`) under standard Lean axioms from Taylor's unitary two-graph over $\mathbb{F}_{25}$ to prove the unconditional $s = 3$ separation $\gamma_{21, 28, 36} < \lambda(21, 126) = 13/3 \le \lambda(21)$ (`muetfLowerBound_21_28_36_lt_maxProjConst_21`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2206.01596`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 Eq. (1), exhaustion $\lambda(m, n) \to \lambda(m)$ | `MaximalProjection.lean` | `NormedSpace.maxRelProjConst`, `NormedSpace.maxProjConst`, `NormedSpace.iSup_maxRelProjConst_eq_maxProjConst`, `NormedSpace.isLUB_maxRelProjConst` |
| Sec. 1 Thm. 1.1 | `ChalmersLewicki.lean` | `Papers.arxiv_2206_01596.chalmersLewickiObjective`, `Papers.arxiv_2206_01596.isGreatest_chalmersLewickiSet`, `Papers.arxiv_2206_01596.maxRelProjConst_eq_sSup_chalmersLewickiSet` |
| Sec. 1 Thm. 1.2, Rem. 1.1, App. Prop. 4.1 | `ETFUpperBound.lean` | `Papers.arxiv_2206_01596.etfProjectionBound`, `Papers.arxiv_2206_01596.etfProjectionBound_lt_sqrt`, `Papers.arxiv_2206_01596.maxRelProjConst_le_etfProjectionBound`, `Papers.arxiv_2206_01596.maxRelProjConst_eq_etfProjectionBound_iff_exists_rowOrthonormal`, `Papers.arxiv_2206_01596.maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF` |
| Sec. 2 Def. 2.1, Lem. 2.1 | `HyperbolicPaired.lean`, `LowerBound.lean` | `Matrix.IsMutuallyUnbiased`, `Matrix.IsMutuallyUnbiased.coherence_eq_inv_sqrt_of_unit`, `Papers.arxiv_2206_01596.muetf_cross_coherence_eq_inv_sqrt` |
| Sec. 2 Thm. 2.1, Prop. 2.1 (Eqs. (4), (5)) | `LowerBound.lean` | `Papers.arxiv_2206_01596.muetfLowerBound`, `Papers.arxiv_2206_01596.muetfTestVec`, `Papers.arxiv_2206_01596.muetfTestMatrix`, `Papers.arxiv_2206_01596.muetfLowerBound_le_maxRelProjConst`, `Papers.arxiv_2206_01596.muetfTest_abs_gram_mulVec`, `Papers.arxiv_2206_01596.muetfTest_sign_eigen`, `Papers.arxiv_2206_01596.muetfTest_abs_gram_le`, `Papers.arxiv_2206_01596.muetfTest_sign_trace_le` |
| Sec. 3 Hadamard & flat-ETF examples (`m = 6, l = 16`, lines 619–638) | `Construction.lean`, `FifthProjectionConstant.lean` | `Papers.arxiv_2206_01596.exists_unit_muetf_of_hadamard`, `Papers.arxiv_2206_01596.isMutuallyUnbiased_one_of_flat_etf`, `Papers.arxiv_2206_01596.explicitSixSixteenFlatMatrix`, `Papers.arxiv_2206_01596.exists_flat_unit_muetf_six_sixteen`, `Papers.arxiv_2206_01596.hadamard_lowerBound_le_maxProjConst`, `Papers.arxiv_2206_01596.flat_etf_lowerBound_le_maxRelProjConst`, `Papers.arxiv_2206_01596.sixth_flat_etf_maxProjConst_ge`, `Papers.arxiv_2206_01596.sixth_flat_etf_lowerBound_approx` |
| Sec. 3 Prop. 3.1 (Eq. (8)) | `HyperbolicPaired.lean`, `Construction.lean` | `Matrix.IsPairedBiEquiangularSignMatrix`, `Matrix.exists_unit_muetf_iff_exists_isPairedBiEquiangularSignMatrix`, `Matrix.IsPairedBiEquiangularSignMatrix.integrality`, `Papers.arxiv_2206_01596.exists_unit_muetf_iff_pairedBiEquiangularSignMatrix_and_integrality` |
| Sec. 3 `6 × 10` matrix & Thm. 3.1 | `HyperbolicPaired.lean`, `Construction.lean` | `Papers.arxiv_2206_01596.explicitSixTenSignMatrix`, `Papers.arxiv_2206_01596.isPairedBiEquiangularSignMatrix_explicitSixTenSignMatrix`, `Papers.arxiv_2206_01596.exists_unit_muetf_five_six_ten`, `Matrix.hyperbolicPairedMatrix`, `Matrix.exists_hyperbolic_unit_muetf`, `Papers.arxiv_2206_01596.exists_muetf_hyperbolic_family` |
| Sec. 4 Eq. (10), Conditions (a)–(b), Rem. 4.1 | `ChalmersLewicki.lean`, `LowerBound.lean`, `FifthProjectionConstant.lean` | `Papers.arxiv_2206_01596.muetfLowerBound_hyperbolic_eq`, `Papers.arxiv_2206_01596.hyperbolic_family_le_maxRelProjConst`, `Papers.arxiv_2206_01596.chalmersLewicki_maximizer_necessary_conditions`, `Papers.arxiv_2206_01596.hyperbolic_muetfTest_satisfies_necessary_conditions` |
| Sec. 4 `s = 3` (`m = 21`) & Main Theorem / Conjecture (`m = 5`) | `FifthProjectionConstant.lean` | `Papers.arxiv_2206_01596.exists_unit_isETF_21_126`, `Papers.arxiv_2206_01596.muetfLowerBound_21_28_36_lt_maxProjConst_21`, `Papers.arxiv_2206_01596.fifth_maxProjConst_ge`, `Papers.arxiv_2206_01596.fifthLowerBound_approx`, `Papers.arxiv_2206_01596.FifthMaximalProjectionConstantConjecture` |

## Formalization Notes

1. **Ambient-dimension condition $m > 1$ in Section 2 (`main.tex:360`, `main.tex:444`, `arXiv:2206.01596`)**:
   - Theorem 2.1 (`main.tex:360–366`) and Proposition 2.1 (Eqs. (4)–(5), `main.tex:444–459`) do not explicitly print $m > 1$, although `main.tex:438` invokes Remark 1.1 ($\delta_{m, n} < \sqrt{m}$ for $n \ge m > 1$) to ensure $a = \delta_{m, k} + \delta_{m, l} - 2\sqrt{m} < 0$ and $-b / a \in [-1, 1]$, and Proposition 3.1 (`main.tex:645`) states $m > 1$.
   - At $m = 1$, for all $k, l \ge 1$ (`Papers.arxiv_2206_01596.muetfLowerBound_denom_eq_zero_of_one`), $\delta_{1, k} = \delta_{1, l} = 1$, so the common denominator $2\sqrt{1} - \delta_{1, k} - \delta_{1, l} = 0$ vanishes identically in both $\gamma_{1, k, l}$ and $\cos(2\theta)$; `Papers.arxiv_2206_01596.exists_unit_muetf_one_one_one_and_denom_zero` exhibits the explicit unit-norm MUETF pair $V = [1], W = [1]$ in `Matrix (Fin 1) (Fin 1) ℝ` where this denominator vanishes.
   - For all $1 < m \le k, l$, `Papers.arxiv_2206_01596.muetfLowerBound_denom_pos`, `Papers.arxiv_2206_01596.muetfLowerBound_le_maxRelProjConst` (Theorem 2.1), `Papers.arxiv_2206_01596.muetfTest_abs_gram_mulVec` (Eq. (4)), and `Papers.arxiv_2206_01596.muetfTest_sign_eigen` (Eq. (5)) carry `(hm : 1 < m)` explicitly, while `NormedSpace.maxRelProjConst_one` settles $\lambda(1, n) = 1$ for all $n \ge 1$.
2. **Proof-level edge cases and minor typographical slips in `main.tex` (`arXiv:2206.01596`)** (intended theorem statements hold unchanged):
   - **Square-frame case $k = m$ or $l = m$ in Eq. (5) (`main.tex:545–596`)**: the proof divides off-diagonal Gram entries by the Welch coherences $\phi_{m, k}$ and $\phi_{m, l}$, which vanish when $k = m$ or $l = m$ (e.g. Hadamard pairs on `main.tex:619–623`). Since $\mathrm{sgn}(V^\top V) = I_m$ and $\delta_{m, m} = 1$ when $k = m$, Eq. (5) still holds, and `Papers.arxiv_2206_01596.muetfTest_sign_eigen` proves it uniformly for all $1 < m \le k, l$.
   - **Appendix Proposition 4.1 (`main.tex:963`, `1002–1033`)**: `main.tex:963` prints `+` instead of multiplication between the two square roots (restored on `main.tex:965`), and `main.tex:1002–1033` implicitly uses $t_i > 0$, $(U^\top U)_{ii} > 0$, $(U^\top U)_{ij} \ne 0$ ($i \ne j$), and constancy of $\mu_h$; `ETFUpperBound.lean` proves each step explicitly and covers the boundary cases $m = 1$ and $n = m$.
   - **Minor notation slips**: `main.tex:326` (Lemma 2.1) writes $\mathbb{R}^n$ for $\mathbb{R}^m$; `main.tex:383` writes $(m / k) W W^\top$ for $(m / l) W W^\top$; `main.tex:396` writes "$U$ and $V$" for "$V$ and $W$"; `main.tex:550` writes "$W^\top V$ and $W^\top V$" for "$V^\top W$ and $W^\top V$"; `main.tex:633` writes $\gamma_{m, l}$ for $\delta_{m, l}$; `main.tex:701` writes "Properties (i)--(ii)" for "Properties (i)--(v)"; `main.tex:856` writes "eignevalues"; and `main.tex:869` writes $\bar{T}\mathrm{sgn}(\bar{U}^\top \bar{U} \bar{T})\bar{U}^\top$ for $\bar{T}\mathrm{sgn}(\bar{U}^\top \bar{U})\bar{T}\bar{U}^\top$ (corrected on `main.tex:870`).
