# Linear Canonical Wavelet Transform and the Associated Uncertainty Principles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bivek Gupta, Amit K. Verma, and Carlo Cattani, *Linear canonical wavelet transform and the associated uncertainty principles* (`arXiv:2202.12244v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record statement discrepancies observed in the compiled LaTeX source `3rdWorkBivek.tex` (`arXiv:2202.12244v1`, Bivek Gupta, Amit K. Verma, Carlo Cattani, *Linear canonical wavelet transform and the associated uncertainty principles*, 2022) during formalization.

1. **Dilation covariance (Theorem 3.1, item 3 in `3rdWorkBivek.tex:209`)**:
   - **Preprint statement**: States $(W^M_\psi \delta_\lambda g)(a, b) = (W^{\tilde{M}}_\psi g)(a/\lambda, b\lambda)$ with the same analyzing wavelet $\psi$ on both sides, where $(\delta_\lambda g)(t) = \sqrt{\lambda} g(\lambda t)$ and $\tilde{M} = \begin{bmatrix} A & \lambda^2 B \\ C/\lambda^2 & D \end{bmatrix}$.
   - **Discrepancy, counterexample & Lean statement**: Substituting $u = \lambda t$ ($t = u/\lambda$) in the integral definition gives the scaled wavelet argument $w = (a/\lambda)(u - \lambda b)$ and leaves a residual quadratic chirp $\exp\!\left(-i \frac{A(1-\lambda^2)}{2\lambda^2 B} w^2\right)$ in the quadratic phase $\frac{A}{2B}(t^2 - b^2 - a^2(t-b)^2)$. Unless $A = 0$ or $\lambda = 1$, the right-hand side therefore uses the chirp-modulated wavelet $\tilde\psi(w) = \exp\!\left(-i \frac{A(1-\lambda^2)}{2\lambda^2 B} w^2\right) \psi(w)$, as proved in `Papers.arxiv_2202_12244.lcwt_dilate_right` (`Basic.lean`). The literal unchirped identity is disproved on intended-domain inputs (`canonicalSL2Matrix`, `canonicalLCWavelet canonicalSL2Matrix`, $\lambda = 2$, $(a, b) = (2, 0)$) in `Papers.arxiv_2202_12244.lcwt_dilate_right_counterexample` (`Uncertainty.lean`).

2. **Threshold in the case split of Shapiro's dispersion theorem (Section 5, proof of Shapiro's dispersion theorem in `3rdWorkBivek.tex:612, 628`)**:
   - **Preprint proof**: Splits on $\operatorname{Card}(\Lambda) > 2^{2(m_0+1)}$ versus $\operatorname{Card}(\Lambda) \le 2^{2(m_0+1)}$ before invoking $\frac{1}{2\log 2} \log(\operatorname{Card}(\Lambda)/C) > m_0 + 1$ in the first branch and $\operatorname{Card}(\Lambda) \le C 2^{2(m_0+1)}$ in the second branch, where $C = \frac{2^{4/p + 2}\|\psi\|_{L^2(\mathbb{R})}^2}{3 |B| C_{\psi,M}}$.
   - **Discrepancy & Lean statement**: Splitting directly at the threshold $C \cdot 2^{2(m_0+1)}$ rather than $2^{2(m_0+1)}$ establishes the exact stated theorem inequality unconditionally for all nonempty finite $\Lambda \subset \mathbb{N}$ (`Papers.arxiv_2202_12244.shapiro_dispersion_lcwt` and `shapiro_dispersion_lcwt_edispersion` in `Dispersion.lean`).

## Source & Attribution

- **Title**: *Linear canonical wavelet transform and the associated uncertainty principles*
- **Author(s)**: Bivek Gupta, Amit K. Verma, Carlo Cattani
- **Copyright**: Copyright © 2022 Bivek Gupta, Amit K. Verma, Carlo Cattani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12244 (`arXiv:2202.12244v1`); arXiv math.FA (2022-02-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2202.12244v1` (`3rdWorkBivek.tex`).
- **Scope**: Formalizes all definitions, lemmas, propositions, theorems, and corollaries across Sections 2–5 of the paper on canonical `Lp ℂ 2`, `SchwartzMap ℝ ℂ`, `SL(2, ℝ)`, `RKHS`, and Hilbert–Schmidt operator carriers, together with concrete non-degenerate Schwartz and orthonormal sequence witnesses (`canonicalSL2Matrix`, `canonicalLCWavelet`, `canonicalIndicatorONS`).

## Module Guide

- [`Papers/arxiv_2202_12244.lean`](Papers/arxiv_2202_12244/): Top-level module re-exporting all submodules under `namespace Papers.arxiv_2202_12244`.
- [`Defs.lean`](Papers/arxiv_2202_12244/Defs.lean): Phase-space measure `lcwtMeasure` (`da db` on `(0, ∞) × ℝ`), half-disk `lcwtHalfDisk` and its measure `π s² / 2`, cross-admissibility `lcwtAdmissibilityConst` and admissibility predicates `IsAdmissibleLCWaveletPair` / `IsAdmissibleLCWavelet`, chirped daughter wavelets `lcwtAtom`, the linear canonical wavelet transform `lcwt`, `ε`-concentration `IsEpsConcentrated`, generalized `p`-th order dispersion `lcwtEDispersion` / `lcwtDispersion`, and the explicit Schwartz admissible wavelet `canonicalLCWavelet`.
- [`Basic.lean`](Papers/arxiv_2202_12244/Basic.lean): LCT-domain integral formula (`lcwt_eq_lct_integral`), time-LCT-frequency window centers, radii, and constant `Q`-factor (`lcwtQFactor_const`, `lcwtWindowArea_const`), linearity (`lcwt_linear_combination_right`, `lcwt_linear_combination_left`), dilation and translation covariances (`lcwt_dilate_right`, `lcwt_translate_right`), inner product relation (`inner_lcwtLp_pair`, `inner_lcwtLp_self`), and Plancherel theorem (`norm_lcwtLp`, `lcwtCLM`).
- [`Reconstruct.lean`](Papers/arxiv_2202_12244/Reconstruct.lean): Weak and strong `L²(ℝ)` reconstruction formulas (`lcwt_reconstruct_weak`, `tendsto_lcwtApproxReconstruct_L2`), reproducing kernel (`lcwtKernel`, `norm_sq_lcwtKernelLp`, `inner_lcwtKernelLp_lcwtLp`), reproducing kernel Hilbert space structure (`rkhsLcwtRange`, `rkhs_kernel_lcwtRange`), and orthogonal projection `lcwtRangeProj` onto `W^M_ψ(L²(ℝ))`.
- [`Uncertainty.lean`](Papers/arxiv_2202_12244/Uncertainty.lean): `Lᵖ(ℝ⁺ × ℝ)` bounds for `p ∈ [2, ∞]` (`eLpNorm_lcwt_top_le`, `memLp_lcwt_of_ge_two`, `eLpNorm_lcwt_le`), Donoho–Stark uncertainty principle (`donoho_stark_lcwt_real`, `donoho_stark_lcwt`), Lieb's uncertainty principle (`lieb_lcwt_real`, `lieb_lcwt`), and joint `L⁴` and `L^∞` concentration bounds (`donoho_stark_lcwt_L4`, `donoho_stark_lcwt_LTop`, `lieb_lcwt_L4`, `lieb_lcwt_LTop`).
- [`Dispersion.lean`](Papers/arxiv_2202_12244/Dispersion.lean): Hilbert–Schmidt norm of `P_Ω P_ψ` (`hilbertSchmidtNorm_sq_lcwtCutoff_comp_proj`), complement energy bound (`lcwt_compl_energy_ge_of_measure_lt`), orthonormal sequence concentration sum bound (`sum_one_sub_norm_compl_lcwt_le`, `tsum_one_sub_norm_compl_lcwt_le`), finite cardinality bounds (`finite_and_ncard_le_of_isEpsConcentrated_lcwtHalfDisk`, `finite_and_ncard_le_of_lcwtDispersion_le`), dyadic lower bound (`exists_two_zpow_le_lcwtEDispersion`), and Shapiro's dispersion theorem (`shapiro_dispersion_lcwt_edispersion`, `shapiro_dispersion_lcwt`).
