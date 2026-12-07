# Formalization of `arXiv:2208.11864`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces**
> Eduard Navas, Ebner Pineda, and Wilfredo O. Urbina
> `arXiv:2208.11864v1` (<https://arxiv.org/abs/2208.11864>), math.CA (2022)

## Scope

This package proves the main result (**Theorem 1.2**) and its constant-exponent corollary (`main.tex:222`), together with all supporting definitions, preliminary lemmas (**Observation 1.1**, **Lemma 1.1**, **Theorem 1.1**, **Corollary 1.1**, **Lemmas 2.1–2.3**), local maximal domination, admissible-ball covering bounds, and global negative- and positive-inner-product estimates, completely inside Lean 4 (`v4.36.0`) under standard Lean axioms only.

## Formalization Notes

- **Observation 1.1 (`main.tex:192-194`, `arXiv:2208.11864`):** The literal paper statement asserts $p(\cdot) \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \implies p(\cdot) \in LH_\infty(\mathbb{R}^d)$ without assuming boundedness near the origin. As verified under standard Lean axioms by `Papers.arxiv_2208_11864.obs_pgammaInf_isLogHolderAtInf_counterexample`, in every dimension $d \ge 1$ the measurable exponent $p(x) = 2 + \|x\|^{-2}$ ($p(0) = 2$) satisfies $p(x) \ge 2$ and belongs to $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ with $p_\infty = 2$ and $C_{\gamma_d} = 1$, yet fails $LH_\infty(\mathbb{R}^d)$ because $p(x) \to \infty$ as $x \to 0$. Adding boundedness `∀ x, p x ∈ Set.Icc pMin pMax` yields the repaired theorem `Papers.arxiv_2208_11864.obs_pgammaInf_isLogHolderAtInf` (which suffices for all downstream uses under the standing $1 < p_- \le p_+ < \infty$ hypothesis).
- **Definition 1.1 & Theorem 1.2 (`main.tex:78-116, 214-220`):** The operator `gaussianRieszPotential` is formalized directly via the integral-kernel representation `gaussianRieszKernel` from Section 1 (`main.tex:108-116`), matching the Section 2 proof, rather than proving equivalence with the spectral Hermite action `hermiteRieszEigenvalue` from Definition 1.1 (`main.tex:78-89`).
- **Explicit Standing Hypotheses (Theorem 1.1, Corollary 1.1, Lemma 2.1):**
  - `theorem_logHolder_memBerezhnoiG` (Theorem 1.1) and `corollary_pgammaInf_logHolder_memBerezhnoiG` (Corollary 1.1) make explicit the standing `MemP p` hypothesis (measurability and $1 < p_- \le p_+ < \infty$).
  - `lemma_cruzUribe_fiorenza_3_26_first` and `lemma_cruzUribe_fiorenza_3_26_second` (Lemma 2.1) replace $N > d / \rho_-$ with explicit integrability of the tail `((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin`, include standard Lean measurability and integrability hypotheses for Bochner integrals on $E$, and include `ρMin ≤ ρInf` in the second inequality to cover $d = 0$.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Def. 1.1 (spectral Hermite action, lines 78–89) | `Papers.arxiv_2208_11864.hermiteRieszEigenvalue` | `Defs.lean` |
| Def. 1.1 (integral-kernel representation, lines 108–116) | `Papers.arxiv_2208_11864.gaussianRieszKernel`, `gaussianRieszPotential` | `Defs.lean` |
| Def. 1.2 (lines 131–142) | `MeasureTheory.VariableLebesgue.{IsLocalLogHolder, IsLogHolderAtInf, IsLogHolder}` | `PaperLib.Analysis.VariableExponent.LogHolder` |
| Def. 1.3 (lines 144–146) | `MeasureTheory.VariableLebesgue.MemPdLog` | `PaperLib.Analysis.VariableExponent.LogHolder` |
| Defs. 1.4–1.5 (modular and Luxemburg norm, lines 147–161) | `MeasureTheory.{eVarLpModular, varLpModular, eVarLpNorm, varLpNorm, MemVarLp}` | `PaperLib.Analysis.VariableExponent.Lebesgue` |
| Def. 1.6 ($N$-finite family & Berezhnoĭ class $\mathcal{G}$, lines 165–176) | `Papers.arxiv_2208_11864.{IsNFiniteBallFamily, MemBerezhnoiG}` | `Defs.lean` |
| Theorem 1.1 (lines 178–180) | `Papers.arxiv_2208_11864.theorem_logHolder_memBerezhnoiG` | `BerezhnoiOverlap.lean` |
| Def. 1.7 (lines 184–190) | `MeasureTheory.VariableLebesgue.MemPGammaInf` | `PaperLib.Analysis.VariableExponent.LogHolder` |
| Observation 1.1 (lines 192–194; boundedness repair & counterexample) | `Papers.arxiv_2208_11864.{obs_pgammaInf_isLogHolderAtInf, obs_pgammaInf_isLogHolderAtInf_counterexample}` | `Defs.lean` |
| Lemma 1.1 (lines 195–205) | `Papers.arxiv_2208_11864.lemma_memPGammaInf_iff_exp_bounds` | `Defs.lean` |
| Corollary 1.1 (lines 208–210) | `Papers.arxiv_2208_11864.corollary_pgammaInf_logHolder_memBerezhnoiG` | `BerezhnoiOverlap.lean` |
| Theorem 1.2 (lines 214–220) | `Papers.arxiv_2208_11864.theorem_gaussianRieszPotential_bounded` | `MainTheorem.lean` |
| Constant-$L^p(\gamma_d)$ corollary (line 222) | `Papers.arxiv_2208_11864.corollary_gaussianRieszPotential_const_Lp_bounded` | `MainTheorem.lean` |
| Lemma 2.1 (lines 226–234) | `Papers.arxiv_2208_11864.{lemma_cruzUribe_fiorenza_3_26_first, lemma_cruzUribe_fiorenza_3_26_second}` | `GammaIntegrals.lean` |
| Lemma 2.2 (lines 235–249) | `Papers.arxiv_2208_11864.{lemma_gamma_log_sqrt_integrable, lemma_gamma_log_sqrt_integral}` | `GammaIntegrals.lean` |
| Lemma 2.3 (lines 251–291) | `Papers.arxiv_2208_11864.{lemma_log_sqrt_integral_half_one, lemma_log_sqrt_integral_zero_half}` | `GammaIntegrals.lean` |
| Local/global splitting & local $L^{p(\cdot)}(\gamma_d)$ bound (lines 294–593) | `Papers.arxiv_2208_11864.{local_potential_bounded, gaussianRieszPotential_ae_integrable_and_decomp}` | `LocalPart.lean`, `MainTheorem.lean` |
| Global $b \le 0$ and $b > 0$ bounds (lines 600–1075) | `Papers.arxiv_2208_11864.{global_neg_inner_potential_bounded, global_pos_inner_potential_bounded, global_potential_bounded}` | `GlobalNegInner.lean`, `GlobalPosInner.lean`, `MainTheorem.lean` |
| Non-vacuity witness for Theorem 1.2 | `Papers.arxiv_2208_11864.theorem_gaussianRieszPotential_bounded_nonvacuous` | `MainTheorem.lean` |

## Modules

- `Papers/arxiv_2208_11864.lean`: public re-export umbrella for the package.
- `Papers/arxiv_2208_11864/Defs.lean`: Gaussian measure $\gamma_d$, Riesz potential kernel $N_{\beta/2}$, $I_\beta$, hyperbolic balls, $N$-finite families, class $\mathcal{G}$, Observation 1.1, and Lemma 1.1.
- `Papers/arxiv-2208.11864/GammaIntegrals.lean`: Cruz-Uribe–Fiorenza Lemma 3.26 (Lemma 2.1) and logarithmic-Beta/Gamma integrability (Lemmas 2.2–2.3).
- `Papers/arxiv-2208.11864/KernelHelpers.lean`, `KernelRepresentation.lean`, `KernelBounds.lean`: derivative representation, Hardy-inequality upper bound, and change-of-variables expansion $I + II + III$ for $|N_{\beta/2}(x,y)|$.
- `Papers/arxiv-2208.11864/LocalKernelIntegration.lean`: local kernel decomposition $\mathcal{K}_2 + \mathcal{K}_3$ on $B_h(x)$.
- `Papers/arxiv-2208.11864/LuxemburgNormAPI.lean`: variable Luxemburg norm duality, Hölder inequality, Hardy–Littlewood maximal operator, and $\gamma_d$-weighted vs. Lebesgue-weighted bridges.
- `Papers/arxiv-2208.11864/BerezhnoiOverlap.lean`: Theorem 1.1 ($LH(\mathbb{R}^d) \implies \mathcal{G}$) and Corollary 1.1 ($\mathcal{P}_{\gamma_d}^\infty \cap LH_0 \implies \mathcal{G}$).
- `Papers/arxiv-2208.11864/GlobalNegInnerKernel.lean`, `GlobalNegInner.lean`: $b = 2\langle x, y\rangle \le 0$ kernel bounds, modular bound, and boundedness of `globalNegInnerOp`.
- `Papers/arxiv-2208.11864/PerezMinimum.lean`, `UrbinaLemma.lean`, `PerezKernelP.lean`, `PerezKernelQ.lean`, `GlobalPosInnerTerms.lean`, `GlobalPosInnerKernel.lean`, `GlobalPosInner.lean`: Pérez minimum-$t_0$ estimates, Urbina Lemma 4.36, kernels $P$ and $Q$, and boundedness of `globalPosInnerOp`.
- `Papers/arxiv-2208.11864/AdmissibleCovering.lean`: countable admissible ball covering $\mathcal{F}$ and dilated family $\hat{\mathcal{F}}$ with bounded overlaps and Gaussian weight equivalence.
- `Papers/arxiv-2208.11864/LocalPart.lean`: dyadic-shell maximal domination and boundedness of `gaussianRieszLocal`.
- `Papers/arxiv-2208.11864/MainTheorem.lean`: global assembly, splitting, Theorem 1.2, constant-$L^p(\gamma_d)$ corollary, and non-vacuity witness.

Upstream shared foundations authored in `PaperLib/`:

- `PaperLib/Analysis/VariableLebesgue/LogHolder.lean`: `IsLocalLogHolder`, `IsLogHolderAtInf`, `IsLogHolder`, `MemPdLog`, `MemPGammaInf`, and exponential-weight equivalences.
- `PaperLib/Analysis/VariableLebesgue/MaximalLogHolder.lean`: `IsLogHolder.memClassB` and Hardy–Littlewood maximal boundedness under $\mathcal{P}_{\gamma_d}^\infty \cap LH_0$.

## Source & Attribution

- **Title:** *Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces*
- **Authors:** Eduard Navas, Ebner Pineda, Wilfredo O. Urbina
- **Original copyright:** Copyright (c) 2022 the authors (`arXiv:2208.11864`, 2022-08-25)
- **Canonical source:** `arXiv:2208.11864` (<https://arxiv.org/abs/2208.11864>)
- **Source license:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legalcode at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of warranties (§5):** The original work is provided on an "as-is" basis without representations or warranties of any kind, express, implied, statutory, or otherwise.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, theorem statements, and proofs from the source paper into Lean 4 under the Apache-2.0 license while preserving attribution under CC BY 4.0.
- **Non-endorsement:** The original authors are not affiliated with this formalization and no endorsement by the original authors is implied.
