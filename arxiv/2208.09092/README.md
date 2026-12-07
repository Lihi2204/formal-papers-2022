# On Target-Oriented Control of Hénon and Lozi Maps (`arXiv:2208.09092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Elena Braverman and Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`).

## Formalization Notes

Notes on Elena Braverman and Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`, `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`). All section and line references below refer strictly to compiled text before `\end{document}`.

### 1. Lozi `ℓ_∞` Stochastic Parameters (, Item 1, Line 1135)

- **Source location**: Section 3.2.2, Item 1 (`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`, lines 1134–1135, `arXiv:2208.09092v1`).
- **Note**: The inequality $\mathbb{E}[\ln \nu(n)] = \ln(2.4) + 0.5 \ln((1 - \alpha_1)^2 - \ell_1^2) < 0$ reduces to $\ell_1^2 > (1 - \alpha_1)^2 - 1 / 2.4^2 \approx (1 - \alpha_1)^2 - 0.1736$. For $\alpha_1 = 0.414$, $(1 - \alpha_1)^2 - 0.1736 \approx 0.1698$, whose square root is $\approx 0.4121$, whereas line 1135 sets $\ell_1 = 0.17$. With $\alpha_1 = 414/1000$ and $\ell_1 = 17/100$, $(2.4)^2 (0.586^2 - 0.17^2) = 1.81149696 > 1$, so $\mathbb{E}[\ln \nu(n)] \approx +0.2971 > 0$.
- **Lean counterexample**: `Papers.arxiv_2208_09092.lozi_stoch_linfty_paper_params_counterexample` in [`StochasticExamples.lean`](Papers/arxiv_2208_09092/StochasticExamples.lean).
- **Amended formalization**: Choosing $\ell_1 = 413/1000 \in (\sqrt{0.586^2 - 1/2.4^2}, 0.414)$ satisfies all admissibility conditions ($\ell_1 < \min\{\alpha_1, 1 - \alpha_1\}$ and $1 - \alpha_2 + \ell_2 \le 8(1 - \alpha_1 - \ell_1)$) together with $\mathbb{E}[\ln \nu(n)] < 0$, yielding local stochastic stabilization (`Papers.arxiv_2208_09092.lozi_stoch_linfty_repaired_stability`).

### 2. Lozi `ℓ_1` Single-Noise Parameters (, Item 2, Line 1211)

- **Source location**: Section 3.2.2, Item 2 (`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`, line 1211, `arXiv:2208.09092v1`).
- **Note**: Under $\mathbb{E}[\ln \nu(n)] = 0.5 \ln((1.4(1 - \alpha_1) + 0.3(1 - \alpha_2))^2 - (1.4 \ell_1)^2)$, the stated amplitudes are truncated slightly below the threshold where the argument drops below $1$:
  - For $(\alpha_1, \alpha_2, \ell_1) = (0.3, 0.8, 0.2039)$, $(1.4 \cdot 0.7 + 0.3 \cdot 0.2)^2 - (1.4 \cdot 0.2039)^2 \approx 1.0001126 > 1$ (exact threshold $\sqrt{1.04^2 - 1}/1.4 \approx 0.204041$), giving $\mathbb{E}[\ln \nu(n)] > 0$.
  - For $(\alpha_1, \alpha_2, \ell_1) = (0.27, 0.9, 0.2332)$, $(1.4 \cdot 0.73 + 0.3 \cdot 0.1)^2 - (1.4 \cdot 0.2332)^2 \approx 1.0001148 > 1$ (exact threshold $\sqrt{1.052^2 - 1}/1.4 \approx 0.233326$), giving $\mathbb{E}[\ln \nu(n)] > 0$.
- **Lean counterexample**: `Papers.arxiv_2208_09092.lozi_stoch_l1_paper_params_counterexample` in [`StochasticExamples.lean`](Papers/arxiv_2208_09092/StochasticExamples.lean).
- **Amended formalization**: Taking $\ell_1 = 205/1000$ and $\ell_1 = 234/1000$, respectively, yields $\mathbb{E}[\ln \nu(n)] < 0$ and local stochastic stabilization (`Papers.arxiv_2208_09092.lozi_stoch_l1_repaired_stability`).

### 3. Lozi `ℓ_1` Two-Noise Parameters (, Item 3, Line 1220)

- **Source location**: Section 3.2.2, Item 3 (`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`, line 1220, `arXiv:2208.09092v1`; compare `\eqref{def:d}` on line 767).
- **Note**: For $\alpha_1 = 0.27$ and $\alpha_2 = 0.9$, line 1220 takes $\ell_1 = 0.2$ and $\ell_2 = 0.55$ (printed as `$\ell_1=0.2$, $\ell_1=0.55$`):
  1. $\ell_2 = 0.55$ violates the standing boundedness/positivity condition $\ell_2 \in [0, \min\{\alpha_2, 1 - \alpha_2\}) = [0, 0.1)$ in `\eqref{def:d}`, causing $d_{2,n} = 0.9 + 0.55(+1) = 1.45 \notin (0, 1)$ with probability $1/2$.
  2. Because $1 - d_{2,n} = -0.45 < 0$ when $\chi_{2,n} = +1$, the true $\ell_1$ operator norm uses $|1 - d_{2,n}| = 0.45$ rather than $1 - d_{2,n}$, so the product over the four symmetric Rademacher outcomes is $1.497 \cdot 1.437 \cdot 0.937 \cdot 0.877 \approx 1.7677 > 1$ and the true expected logarithm is strictly positive ($\approx +0.1424 > 0$).
  3. Moreover, when $\alpha_1 = 0.27$, $\alpha_2 = 0.9$, and $\ell_1 = 0.2$, no $\ell_2 \in [0, 0.1)$ satisfies $\mathbb{E}[\ln \nu(n)] < 0$.
- **Lean counterexample**: `Papers.arxiv_2208_09092.lozi_stoch_l1_two_noise_paper_params_counterexample` in [`StochasticExamples.lean`](Papers/arxiv_2208_09092/StochasticExamples.lean).
- **Amended formalization**: The qualitative conclusion—that adding nonzero second-coordinate noise $\ell_2$ lowers the required first-coordinate amplitude $\ell_1$—holds within `\eqref{def:d}` at $\alpha_1 = 27/100$, $\alpha_2 = 9/10$, $\ell_1 = 233/1000$, and $\ell_2 = 9/100 \in [0, 1/10)$: single-noise ($\ell_2 = 0$) gives $\mathbb{E}[\ln \nu(n)] > 0$, whereas $\ell_2 = 9/100$ yields $\mathbb{E}[\ln \nu(n)] < 0$ and local stochastic stabilization (`Papers.arxiv_2208_09092.lozi_stoch_l1_two_noise_repaired_stability`).

### 4. Minor Numerical Threshold Notes (Sections 2.2.2 and 3.2.1)

- **Lozi global `ℓ_∞` threshold (, line 529)**: For $a = 1.4 = 7/5$, $1 - 1/(1 + a) = 7/12 = 0.58333\ldots > 0.5833$, so global contraction requires $\alpha > 7/12$ rather than $\alpha > 0.5833$. Formalized with exact threshold $7/12$ (`Papers.arxiv_2208_09092.lozi_global_linfty_sevenFifths_threeTenths`) and $584/1000$ (`Papers.arxiv_2208_09092.lozi_linfty_sevenFifths_threeTenths_concrete`) in [`Lozi.lean`](Papers/arxiv_2208_09092/Lozi.lean).
- **Hénon deterministic comparison threshold for $a = 2, b = 0.5, \alpha_2 = 0.8$ (Section 3.2.1, Item 4, line 1112)**: The Schur–Cohn condition $1 - \alpha_1 < 1 / (2ax^* + 0.2 \cdot 0.5)$ yields $\alpha_1 > 1 - 1/((\sqrt{33} - 1)/2 + 0.1) \approx 0.595515$, rather than `0.5801`. Formalized in `Papers.arxiv_2208_09092.henon_two_oneHalf_det_eigenvalue_threshold` in [`StochasticExamples.lean`](Papers/arxiv_2208_09092/StochasticExamples.lean).

## Source & Attribution

- **Title**: On Target-Oriented Control of Hénon and Lozi maps
- **Authors**: Elena Braverman (University of Calgary) and Alexandra Rodkina (The University of the West Indies, Mona Campus)
- **Source**: `arXiv:2208.09092v1` ([https://arxiv.org/abs/2208.09092](https://arxiv.org/abs/2208.09092)), `arXiv math.DS (2022)`, publication date `2022-08-18`, DOI `10.1080/10236198.2022.2088286` (`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`)
- **Copyright**: Copyright © 2022 Elena Braverman and Alexandra Rodkina (retained by the authors under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2208_09092.lean`, `Papers/arxiv_2208_09092/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, and proofs of the preprint into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Elena Braverman, Alexandra Rodkina, or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration across all modules is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero additional axioms, and zero unproven conjectures.
- **Compiled Scope & Omissions**: The formalization covers all mathematical definitions, theorems, propositions, lemmas, corollaries, norm-dependent stability estimates, and stochastic log-expectation computations in Sections 1–3 of `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex` (strictly prior to `\end{document}`), in `namespace Papers.arxiv_2208_09092`. Numerical bifurcation diagrams and trajectory simulations (Figures 1–7) are outside deductive scope.
- **Numerical Discrepancies (`## Formalization Notes`)**: Section 2.2.2 (`0.5833` vs exact `7/12`), Section 3.2.1 Item 4 (`0.5801` vs exact `≈ 0.5955`), and Section 3.2.2 Items 1–3 (`ℓ₁ = 0.17`, `ℓ₁ = 0.2039`, `ℓ₁ = 0.2332`, and `ℓ₁ = 0.2, ℓ₂ = 0.55`) contain numerical discrepancies documented with Lean counterexamples and repaired parameter theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | `GDEA-..._for_arxiv.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Sections 1–3 | [`Papers.arxiv_2208_09092`](Papers/arxiv_2208_09092/) | Re-exports all seven main paper modules (`Deterministic`, `Henon`, `HenonBasin`, `Lozi`, `MatrixNorms`, `Stochastic`, `StochasticExamples`) |
| Section 2.1 (General step-dependent VMTOC, local Lipschitz & $\ell_\infty$ stabilization, Mean Value linearization) | Lines 282–425 | [`Deterministic.lean`](Papers/arxiv_2208_09092/Deterministic.lean) | `vmtocStep`, `vmtocOrbit`, `IsAsymptoticallyStableInBall`, `vmtocOrbit_mem_ball_and_norm_le`, `vmtocOrbit_tendsto`, `isAsymptoticallyStableInBall_vmtoc`, `exists_diagonal_vmtoc_asymptoticallyStable`, `exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable`, `exists_diagonal_linfty_vmtoc_asymptoticallyStable`, `componentwise_lipschitz_of_fderiv_bound` |
| Sections 2.2–2.3 ($2 \times 2$ Schur–Cohn stability, adapted contraction norm, `ctrlMatrix` operator norms in $\ell_\infty/\ell_1/\ell_2$, diagonal norm bound) | Lines 444–715 | [`MatrixNorms.lean`](Papers/arxiv_2208_09092/MatrixNorms.lean) | `abs_eigenvalue_lt_one_iff_trace_det`, `exists_adapted_contraction_of_trace_det`, `exists_adapted_norm_contraction_of_trace_det`, `ctrlMatrix`, `linfty_opNorm_ctrlMatrix`, `l1_mulVec_ctrlMatrix_le`, `l2_opNorm_ctrlMatrix_le_iff`, `exists_l2_opNorm_ctrlMatrix_lt_one`, `exists_pos_norm_toLin_diagonal_le` |
| Sections 1, 2.2.1, 2.3.1, 3.2 (Hénon map, equilibria, constant/variable VMTOC in $\ell_\infty/\ell_1/\ell_2$ and arbitrary norms, bounded-noise stabilization) | Lines 114–127, 433–482, 569–663, 885–890 | [`Henon.lean`](Papers/arxiv_2208_09092/Henon.lean) | `henonMap`, `henonEqPos`, `henonEqNeg`, `henonMap_fixed_iff`, `henonEqPos_14_03_bounds`, `henon_const_schurCohn_iff`, `henon_const_vmtoc_locally_asymptoticallyStable`, `henon_var_linfty_asymptoticallyStable`, `henon_var_l1_asymptoticallyStable`, `henon_var_l2_asymptoticallyStable`, `henonVarThreshold`, `prop_henon_threshold`, `prop_henon`, `prop_henon_stoch` |
| Section 2.2.1 (Explicit basin of attraction $R < \frac{1}{2a(1-\alpha)} - x^*$ for constant Hénon VMTOC at $a=1.4, b=0.3, \beta=0$ in $\ell_\infty/\ell_1/\ell_2$) | Lines 469–472 | [`HenonBasin.lean`](Papers/arxiv_2208_09092/HenonBasin.lean), [`HenonBasinCerts.lean`](Papers/arxiv_2208_09092/HenonBasinCerts.lean), [`HenonBasinDecay.lean`](Papers/arxiv_2208_09092/HenonBasinDecay.lean), [`HenonBasinCertData.lean`](Papers/arxiv_2208_09092/HenonBasinCertData.lean) | `henon_const_14_03_beta_zero_explicit_basin`, `henon_const_14_03_beta_zero_explicit_basin_l1`, `henon_const_14_03_beta_zero_explicit_basin_l2`, `RegimeBCert`, `step1_invariance`, `stepS_invariant_and_decay`, `lyapunov_seq_tendsto_zero`, `certI1`–`certI5` |
| Sections 1, 2.2.2, 2.3.2, 3.2 (Lozi map, equilibria, constant/global/variable VMTOC in $\ell_\infty/\ell_1/\ell_2$ and arbitrary norms, bounded-noise stabilization) | Lines 128–142, 485–531, 666–734, 891–896 | [`Lozi.lean`](Papers/arxiv_2208_09092/Lozi.lean) | `loziMap`, `loziEqPos`, `loziEqNeg`, `loziMap_fixed_iff`, `loziEqPos_sevenFifths_threeTenths`, `lozi_const_schurCohn_iff`, `lozi_const_vmtoc_locally_asymptoticallyStable`, `lozi_global_linfty_vmtoc_contraction`, `lozi_global_linfty_vmtoc_tendsto`, `lozi_l1_vmtoc_asymptoticallyStable`, `lozi_l2_vmtoc_asymptoticallyStable`, `loziVarThreshold`, `prop_lozi_explicit`, `prop_lozi`, `prop_lozi_stoch`, `prop_lozi_stoch_solution` |
| Section 3.1 (Kolmogorov SLLN, local stochastic VMTOC stability in probability, canonical product noise spaces) | Lines 743–855 | [`Stochastic.lean`](Papers/arxiv_2208_09092/Stochastic.lean) | `stochControl`, `kolmogorov_slln`, `stochastic_vmtoc_local_stability`, `iidNoiseSpace`, `clampedNoise`, `rademacherNoiseSpace`, `uniformNoiseSpace`, `lozi_stochastic_vmtoc_rademacher_witness` |
| Sections 3.2.1–3.2.2 (Rademacher and uniform log-expectation formulas, stochastic Hénon/Lozi applications, counterexamples, and repairs) | Lines 897–1291 | [`StochasticExamples.lean`](Papers/arxiv_2208_09092/StochasticExamples.lean) | `integral_log_sub_mul_rademacher`, `integral_log_sub_two_clampedNoise_rademacher`, `integral_log_sub_mul_uniform`, `henon_stoch_linfty_rademacher_stability`, `henon_stoch_l1_rademacher_stability`, `henon_stoch_l1_uniform_stability`, `henon_two_oneHalf_stoch_l1_rademacher_stability`, `henon_two_oneHalf_det_eigenvalue_threshold`, `lozi_stoch_linfty_paper_params_counterexample`, `lozi_stoch_linfty_repaired_stability`, `lozi_stoch_l1_paper_params_counterexample`, `lozi_stoch_l1_repaired_stability`, `lozi_stoch_l1_two_noise_paper_params_counterexample`, `lozi_stoch_l1_two_noise_repaired_stability` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_09092'
lake exe axioms --module 'Papers.arxiv_2208_09092'
```
