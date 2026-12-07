# Some aspects of noise in binary classification with quantum circuits (`arXiv:2211.06492`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Some aspects of noise in binary classification with quantum circuits* by Yonghoon Lee, Doga Murat Kurkcuoglu, and Gabriel Nathan Perdue (`arXiv:2211.06492`).

## Source & Attribution

- **Title**: *Some aspects of noise in binary classification with quantum circuits*
- **Author(s)**: Yonghoon Lee, Doga Murat Kurkcuoglu, Gabriel Nathan Perdue
- **Copyright**: Copyright © 2022 Yonghoon Lee, Doga Murat Kurkcuoglu, Gabriel Nathan Perdue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06492 (`arXiv:2211.06492v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, assumptions, lemmas, remarks, and theorems of `arXiv:2211.06492` (Sections 2–3 and Appendices A–D) under standard Lean axioms, reusing canonical `Mathlib` carriers (`EuclideanSpace ℂ`, `Matrix.unitaryGroup`, `NormedSpace.exp`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.condExp`, `ConvexOn`) and shared `PaperLib` linear-algebra carriers (`PaperLib.LinearAlgebra.Matrix.Pauli` for the Pauli matrices $\sigma_1, \sigma_2, \sigma_3$ and `PaperLib.LinearAlgebra.Matrix.WalshHadamard` for iterated single-qubit Kronecker products `Matrix.qubitTensor` and `Matrix.bitsEquiv`).

### Module Structure

- `Papers/arxiv_2211_06492/Defs.lean`: `(n + 1)`-qubit Hilbert space block splits (`firstQubitEquiv`, `topBlock`, `botBlock`, `firstQubitKronecker`, `firstQubitOnly`), measurement operator $M_1$ (`measOp`), measurement probability $\mathbb{P}_\psi\{m^1 = 1\}$ (`measProb`), centered readout $m(x)$ (`centeredMeas`), expected readouts under random noise (`expectedMeasProb`, `expectedCenteredMeas`), Pauli matrices (`pauliMat`), matrix-exponential rotation gates $e^{-i (\theta/2) \sigma_j}$ (`pauliRotation`), and depolarizing Pauli distributions (`pauliProb`, `HasPauliLaw`, `pauliMeasure`).
- `Papers/arxiv_2211_06492/QubitNoise.lean`: Theorem 1 and Remark 1 (`remark_qubit_noise_part1`, `remark_qubit_noise_part2`, `thm_qubit_noise_part1`, `thm_qubit_noise_part2`), plus a concrete 2-qubit entangling CNOT witness (`thm_qubit_noise_witness`).
- `Papers/arxiv_2211_06492/RotationNoise.lean`: Gaussian trigonometric expectations (`integral_cos_add_gaussianReal`, `integral_sin_add_gaussianReal`), Lemma 1, Theorem 2, sign-preservation and $\mu = 0$ shrinkage corollaries (`thm_W_noise_sign_preserved`, `thm_W_noise_mu_zero`), a 2-qubit entangled joint witness (`thm_W_noise_witness`), and compiling counterexamples (`lem_m_theta_j_part_b_eq_counterexample`, `thm_W_noise_neg_eta_counterexample`).
- `Papers/arxiv_2211_06492/Regularization.lean`: Assumption 2 (`LossAssumption`), verification of hinge and logistic losses (`hingeLoss_satisfies_lossAssumption`, `logisticLoss_satisfies_lossAssumption`), Lemma 2, symmetrized penalty monotonicity (`regularizationLowerTerm_monotoneOn`), Theorem 3 using `MeasureTheory.condExp`, a 2-sample, 2-qubit entangled joint witness (`thm_regularization_witness`), and the $p = 1/4$ counterexample (`thm_regularization_quarter_counterexample`).
- `Papers/arxiv_2211_06492.lean`: top-level re-export umbrella module.

### Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2211_06492`) | Status |
| :--- | :--- | :--- |
| Measurement operator $M_1$ & readout $m(x)$ (Sec. 2.1, L145–161) | `measOp`, `measProb`, `centeredMeas` | Faithful |
| Noise model Eqs. (1)–(3) (Sec. 2.1–2.2, L170–180, L247–290) | `pauliMat`, `pauliRotation`, `pauliProb`, `HasPauliLaw` | Faithful |
| Theorem 1 (`\label{thm:qubit_noise}`, L188–206) | `thm_qubit_noise_part1`, `thm_qubit_noise_part2` | Faithful |
| Remark 1 (Sec. 2.2, L208–211) | `remark_qubit_noise_part1`, `remark_qubit_noise_part2` | Faithful |
| Lemma 1 (`\label{lem:m_theta_j}`, L589–600) | `lem_m_theta_j_part_a`, `lem_m_theta_j_part_b_zero`, `lem_m_theta_j_part_b_three`, `lem_m_theta_j_part_b_one_bound`, `lem_m_theta_j_part_b_two_bound` | Repaired (see Formalization Notes) |
| Theorem 2 (`\label{thm:W_noise}`, L293–302) | `thm_W_noise`, `thm_W_noise_additive`, `thm_W_noise_sign_preserved`, `thm_W_noise_mu_zero` | Clarified / Repaired (see Formalization Notes) |
| Assumption 1 (`\label{asm:noise}`, L387–400) | `HasPauliLaw`, `Matrix.qubitTensor` | Faithful |
| Assumption 2 (`\label{asm:ell}`, L404–412) | `LossAssumption`, `hingeLoss_satisfies_lossAssumption`, `logisticLoss_satisfies_lossAssumption` | Clarified boundary (see Formalization Notes) |
| Lemma 2 (`\label{lem:reg}`, L626–631) | `lem_reg_general`, `lem_reg`, `lem_reg_univ`, `regularizationLowerTerm_monotoneOn` | Faithful |
| Theorem 3 (`\label{thm:regularization}`, L418–428) | `thm_regularization_unfactored`, `thm_regularization`, `regularizationPenalty_ge` | Clarified / Repaired (see Formalization Notes) |

## Formalization Notes

During formalization of `arXiv:2211.06492` (`main.tex`), three statement discrepancies were identified and verified with compiling counterexamples under standard Lean axioms, together with sharp repairs that preserve all main conclusions:

1. **Lemma 1(b), `m^{01}(x) = m^{02}(x)` (`main.tex:597`, `arXiv:2211.06492`)**:
   The statement asserts $m^{01}(x) = m^{02}(x)$, while the exact expectations under $U_1 = e^{-i \frac{\mu + \varepsilon}{2} \sigma_1}$ and $U_1 = e^{-i \frac{\mu + \varepsilon}{2} \sigma_2}$ are
   $$m^{01}(x) = \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x) - \sin\mu \cdot e^{-\frac{1}{2}\tau^2} \mathrm{Im}\langle\Psi_1, \Psi_2\rangle,$$
   $$m^{02}(x) = \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x) + \sin\mu \cdot e^{-\frac{1}{2}\tau^2} \mathrm{Re}\langle\Psi_1, \Psi_2\rangle$$
   (`lem_m_theta_j_part_b_one_exact`, `lem_m_theta_j_part_b_two_exact`). On the 1-qubit state $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ with $W = I_2$, $\mu = \pi/2 \in [-\pi, \pi]$, and $\tau = 1 > 0$, we obtain $m^{01}(|+\rangle) = 0 \neq \frac{1}{2} e^{-1/2} = m^{02}(|+\rangle)$, formalized in `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_eq_counterexample`. Both $m^{01}(x)$ and $m^{02}(x)$ nevertheless obey the identical bound $|m^{0l}(x) - \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x)| \le \frac{1}{2}|\sin\mu| e^{-\frac{1}{2}\tau^2}$ (`lem_m_theta_j_part_b_one_bound`, `lem_m_theta_j_part_b_two_bound`), which suffices to prove Theorem 2.

2. **Theorem 2, sign condition $\eta > 0$ (`main.tex:293-302`, `arXiv:2211.06492`)**:
   Equations (2) and (3) define valid probability distributions on $\{0,1,2,3\}$ for all $p, q \in [0, 1/3]$. Whenever $\eta = (1 - 4p)(1 - 2q(1 - \cos\mu \cdot e^{-\frac{1}{2}\tau^2})) < 0$ and $q \sin\mu \neq 0$, the quantity $\delta = 2q|\sin\mu| e^{-\frac{1}{2}\tau^2} / \eta$ is strictly negative, so the closed interval $[m(x) - \delta, m(x) + \delta]$ is empty and $\tilde{m}(x) \in \eta \cdot [m(x) - \delta, m(x) + \delta]$ fails for every quantum state (formalized at interior valid parameters $p = 7/24$, $q = 1/6$, $\mu = \pi/2$, $\tau = 1$ in `Papers.arxiv_2211_06492.thm_W_noise_neg_eta_counterexample`). Under the sharp hypothesis $\eta > 0$ (which holds, for example, whenever $p < 1/4$ and $q < 1/4$), the exact interval inclusion holds (`Papers.arxiv_2211_06492.thm_W_noise`), and without any restriction on the sign of $\eta$ the additive bound $|\tilde{m}(x) - \eta m(x)| \le 2q|\sin\mu| e^{-\frac{1}{2}\tau^2}$ holds unconditionally (`Papers.arxiv_2211_06492.thm_W_noise_additive`). Likewise, the sign-preservation consequence (`main.tex:304`) requires $\eta > 0$ alongside $|m(x)| > \delta$ (`Papers.arxiv_2211_06492.thm_W_noise_sign_preserved`).

3. **Theorem 3, $p \neq 1/4$ for the factored form (`main.tex:418-428`, `arXiv:2211.06492`) and closed domain in Assumption 2 (`main.tex:404-410`)**:
   Assumption 1 permits $p = 1/4$ (uniform Pauli noise, $1 - 3p = p = 1/4$), where $\lambda = 4p / (1 - 4p)$ divides by zero and $(1 - 4p)[\hat{R}_N(\theta) + \lambda\hat{P}_N(\theta)] = 0$ cannot equal $\mathbb{E}[\tilde{R}_N(\theta) \mid \psi_{1:N}, Y_{1:N}] = \hat{P}_N(\theta) \ge 1$ for any $\lambda \in \mathbb{R}$ (`Papers.arxiv_2211_06492.thm_regularization_quarter_counterexample`). We formalize both the unfactored conditional expectation identity $(1 - 4p)\hat{R}_N(\theta) + 4p\hat{P}_N(\theta)$ valid for all $p \in [0, 1/3]$ (`Papers.arxiv_2211_06492.thm_regularization_unfactored`) and the factored form with $\lambda = 4p/(1 - 4p)$ under $p \neq 1/4$ (`Papers.arxiv_2211_06492.thm_regularization`). Because centered readouts $m_\theta(\psi_i) Y_i$ range over the closed interval $[-1/2, 1/2]$ (attaining $\pm 1/2$ on computational basis states), `LossAssumption` states Assumption 2 on $[-1/2, 1/2]$, which both hinge loss and normalized logistic loss (`main.tex:412`) satisfy on all of $\mathbb{R}$.
