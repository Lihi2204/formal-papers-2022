# Uniform Entropy and Energy Bounds for Fully Non-Linear Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Uniform entropy and energy bounds for fully non-linear equations** by Bin Guo and Duong H. Phong (`arXiv:2207.08983v1`).

## Source & Attribution

- **Title**: *Uniform entropy and energy bounds for fully non-linear equations*
- **Author(s)**: Bin Guo, Duong H. Phong
- **Copyright**: Copyright © 2022 Bin Guo, Duong H. Phong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08983 (`arXiv:2207.08983v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All compiled definitions, structural conditions, auxiliary analytic estimates, lemmas (Lemmas 1–3), and main theorems (Theorems 1–3) in `arXiv:2207.08983v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical compact Kähler manifold, smooth differential-form, and Gårding cone carriers:

1. **Admissible cone operators & linearized operator (`Operator.lean`)**: formalizes conditions (1)–(4) on symmetric open cones $\Gamma_n \subseteq \Gamma \subseteq \Gamma_1 \subset \mathbb{R}^n$ and degree-$1$ homogeneous elliptic operators $f : \Gamma \to \mathbb{R}_+$ with $\prod_{j=1}^n \partial f / \partial \lambda_j \ge \gamma > 0$, Euler's homogeneity identity, coordinate-free $C^2$ complex Hessians $i\partial\bar{\partial}\varphi$, the relative Hermitian endomorphism $h_\varphi$ and its eigenvalues $\lambda[h_\varphi]$, and the linearized operator $\Box_{\omega_\varphi} u = G^{i\bar{j}} u_{i\bar{j}}$.
2. **Auxiliary analytic estimates & Lemmas 1–2 (`AuxiliaryEstimates.lean`)**: proves smooth positive density approximation on compact manifolds, uniform Tian $\alpha$-invariant exponential integrability under $\omega \le \kappa \omega_X$, the weighted Hölder–Young inequality, the uniform $L^1(X, \omega_X^n)$ bound $\int_X |\varphi| \omega_X^n \le C_0$ (**Lemma 1**), logarithmic sublevel decay $\phi(s) \le C_1 (\log s)^{-p}$ (**Lemma 2**, (3.3)), and De Giorgi superlevel iteration.
3. **Sublevel auxiliary Monge–Ampère barrier (`SublevelBarrier.lean`)**: proves the concave auxiliary barrier differential inequality and sublevel Monge–Ampère comparison estimate (equations (3.4)–(3.11), Steps 1–2 and the opening estimate of Step 3 of Theorem 1).
4. **Uniform Trudinger-like and energy-like inequalities (`EntropyEnergy.lean`)**: proves **Theorem 1** for all $p > 0$ ($p < n$, $p = n$, and $p > n$) via the sublevel auxiliary Monge–Ampère comparison method, bypassing the Alexandrov–Bakelman–Pucci maximum principle.
5. **Uniform $L^\infty$ bound for $p > n$ (`UniformLinfty.lean`)**: proves **Theorem 2**, establishing $\sup_X |\varphi| \le C$ uniformly in $\omega \le \kappa \omega_X$ whenever $p > n$.
6. **Mean-value inequality for $\Box_{\omega_\varphi}$ (`MeanValueInequality.lean`)**: proves **Lemma 3**, bounding $\sup_X u$ by $C(1 + \frac{c_\omega^n}{V_\omega} \int_X |u| e^{nF} \omega_X^n)$ whenever $\Box_{\omega_\varphi} u \ge -a$ ($a \ge 0$).
7. **Coupled nonlinear–linearized systems (`CoupledSystem.lean`)**: proves **Theorem 3**, giving uniform $C^0$ bounds on $\varphi$ and upper/lower bounds on $F_\omega$ for $C^2$ solutions $(\varphi, F_\omega)$ of the coupled system (2.9) for any $p > 0$ (in particular $p \in (0, n]$) under $\theta \ge -K_2 \omega$ and $\theta \le K_3 \omega$ ($K_3 \in \mathbb{R}$), together with joint intended-domain non-vacuity checks on arbitrary compact Kähler manifolds and concretely on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$.
8. **Necessity of entropy dependence for $\alpha$ in Theorem 1 (`TrudingerCounterexample.lean`)**: constructs a concrete family of smooth Kähler potentials on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$ proving that the Trudinger exponent $\alpha > 0$ in Theorem 1 (equation (2.4), Section 2) cannot be chosen independently of the entropy bound $K$.

## Formalization Notes

- **Parameter dependence of $\alpha$ in Theorem 1 (Section 2, `arXiv:2207.08983v1`)**: The statement of Theorem 1 lists the Trudinger exponent $\alpha > 0$ in (2.4) as depending only on $(n, p, \gamma, c_\omega^n/V_\omega, \kappa)$, omitting the entropy upper bound $K$ (as well as $\omega_X$ and $q$). In the paper's own proof (Section 3, Step 4), $\alpha$ is chosen via $(2 C_6)^{1/n} C_9 (c_\omega^n/V_\omega)^{(n+a)/n^2} \alpha < \alpha(X, \kappa\omega_X)$, where $C_6$ depends on $K, \omega_X, q$ and $\alpha(X, \kappa\omega_X)$ depends on $\omega_X, \kappa$. In fact, an entropy-independent $\alpha > 0$ is impossible even for fixed $(X, \omega_X) = (\mathbb{CP}^1, \omega_{\mathrm{FS}})$, $n = 1$, $\omega = \omega_{\mathrm{FS}}$ ($\kappa = 1$), Monge–Ampère ($\gamma = 1$), $c_\omega = 1$, $p = 1/2$, and $q = 2$: this is formally proved under standard Lean axioms in `Papers.arxiv_2207_08983.theorem1_alpha_must_depend_on_entropy` and `Papers.arxiv_2207_08983.theorem1_no_entropy_independent_alpha` (`TrudingerCounterexample.lean`). Our main formalization `Papers.arxiv_2207_08983.theorem1_trudinger_and_energy` proves the sharp repaired statement matching Section 3, Step 4, in which $\alpha, C_T, C_e > 0$ depend on $(n, p, q, \omega_X, \kappa, \gamma, M_{\mathrm{vol}}, K)$ uniformly over all admissible cone operators $(\Gamma, f)$, Kähler metrics $\omega \le \kappa\omega_X$, and $C^2$ solutions $(\varphi, F_\omega)$; all downstream results (Theorems 2–3 and Lemma 3) follow unchanged.

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| Section 1 (1.3), Section 2 ((2.1)–(2.2)) | Admissible cone operators, $C^2$ complex Hessians, relative eigenvalues, $\Box_{\omega_\varphi}$ | `Papers/arxiv_2207_08983/Operator.lean` (`IsAdmissibleConeOperator`, `c2IDelDelBarAt`, `relEigenvalues`, `boxOp`, `boxOp_smooth_potential_ge`) |
| Section 3 (Lemma 1, Lemma 2 (3.3), (3.13)–(3.14)), Section 4 (De Giorgi) | Smooth density approximation, uniform Tian $\alpha$-invariant, Hölder–Young, Lemmas 1–2, De Giorgi iteration | `Papers/arxiv_2207_08983/AuxiliaryEstimates.lean` (`exists_uniform_tian_alpha_of_le_smul`, `holderYoung_rpow_exp_scaled`, `lemma1_integral_abs_le`, `lemma2_sublevel_decay`, `deGiorgi_superlevel_vanish`) |
| Section 3 (Steps 1–2, (3.4)–(3.11)) | Concave auxiliary barrier & sublevel Monge–Ampère comparison | `Papers/arxiv_2207_08983/SublevelBarrier.lean` (`boxOp_neg_rpow_shift_ge`, `exists_aux_mongeAmpere_sublevel_bound`) |
| Section 2 (Theorem 1, (2.3)–(2.5)), Section 3 (Steps 3–4, (3.12)–(3.27)) | Theorem 1: uniform Trudinger-like and energy-like inequalities for all $p > 0$ | `Papers/arxiv_2207_08983/EntropyEnergy.lean` (`theorem1_trudinger_and_energy`) |
| Section 2 (Theorem 1, (2.4)) | Counterexample showing $\alpha$ in Theorem 1 must depend on the entropy bound $K$ | `Papers/arxiv_2207_08983/TrudingerCounterexample.lean` (`theorem1_alpha_must_depend_on_entropy`, `theorem1_no_entropy_independent_alpha`) |
| Section 2 (Theorem 2, (2.7)–(2.8)) | Theorem 2: uniform $L^\infty$ bound $\sup_X \lvert\varphi\rvert \le C$ for $p > n$ | `Papers/arxiv_2207_08983/UniformLinfty.lean` (`theorem2_linfty_estimate`) |
| Section 4 (Lemma 3, (4.4)–(4.8)) | Lemma 3: mean-value type inequality for $\Box_{\omega_\varphi} u \ge -a$ | `Papers/arxiv_2207_08983/MeanValueInequality.lean` (`exists_aux_mongeAmpere_superlevel_shifted_bound`, `lemma3_mean_value_inequality`) |
| Section 2 (Theorem 3, (2.9)–(2.11)), Section 4 ((4.1)–(4.3)) | Theorem 3: uniform $C^0$ bounds for coupled systems & non-vacuity checks | `Papers/arxiv_2207_08983/CoupledSystem.lean` (`theorem3_coupled_system_estimate`, `theorem3_coupled_system_lower_bound`, `coupledSystem_intended_domain_witness`, `coupledSystem_fubiniStudy_witness`) |
