# Anticorrelated Noise Injection for Improved Generalization (`arXiv:2202.02831v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled mathematical definition, lemma, proposition, theorem,
corollary, and key identity from Antonio Orvieto, Hans Kersting, Frank Proske, Francis Bach, and
Aurelien Lucchi, *Anticorrelated Noise Injection for Improved Generalization*
(`arXiv:2202.02831v3`, ICML 2022 / updated 2023-05-19), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Formalization Notes

This section records differences from the source statements and formalization conventions observed
in the compiled LaTeX source of Antonio Orvieto, Hans Kersting, Frank Proske, Francis Bach, and
Aurelien Lucchi, *Anticorrelated Noise Injection for Improved Generalization*
(`arXiv:2202.02831v3`, ICML 2022 / updated 2023-05-19, `{paper.tex,appendix.tex}`).
Items 1–8 are locally repairable mathematical discrepancies without overturning any main result;
each is witnessed by an explicit counterexample in
`Papers/arxiv_2202_02831/ErrataCounterexamples.lean` (proved under standard Lean axioms) alongside
the amended statement proved in the corresponding module. Item 9 records the domain-clamped PGD
dynamics and $\liminf$/$\limsup$ formulation used for Theorem 3.1 and Corollary 3.1.

---

### 1. Smoothness of the Modified Loss $\tilde{L}$ and Noise-Scale Bound (Theorem 2.1 & Appendix B)

- **Location**: `paper.tex:297-301` (Theorem 2.1) and `appendix.tex:95, 104, 152` (Appendix B,
  `arXiv:2202.02831v3`).
- **Source statement**: Theorem 2.1 assumes only that $L : \mathbb{R}^d \to \mathbb{R}$ is lower
  bounded with continuous fourth-order partial derivatives and $\beta$-Lipschitz third-order
  partial derivatives, sets $\eta = \Theta(\epsilon/\sigma^2) < 1/\beta$, and states the
  $O(\epsilon) + O(\sigma^3)$ bound without an explicit upper bound on $|\sigma|$ (while
  `appendix.tex:104` infers $\tilde{L}$ is $\beta$-smooth, `appendix.tex:152` additionally writes
  "since we assumed $L$ has Lipschitz gradients", and `appendix.tex:95` notes "under the
  assumption that $\sigma$ is smaller than $1$").
- **Note**: $\beta$-Lipschitz third-order partial derivatives do not imply that $\nabla L$
  or $\nabla \tilde{L}$ is globally Lipschitz, and even when $\nabla L$ is $L_1$-Lipschitz, the
  Lipschitz constant of $\nabla \tilde{L}$ depends on $L_1$, $d$, $\sigma^2$, and $\beta$ rather
  than $\beta$ alone. Moreover, without a bound on $|\sigma|$, the remainder term $O(\sigma^6)$ in
  the one-step descent bound grows faster than $O(|\sigma|^3)$ as $|\sigma| \to \infty$, so no
  uniform $C_\epsilon \epsilon + C_\sigma |\sigma|^3$ bound holds across all $\sigma \ne 0$.
- **Counterexamples**:
  - `Papers.arxiv_2202_02831.erratum_modifiedLoss_not_beta_smooth`
    (`ErrataCounterexamples.lean`) shows on $\mathbb{R}^1$ that (i) $L(x) = 2 x_0^2$ is lower
    bounded, $C^4$, has $1$-Lipschitz third derivative (identically $0$) and $4$-Lipschitz
    gradient, yet $\nabla \tilde{L}$ is not $1$-Lipschitz; and (ii) $L(x) = x_0^4$ is lower
    bounded, $C^4$, and has $24$-Lipschitz third derivative, yet $\nabla \tilde{L}$ is not
    globally $M$-Lipschitz for any $M \ge 0$.
  - `Papers.arxiv_2202_02831.erratum_implicit_reg_unbounded_sigma`
    (`ErrataCounterexamples.lean`) shows on $L(x) = \sin(x_0)$ that without an upper bound on
    $|\sigma|$, the uniform $C_\epsilon \epsilon + C_\sigma |\sigma|^3$ bound fails for arbitrarily
    large $\sigma$ even when $\eta \tilde{\beta} \le 1$.
- **Formalization**: Explicitly assume global $L_1$-Lipschitz continuity of $\nabla L$ (matching
  `appendix.tex:152`), derive the exact smoothness constant
  $\tilde{\beta} = L_1 + \frac{\sigma^2}{2} d \sqrt{d}\,\beta$
  (`lipschitzWith_gradient_modifiedLoss`), impose the step-size condition $\eta \tilde{\beta} \le 1$
  (covering $\eta < 1/\tilde{\beta}$ and $0 < \eta \le 1/\tilde{\beta}$ from `appendix.tex:121`),
  and assume $|\sigma| \le 1$ (`appendix.tex:95`) in `antiPgd_regularized_gradient_convergence`.

---

### 2. Conditional Variance of Anti-PGD (Appendix A)

- **Location**: `appendix.tex:38-55` (Appendix A, conditional variance of Anti-PGD, `arXiv:2202.02831v3`).
- **Source statement**: Appendix A writes
  $\operatorname{var}[z_{n+1}^{(i)} \mid z_n] = \eta^2 [\partial_i L(z_n)]^2 + \cdots$.
- **Note**: The right-hand side computes the uncentered conditional second moment
  $\mathbb{E}[(z_{n+1}^{(i)} - z_n^{(i)})^2 \mid z_n]$ rather than the centered conditional variance
  $\operatorname{var}[z_{n+1}^{(i)} \mid z_n] = \mathbb{E}[(z_{n+1}^{(i)} - \mathbb{E}[z_{n+1}^{(i)} \mid z_n])^2 \mid z_n]$,
  retaining the deterministic drift term $\eta^2 [\partial_i L(z_n)]^2$.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_anti_cond_var_linear`
  (`ErrataCounterexamples.lean`) evaluates the linear loss $L(z) = z_0$ on $\mathbb{R}^1$ with
  $\eta = 1$, $\sigma = 1$, where $z_{n+1} = z_n - e_0$ is deterministic with conditional variance
  $0$, while $\eta^2 [\partial_0 L(z_n)]^2 = 1 \ne 0$.
- **Formalization**: The conditional mean of Anti-PGD (`antiPgd_conditional_mean_error`), the exact
  mean-zero perturbation second-moment bound (`integral_norm_sq_antiPgdNoiseTerm_le`), and the
  conditional mean and variance of PGD (`pgd_conditional_mean_and_variance`) are proved cleanly
  in `ImplicitRegularizationTaylor.lean`.

---

### 3. Matrix Product Order in Corollary C.2

- **Location**: `appendix.tex:260` (Corollary C.2, `arXiv:2202.02831v3`).
- **Source statement**: For general matrices $A_k \in \mathbb{R}^{d \times d}$, Corollary C.2
  writes the summand as $(A_{i+1} - I)\left(\prod_{j=i+2}^k A_j\right) \xi_i$.
- **Note**: Under left-multiplication $w_{k+1} = A_k w_k + \varepsilon_k$, the telescoping
  difference in `appendix.tex:270` is
  $\left(\prod_{j=i+1}^k A_j\right) - \left(\prod_{j=i+2}^k A_j\right) = \left(\prod_{j=i+2}^k A_j\right)(A_{i+1} - I)$,
  with $(A_{i+1} - I)$ on the right rather than the left. For non-commuting matrices the two orders
  differ.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_cor_anti_variations_noncommuting`
  (`ErrataCounterexamples.lean`) exhibits explicit $2 \times 2$ matrices $A_0, A_1, A_2$ for which
  the left-factored formula differs from `linearDynIterates` at $k = 2$.
- **Formalization**: `LinearDynamics.lean` proves the exact right-factored identity for general matrices
  (`anti_variation_of_constants`) and the paper's left-factored order under pairwise commutativity
  (`anti_variation_of_constants_comm`), which holds in all scalar downstream applications
  $A_k = \rho_k I$.

---

### 4. Finite-$k$ Geometric-Sum Exponent in Corollary C.5

- **Location**: `appendix.tex:306` (Corollary C.5, `arXiv:2202.02831v3`).
- **Source statement**: For constant $\rho \in (0, 1)$ under anticorrelated noise, Corollary C.5
  (`appendix.tex:306`) prints
  $\mathbb{E}[\|w_{k+1}\|^2] = \rho^{2(k+1)} \|w_0\|^2 + \left(1 + \frac{(1 - \rho)^2(1 - \rho^{2(k+1)})}{1 - \rho^2}\right) d \sigma^2$.
- **Note**: The sum in Proposition C.4 (`appendix.tex:283`) runs over $i = 0, \dots, k - 1$
  ($k$ terms), so its geometric sum has numerator $1 - \rho^{2k}$, not $1 - \rho^{2(k+1)}$.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_cor_ito_discrete_const_exponent`
  (`ErrataCounterexamples.lean`) evaluates $d = 1$, $\rho = 1/2$, $\sigma = 1$, $w_0 = 0$, $k = 0$:
  the true value is $\mathbb{E}[\|w_1\|^2] = 1$, whereas the printed formula gives $5/4 \ne 1$.
- **Formalization**: `ito_discrete_const_anti` (`LinearDynamics.lean`) proves the exact finite-$k$ formula
  with $1 - \rho^{2k}$ and the unchanged $k \to \infty$ limit $\frac{2}{1 + \rho} d \sigma^2$
  (`ito_discrete_const_anti_tendsto`).

---

### 5. Bottom-Right Block of the Widening Valley Hessian

- **Location**: `paper.tex:376` (Eq. (11), `arXiv:2202.02831v3`).
- **Source statement**: The $(2, 2)$ entry of $\nabla^2 L(u, v)$ for
  $L(u, v) = \frac{1}{2} v^2 \|u\|^2$ is printed as $\|u\|$ (whereas Eq. (12)
  immediately below correctly writes $\operatorname{Tr}(\nabla^2 L(u, v)) = d v^2 + \|u\|^2$).
- **Note**: $\partial^2_{vv} \left(\frac{1}{2} v^2 \|u\|^2\right) = \|u\|^2$, not $\|u\|$.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_wv_hessian_bottom_right`
  (`ErrataCounterexamples.lean`) evaluates the Hessian operator at $u = (2) \in \mathbb{R}^1$,
  $v = 0$, obtaining $4 = \|u\|^2 \ne 2 = \|u\|$.
- **Formalization**: `wideningValley_hessianOperator_apply` and `wideningValley_hessian_trace_eq`
  (`WideningValleyLandscape.lean`) prove the exact Hessian operator and trace $d v^2 + \|u\|^2$.

---

### 6. Factor of $2$ and Dimension Threshold in Theorem 3.1 Part 1 / Appendix C.2

- **Location**: `paper.tex:421` (Theorem 3.1 Part 1) and `appendix.tex:436, 441, 449`
  (Appendix C.2, `arXiv:2202.02831v3`).
- **Source statement**: With $\rho = \frac{\alpha^3 D - 2 \sigma^2}{\alpha^3 D}$, `appendix.tex:436`
  writes $\frac{d \sigma^2}{1 - \rho^2} = \frac{d D^2 \alpha^6}{2 D \alpha^3 - 2 \sigma^2}$,
  `appendix.tex:441` concludes that this limit lies in $\left(\frac{d D \alpha^3}{2}, d D \alpha^3\right)$,
  `appendix.tex:449` deduces the dimension requirement $d \ge \frac{2}{\alpha^4}$, and
  `paper.tex:421` states $d \ge \frac{2}{\alpha^2}$.
- **Note**: Expanding $1 - \rho^2 = (1 - \rho)(1 + \rho)$ yields
  $1 - \rho^2 = \frac{4 \sigma^2 (\alpha^3 D - \sigma^2)}{\alpha^6 D^2}$, so
  $\frac{d \sigma^2}{1 - \rho^2} = \frac{d D^2 \alpha^6}{4 D \alpha^3 - 4 \sigma^2}$ — half the
  printed formula. Over $\sigma^2 \in (0, \alpha^3 D / 2]$, this value lies in
  $\left(\frac{d D \alpha^3}{4}, \frac{d D \alpha^3}{2}\right]$, so ensuring the lower bound
  exceeds $D / \alpha$ for all admissible $\sigma^2$ requires $d \ge \frac{4}{\alpha^4}$.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_wv_pgd_surrogate_factor_two`
  (`ErrataCounterexamples.lean`) proves the exact factor-of-2 mismatch for all admissible
  parameters, refutes the open interval $\left(\frac{d D \alpha^3}{2}, d D \alpha^3\right)$, and
  gives explicit witnesses at $\alpha = 1/2, D = 1, \sigma = 1/8$ showing that both
  $d = 8 = 2 / \alpha^2$ and $d = 32 = 2 / \alpha^4$ give a surrogate limit strictly below $D / \alpha$.
- **Formalization**: `wvPgdClamped_liminf_ge`, `wvPgdClamped_liminf_gt`, `wvPgd_exits_domain`
  (`WideningValleyLandscape.lean`), and `wvPgdClamped_hessian_trace_liminf_ge`
  (`WideningValley.lean`) prove the sharp lower bound $\frac{d D^2 \alpha^6}{4 D \alpha^3 - 4 \sigma^2}$
  and exit from $\mathcal{D}_\alpha$ under the exact threshold $d \ge \frac{4}{\alpha^4}$.

---

### 7. Reversed Contraction Interval and One-Step $v$-Bound in Appendix C.2

- **Location**: `appendix.tex:458-460` (Appendix C.2, `arXiv:2202.02831v3`).
- **Source statement**: For $\alpha \in (0, 1)$ and $\|u_k\|^2 \in [\alpha D, D / \alpha]$ with
  $\eta = \frac{\alpha}{2D}$, `appendix.tex:458` writes
  $(1 - \eta \|u_k\|^2) \in \left(1 - \frac{\alpha^2}{2}, \frac{1}{2}\right)$ and `appendix.tex:460`
  writes the one-step recursion $|v_{k+1}| \le \frac{1}{2} |v_k| + 2 \sigma \varepsilon_k^v$ to
  deduce $|v_k| \le 4 \sigma$.
- **Note**: Since $\alpha \in (0, 1)$, $\frac{1}{2} < 1 - \frac{\alpha^2}{2}$, so the
  printed interval is empty, and the contraction factor can exceed $\frac{1}{2}$, causing the
  one-step inequality $|v_{k+1}| \le \frac{1}{2} |v_k| + 2\sigma$ to fail (apart from the extra
  factor $\varepsilon_k^v$).
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_wv_anti_v_contraction_interval`
  (`ErrataCounterexamples.lean`) proves that $\left(1 - \frac{\alpha^2}{2}, \frac{1}{2}\right) = \emptyset$
  for all $\alpha \in (0, 1)$ and constructs an explicit widening-valley state inside $\mathcal{D}_\alpha$
  violating $|v_{k+1}| \le \frac{1}{2} |v_k| + 2 \sigma$.
- **Formalization**: The claimed global bound $|v_k| \le 4 \sigma$ remains true — in fact unconditionally
  for the exact unclamped Anti-PGD dynamics — via the anticorrelated shift $y_k = v_{k+1} - \xi_k^v$
  proved in `WideningValley.lean` (`wvAntiPgd_second_moment_le`, `wvAntiPgd_limsup_le`, and
  `wvAntiPgd_hessian_trace_limsup_le`).

---

### 8. Cross-Term Factor in One-Hidden-Unit Linear Network Loss

- **Location**: `paper.tex:482, 484` (Eq. (18), `arXiv:2202.02831v3`).
- **Source statement**: Dividing $2 L(u, v) = \mathbb{E}_i[(y^i)^2] - 2 v \cdot u^\top \mathbb{E}[y^i x^i] + v^2 \|u\|^2$
  by $2$ and dropping the constant term, `paper.tex:484` prints
  $L(u, v) = \frac{1}{2} v^2 \|u\|^2 - 2 v \cdot u_{1:m}^\top \mathbb{E}[y^i x^i_{1:m}]$.
- **Note**: Dividing the cross term $-2 v \cdot u^\top \mathbb{E}[y^i x^i]$ by $2$ gives
  $-v \cdot u_{1:m}^\top \mathbb{E}[y^i x^i_{1:m}]$, not $-2 v \cdot u_{1:m}^\top \mathbb{E}[y^i x^i_{1:m}]$.
- **Counterexample**: `Papers.arxiv_2202_02831.erratum_sparse_loss_cross_coeff`
  (`ErrataCounterexamples.lean`) exhibits an explicit $4 \times 4$ Hadamard isotropic sparse
  dataset ($M = 4, m = 2, d = 2$, satisfying the standing hypothesis $d, m > 1$ of `paper.tex:454`)
  where the true excess loss is $-1/2$ while the printed formula gives $-3/2$.
- **Formalization**: `linearNetwork_oneHiddenUnit_loss_eq` (`WideningValley.lean`) proves the exact
  identity with the true coefficient $-v$.

---

### 9. Domain-Clamped PGD Dynamics and $\liminf$/$\limsup$ Formulation (Theorem 3.1 & Corollary 3.1)

- **Location**: `paper.tex:413-448` (Theorem 3.1 and Corollary 3.1, `arXiv:2202.02831v3`).
- **Source statement**: Theorem 3.1 and Corollary 3.1 state asymptotic bounds in terms of
  $\lim_{n \to \infty} \mathbb{E}[\|u_n\|^2]$ and
  $\lim_{n \to \infty} \mathbb{E}[\operatorname{Tr}(\nabla^2 L(w_n))]$ while working inside the
  stability domain $\mathcal{D}_\alpha = \{(u, v) : \|u\|^2 \in (\alpha D, D / \alpha)\}$ to
  characterize how PGD and Anti-PGD exit $\mathcal{D}_\alpha$.
- **Formalization**:
  - For Theorem 3.1 Part 1 (`wvPgdClamped_liminf_ge`, `wvPgdClamped_liminf_gt` in
    `WideningValleyLandscape.lean`) and Corollary 3.1 Part 2
    (`wvPgdClamped_hessian_trace_liminf_ge` in `WideningValley.lean`), the asymptotic $\liminf$
    lower bounds are proved for the $\mathcal{D}_\alpha$-clamped PGD dynamics
    `wvPgdClampedIterates` (which keeps the contraction factor within the $\mathcal{D}_\alpha$
    stability regime used in Appendix C.2). From this, `wvPgd_exits_domain` proves that the exact
    unclamped PGD dynamics (`pgdIterates₀`) cannot remain inside $\mathcal{D}_\alpha$ for all
    steps.
  - For Theorem 3.1 Part 2 (`wvAntiPgd_second_moment_le`, `wvAntiPgd_limsup_le`) and
    Corollary 3.1 Part 1 (`wvAntiPgd_hessian_trace_limsup_le`), the upper bounds are proved
    unconditionally for the exact unclamped Anti-PGD dynamics without domain clamping.
  - Because existence of the exact limit $\lim_{n \to \infty}$ is not established for the coupled
    nonlinear widening-valley dynamics, the formalization uses $\liminf$ for the PGD lower bounds
    and $\limsup$ for the Anti-PGD upper bounds in place of $\lim$.

## Source & Attribution

- **Title**: *Anticorrelated Noise Injection for Improved Generalization*
- **Author(s)**: Antonio Orvieto, Hans Kersting, Frank Proske, Francis Bach, Aurelien Lucchi
- **Copyright**: Copyright © 2022 Antonio Orvieto, Hans Kersting, Frank Proske, Francis Bach, Aurelien Lucchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02831 (`arXiv:2202.02831v3`, ICML 2022 / updated 2023-05-19); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical results in Sections 2–3 and Appendices A–C of
  `arXiv:2202.02831v3` (ICML 2022 / updated 2023-05-19, `paper.tex` and
  `appendix.tex`). Empirical simulation sections and plots (Sections 3.2 and 4, Appendix D —
  quadratic regression, matrix sensing, and CIFAR-10 ResNet-18 experiments) and the prose-only
  conclusion (Section 5) contain no mathematical theorems to formalize.
- **Formalization notes**: Eight locally repairable mathematical discrepancies in the compiled
  source (with explicit counterexamples proved in
  `Papers/arxiv_2202_02831/ErrataCounterexamples.lean` and sharp amended statements proved in the
  corresponding modules) and the domain-clamped PGD / $\liminf$–$\limsup$ formulation for Theorem 3.1
  and Corollary 3.1 are documented in [Formalization Notes](#formalization-notes).

## Module Structure

All declarations live in `namespace Papers.arxiv_2202_02831`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2202_02831/Defs.lean` | Symmetric centered Bernoulli noise (`IsSymmetricBernoulliNoise`), canonical product probability space (`canonicalBernoulliMeasure`, `canonicalBernoulliNoise`), GD / PGD / Anti-PGD / `z`-iterates, lag-1 anticorrelation identity (`anticorrelated_increment_cov`), and Hessian-trace regularized modified loss (`modifiedLoss`). |
| `Papers/arxiv_2202_02831/ImplicitRegularizationTaylor.lean` | Derivative and Laplacian bounds, Clairaut identity (`gradient_laplacian_coord_eq`), global smoothness of `modifiedLoss` (`lipschitzWith_gradient_modifiedLoss`), coordinate-wise Taylor decomposition and remainder bound (`norm_antiPgdTaylorRemainder_le`), conditional mean bias of Anti-PGD (`antiPgd_conditional_mean_error`), and conditional mean/variance of PGD (`pgd_conditional_mean_and_variance`). |
| `Papers/arxiv_2202_02831/ImplicitRegularization.lean` | Measurability and independence of `z_n`, one-step descent (`antiPgd_one_step_descent`), telescoping bound (`antiPgd_regularized_gradient_bound`), Theorem 2.1 (`antiPgd_regularized_gradient_convergence`), non-vacuity witness (`exists_implicit_reg_witness`), and Section 2.3 label-noise gradient identity (`labelNoise_gradient_eq`). |
| `Papers/arxiv_2202_02831/PacBayes.lean` | Theorem 2.2 expected-sharpness PAC-Bayes bound (`pacBayes_expected_sharpness_bound_Icc`, `pacBayes_expected_sharpness_bound`), exact quadratic expected-sharpness Hessian-trace identity (`expected_sharpness_quadratic_eq`, `expected_sharpness_quadratic_bernoulli`), and non-vacuity witness (`exists_pacBayes_expected_sharpness_witness`). |
| `Papers/arxiv_2202_02831/LinearDynamics.lean` | Variation of constants (Lemma C.1, `variation_of_constants`), anticorrelated variation of constants (Corollary C.2 & Remark C.3, `anti_variation_of_constants`, `anti_variation_of_constants_comm`), discrete Itô-like second-moment identities (Proposition C.4, `ito_discrete_anti`, `ito_discrete_std`), constant-contraction limits and reversed trend (Corollary C.5 & Remark C.6, `ito_discrete_const_anti_tendsto`, `ito_discrete_const_std_tendsto`), and uniform `2 d σ^2` limit bounds for deterministic and adapted stochastic contractions (Proposition C.7, `ito_discrete_all_rho_deterministic`, `ito_discrete_all_rho_adapted`). |
| `Papers/arxiv_2202_02831/WideningValleyLandscape.lean` | Widening valley loss `L(u, v) = (1/2) v^2 ‖u‖^2`, exact gradient, Hessian operator, trace, Laplacian, GD fixed-point property, coupled PGD/Anti-PGD dynamics, Theorem 3.1 Part 1 (`wvPgdClamped_liminf_ge`, `wvPgdClamped_liminf_gt`, `wvPgd_exits_domain`), and zero-noise phase transition (Remark C.8, `wvPgd_phase_transition_zero`). |
| `Papers/arxiv_2202_02831/WideningValley.lean` | Theorem 3.1 Part 2 unconditional Anti-PGD upper bound (`wvAntiPgd_second_moment_le`, `wvAntiPgd_limsup_le`), Corollary 3.1 Hessian trace separation (`wvAntiPgd_hessian_trace_limsup_le`, `wvPgdClamped_hessian_trace_liminf_ge`), Section 3.4 one-hidden-unit linear network reduction (`linearNetwork_oneHiddenUnit_loss_eq`), and joint non-vacuity witness (`exists_wideningValley_witness`). |
| `Papers/arxiv_2202_02831/ErrataCounterexamples.lean` | Nine explicit counterexamples witnessing items 1–8 catalogued in `## Formalization Notes`. |

## Paper-to-Lean Theorem Map

| Paper item (`arXiv:2202.02831v3`) | Lean declaration (`Papers.arxiv_2202_02831.*`) |
| --- | --- |
| Lag-1 anticorrelation identity (`paper.tex:259-260`) | `anticorrelated_increment_cov` |
| Change of variables $z_n = w_n - \xi_n$ (Eq. (3)) | `antiPgdIterates_sub_eq_antiPgdZIterates` |
| Conditional mean bias (Eq. (5), `paper.tex:278-281`) | `antiPgd_conditional_mean_error` |
| Theorem 2.1 (`paper.tex:296-304`) | `antiPgd_regularized_gradient_bound`, `antiPgd_regularized_gradient_convergence` |
| Theorem 2.2 (`paper.tex:312-321`) | `pacBayes_expected_sharpness_bound_Icc`, `pacBayes_expected_sharpness_bound` |
| Expected sharpness trace formula (Eq. (8), `paper.tex:327`) | `expected_sharpness_quadratic_eq`, `expected_sharpness_quadratic_bernoulli` |
| Label-noise gradient identity (Eq. (9), `paper.tex:350`) | `labelNoise_gradient_eq` |
| Widening valley gradient, Hessian, and trace (Eqs. (11)–(12)) | `wideningValley_gradient_eq`, `wideningValley_hessianOperator_apply`, `wideningValley_hessian_trace_eq`, `wideningValley_laplacian_eq` |
| Theorem 3.1 Part 1 (Eq. (13)) | `wvPgdClamped_liminf_ge`, `wvPgdClamped_liminf_gt`, `wvPgd_exits_domain` |
| Theorem 3.1 Part 2 (Eq. (14)) | `wvAntiPgd_second_moment_le`, `wvAntiPgd_limsup_le` |
| Corollary 3.1 (`paper.tex:438-448`) | `wvAntiPgd_hessian_trace_limsup_le`, `wvPgdClamped_hessian_trace_liminf_ge` |
| One-hidden-unit linear network (Eq. (18), `paper.tex:458-485`) | `linearNetwork_oneHiddenUnit_loss_eq` |
| PGD conditional mean & variance (Appendix A, `appendix.tex:19-34`) | `pgd_conditional_mean_and_variance` |
| Lemma C.1 (`appendix.tex:236-242`) | `variation_of_constants` |
| Corollary C.2 & Remark C.3 (`appendix.tex:256-275`) | `anti_variation_of_constants`, `anti_variation_of_constants_comm`, `anti_variation_of_constants_of_eq_one` |
| Proposition C.4 (`appendix.tex:280-290`) | `ito_discrete_anti`, `ito_discrete_std` |
| Corollary C.5 & Remark C.6 (`appendix.tex:306`) | `ito_discrete_const_anti`, `ito_discrete_const_anti_tendsto`, `ito_discrete_const_std`, `ito_discrete_const_std_tendsto`, `reversed_trend_anti_strictAntiOn`, `reversed_trend_std_strictMonoOn` |
| Proposition C.7 (`appendix.tex:342-348`) | `ito_discrete_all_rho_deterministic`, `ito_discrete_all_rho_adapted_step`, `ito_discrete_all_rho_adapted` |
| Remark C.8 — Phase transition (`appendix.tex:444-446`) | `wvPgd_phase_transition_zero` |
