# Formalization of `arXiv:2203.00711v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Radu Ioan Boț and Mikhail A. Karapetyants**, *"A fast continuous time approach with time scaling for nonsmooth convex optimization"* (`arXiv:2203.00711v1`, `timescalingnonsmooth20220227.tex`).

## Formalization Notes

The notes below record four minor mathematical discrepancies identified in the compiled LaTeX source `timescalingnonsmooth20220227.tex` (`arXiv:2203.00711v1`, Radu Ioan Boț and Mikhail A. Karapetyants, *"A fast continuous time approach with time scaling for nonsmooth convex optimization"*), together with the sharp amended statements formalized in Lean 4 and concrete counterexamples verified in `Papers/arxiv_2203_00711/ErrataWitnesses.lean`.

### 1. Section 1.4, Theorem 1 (lines 255–257): Local absolute continuity of $\lambda$ when $\beta > 0$

- **Compiled statement**: Theorem 1 assumes that $\beta : [t_0, +\infty) \to [0, +\infty)$ is twice continuously differentiable with either $\beta(t) > 0$ for all $t \ge t_0$ or $\beta(t) = 0$ for all $t \ge t_0$, that $b, \lambda : [t_0, +\infty) \to (0, +\infty)$ are differentiable (from Section 1, line 87), and that $\lambda(t) \ge \lambda_0 > 0$, concluding existence and uniqueness of a strong global solution $x : [t_0, +\infty) \to H$.
- **Note**: For a strong global solution in $W^{2,1}_{\mathrm{loc}}([t_0, +\infty); H)$, the velocity $\dot x$ is locally absolutely continuous on $[t_0, +\infty)$. When $\beta(t) > 0$, the first-order reformulation $\dot x(t) = -z(t) - \beta(t)\nabla\Phi_{\lambda(t)}(x(t))$ (line 222) requires $t \mapsto \nabla\Phi_{\lambda(t)}(x(t))$ to be locally absolutely continuous, which fails if $\lambda$ is differentiable everywhere without $\dot\lambda$ being locally integrable.
- **Counterexample (`errata1_theorem1_counterexample`)**: On $H = \mathbb{R}$ with $\Phi(z) = z^2 / 2$, $t_0 = 1$, $\alpha = 1$, $\beta \equiv 1$, $b \equiv 1$, $(x_0, u_0) = (1, 0)$, and the everywhere differentiable schedule
  $$\lambda(t) = 2 + \frac{(t - 1)^2}{1 + (t - 1)^2} \sin\!\left(\frac{\pi}{2(t - 1)^2}\right) \quad (t \neq 1), \qquad \lambda(1) = 2,$$
  all standing assumptions hold ($\lambda(t) \ge 1$ everywhere), and there is a unique global $(x, z)$ ODE solution, yet no $W^{2,1}_{\mathrm{loc}}([1, +\infty); \mathbb{R})$ strong solution exists because $\dot\lambda \notin L^1_{\mathrm{loc}}([1, +\infty))$.
- **Amended formalization**: `existsUnique_strongSolution_of_ac` requires local absolute continuity of $\lambda$ when $\beta \not\equiv 0$ (which holds automatically for $\lambda \in C^1([t_0, +\infty))$ in `existsUnique_strongSolution_of_contDiffOn` and for differentiable monotone $\lambda$ in `existsUnique_strongSolution_of_monotoneOn`), while `existsUnique_strongSolution_of_beta_eq_zero` needs only continuity and positivity of $\lambda$. In addition, the $(x, z)$ reformulation avoids needing $\dot b$ in the existence theorem (`b` only needs to be continuous).

### 2. Section 2, Theorem 2(i) (line 322): Range of $c$ for energy monotonicity

- **Compiled statement**: Theorem 2(i) asserts $\dot E_c(t) \le 0$ for every $c \in [0, \alpha - 1]$ and $t \ge t_0$ under (11) ($w(t) > 0$) and (12) ($(\alpha - 3)w(t) - t\dot w(t) \ge 0$).
- **Note**: In (17) (line 395), the coefficient of $\Phi_{\lambda(t)}(x(t)) - \Phi^*$ is $(2 - c) t w(t) + t^2 \dot w(t) + (\alpha - 1 - c)(\beta(t) + t \dot\beta(t))$. At $c = \alpha - 1$ this simplifies to $-t((\alpha - 3)w(t) - t\dot w(t)) \le 0$ under (12), as shown in line 402; however, for $c < \alpha - 1$ the extra term $(\alpha - 1 - c)(\beta(t) + t\dot\beta(t))$ can make the coefficient positive.
- **Counterexample (`erratum2_theorem2_i_counterexample`)**: On $H = \mathbb{R}$ with $\Phi(z) = z^2 / 2$, $t_0 = 1$, $\alpha = 4$, $\beta \equiv 0$, $b \equiv 1$, $\lambda \equiv 1$, $z = 0$, $c = 0 \in [0, 3]$, and $(x_0, u_0) = (1, 0)$, all standing hypotheses including (11), (12), and (13) hold, yet $\dot E_0(1) = 1/2 > 0$ and `¬ AntitoneOn E₀`, so $E_0$ is not nonincreasing.
- **Amended formalization**: `theorem2_i_alpha_sub_one` establishes $\dot E_{\alpha - 1} \le 0$ a.e. and antitone decay of $E_{\alpha - 1}$ under (12), and `theorem2_i_of_as2` establishes $\dot E_c \le 0$ a.e. and antitone decay of $E_c$ for every $c \in [\alpha - 1 - \varepsilon, \alpha - 1]$ under (13) with $b \ge 0$.

### 3. Section 3, Theorem 5 (lines 592–661), Remark 1 (lines 663–668), and Section 4, Setting 1 (line 798): Weak convergence when $\beta \equiv 0$

- **Compiled statement**: Theorem 5, Remark 1, and Section 4 Setting 1 assert weak convergence of $x(t)$ to a minimizer of $\Phi$ under $\alpha > 1$, (11), (13), (32) (or boundedness of $\beta / (t w)$), and (33) ($\sup_{t \ge t_0} \lambda(t) / t < +\infty$), allowing $\beta \equiv 0$.
- **Note**: On lines 654–655, the proof deduces $\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t))) \to \Phi^*$ and $\|\mathrm{prox}_{\lambda(t)\Phi}(x(t)) - x(t)\| \to 0$ from $\lim_{t \to +\infty} t\beta(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*) = 0$ by dividing by $t\beta(t)$ (using monotonicity of $\beta$), which requires $\beta(t_1) > 0$ for some $t_1 \ge t_0$. When $\beta \equiv 0$, $t\beta(t)$ vanishes identically and the estimate $\Phi_{\lambda(t)}(x(t)) - \Phi^* = O((t^2 b(t))^{-1})$ only yields $\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t))) \to \Phi^*$ and $\|\mathrm{prox}_{\lambda(t)\Phi}(x(t)) - x(t)\| \to 0$ when $\lambda(t) / (t^2 b(t))$ remains bounded.
- **Counterexample (`erratum3_theorem5_remark1_counterexample`)**: On $H = \mathbb{R}$ with $\Phi(z) = z^2 / 2$, $t_0 = 1$, $\alpha = 4$, $\beta \equiv 0$, $b(t) = t^{-3}$ ($n = -3 < \alpha - 3 = 1$), $\lambda \equiv 1$ ($l = 0$), and $(x_0, u_0) = (1, 0)$, every hypothesis of Theorem 5, Remark 1, and Section 4 Setting 1 holds, yet the unique strong global solution satisfies $x(t) > 1/2$ for all $t \ge 1$, so $x(t)$ neither converges weakly to $\arg\min\Phi = \{0\}$ nor minimizes $\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t)))$.
- **Amended formalization**: `theorem5_weak_convergence` and `remark1_weak_convergence` include the alternative $(\exists t_1 \ge t_0,\, \beta(t_1) > 0) \lor (\exists c > 0,\, \forallᶠ t,\, c \lambda(t) \le t^2 b(t))$, specialized to $\beta(t_1) > 0$ (`theorem5_weak_convergence_of_exists_pos_beta`), $\beta \equiv 0$ (`theorem5_weak_convergence_of_beta_eq_zero`), and polynomial Setting 1 with $l \le n + 2$ (`poly_beta_zero_setting1_weak_convergence`).

### 4. Section 4, Case 2 of Condition (IV) (lines 771–784): Constant Moreau parameter $l = 0$

- **Compiled statement**: Lines 771–784 claim that whenever $n + l < 2m$ (with $0 \le m \le n + 1$ and $0 \le l \le 1$), the integral in Condition (IV) diverges to $+\infty$.
- **Note**: When $l = 0$ (for example $n = 0$, $m = 1$, $l = 0$, where $n + l = 0 < 2 = 2m$), $\lambda(t) \equiv \lambda$ is constant so $\dot\lambda(t) \equiv 0$ and the integrand in Condition (IV) vanishes identically, making the integral $0 < +\infty$. Divergence holds whenever $0 < l \le 1$ and $n + l < 2m$.
- **Amended formalization**: `poly_beta_pos_condition_IV_of_lt` covers all $0 \le l \le 1$ with $2m < n + l$ (while for $l = 0$, the integrand vanishes identically for all $m, n$), and `poly_beta_pos_not_condition_IV_of_gt` proves non-integrability for all $0 < l \le 1$ with $n + l < 2m$ and $0 \le m \le n + 1$.

## Source & Attribution

- **Title**: *A fast continuous time approach with time scaling for nonsmooth convex optimization*
- **Author(s)**: Radu Ioan Boț, Mikhail A. Karapetyants
- **Copyright**: Copyright © 2022 Radu Ioan Boț, Mikhail A. Karapetyants (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00711 (`arXiv:2203.00711v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

In an arbitrary real Hilbert space $H$ (without finite-dimensionality or separability assumptions) and for a proper, convex, lower semicontinuous objective $\Phi : H \to \overline{\mathbb{R}}$ with $\arg\min_H \Phi \neq \emptyset$, the paper studies the second-order in time inertial dynamical system
$$\ddot x(t) + \frac{\alpha}{t} \dot x(t) + \beta(t) \frac{d}{dt} \nabla \Phi_{\lambda(t)}(x(t)) + b(t) \nabla \Phi_{\lambda(t)}(x(t)) = 0 \qquad (t \ge t_0 > 0),$$
combining asymptotically vanishing viscous damping, time-dependent Hessian-driven damping $\beta(t)$, time scaling $b(t)$, and a time-dependent Moreau envelope $\Phi_{\lambda(t)}$.

Every formalizable definition, lemma, proposition, theorem, remark, and appendix lemma in Sections 1–4 and the Appendix of `arXiv:2203.00711v1` is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 1.4 (Well-posedness)**: Formulation of $W^{2,1}_{\mathrm{loc}}([t_0, \infty); H)$ strong global solutions, equivalence with first-order product-space ODEs in $(x, z)$ and $(x, y)$ coordinates (both $\beta > 0$ and $\beta \equiv 0$), and global existence and uniqueness (`existsUnique_strongSolution_of_ac`, `existsUnique_strongSolution_of_contDiffOn`, `existsUnique_strongSolution_of_monotoneOn`, `existsUnique_strongSolution_of_beta_eq_zero`).
- **Section 2 (Energy function and fast convergence rates)**: Auxiliary coefficient $w(t) = b(t) - \dot\beta(t) - \beta(t)/t$, Lyapunov energy $E_c(t)$, differential energy inequalities, energy decay and $L^1$ estimates (`theorem2_i_alpha_sub_one`, `theorem2_i_of_as2`, `theorem2_i_to_iv`, `theorem2_v_to_vii`), the subgradient integrability bound (`lemma3_integrableOn_t_mul_wFun_inner`), and little-$o$ convergence rates for Moreau envelope values, velocity, envelope gradient, objective values along $\mathrm{prox}_{\lambda(t)\Phi}(x(t))$, and proximal residuals (`theorem4_fast_rates`, `theorem4_fast_rates_of_beta_eq_zero`).
- **Section 3 (Weak convergence of trajectories)**: Weak convergence of $x(t)$ in $H$ to a unique global minimizer $x^\star \in \arg\min_H \Phi$ (`theorem5_weak_convergence`, `theorem5_weak_convergence_of_exists_pos_beta`, `theorem5_weak_convergence_of_beta_eq_zero`, and `remark1_weak_convergence`).
- **Section 4 (Polynomial parameter choices)**: Full analysis of $b(t) = b t^n$, $\beta(t) = \beta t^m$, $\lambda(t) = \lambda t^l$, verification of Conditions (I)–(VII) (including the exact trichotomy on $2m \lesseqgtr n + l$ for Condition (IV)), Settings 1–2, and explicit polynomial convergence rates (`poly_beta_zero_setting1_fast_rates_and_remark2`, `poly_beta_zero_setting1_weak_convergence`, `poly_beta_pos_setting2_rates_and_weak_convergence`).
- **Appendix**: Quasi-Fejér convergence (`appendix_lemma_l`), first-order linear asymptotic limit (`appendix_lemma_A`), and continuous-time Opial's lemma (`appendix_lemma_O`).
- **Section 5 (Numerical examples)**: Consists solely of numerical simulation plots illustrating parameter behavior rather than formal mathematical theorems.

Four minor statement discrepancies in `arXiv:2203.00711v1` are documented in `## Formalization Notes`, proved sharp via concrete counterexamples on $\Phi(z) = z^2 / 2$ over $\mathbb{R}$ in `ErrataWitnesses.lean`, and paired with repaired sharp theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2203_00711.lean` | Top-level umbrella exporting all formalization modules |
| `Papers/arxiv_2203_00711/Prelims.lean` | $\Phi^*$, $\arg\min\Phi$, $\Phi_\lambda$, $\nabla\Phi_\lambda$, $\mathrm{prox}_{\lambda\Phi}$, Moreau–Yosida identities, weak sequential minimizer limit, and Hilbert-space Bochner AC calculus |
| `Papers/arxiv_2203_00711/WellPosedness.lean` | `IsStrongGlobalSolution`, $(x, z)$ and $(x, y)$ first-order ODE equivalences, and Section 1.4 global existence and uniqueness theorems |
| `Papers/arxiv_2203_00711/EnergyAndRates.lean` | `wFun`, `energy`, Lyapunov inequalities, Theorem 2 (`i`–`vii`), Lemma 3, and Theorem 4 fast convergence rates |
| `Papers/arxiv_2203_00711/TrajectoryConvergence.lean` | Auxiliary convergence limits, Theorem 5, Remark 1, and Appendix Lemmas 7 and 8 |
| `Papers/arxiv_2203_00711/PolynomialChoices.lean` | Polynomial schedules `polyB`, `polyBeta`, `polyLam`, Conditions (I)–(VII), Settings 1–2, Remark 2 explicit rates, and Appendix Lemma 6 |
| `Papers/arxiv_2203_00711/ErrataWitnesses.lean` | Compiling counterexamples on $\Phi(z) = z^2 / 2$ over $\mathbb{R}$ for the compiled statement discrepancies |
