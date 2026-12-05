# Formation of Singularities for a Family of 1D Quasilinear Wave Equations

- **Author:** Yuusuke Sugiyama
- **Title:** *Formation of singularities for a family of 1D quasilinear wave equations*
- **Source:** `arXiv:2203.04807v1` (`CC0 1.0`)
- **Lean Entrypoint:** [`Papers/arxiv_2203_04807.lean`](Papers/arxiv_2203_04807/) (`namespace Papers.arxiv_2203_04807`)

## Source & Attribution

- **Title**: *Formation of singularities for a family of 1D quasilinear wave equations*
- **Author(s)**: Yuusuke Sugiyama
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.04807 (`arXiv:2203.04807v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical results of `arXiv:2203.04807` for the parameterized 1D quasilinear wave equation
$$u_{tt} = c(u)^2 u_{xx} + \lambda c(u) c'(u) (u_x)^2, \qquad 0 < \lambda \le 1,$$
with scaled compactly supported initial data $u(0, x) = \varepsilon \varphi(x / \varepsilon)$, $u_t(0, x) = -c(u(0, x)) \partial_x u(0, x)$ ($\varphi'(0) < 0$), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Riemann variables, characteristics, and $L^{2/\lambda}$ energy):** Riemann-type variables $R = u_t + c(u) u_x$ and $S = u_t - c(u) u_x$, characteristic curves $x_\pm$, weighted transport equations along $x_\pm$, sign preservation (Lemma 2.1), pointwise flux balance laws for $|R|^p$ and $|S|^p$ ($p = 2 / \lambda \ge 2$), and the exponential spatial $L^{2/\lambda}$ energy bound (Lemma 2.2).
- **Section 3 & Theorem 1.1 (Continuity bootstrap and finite-time gradient blow-up):** Characteristic triangle integral identity, small-data continuity bootstrap on $[0, T_b]$ for $\|u\|_{L^\infty}$, $\|R\|_{L^\infty}$, $c(u)$, $c'(u)$, and $\int_{\mathbb{R}} (|R|^{2/\lambda} + |S|^{2/\lambda})\,dx$, Riccati ODE blow-up comparison along the forward $+$-characteristic through $(0, 0)$, uniform lifespan bound $T^* \le T_b < \infty$, uniform estimates (1.5)–(1.7), and finite-time gradient blow-up ($\limsup_{t \to T^{*-}} (\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}) = \infty$). Local existence and continuation of classical solutions up to the lifespan $T^*$ defined in eq. (1.4) are taken as hypotheses on the solution family, as in Section 1.2 of the paper.
- **Section 4, Theorem 1.2 & Remark 1.3 (Space-time Hölder continuity, blow-up limit, and non-oscillation):** Time-integrated $L^{2/\lambda}$ flux bound, uniform space-time Hölder continuity with exponent $1 - \lambda / 2$ on $[0, T^*) \times \mathbb{R}$ (eq. (1.8)), existence and spatial Hölder continuity of the blow-up limit $u^*(x) = \lim_{t \to T^{*-}} u(t, x)$ (eq. (1.9)), uniform lower bound on $S$, non-oscillation $\lim_{t \to T^{*-}} (\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}) = \infty$ (eq. (1.10)), and sign blow-up $u_t \to +\infty$, $u_x \to -\infty$ (eq. (1.11)).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Algebraic $L^p$ identities) | [`LpIdentity.lean`](Papers/arxiv_2203_04807/LpIdentity.lean) | `flux_sum_direct_identity`, `flux_diff_direct_identity`, `abs_mul_sub_abs_rpow_sub_le`, `abs_mul_mul_sub_abs_rpow_add_le`, `contDiff_one_abs_rpow` |
| Sections 1.2 & 2 (PDE, characteristics, Lemma 2.1) | [`Basic.lean`](Papers/arxiv_2203_04807/Basic.lean) | `IsClassicalWaveSol`, `HasScaledInitData`, `lifespan`, `riemannR`, `riemannS`, `exists_plusSpaceChar_and_minusSpaceChar`, `hasDerivAt_weighted_riemannR_minusChar`, `hasDerivAt_weighted_riemannS_plusChar`, `riemannR_nonpos_of_init_nonpos` |
| Sections 2.2 & 3.1 (Lemma 2.2, eq. (3.8), eq. (4.1)) | [`LpEstimate.lean`](Papers/arxiv_2203_04807/LpEstimate.lean) | `dt_abs_rpow_riemannR_sub_dx_flux`, `dt_abs_rpow_riemannS_add_dx_flux`, `flux_sum_conservation`, `flux_diff_conservation`, `riemannLpEnergy`, `riemannLpEnergy_le_exp`, `charTriangle_lp_identity` |
| Section 3.1 (Continuity bootstrap) | [`Bootstrap.lean`](Papers/arxiv_2203_04807/Bootstrap.lean) | `bootstrapC1`, `bootstrapC2`, `bootstrapC3`, `bootstrapC4`, `blowupTimeBound`, `bootstrap_step_tight_of_rough`, `bootstrap_bounds_on_Icc` |
| Section 3.2 & Theorem 1.1 | [`Blowup.lean`](Papers/arxiv_2203_04807/Blowup.lean) | `riccatiBlowupTime`, `riccatiComparisonSol`, `riccati_super_sol_blowup_contradiction`, `weighted_riemannS_riccati_ineq`, `lifespan_le_blowupTimeBound`, `main_blowup_theorem`, `nonvacuity_model_waveSpeed_and_profile` |
| Section 4.1 & Theorem 1.2 | [`HolderEstimate.lean`](Papers/arxiv_2203_04807/HolderEstimate.lean) | `integral_abs_rpow_sum_time_le`, `holderConst`, `spacetime_holder_on_Icc`, `main_holder_and_limit_theorem` |
| Section 4.2 & Remark 1.3 | [`NonOscillation.lean`](Papers/arxiv_2203_04807/NonOscillation.lean) | `weighted_riemannS_riccati_ineq_from`, `riemannS_lower_bound_on_Icc`, `lim_gradient_blowup_no_oscillation`, `sign_blowup_dt_dx_near_blowup` |

## Formalization Notes

Several minor technical details and typographical conventions from the preprint are made explicit or slightly adjusted in the formalization:

- **Local existence and regularity assumptions (Section 1.2, Theorem 1.1):** Following Section 1.2 of the paper, local existence and continuation of compactly supported $C^2$ classical solutions up to the lifespan $T^*$ (eq. (1.4)) are taken as explicit hypotheses on the solution family. The initial profile condition $\phi \in C^\infty_0(\mathbb{R})$ is slightly generalized to bounded differentiable $\phi$ with $\phi' \in L^{2/\lambda}(\mathbb{R})$.
- **Backward characteristics and sign preservation (Section 2.1, Lemma 2.1):** Constructing backward characteristic curves on $[0, t]$ back to $s = 0$ requires a global spatial Lipschitz assumption on $x \mapsto c(u(s, x))$, which is made explicit (`hlip`) alongside $C^2$ regularity (`IsClassicalWaveSol`) for Schwarz symmetry of mixed derivatives. In the proof of Lemma 2.1, substituting $\tilde{R} = c^{(\lambda-1)/2} R$ into eq. (2.5) yields $\frac{d}{dt}\tilde{R}(t, x_-(t)) \le \frac{\lambda c' c^{-(\lambda+1)/2}}{4} \tilde{R}^2$; the paper's display omits the factor $\lambda$, which is retained in the formalization so the differential inequality holds for all $0 \le \lambda \le 2$.
- **$L^{2/\lambda}$ energy estimate (Section 2.2, Lemma 2.2):** Compact spatial support on $[0, T)$ (`HasCompactSpatialSupportOn`) and $C^2$ regularity are made explicit to justify vanishing boundary fluxes and moving-boundary Leibniz differentiation. In the proof of Lemma 2.2, the paper writes "$p \ge 2$ for $0 < \lambda \le 2$", whereas $p = 2/\lambda \ge 2$ holds under the lemma's hypothesis $0 < \lambda \le 1$.
- **Continuity bootstrap (Section 3.1):**
  - In the inline pointwise inequality preceding eq. (3.9), a factor of $|R|$ is omitted on the right-hand side of $|R||S||R-S|\big||R|^{p-2} - |S|^{p-2}\big| \le 4|R|(|R|^p + |S|^p)$, though the surrounding integral bound includes $\sup \|R(t)\|_{L^\infty}$.
  - In the chain of inequalities leading to eq. (3.10), a factor of $4$ from $(2-\lambda) c' \le 4 c_1$ is dropped between the first and second displays (the subsequent step to eq. (3.10) validly drops $2^{-\lambda} \le 1$); `bootstrapC1` in the formalization retains this factor.
  - In the integral representation of $u$ following eq. (3.10), the preprint writes $x_-(s)$ instead of $x_+(s)$ when integrating $R$ along characteristics; since $R(t, x_+(t)) = \frac{d}{dt} u(t, x_+(t))$, the formalization integrates along $x_+$.
- **Riccati ODE comparison (Section 3.2):**
  - In eq. (3.12), substituting $c' \ge c_1 / 2$ and $c^{-(\lambda+1)/2} \ge (2 c_0)^{-(\lambda+1)/2}$ into $\frac{\lambda}{4} c' c^{-(\lambda+1)/2}$ yields $2^{-(\lambda+7)/2} \lambda c_1 c_0^{-(\lambda+1)/2}$ rather than $\lambda c_1 c_0^{-(\lambda+1)/2}$; `bootstrapC3` includes this factor.
  - In the explicit formula for $T^*_{b,\varepsilon}$ at the end of Section 3.2, there is an extraneous factor $\sigma$ in the denominator (inconsistent with the stated asymptotic $T^*_{b,\varepsilon} \to 1/(a^2 \sigma^2)$ as $\varepsilon \to 0$); the formalization uses the exact Riccati blow-up time without this extra $\sigma$.
- **Space-time Hölder continuity (Section 4.1):**
  - The opening prose of Section 4.1 refers to subtracting eq. (2.12) from eq. (2.11) while displaying the difference eq. (2.12) minus eq. (2.11).
  - Eq. (4.1) contains an extraneous $\int_{\mathbb{R}}$ on the right-hand side of the pointwise differential identity; the formalization uses the pointwise identity before integrating over $[t_1, t_2] \times (-\infty, x]$.
