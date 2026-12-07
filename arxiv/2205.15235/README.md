# Non-Convex Online Learning via Algorithmic Equivalence (`arXiv:2205.15235v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Udaya Ghai, Zhou Lu, and Elad Hazan, *"Non-convex online learning via algorithmic equivalence"*, `arXiv:2205.15235v2` (`cs.LG`, `math.OC`, 2022), verified under standard Lean axioms (`#print axioms Papers.arxiv_2205_15235...`).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Udaya Ghai, Zhou Lu,
and Elad Hazan, *"Non-convex online learning via algorithmic equivalence"*, `arXiv:2205.15235v2`
(`cs.LG`, `math.OC`), together with the corresponding machine-checked counterexamples in
[`Papers/arxiv_2205_15235/ErrataCounterexamples.lean`](Papers/arxiv_2205_15235/ErrataCounterexamples.lean) and the adjusted
statements verified in the Lean 4 modules.

---

### 1. Transposed Jacobian Factor in Algorithm 2 (`algorithm.tex:32`)

- **Source (`arXiv:2205.15235v2`, `algorithm.tex`, Algorithm 2 / , line 32)**:
  Algorithm 2 defines $\tilde{f}_t(u) = f_t(q(u))$ on line 31 and updates
  $u_{t+1} = \Pi_{\mathcal{K}'}(u_t - \eta \nabla \tilde{f}_t(u_t))$ on line 33, but line 32 writes
  "Observe loss $f_t$ and compute $\nabla \tilde{f}_t(u_t) = \nabla f_t(q(u_t))$", omitting the
  transposed Jacobian factor $J_q(u_t)^\top$. Both the remark immediately below Algorithm 2
  (`algorithm.tex:47–49`) and the proof of Lemma 1 (`analysis.tex:16`,
  $u_{t+1}' = u_t - \eta J_q(u_t)^\top \nabla f_t(x_t)$) use the chain-rule gradient
  $\nabla \tilde{f}_t(u_t) = J_q(u_t)^\top \nabla f_t(q(u_t))$.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2205_15235.erratum_alg2_missing_jacobian_counterexample` exhibits a 1D instance on
  `EuclideanSpace ℝ (Fin 1)` satisfying Assumptions 1–3 (`K = K' = [-1, 1]`, $q(u) = -u$,
  $R(x) = \frac{1}{2}\|x\|_2^2$, $G = 2$, $f_t(x) = x$, $G_F = 1$, $D = 2$) where updating along
  the untransposed gradient $\nabla f_t(q(u_t))$ (`untransposedReparamOgdSeq`) moves strictly
  uphill in primal space and incurs linear regret $\ge T / 2$ for every $\eta \ge 0$ and $T \ge 4$,
  whereas `reparamOgdSeq` matches OMD identically.
- **Formalization**:
  `ogdStep` and `reparamOgdSeq` (`Assumptions.lean`) update along the chain-rule gradient
  `gradient (fun z ↦ f t (q z)) u_t`, connected to the primal gradient oracle via
  `gradient_comp_eq_adjoint` (`J_q(u_t).adjoint (gradient (f t) (q u_t))`).

---

### 2. Loss-Gradient Constant $G_F^2$ vs. $G^2$ and Domain Membership in Lemma 2 (`analysis.tex:74–78`, `appendix.tex:29,31`)

- **Source (`arXiv:2205.15235v2`, `analysis.tex:74–78` and `appendix.tex:29,31`)**:
  1. Lemma 2 writes $\eta G^2 T / 2$ in the third regret term instead of
     $\eta G_F^2 T / 2$: in `appendix.tex:29`, the step bounding
     $\langle \nabla f_t(x_t), x_t - \hat{x}_{t+1}\rangle - \frac{1}{2\eta}\|x_t - \hat{x}_{t+1}\|_2^2$
     uses $\|\nabla f_t(x_t)\|_2 \le G_F$ (Assumption 3), which yields $\frac{\eta}{2} G_F^2$ rather
     than $\frac{\eta}{2} G^2$ (`G` only bounds the reparameterization and regularizer geometry in
     Assumption 2 and is independent of the loss scale $G_F$).
  2. Lemma 2 states its perturbation hypothesis for arbitrary iterates $x_t$ satisfying
     $\|x_{t+1} - x'_{t+1}\|_2 \le C$ without explicitly requiring $x_t \in \mathcal{K}$ for
     $t \le T$, even though the proof (`appendix.tex:5,29`) invokes convexity and the gradient bound
     $\|\nabla f_t(x_t)\|_2 \le G_F$ on $\mathcal{K}$ (satisfied automatically when Lemma 2 is
     applied to $x_t = q(u_t)$ with $u_t \in \mathcal{K}'$).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2205_15235.erratum_lem2_G_sq_vs_GF_sq_counterexample`: on $K = K' = [-1, 1]$
    with $q = \mathrm{id}$, $R(x) = \frac{1}{2}\|x\|_2^2$, $G = 3$, $f_0(x) = 10 x$ ($G_F = 10$,
    $D = 2$), $T = 1$, $C = 0$, and $\eta = 1/5$, unperturbed OMD achieves regret $20$, strictly
    exceeding $D/\eta + \eta G^2 T / 2 = 109/10$ while matching $D/\eta + \eta G_F^2 T / 2 = 20$.
  - `Papers.arxiv_2205_15235.erratum_lem2_outside_domain_counterexample`: on $K = [-1, 1]$ with
    $G = 3$, $G_F = 4$, $D = 2$, $T = 2$, $\eta = 1$, $C = 2$, $f_0 = 0$, and $f_1(x) = x^4$, an
    perturbed iterate $x_1 = 3 \notin K$ within distance $C = 2$ of the OMD step $x_1' = 1 \in K$
    incurs regret $81$, exceeding both $23$ (with $G^2$) and $30$ (with $G_F^2$).
- **Formalization**:
  `perturbed_omd_regret_le` and `perturbed_omd_regret_le_of_reparamJacobian` (`PerturbedOMD.lean`)
  include the domain-membership hypothesis `∀ t ≤ T, xSeq t ∈ K` and prove the tight bound
  `C * T * G / η + D / η + η * G_F ^ 2 * T / 2`.

---

### 3. Strong-Convexity Modulus Normalization in Theorem 2 (`application.tex:17–40`)

- **Source (`arXiv:2205.15235v2`, `application.tex`, Theorem 2 / , lines 17–40)**:
  Under Assumption 4, the ODE construction in `application.tex:21–40`
  builds a separable regularizer $R(x) = \sum_{i=1}^d R_i(x_i)$ satisfying
  $\nabla^2 R(q(u)) = (J_q(u) J_q(u)^\top)^{-1}$. Because $\|J_q(u)\|_{\mathrm{op}}$ on the compact
  set $\mathcal{K}'$ can exceed $1$, the eigenvalues of $(J_q(u) J_q(u)^\top)^{-1}$ are bounded
  below by a positive constant $c = (\sup_{u \in \mathcal{K}'} \|J_q(u)\|_{\mathrm{op}})^{-2} > 0$,
  which need not be $\ge 1$ as required directly by Assumption 1 (`StrongConvexOn K 1 R`).
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2205_15235.erratum_thm_app_strong_convexity_modulus_counterexample` shows that for
  $K' = [-1, 1]$ and the linear diagonal diffeomorphism $q(u) = 2u$ ($K = [-2, 2]$), *every* $C^2$
  function $R$ satisfying $\nabla^2 R(q(u)) J_q(u) J_q(u)^\top = I$ on $K'$ has constant second
  derivative $1/4$ and therefore fails $1$-strong convexity on $K$.
- **Formalization**:
  In `ImplicitOMD.lean` and `MainRegret.lean`:
  1. `exists_implicitRegularizer_strongConvexOn` proves the exact unrescaled ODE Hessian identity
     and $c$-strong convexity (`StrongConvexOn (D.q '' D.K') c (implicitRegularizer D)`) for an
     explicit $c > 0$.
  2. `exists_rescaled_implicit_omd` applies the canonical primal rescaling
     $\hat{q}(u) = \sqrt{c}\, q(u)$, $\hat{R}(\hat{x}) = c^{-1} R(\hat{x} / \sqrt{c})$,
     $\hat{f}_t(\hat{x}) = f_t(\hat{x} / \sqrt{c})$ (which leaves the composite losses
     $\tilde{f}_t(u) = f_t(q(u))$ and Algorithm 2 iterates completely unchanged) to satisfy
     Assumptions 1–3 with $1$-strong convexity.
  3. `implicit_omd_regret_le` and `implicit_omd_regret_of_diagonal_diffeo` deduce the uniform
     `O(T^{2/3})` regret bound for Algorithm 2 directly on `(D.K', D.q, f)` (without logarithmic
     factors).

---

### 4. Minor Proof & Asymptotic Exposition Clarifications (`arXiv:2205.15235v2`)

1. **Absorption of the lower-order term in Theorem 1 (`analysis.tex:93`)**:
   Substituting $\eta = T^{-2/3} D^{2/3} G^{-10/3} G_F^{-1}$ into Lemma 2 produces
   $4 T^{2/3} D^{1/3} G^{10/3} G_F + \frac{1}{2} T^{1/3} D^{2/3} G^{-10/3} G_F$. In `MainRegret.lean`,
   `reparam_ogd_regret_tuned_explicit_le` proves this exact unconditional two-term bound for all
   $T, D, G_F > 0$, and `reparam_ogd_regret_le` proves the single-term bound
   $\frac{9}{2} T^{2/3} D^{1/3} G^{10/3} G_F$ whenever $D \le G^{20} T$ (in particular for all
   sufficiently large $T$).
2. **Parameter symbol slip and Lipschitz scaling in Appendix B (`appendix.tex:38–44`)**:
   In `appendix.tex:44`, "Setting $\eta = \frac{1}{23}$" is a typographical slip for setting the
   smoothing exponent $\varepsilon = \frac{1}{23}$ in $\delta = T^{-\varepsilon}$ on
   $\mathcal{K}_\delta = \{x \in B_1^+ \mid x_i \ge \delta\}$ (the formalization proves
   `smoothed_eg_ogd_regret_le` in `SmoothedSimplex.lean` for $\delta = T^{-1/23}$, where
   $D = 1 + \log T$, $G = 2\sqrt{d}\,\delta^{-2} = 2\sqrt{d}\,T^{2/23}$, and
   $\eta = (1 + \log T)^{2/3} G_F^{-1} T^{-22/23}$, yielding regret at most
   $100(\sqrt{d})^5 G_F (1 + \log T)^{1/3} T^{22/23}$).
3. **Minor algebra/notation clarifications in Lemma 1 and Tempered Bregman (`analysis.tex:31, 33, 44, 54, 60`, `algorithm.tex:86`)**:
   - `analysis.tex:31` writes $+\varepsilon(x)$ instead of $+\frac{1}{\eta}\varepsilon(x)$ inside the factored $\arg\min$, though line 32 immediately restores the $1/\eta$ scale via first-order optimality.
   - `analysis.tex:54` writes $\nabla^2 R(x_t) = J_q^{-1}(u_t) J_q^{-\top}(u_t)$ instead of $(J_q(u_t) J_q(u_t)^\top)^{-1} = J_q^{-\top}(u_t) J_q^{-1}(u_t)$ (`ReparamJacobian.hessianOperator_eq_adjoint_comp` in `Assumptions.lean`).
   - `analysis.tex:33, 44, 60` write $q(\mathcal{K}'_t)$ alongside $\bar{\mathcal{K}}_t$ when parameterizing $x = x_t + J_q(u_t)\Delta u$ over $\mathcal{K}'_t = \mathcal{K}' - u_t$; `OneStepEquivalence.lean` carries both sets explicitly and bounds their discrepancy via second-order Taylor remainder.
   - `algorithm.tex:86` explicitly notes "ignoring constant factors" when writing $q(u) = u^{2/(2-\tau)}$; `temperedPotential_hessian_comp_unnormPowerReparam_jac` (`Examples.lean`) proves the exact factor $(4 / (2 - \tau)^2) I$ for `unnormPowerReparam`, `temperedPotential_hessian_comp_powerReparam_jac` proves the exact identity $I$ for normalized `powerReparam`, and `convex_posLpBall_preimage` proves convexity for all $p \ge 1 - \tau / 2$ (including the endpoint $p = 1 - \tau / 2$).

## Source & Attribution

- **Title**: *Non-convex online learning via algorithmic equivalence*
- **Author(s)**: Udaya Ghai, Zhou Lu, Elad Hazan
- **Copyright**: Copyright © 2022 Udaya Ghai, Zhou Lu, Elad Hazan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15235 (`arXiv:2205.15235v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All mathematical definitions, assumptions, lemmas, theorems, examples, and proof arguments compiled in `main_0.tex` (`header.tex`, `abstract.tex`, `intro.tex`, `preliminary.tex`, `algorithm.tex`, `analysis.tex`, `application.tex`, `conclusion.tex`, `appendix.tex`) are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `bregmanDivergence`, `Optimization.bregmanProx`, `Optimization.convexProj`, `Convex.negEntropy`, `Convex.probSimplex`, `TauCeti.hessianOperator`, `StrongConvexOn`) strictly inside `namespace Papers.arxiv_2205_15235`.

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms or `megatheorem`s are used.
- **Non-theorem empirical illustration**: `algorithm.tex` Figure 1 (`md_gd.png`) plots an illustrative empirical experiment comparing reparameterized GD and Exponentiated Gradient iterates; the underlying quadratic reparameterization, Hessian–Jacobian compatibility, non-convexity, and smoothed regret theory are formalized in `ExponentiatedGradient.lean` and `SmoothedSimplex.lean`, while the numerical plot itself is outside formal proof scope.
- **Discrepancies and repairs**: Four statement discrepancies discovered in `arXiv:2205.15235v2` during formalization (the omitted $J_q(u_t)^\top$ factor in Algorithm 2, the $G_F^2$ vs. $G^2$ coefficient and domain-membership condition in Lemma 2, and the rescaling required for $1$-strong convexity in Theorem 2) are proved via explicit counterexamples in `ErrataCounterexamples.lean` and documented with their repaired formal statements in `## Formalization Notes`.

## Module Map

| Module | Source Correspondence | Main Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2205_15235.lean`](Papers/arxiv_2205_15235/) | Umbrella re-export | Imports all formalization modules below |
| [`Assumptions.lean`](Papers/arxiv_2205_15235/Assumptions.lean) | Section 2, Algorithms 1–2, Assumptions 1–3 | `ocoRegret`, `bregmanProj`, `omdStep`, `omdSeq`, `ogdStep`, `reparamOgdSeq`, `ReparamJacobian`, `ReparamLipschitz`, `BoundedLossAndDiameter` |
| [`OneStepEquivalence.lean`](Papers/arxiv_2205_15235/OneStepEquivalence.lean) | Lemma 1 (`analysis.tex`) & projection remark | `omdStep_norm_sub_le`, `ogdStep_norm_sub_le`, `one_step_equivalence`, `unprojected_one_step_equivalence` |
| [`PerturbedOMD.lean`](Papers/arxiv_2205_15235/PerturbedOMD.lean) | Lemma 2 & Appendix A | `perturbed_omd_step_le`, `perturbed_omd_regret_le`, `perturbed_omd_regret_le_of_reparamJacobian` |
| [`ImplicitOMD.lean`](Papers/arxiv_2205_15235/ImplicitOMD.lean) | Section 4, Assumption 4 & Theorem 2 (ODE construction) | `DiagonalReparam`, `DiagonalReparam.of_diagonal_fderiv`, `implicitRegularizer`, `implicitRegularizer_hessian_eq_jacInv`, `exists_implicitRegularizer_strongConvexOn`, `exists_rescaled_implicit_omd` |
| [`MainRegret.lean`](Papers/arxiv_2205_15235/MainRegret.lean) | Theorem 1 & Theorem 2 regret bounds | `optimalStepSize`, `reparam_ogd_regret_tuned_explicit_le`, `reparam_ogd_regret_le`, `implicit_omd_regret_le`, `implicit_omd_regret_of_diagonal_diffeo` |
| [`ExponentiatedGradient.lean`](Papers/arxiv_2205_15235/ExponentiatedGradient.lean) | Section 3.1 (EG on $B_1^+$, Footnote 1, singularities) | `filledSimplex`, `twoPositiveL2Ball`, `quadReparam`, `bijOn_quadReparam_twoPositiveL2Ball`, `negEntropy_hessian_comp_quadReparam_jac`, `exists_convex_loss_not_convexOn_comp_quadReparam`, `not_convex_quadReparamInv_image_probSimplex`, `negEntropy_d3_unbounded_on_filledSimplex`, `not_lipschitzOn_quadReparamInv_filledSimplex` |
| [`SmoothedSimplex.lean`](Papers/arxiv_2205_15235/SmoothedSimplex.lean) | Appendix B ($\tilde{O}(T^{22/23})$ smoothed EG) | `smoothedFilledSimplex`, `smoothedPositiveL2Ball`, `egSmoothedReparam`, `egSmoothedReparam_lipschitz`, `ocoRegret_filledSimplex_le_smoothedFilledSimplex`, `smoothed_eg_ogd_regret_le`, `quadDiagonalReparam`, `quadDiagonalReparam_implicit_omd_regret_le` |
| [`Examples.lean`](Papers/arxiv_2205_15235/Examples.lean) | Section 3.1 (log-barrier & $(1-\tau)$-tempered Bregman) | `boxDomain`, `logBoxDomain`, `expReparam`, `logBarrier`, `logBarrierReparam`, `exists_logBarrierReparam_lipschitz`, `expDiagonalReparam`, `expDiagonalReparam_implicit_omd_regret_le`, `temperedLog`, `temperedPotential`, `powerReparam`, `unnormPowerReparam`, `posLpBall`, `bijOn_unnormPowerReparam_posLpBall` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2205_15235/ErrataCounterexamples.lean) | Machine-checked formalization notes witnesses | `erratum_alg2_missing_jacobian_counterexample`, `erratum_lem2_G_sq_vs_GF_sq_counterexample`, `erratum_lem2_outside_domain_counterexample`, `erratum_thm_app_strong_convexity_modulus_counterexample` |
