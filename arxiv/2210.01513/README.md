# Lean 4 Formalization of `arXiv:2210.01513v2`

Lean 4 formalization of Peter L. Bartlett, Philip M. Long, and Olivier Bousquet, *The Dynamics of
Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting Towards Wide Minima*
(`arXiv:2210.01513v2`).

## Scope

This formalization proves every compiled definition, lemma, remark, and theorem in
`paper.tex` (`arXiv:2210.01513v2`) in
`namespace Papers.arxiv_2210_01513`, using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

Thirteen minor statement-level discrepancies in the source preprint are documented in
[Formalization Notes](#formalization-notes), each paired with a formally verified counterexample and a sharp repaired
theorem under standard Lean axioms; all downstream theorems are proved in full.

## Module Map

- [Papers/arxiv-2210.01513.lean](Papers/arxiv_2210_01513/): umbrella module re-exporting all nine
  submodules.
- [Defs.lean](Papers/arxiv_2210_01513/Defs.lean): SAM update (`samStep`, `samIter`), diagonal quadratic objective
  (`quadLoss`), gradient-space recurrence (`samGradStep`, `samGradIter`), characteristic constants
  (`samGamma`, `samBeta`, `samAlpha`, `samBallRadius`, `samMu`, `samEnergyGap`, `samLeadSign`,
  `posPart`), and canonical coordinate Hessian (`hessianMatrix`).
- [OneStep.lean](Papers/arxiv_2210_01513/OneStep.lean): Lemma 4 and Lemma 5 (Parts 1–5) plus the zero-coordinate
  counterexample for Part 2.
- [EarlyDescent.lean](Papers/arxiv_2210_01513/EarlyDescent.lean): Subsection 3.2 — Lemma 6 (early descent into the
  absorbing ball) and Lemma 7 (critical-sphere avoidance via Lebesgue Jacobian change of
  variables), plus counterexamples for unrounded $T$ and small $R < \gamma_1$.
- [GradientDescentForm.lean](Papers/arxiv_2210_01513/GradientDescentForm.lean): Subsection 3.3 — Lemma 8
  (alternating-sign gradient descent on the non-convex potential $J$), Remark 9 (stationary-point
  Hessian), and Lemma 10 (sharp breakaway step bound with constant $4$), plus counterexamples.
- [AvoidingSaddles.lean](Papers/arxiv_2210_01513/AvoidingSaddles.lean): Subsection 3.4 (first half) — Lemma 12 (transverse
  energy gap) and Lemma 13 (exponential contraction of the transverse-to-leading squared ratio),
  plus counterexample.
- [OscillationConvergence.lean](Papers/arxiv_2210_01513/OscillationConvergence.lean): Subsection 3.4 (second half) —
  Lemmas 15, 16, 17, 18, and 19, plus counterexamples.
- [QuadraticConvergence.lean](Papers/arxiv_2210_01513/QuadraticConvergence.lean): Subsection 3.5 — Theorem 3 (repaired
  explicit convergence bound and small-eigenvalue counterexample) and a concrete joint non-vacuity
  witness (`exists_sam_quadratic_witness`).
- [QuadraticMainTheorems.lean](Papers/arxiv_2210_01513/QuadraticMainTheorems.lean): Section 2 — Theorem 1 (repaired
  polynomial-in-$\log(1/\epsilon)$ convergence with universal linear $p$ and instance-dependent
  threshold $\epsilon_0 > 0$, plus universal-polynomial counterexample) and Theorem 2 (almost-sure
  asymptotic oscillation for any absolutely continuous initialization).
- [WideMinimaDrift.lean](Papers/arxiv_2210_01513/WideMinimaDrift.lean): Section 4 — overparameterized local quadratic
  subspace invariance, differentiability and gradient of $\lambda_{\max}(\nabla^2 \ell(w))$, and
  Theorem 20 (one-step drift along $-\nabla \lambda_{\max}(\nabla^2 \ell(w_z))$), paired with a
  2D cubic counterexample and a smooth non-degenerate witness (`exists_sam_drift_witness`).

## Source & Attribution

- **Title**: *The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting Towards Wide Minima*
- **Author(s)**: Peter L. Bartlett, Philip M. Long, Olivier Bousquet
- **Copyright**: Copyright © 2022 Peter L. Bartlett, Philip M. Long, Olivier Bousquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01513 (`arXiv:2210.01513v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records minor statement-level discrepancies encountered while formalizing Peter L.
Bartlett, Philip M. Long, and Olivier Bousquet, *The Dynamics of Sharpness-Aware Minimization:
Bouncing Across Ravines and Drifting Towards Wide Minima* (`arXiv:2210.01513v2`, compiled source
`paper.tex`). Every item below is accompanied by a formally verified
counterexample and a sharp repaired theorem proved under standard Lean axioms in
`namespace Papers.arxiv_2210_01513`, and all downstream theorems are proved in full.

1. **Lemma 5, Part 2 (`paper.tex:409`, `arXiv:2210.01513v2`) — zero coordinate
   in strict decrease equivalence.**
   The stated equivalence $v_{t+1,i}^2 < v_{t,i}^2 \iff \|v_t\| > \beta_i$ requires $v_{t,i} \neq 0$:
   when $v_{t,i} = 0$ and $\|v_t\| > \beta_i$, both sides of the strict inequality equal $0$.
   - Counterexample: `Papers.arxiv_2210_01513.not_samGradStep_sq_lt_of_coord_zero_counterexample`
     (`Papers/arxiv-2210.01513/OneStep.lean`).
   - Repaired theorem: `Papers.arxiv_2210_01513.samGradStep_sq_lt_iff` (with explicit
     `v i ≠ 0`).

2. **Lemma 6, Part 2 (`paper.tex:487-500`, `arXiv:2210.01513v2`) — unrounded
   real hitting time $T$.**
   For $R > b$ with $0 < T = [\log(R / b)]_+ / (\eta \lambda_d) < 1$ and $\|v_0\| = R$, no
   nonnegative integer $T_0 \le T$ satisfies $\|v_{T_0}\| \le b$, and at $T_0 = 1$ the squared
   coordinate ratio can strictly exceed $(2 R / \Delta)^{2 T}$ times its initial value.
   - Counterexample: `Papers.arxiv_2210_01513.fast_to_b_unrounded_counterexample`
     (`Papers/arxiv-2210.01513/EarlyDescent.lean`).
   - Repaired theorem: `Papers.arxiv_2210_01513.exists_first_ball_le_ceil_and_ratio_le`
     (rounding $T$ up to $\lceil T \rceil$).

3. **Lemma 7 (`paper.tex:561-580`, `arXiv:2210.01513v2`) — small
   radius $0 < R < \gamma_1$.**
   When $0 < R < \gamma_1$, the quantity $[\log(R / b)]_+ / (\eta \lambda_d)$ can vanish (so no
   integer $T_0 \ge 1$ satisfies $T_0 \le [\log(R / b)]_+ / (\eta \lambda_d)$), and for small $R$
   the formula for $\Delta$ exceeds $\gamma_1 + R$, causing the avoidance event to have probability
   $0 < 1 - 2 \delta$.
   - Counterexample: `Papers.arxiv_2210_01513.far_from_gammaone_small_radius_counterexample`
     (`Papers/arxiv-2210.01513/EarlyDescent.lean`).
   - Repaired theorems: `Papers.arxiv_2210_01513.prob_forall_abs_norm_sub_gamma_ge` (under
     $\gamma_1 \le R$) and `Papers.arxiv_2210_01513.prob_forall_abs_norm_sub_gamma_ge_max`
     (for arbitrary $R$ via $R' = \max(R, \gamma_1)$).

4. **Lemma 8 (`paper.tex:748-755`, proof `paper.tex:842-849`, `arXiv:2210.01513v2`) —
   rank-one Hessian term at stationary points of a degenerate eigenspace.**
   At a stationary point $u \neq 0$ in a repeated eigenspace $S_i = \{j : \lambda_j = \lambda_i\}$
   with $\hat u = u / \|u\|$, the Hessian is
   $\nabla^2 J(u) = \frac{1}{\eta \rho}(2 I - \eta \Lambda) - \frac{1}{\|u\| \lambda_i} \Lambda^2 +
   \frac{\lambda_i^2}{\beta_i} \hat u \hat u^\top$; replacing $\hat u \hat u^\top$ with
   $e_i e_i^\top$ disagrees whenever $u$ is not collinear with $e_i$.
   - Counterexample: `Papers.arxiv_2210_01513.hessian_samPotential_degenerate_counterexample`
     (`Papers/arxiv-2210.01513/GradientDescentForm.lean`).
   - Repaired theorem: `Papers.arxiv_2210_01513.hessianOperator_samPotential_stationary`.

5. **Remark 9 (`paper.tex:757-766`, `arXiv:2210.01513v2`) — missing $\lambda_1^2$ factor in the
   negative-eigenvalue bound.**
   At a non-minimal stationary point $u$ in an eigenspace with eigenvalue $\lambda_i < \lambda_1$,
   the curvature along $e_1$ is
   $\frac{2 - \eta \lambda_1}{\eta \rho} - \frac{\lambda_1^2}{\beta_i} =
   -\frac{\lambda_1^2}{\eta \rho}\left(\frac{2 - \eta \lambda_i}{\lambda_i^2} -
   \frac{2 - \eta \lambda_1}{\lambda_1^2}\right) \le
   -\frac{\lambda_1^2}{\eta \rho}\left(\frac{2 - \eta \lambda_2}{\lambda_2^2} -
   \frac{2 - \eta \lambda_1}{\lambda_1^2}\right)$, which carries a leading $\lambda_1^2$ factor
   that cannot be dropped when $\lambda_1 < 1$.
   - Counterexample:
     `Papers.arxiv_2210_01513.remark_neg_eigenvalue_without_lam_sq_counterexample`
     (`Papers/arxiv-2210.01513/GradientDescentForm.lean`).
   - Repaired theorems: `Papers.arxiv_2210_01513.exists_unit_rayleigh_hessian_samPotential_le`
     and `Papers.arxiv_2210_01513.exists_neg_eigenvalue_hessianMatrix_samPotential_le`.

6. **Lemma 10 (`paper.tex:860-874, 909-927`, `arXiv:2210.01513v2`) — constant
   $4$ vs. $3$ in the breakaway step bound.**
   In the proof (`paper.tex:921-927`), the potential gap
   $\max_{\|\Lambda w\| \le b} J(w) - \min_u J(u) = \frac{b^2}{2 \beta_d} - b + \frac{\beta_1}{2}$
   can exceed $\frac{3 \beta_1^2}{2 \beta_d}$ (approaching $\frac{2 \beta_1^2}{\beta_d}$ as
   $\eta \lambda_1 \to 0$ and $\lambda_d / \lambda_1 \to 0$, where $b = (2 - \eta \lambda_1) \beta_1
   \to 2 \beta_1$), yielding a sharp upper bound $\frac{2 \beta_1^2}{\beta_d}$ and a step-count
   constant of $4$ rather than $3$.
   - Counterexample: `Papers.arxiv_2210_01513.breakaway_potential_gap_gt_three_counterexample`
     (`Papers/arxiv-2210.01513/GradientDescentForm.lean`).
   - Repaired theorems: `Papers.arxiv_2210_01513.maxBallPotential_sub_minPotential_le` and
     `Papers.arxiv_2210_01513.ncard_norm_ge_one_add_mul_samBeta_le`.

7. **Lemma 13 (`paper.tex:967-1018`, `arXiv:2210.01513v2`) — nonzero
   coordinates, constant $4$, and shifted step count $t - T_0$.**
   The strict ratio equivalence requires $v_i \neq 0$ for all $i$; the bad-step upper bound
   inherits the constant $4$ from Lemma 10; and the exponential decay bounds
   apply to the elapsed step count $t - T_0$ after entering the absorbing ball at $T_0$.
   - Counterexample:
     `Papers.arxiv_2210_01513.not_p_one_bigger_iff_of_coord_zero_counterexample`
     (`Papers/arxiv-2210.01513/AvoidingSaddles.lean`).
   - Repaired theorems: `Papers.arxiv_2210_01513.samGradStep_ratio_lt_iff_norm_div_samBeta_lt`,
     `Papers.arxiv_2210_01513.ncard_bad_ratio_steps_le`,
     `Papers.arxiv_2210_01513.samEnergyGap_le_of_ball_le`, and
     `Papers.arxiv_2210_01513.samEnergyGap_le_eps_of_ge`.

8. **Lemma 15 (`paper.tex:1150-1152`, `arXiv:2210.01513v2`) — sign of the
   displayed one-step identity.**
   The displayed equality writes $-(1 - \eta \lambda_1)(v_{t,1} - s_t \beta_1 + s_t \gamma_1
   \delta_t)$, whereas the true identity has a positive leading sign
   $+(1 - \eta \lambda_1)(v_{t,1} - s_t \beta_1 + s_t \gamma_1 \delta_t)$. (The absolute-value
   inequality in the second part of the lemma is unaffected and holds verbatim.)
   - Counterexample: `Papers.arxiv_2210_01513.v_one_closer_neg_sign_counterexample`
     (`Papers/arxiv-2210.01513/OscillationConvergence.lean`).
   - Repaired theorem: `Papers.arxiv_2210_01513.samGradStep_zero_sub_neg_sign_samBeta`.

9. **Lemma 16 (`paper.tex:1272-1285`, `arXiv:2210.01513v2`) —
   positive part $[\cdot]_+$ and $T_0$-shift in $T_2$.**
   When $v_{T_0}$ is nearly aligned with $e_1$, the logarithmic term
   $\frac{1}{2} \log(\sum_{i \ge 2} v_{T_0,i}^2 / (2 \epsilon^2 v_{T_0,1}^2))$ can be arbitrarily
   negative, making the literal formula for $T_2$ negative so that $t = T_0$ satisfies $t \ge T_2$
   while $|v_{T_0,1} - s_{T_0} \beta_1| > \epsilon$. Wrapping the first stage in $[\cdot]_+$,
   shifting by $T_0$, and rounding up repairs the bound (and similarly in Lemma 18).
   - Counterexample: `Papers.arxiv_2210_01513.lead_conv_missing_posPart_counterexample`
     (`Papers/arxiv-2210.01513/OscillationConvergence.lean`).
   - Repaired theorems: `Papers.arxiv_2210_01513.abs_samGradIter_zero_and_energyGap_le` and
     `Papers.arxiv_2210_01513.norm_samGradIter_sub_alt_le`.

10. **Lemma 17 (`paper.tex:1350-1357`,
    `arXiv:2210.01513v2`) — upper range on $\epsilon$.**
    The bound $\|v_t - s \beta_1 e_1\| \le 2(1 + \beta_1)\epsilon$ fails at $\epsilon = 1$ (where
    $\delta_t \le 1$ is vacuous and $1/(1 - \epsilon^2)^2 - 1$ diverges). Restricting to
    $\epsilon^2 \le 1 / 3$ (which holds automatically for $\epsilon' = \epsilon / (2(1+\beta_1))$
    in Lemma 18) repairs the inequality.
    - Counterexample: `Papers.arxiv_2210_01513.v_one_and_pone_close_eps_one_counterexample`
      (`Papers/arxiv-2210.01513/OscillationConvergence.lean`).
    - Repaired theorem: `Papers.arxiv_2210_01513.norm_sub_single_samBeta_le`.

11. **Theorem 3 (`paper.tex:280-344, 1502-1571`, `arXiv:2210.01513v2`) —
    explicit time formula and $\epsilon$ scaling.**
    In the explicit four-term bound of Theorem 3: (i) the pushforward density of
    $v_0 = \Lambda w_0$ scales by the Jacobian factor $(\prod_{i=1}^d \lambda_i)^{-1}$; (ii) the
    logarithmic terms $\log(2 \lambda_1 R) + \log(1/\Delta)$ and $\log(R^2 / q)$ require
    $[\cdot]_+$; (iii) the first-stage constant is $32/3$ rather than $6$ (combining the constant
    $4$ from Lemma 10 with $\beta_1 / \beta_d \le \frac{4}{3}
    (\lambda_1 / \lambda_d)^2$); (iv) the step threshold includes the hitting-time and ceiling
    shift $\lceil T \rceil + 1$ with $R_v = \max(\lambda_1 R, \gamma_1)$; and (v) the smallness
    conditions on $\epsilon$ apply to $\lambda_d \epsilon$. Without these adjustments, the literal
    four-term formula becomes strictly negative for sufficiently small eigenvalues $\lambda_1$, so
    $t = 0$ satisfies the bound while failing the oscillation conclusion with high probability.
    - Counterexample: `Papers.arxiv_2210_01513.t_quadratic_small_lambda_counterexample`
      (`Papers/arxiv-2210.01513/QuadraticConvergence.lean`).
    - Repaired theorem: `Papers.arxiv_2210_01513.sam_quadratic_convergence` (implying Theorems
      1 and 2).

12. **Theorem 1 (`paper.tex:213-253`, `arXiv:2210.01513v2`) — universal
    polynomial threshold $p'$.**
    Under the universal-polynomial reading in which both $p$ and
    $p'(1/\lambda_1, \lambda_d, \eta, \rho, \delta, 1/\rho, A, R)$ are fixed polynomials
    independent of the problem instance, any polynomial $p'$ that remains positive as $R \to \infty$
    (with $d = 2$, $\lambda = (2, 1)$, $\eta = 1/8$, $\rho = 1$, $A = 1$, $\delta = 1/4$, $q = 1$
    fixed) is bounded below by some $c_0 > 0$ for all large $R$. Choosing
    $\epsilon = \min(c_0 / 2, 1)$ fixes a finite step threshold $T$ independent of $R$, whereas a
    uniform unit-disk initialization centered at $(R - 1) e_1$ remains at distance at least $4 - 1/7$
    from the oscillation poles at step $T$ for sufficiently large $R$, failing with probability $1$.
    Allowing an instance-dependent positive threshold $\epsilon_0 > 0$ with universal linear
    $p(x) = 9 x$ repairs the bound.
    - Counterexample: `Papers.arxiv_2210_01513.t_medium_universal_poly_counterexample`
      (`Papers/arxiv-2210.01513/QuadraticMainTheorems.lean`).
    - Repaired theorem: `Papers.arxiv_2210_01513.sam_quadratic_medium`.

13. **Theorem 20 (`paper.tex:1600-1628, 1746-1774`, `arXiv:2210.01513v2`) —
    third-derivative norm bound vs. Lipschitz constant.**
    The statement assumes only that $D^3 \ell$ is $B$-Lipschitz, while the proof also bounds
    $\|D^3 \ell(w)\| \le B$ on the closed ball of radius $\beta_1 / \lambda_1 + \rho$ around $w_z$.
    For a cubic polynomial objective, $D^3 \ell$ is constant ($0$-Lipschitz, so $B = 0$), yet
    $D^3 \ell(w_z) \neq 0$ produces a nonzero third-order remainder.
    - Counterexample: `Papers.arxiv_2210_01513.sam_drift_cubic_counterexample`
      (`Papers/arxiv-2210.01513/WideMinimaDrift.lean`).
    - Repaired theorems: `Papers.arxiv_2210_01513.sam_drift_two_lipschitz` (separate constants
      $M_3$ for $\|D^3 \ell\|$ and $L_3$ for $\mathrm{Lip}(D^3 \ell)$) and
      `Papers.arxiv_2210_01513.sam_drift` (single constant $B$ bounding both).
