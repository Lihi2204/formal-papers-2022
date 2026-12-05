module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

/-!
# Core Definitions for Forward-Backward Splitting with Deviations and DWIFOB

Definitions, standing assumptions, algorithm trajectory predicates, and Lyapunov functionals for
forward-backward splitting with deviations (`PFOB`), regularized Anderson acceleration (`RAA`), and
the dynamically weighted inertial forward-backward algorithm (`DWIFOB`) on real Hilbert spaces.

## Main declarations

- Metric-induced inverse inner product and cocoercivity: `metricInvInner`, `metricInvNormSq`,
  `IsMetricCocoercive`.
- Standing assumptions: `MonotoneInclusionAssumptions`, `ParamAssumptions`.
- Forward-backward splitting with deviations: `pfobStepPoint`, `pfobNormBoundSq`, `IsPFOBSeq`,
  `pfobLyapunov`, `chambollePockLyapunov`.
- Regularized Anderson acceleration and `DWIFOB`: `gramFrobeniusSq`, `gramFrobeniusNorm`,
  `aaObjective`, `IsSimplexMinimizer`, `IsRegularizedAndersonSeq`, `aaUnconstrainedObjective`,
  `dwifobBoundSq`, `dwifobDeviation`, `IsDWIFOBSeq`.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Section 2.1 (`ms.tex:195-207`): `metricInvInner`, `metricInvNormSq`, `IsMetricCocoercive`.
  - Section 2.2:
    `MonotoneInclusionAssumptions`.
  - Section 2.3: `pfobStepPoint`,
    `pfobNormBoundSq`, `IsPFOBSeq`, `ParamAssumptions`.
  - Section 2.4: `gramFrobeniusSq`, `gramFrobeniusNorm`,
    `aaObjective`, `IsSimplexMinimizer`, `IsRegularizedAndersonSeq`, `aaUnconstrainedObjective`.
  - Section 3: `dwifobBoundSq`, `dwifobDeviation`, `IsDWIFOBSeq`.
  - Section 5: `pfobLyapunov`, `chambollePockLyapunov`.

## Formalization Notes

- None in the primal `PFOB` and `DWIFOB` definitions.
-/

@[expose] public section

open MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00028

/-! ### Metric Inverse Inner Product and Cocoercivity -/

section MetricCocoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The $M^{-1}$-induced inner product $\langle u, v \rangle_{M^{-1}} = \langle u, M^{-1} v \rangle$
for a strongly positive self-adjoint metric operator $M$. -/
noncomputable def metricInvInner {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u v : H) : ℝ :=
  ⟪u, hM.toContinuousLinearEquiv.symm v⟫_ℝ

/-- Definitional unfolding of `metricInvInner`. -/
theorem metricInvInner_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u v : H) :
    metricInvInner hM u v = ⟪u, hM.toContinuousLinearEquiv.symm v⟫_ℝ := rfl

/-- Evaluation lemma for `metricInvInner`. -/
@[simp]
theorem metricInvInner_apply {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u v : H) :
    metricInvInner hM u v = ⟪u, hM.toContinuousLinearEquiv.symm v⟫_ℝ := rfl

/-- The squared $M^{-1}$-induced norm $\|u\|_{M^{-1}}^2 = \langle u, M^{-1} u \rangle$. -/
noncomputable def metricInvNormSq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u : H) : ℝ :=
  metricInvInner hM u u

/-- Definitional unfolding of `metricInvNormSq`. -/
theorem metricInvNormSq_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u : H) :
    metricInvNormSq hM u = metricInvInner hM u u := rfl

/-- Evaluation lemma for `metricInvNormSq`. -/
@[simp]
theorem metricInvNormSq_apply {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u : H) :
    metricInvNormSq hM u = ⟪u, hM.toContinuousLinearEquiv.symm u⟫_ℝ := rfl

/-- A single-valued operator $T : H \to H$ is $(1 / \beta)$-cocoercive with respect to
$\|\cdot\|_M$ if $\beta > 0$ and
$\langle T x - T y, x - y \rangle \ge \frac{1}{\beta} \|T x - T y\|_{M^{-1}}^2$ for all
$x, y \in H$. -/
def IsMetricCocoercive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (β : ℝ) (T : H → H) : Prop :=
  0 < β ∧ ∀ x y : H, (1 / β) * metricInvNormSq hM (T x - T y) ≤ ⟪T x - T y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMetricCocoercive`. -/
theorem isMetricCocoercive_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (β : ℝ) (T : H → H) :
    IsMetricCocoercive hM β T =
      (0 < β ∧ ∀ x y : H, (1 / β) * metricInvNormSq hM (T x - T y) ≤ ⟪T x - T y, x - y⟫_ℝ) :=
  rfl

/-- Characterization of `IsMetricCocoercive`. -/
@[simp]
theorem isMetricCocoercive_iff {M : H →L[ℝ] H} {lMin lMax : ℝ}
    {hM : IsMetricOperator M lMin lMax} {β : ℝ} {T : H → H} :
    IsMetricCocoercive hM β T ↔
      0 < β ∧ ∀ x y : H, (1 / β) * metricInvNormSq hM (T x - T y) ≤ ⟪T x - T y, x - y⟫_ℝ :=
  Iff.rfl

end MetricCocoercive

/-! ### Standing Assumptions for Structured Monotone Inclusions -/

section Assumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing hypotheses for the structured monotone inclusion $0 \in A x + C x$:
(i) $A$ is maximally monotone, (ii) $C$ is $(1 / \beta)$-cocoercive with respect to $\|\cdot\|_M$,
and (iii) $\mathrm{zer}(A + C)$ is nonempty. -/
structure MonotoneInclusionAssumptions {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (β : ℝ) : Prop where
  /-- The set-valued operator $A$ is maximally monotone. -/
  isMaximalMonotone_A : IsMaximalMonotone A
  /-- The single-valued operator $C$ is $(1 / \beta)$-cocoercive with respect to $\|\cdot\|_M$. -/
  isMetricCocoercive_C : IsMetricCocoercive hM β C
  /-- The solution set $\mathrm{zer}(A + C)$ is nonempty. -/
  nonempty_zeroSet : (zeroSet (opAdd A (ofFun C))).Nonempty

/-- Step-size, relaxation, and deviation-bound parameter requirements for forward-backward
splitting with deviations with safety margin $\epsilon \in (0, \min\{1, 4 / (3 + \beta)\})$:
for all $n \in \mathbb{N}$, $0 \le \zeta_n \le 1 - \epsilon$,
$\epsilon \le \gamma_n \le (4 - 3\epsilon) / \beta$, and
$\epsilon \le \lambda_n \le 2 - \gamma_n \beta / 2 - \epsilon / 2$. -/
structure ParamAssumptions (β eps : ℝ) (γ lam zeta : ℕ → ℝ) : Prop where
  /-- Positivity of $\epsilon$. -/
  eps_pos : 0 < eps
  /-- Upper bound $\epsilon < 1$. -/
  eps_lt_one : eps < 1
  /-- Upper bound $\epsilon < 4 / (3 + \beta)$. -/
  eps_lt_four_div : eps < 4 / (3 + β)
  /-- Nonnegativity of $\zeta_n$. -/
  zeta_nonneg : ∀ n, 0 ≤ zeta n
  /-- Upper bound $\zeta_n \le 1 - \epsilon$. -/
  zeta_le : ∀ n, zeta n ≤ 1 - eps
  /-- Lower bound $\epsilon \le \gamma_n$. -/
  gamma_ge : ∀ n, eps ≤ γ n
  /-- Upper bound $\gamma_n \le (4 - 3\epsilon) / \beta$. -/
  gamma_le : ∀ n, γ n ≤ (4 - 3 * eps) / β
  /-- Lower bound $\epsilon \le \lambda_n$. -/
  lam_ge : ∀ n, eps ≤ lam n
  /-- Upper bound $\lambda_n \le 2 - \gamma_n \beta / 2 - \epsilon / 2$. -/
  lam_le : ∀ n, lam n ≤ 2 - γ n * β / 2 - eps / 2

section ParamLemmas

variable {β eps : ℝ} {γ lam zeta : ℕ → ℝ} (hp : ParamAssumptions β eps γ lam zeta)
include hp

/-- Positivity of the step-size sequence $\gamma_n$. -/
theorem ParamAssumptions.gamma_pos (n : ℕ) : 0 < γ n :=
  hp.eps_pos.trans_le (hp.gamma_ge n)

/-- Positivity of the relaxation sequence $\lambda_n$. -/
theorem ParamAssumptions.lam_pos (n : ℕ) : 0 < lam n :=
  hp.eps_pos.trans_le (hp.lam_ge n)

/-- Lower bound $\epsilon \le 4 - 2\lambda_n - \gamma_n \beta$. -/
theorem ParamAssumptions.four_sub_ge_eps (n : ℕ) : eps ≤ 4 - 2 * lam n - γ n * β := by
  linarith [hp.lam_le n]

/-- Strict positivity $0 < 4 - 2\lambda_n - \gamma_n \beta$. -/
theorem ParamAssumptions.four_sub_pos (n : ℕ) : 0 < 4 - 2 * lam n - γ n * β :=
  hp.eps_pos.trans_le (hp.four_sub_ge_eps n)

/-- Upper bound $\lambda_n < 2$ when $\beta > 0$. -/
theorem ParamAssumptions.lam_lt_two (hβ : 0 < β) (n : ℕ) : lam n < 2 := by
  have hgb : 0 < γ n * β := mul_pos (hp.gamma_pos n) hβ
  linarith [hp.lam_le n, hp.eps_pos]

/-- Lower bound $\epsilon^2 \le 1 - \zeta_n^2$. -/
theorem ParamAssumptions.eps_sq_le_one_sub_zeta_sq (n : ℕ) : eps ^ 2 ≤ 1 - zeta n ^ 2 := by
  have h1 : zeta n ^ 2 ≤ (1 - eps) ^ 2 :=
    pow_le_pow_left₀ (hp.zeta_nonneg n) (hp.zeta_le n) 2
  nlinarith [hp.eps_pos, hp.eps_lt_one]

/-- Strict positivity $0 < 1 - \zeta_n^2$. -/
theorem ParamAssumptions.one_sub_zeta_sq_pos (n : ℕ) : 0 < 1 - zeta n ^ 2 :=
  (sq_pos_of_pos hp.eps_pos).trans_le (hp.eps_sq_le_one_sub_zeta_sq n)

end ParamLemmas

end Assumptions

/-! ### Forward-Backward Splitting with Deviations (`PFOB`) -/

section PFOB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section PFOBStep

variable [CompleteSpace H]

/-- The preconditioned forward-backward step
$p_n = (M + \gamma_n A)^{-1}(M y_n - \gamma_n C y_n)
= P_{\gamma_n A}^M(y_n - \gamma_n M^{-1} C y_n)$. -/
noncomputable def pfobStepPoint {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (γ_n : ℝ) (y_n : H) : H :=
  precondResolvent M A γ_n (y_n - γ_n • hM.toContinuousLinearEquiv.symm (C y_n))

/-- Definitional unfolding of `pfobStepPoint`. -/
theorem pfobStepPoint_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (γ_n : ℝ) (y_n : H) :
    pfobStepPoint hM A C γ_n y_n =
      precondResolvent M A γ_n (y_n - γ_n • hM.toContinuousLinearEquiv.symm (C y_n)) :=
  rfl

/-- Evaluation lemma for `pfobStepPoint`. -/
@[simp]
theorem pfobStepPoint_apply {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (γ_n : ℝ) (y_n : H) :
    pfobStepPoint hM A C γ_n y_n =
      precondResolvent M A γ_n (y_n - γ_n • hM.toContinuousLinearEquiv.symm (C y_n)) :=
  rfl

end PFOBStep

/-- The squared norm bound on the deviation vector $u_{n+1}$ in forward-backward splitting
with deviations:
$$\zeta_n^2 \frac{\lambda_n (4 - 2\lambda_n - \gamma_n \beta)
(4 - 2\lambda_{n+1} - \gamma_{n+1}\beta)}{4 \lambda_{n+1}}
\left\| p_n - x_n + \frac{2\lambda_n + \gamma_n \beta - 2}
{4 - 2\lambda_n - \gamma_n \beta} u_n \right\|_M^2.$$ -/
noncomputable def pfobNormBoundSq (M : H →L[ℝ] H) (β : ℝ) (γ lam zeta : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) : ℝ :=
  zeta n ^ 2 *
    (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
      (4 * lam (n + 1))) *
    metricNorm M
      (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2

/-- Definitional unfolding of `pfobNormBoundSq`. -/
theorem pfobNormBoundSq_def (M : H →L[ℝ] H) (β : ℝ) (γ lam zeta : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) :
    pfobNormBoundSq M β γ lam zeta p x u n =
      zeta n ^ 2 *
        (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
          (4 * lam (n + 1))) *
        metricNorm M
          (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

/-- Evaluation lemma for `pfobNormBoundSq`. -/
@[simp]
theorem pfobNormBoundSq_apply (M : H →L[ℝ] H) (β : ℝ) (γ lam zeta : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) :
    pfobNormBoundSq M β γ lam zeta p x u n =
      zeta n ^ 2 *
        (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
          (4 * lam (n + 1))) *
        metricNorm M
          (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

section PFOBSeqDef

variable [CompleteSpace H]

/-- Sequence predicate for forward-backward splitting with deviations: starting from $y_0 = x_0$
and $u_0 = 0$, each step computes $p_n = (M + \gamma_n A)^{-1}(M y_n - \gamma_n C y_n)$,
$x_{n+1} = x_n + \lambda_n(p_n - y_n)$, chooses $u_{n+1}$ satisfying
$\|u_{n+1}\|_M^2 \le \mathrm{pfobNormBoundSq}(n)$, and sets $y_{n+1} = x_{n+1} + u_{n+1}$. -/
def IsPFOBSeq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (γ lam zeta : ℕ → ℝ) (x₀ : H) (x y p u : ℕ → H) : Prop :=
  x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
    ∀ n : ℕ,
      p n = pfobStepPoint hM A C (γ n) (y n) ∧
      x (n + 1) = x n + lam n • (p n - y n) ∧
      metricNorm M (u (n + 1)) ^ 2 ≤ pfobNormBoundSq M β γ lam zeta p x u n ∧
      y (n + 1) = x (n + 1) + u (n + 1)

/-- Definitional unfolding of `IsPFOBSeq`. -/
theorem isPFOBSeq_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (γ lam zeta : ℕ → ℝ) (x₀ : H) (x y p u : ℕ → H) :
    IsPFOBSeq hM A C β γ lam zeta x₀ x y p u =
      (x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
        ∀ n : ℕ,
          p n = pfobStepPoint hM A C (γ n) (y n) ∧
          x (n + 1) = x n + lam n • (p n - y n) ∧
          metricNorm M (u (n + 1)) ^ 2 ≤ pfobNormBoundSq M β γ lam zeta p x u n ∧
          y (n + 1) = x (n + 1) + u (n + 1)) :=
  rfl

/-- Characterization of `IsPFOBSeq`. -/
@[simp]
theorem isPFOBSeq_iff {M : H →L[ℝ] H} {lMin lMax : ℝ}
    {hM : IsMetricOperator M lMin lMax} {A : H → Set H} {C : H → H}
    {β : ℝ} {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H} :
    IsPFOBSeq hM A C β γ lam zeta x₀ x y p u ↔
      x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
        ∀ n : ℕ,
          p n = pfobStepPoint hM A C (γ n) (y n) ∧
          x (n + 1) = x n + lam n • (p n - y n) ∧
          metricNorm M (u (n + 1)) ^ 2 ≤ pfobNormBoundSq M β γ lam zeta p x u n ∧
          y (n + 1) = x (n + 1) + u (n + 1) :=
  Iff.rfl

end PFOBSeqDef

/-- Lyapunov energy functional for forward-backward splitting with deviations:
$$W_n(x^\star) = \|x_{n+1} - x^\star\|_M^2 + \frac{\lambda_n (4 - 2\lambda_n - \gamma_n \beta)}{2}
\left\| p_n - x_n + \frac{2\lambda_n + \gamma_n \beta - 2}{4 - 2\lambda_n - \gamma_n \beta}
u_n \right\|_M^2.$$ -/
noncomputable def pfobLyapunov (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) : ℝ :=
  metricNorm M (x (n + 1) - xStar) ^ 2 +
    (lam n * (4 - 2 * lam n - γ n * β) / 2) *
      metricNorm M
        (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2

/-- Definitional unfolding of `pfobLyapunov`. -/
theorem pfobLyapunov_def (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) :
    pfobLyapunov M β γ lam p x u xStar n =
      metricNorm M (x (n + 1) - xStar) ^ 2 +
        (lam n * (4 - 2 * lam n - γ n * β) / 2) *
          metricNorm M
            (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

/-- Evaluation lemma for `pfobLyapunov`. -/
@[simp]
theorem pfobLyapunov_apply (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) :
    pfobLyapunov M β γ lam p x u xStar n =
      metricNorm M (x (n + 1) - xStar) ^ 2 +
        (lam n * (4 - 2 * lam n - γ n * β) / 2) *
          metricNorm M
            (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

/-- The $\beta = 0$ Lyapunov quantity $V_n$ monitored in numerical experiments:
$$V_n(x^\star) = \|x_{n+1} - x^\star\|_M^2 + \lambda_n(2 - \lambda_n)
\left\| p_n - x_n + \frac{\lambda_n - 1}{2 - \lambda_n} u_n \right\|_M^2.$$ -/
noncomputable def chambollePockLyapunov (M : H →L[ℝ] H) (lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) : ℝ :=
  metricNorm M (x (n + 1) - xStar) ^ 2 +
    lam n * (2 - lam n) *
      metricNorm M (p n - x n + ((lam n - 1) / (2 - lam n)) • u n) ^ 2

/-- Definitional unfolding of `chambollePockLyapunov`. -/
theorem chambollePockLyapunov_def (M : H →L[ℝ] H) (lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) :
    chambollePockLyapunov M lam p x u xStar n =
      metricNorm M (x (n + 1) - xStar) ^ 2 +
        lam n * (2 - lam n) *
          metricNorm M (p n - x n + ((lam n - 1) / (2 - lam n)) • u n) ^ 2 :=
  rfl

/-- Evaluation lemma for `chambollePockLyapunov`. -/
@[simp]
theorem chambollePockLyapunov_apply (M : H →L[ℝ] H) (lam : ℕ → ℝ)
    (p x u : ℕ → H) (xStar : H) (n : ℕ) :
    chambollePockLyapunov M lam p x u xStar n =
      metricNorm M (x (n + 1) - xStar) ^ 2 +
        lam n * (2 - lam n) *
          metricNorm M (p n - x n + ((lam n - 1) / (2 - lam n)) • u n) ^ 2 :=
  rfl

end PFOB

/-! ### Regularized Anderson Acceleration and `DWIFOB` -/

section AndersonAndDWIFOB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared Frobenius norm
$\|\mathscr{R}^T \mathscr{R}\|_F^2 = \sum_{i,j} \langle r_i, r_j \rangle^2$
of the Gram matrix of a finite tuple of residual vectors $r_0, \dots, r_k \in H$. -/
def gramFrobeniusSq {k : ℕ} (r : Fin (k + 1) → H) : ℝ :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ⟪r i, r j⟫_ℝ ^ 2

/-- Definitional unfolding of `gramFrobeniusSq`. -/
theorem gramFrobeniusSq_def {k : ℕ} (r : Fin (k + 1) → H) :
    gramFrobeniusSq r = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ⟪r i, r j⟫_ℝ ^ 2 := rfl

/-- Evaluation lemma for `gramFrobeniusSq`. -/
@[simp]
theorem gramFrobeniusSq_apply {k : ℕ} (r : Fin (k + 1) → H) :
    gramFrobeniusSq r = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ⟪r i, r j⟫_ℝ ^ 2 := rfl

/-- Frobenius norm $\|\mathscr{R}^T \mathscr{R}\|_F = \sqrt{\sum_{i,j} \langle r_i, r_j \rangle^2}$
of the Gram matrix of a finite tuple of residual vectors. -/
noncomputable def gramFrobeniusNorm {k : ℕ} (r : Fin (k + 1) → H) : ℝ :=
  Real.sqrt (gramFrobeniusSq r)

/-- Definitional unfolding of `gramFrobeniusNorm`. -/
theorem gramFrobeniusNorm_def {k : ℕ} (r : Fin (k + 1) → H) :
    gramFrobeniusNorm r = Real.sqrt (gramFrobeniusSq r) := rfl

/-- Evaluation lemma for `gramFrobeniusNorm`. -/
@[simp]
theorem gramFrobeniusNorm_apply {k : ℕ} (r : Fin (k + 1) → H) :
    gramFrobeniusNorm r = Real.sqrt (gramFrobeniusSq r) := rfl

/-- Tikhonov-regularized Anderson acceleration least-squares objective
$\|\sum_{i=0}^k \alpha_i r_i\|^2 + \xi \|\mathscr{R}^T \mathscr{R}\|_F \|\alpha\|_2^2$. -/
noncomputable def aaObjective {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ)
    (α : Fin (k + 1) → ℝ) : ℝ :=
  ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2 +
    ξ * gramFrobeniusNorm r * ∑ i : Fin (k + 1), α i ^ 2

/-- Definitional unfolding of `aaObjective`. -/
theorem aaObjective_def {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ) (α : Fin (k + 1) → ℝ) :
    aaObjective r ξ α =
      ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2 +
        ξ * gramFrobeniusNorm r * ∑ i : Fin (k + 1), α i ^ 2 :=
  rfl

/-- Evaluation lemma for `aaObjective`. -/
@[simp]
theorem aaObjective_apply {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ) (α : Fin (k + 1) → ℝ) :
    aaObjective r ξ α =
      ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2 +
        ξ * gramFrobeniusNorm r * ∑ i : Fin (k + 1), α i ^ 2 :=
  rfl

/-- Predicate stating that $\alpha \in \mathbb{R}^{k+1}$ minimizes `aaObjective r ξ` subject to
the affine constraint $\sum_{i=0}^k \alpha_i = 1$. -/
def IsSimplexMinimizer {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ)
    (α : Fin (k + 1) → ℝ) : Prop :=
  (∑ i : Fin (k + 1), α i = 1) ∧
    ∀ α' : Fin (k + 1) → ℝ, (∑ i : Fin (k + 1), α' i = 1) →
      aaObjective r ξ α ≤ aaObjective r ξ α'

/-- Definitional unfolding of `IsSimplexMinimizer`. -/
theorem isSimplexMinimizer_def {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ)
    (α : Fin (k + 1) → ℝ) :
    IsSimplexMinimizer r ξ α =
      ((∑ i : Fin (k + 1), α i = 1) ∧
        ∀ α' : Fin (k + 1) → ℝ, (∑ i : Fin (k + 1), α' i = 1) →
          aaObjective r ξ α ≤ aaObjective r ξ α') :=
  rfl

/-- Characterization of `IsSimplexMinimizer`. -/
@[simp]
theorem isSimplexMinimizer_iff {k : ℕ} {r : Fin (k + 1) → H} {ξ : ℝ}
    {α : Fin (k + 1) → ℝ} :
    IsSimplexMinimizer r ξ α ↔
      (∑ i : Fin (k + 1), α i = 1) ∧
        ∀ α' : Fin (k + 1) → ℝ, (∑ i : Fin (k + 1), α' i = 1) →
          aaObjective r ξ α ≤ aaObjective r ξ α' :=
  Iff.rfl

/-- Unconstrained difference least-squares objective $\|r_{\mathrm{last}} - \sum_{i=0}^{k-1}
\omega_i \Delta r_i\|^2$ for unregularized Anderson acceleration ($\xi = 0$). -/
def aaUnconstrainedObjective {k : ℕ} (rLast : H) (dr : Fin k → H) (ω : Fin k → ℝ) : ℝ :=
  ‖rLast - ∑ i : Fin k, ω i • dr i‖ ^ 2

/-- Definitional unfolding of `aaUnconstrainedObjective`. -/
theorem aaUnconstrainedObjective_def {k : ℕ} (rLast : H) (dr : Fin k → H) (ω : Fin k → ℝ) :
    aaUnconstrainedObjective rLast dr ω = ‖rLast - ∑ i : Fin k, ω i • dr i‖ ^ 2 := rfl

/-- Evaluation lemma for `aaUnconstrainedObjective`. -/
@[simp]
theorem aaUnconstrainedObjective_apply {k : ℕ} (rLast : H) (dr : Fin k → H) (ω : Fin k → ℝ) :
    aaUnconstrainedObjective rLast dr ω = ‖rLast - ∑ i : Fin k, ω i • dr i‖ ^ 2 := rfl

/-- Sequence predicate for Regularized Anderson Acceleration (`RAA`): starting from $y_0$, each
step computes $x_n = T(y_n)$, finds $\alpha^{(n)}$ minimizing `aaObjective` over the $m_n + 1$
recent residuals $r_j = y_j - x_j$ subject to $\mathbf{1}^T \alpha^{(n)} = 1$, and sets
$y_{n+1} = \sum_{i=0}^{m_n} \alpha_i^{(n)} x_{n - m_n + i}$. -/
def IsRegularizedAndersonSeq (T : H → H) (m : ℕ) (ξ : ℝ) (y₀ : H)
    (x y : ℕ → H) (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) : Prop :=
  y 0 = y₀ ∧
    ∀ n : ℕ,
      x n = T (y n) ∧
      IsSimplexMinimizer
        (fun i : Fin (min m n + 1) ↦ y (n - min m n + i.1) - x (n - min m n + i.1)) ξ (α n) ∧
      y (n + 1) = ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1)

/-- Definitional unfolding of `IsRegularizedAndersonSeq`. -/
theorem isRegularizedAndersonSeq_def (T : H → H) (m : ℕ) (ξ : ℝ) (y₀ : H)
    (x y : ℕ → H) (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) :
    IsRegularizedAndersonSeq T m ξ y₀ x y α =
      (y 0 = y₀ ∧
        ∀ n : ℕ,
          x n = T (y n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦ y (n - min m n + i.1) - x (n - min m n + i.1)) ξ (α n) ∧
          y (n + 1) = ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1)) :=
  rfl

/-- Characterization of `IsRegularizedAndersonSeq`. -/
@[simp]
theorem isRegularizedAndersonSeq_iff {T : H → H} {m : ℕ} {ξ : ℝ} {y₀ : H}
    {x y : ℕ → H} {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ} :
    IsRegularizedAndersonSeq T m ξ y₀ x y α ↔
      y 0 = y₀ ∧
        ∀ n : ℕ,
          x n = T (y n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦ y (n - min m n + i.1) - x (n - min m n + i.1)) ξ (α n) ∧
          y (n + 1) = ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1) :=
  Iff.rfl

/-- The squared safeguarding radius $\ell_n^2$ in `DWIFOB`:
$$\ell_n^2 = \frac{\lambda_n (4 - 2\lambda_n - \gamma_n \beta)
(4 - 2\lambda_{n+1} - \gamma_{n+1}\beta)}{4 \lambda_{n+1}}
\left\| p_n - x_n + \frac{2\lambda_n + \gamma_n \beta - 2}
{4 - 2\lambda_n - \gamma_n \beta} u_n \right\|_M^2.$$ -/
noncomputable def dwifobBoundSq (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) : ℝ :=
  (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
      (4 * lam (n + 1))) *
    metricNorm M
      (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2

/-- Definitional unfolding of `dwifobBoundSq`. -/
theorem dwifobBoundSq_def (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) :
    dwifobBoundSq M β γ lam p x u n =
      (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
          (4 * lam (n + 1))) *
        metricNorm M
          (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

/-- Evaluation lemma for `dwifobBoundSq`. -/
@[simp]
theorem dwifobBoundSq_apply (M : H →L[ℝ] H) (β : ℝ) (γ lam : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) :
    dwifobBoundSq M β γ lam p x u n =
      (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
          (4 * lam (n + 1))) *
        metricNorm M
          (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  rfl

/-- Scaled deviation vector $u_{n+1} = \zeta_n \sqrt{\ell_n^2}
\frac{\widehat{u}_{n+1}}{\varepsilon + \|\widehat{u}_{n+1}\|_M}$ in `DWIFOB`. -/
noncomputable def dwifobDeviation (M : H →L[ℝ] H) (ζ_n ellSq ε : ℝ) (uHat : H) : H :=
  (ζ_n * Real.sqrt ellSq / (ε + metricNorm M uHat)) • uHat

/-- Definitional unfolding of `dwifobDeviation`. -/
theorem dwifobDeviation_def (M : H →L[ℝ] H) (ζ_n ellSq ε : ℝ) (uHat : H) :
    dwifobDeviation M ζ_n ellSq ε uHat =
      (ζ_n * Real.sqrt ellSq / (ε + metricNorm M uHat)) • uHat :=
  rfl

/-- Evaluation lemma for `dwifobDeviation`. -/
@[simp]
theorem dwifobDeviation_apply (M : H →L[ℝ] H) (ζ_n ellSq ε : ℝ) (uHat : H) :
    dwifobDeviation M ζ_n ellSq ε uHat =
      (ζ_n * Real.sqrt ellSq / (ε + metricNorm M uHat)) • uHat :=
  rfl

section DWIFOBSeq

variable [CompleteSpace H]

/-- Sequence predicate for the Dynamically Weighted Inertial Forward-Backward algorithm
(`DWIFOB`): combines preconditioned forward-backward steps with Anderson-type linear combination
of the recent iterates $x_{n - m_n + i + 1}$ scaled to satisfy the safeguarding radius. -/
def IsDWIFOBSeq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (m : ℕ) (γ lam zeta : ℕ → ℝ) (ξ ε : ℝ) (x₀ : H)
    (x y p u uHat : ℕ → H) (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) : Prop :=
  1 ≤ m ∧ 0 ≤ ε ∧ x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
    ∀ n : ℕ,
      p n = pfobStepPoint hM A C (γ n) (y n) ∧
      x (n + 1) = x n + lam n • (p n - y n) ∧
      IsSimplexMinimizer
        (fun i : Fin (min m n + 1) ↦ x (n - min m n + i.1 + 1) - y (n - min m n + i.1)) ξ (α n) ∧
      uHat (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
      u (n + 1) = dwifobDeviation M (zeta n) (dwifobBoundSq M β γ lam p x u n) ε (uHat (n + 1)) ∧
      y (n + 1) = x (n + 1) + u (n + 1)

/-- Definitional unfolding of `IsDWIFOBSeq`. -/
theorem isDWIFOBSeq_def {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (m : ℕ) (γ lam zeta : ℕ → ℝ) (ξ ε : ℝ) (x₀ : H)
    (x y p u uHat : ℕ → H) (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) :
    IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α =
      (1 ≤ m ∧ 0 ≤ ε ∧ x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
        ∀ n : ℕ,
          p n = pfobStepPoint hM A C (γ n) (y n) ∧
          x (n + 1) = x n + lam n • (p n - y n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦ x (n - min m n + i.1 + 1) - y (n - min m n + i.1))
            ξ (α n) ∧
          uHat (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
          u (n + 1) =
            dwifobDeviation M (zeta n) (dwifobBoundSq M β γ lam p x u n) ε (uHat (n + 1)) ∧
          y (n + 1) = x (n + 1) + u (n + 1)) :=
  rfl

/-- Characterization of `IsDWIFOBSeq`. -/
@[simp]
theorem isDWIFOBSeq_iff {M : H →L[ℝ] H} {lMin lMax : ℝ}
    {hM : IsMetricOperator M lMin lMax} {A : H → Set H} {C : H → H}
    {β : ℝ} {m : ℕ} {γ lam zeta : ℕ → ℝ} {ξ ε : ℝ} {x₀ : H}
    {x y p u uHat : ℕ → H} {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ} :
    IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α ↔
      1 ≤ m ∧ 0 ≤ ε ∧ x 0 = x₀ ∧ y 0 = x₀ ∧ u 0 = 0 ∧
        ∀ n : ℕ,
          p n = pfobStepPoint hM A C (γ n) (y n) ∧
          x (n + 1) = x n + lam n • (p n - y n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦ x (n - min m n + i.1 + 1) - y (n - min m n + i.1))
            ξ (α n) ∧
          uHat (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
          u (n + 1) =
            dwifobDeviation M (zeta n) (dwifobBoundSq M β γ lam p x u n) ε (uHat (n + 1)) ∧
          y (n + 1) = x (n + 1) + u (n + 1) :=
  Iff.rfl

end DWIFOBSeq

end AndersonAndDWIFOB

end Papers.arxiv_2203_00028
