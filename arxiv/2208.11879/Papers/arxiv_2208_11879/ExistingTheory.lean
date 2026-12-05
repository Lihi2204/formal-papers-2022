module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.DescentRecurrence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Existing Almost-Sure Convergence Theory for BRSGD (Section 2.3)

Formalization of Section 2.3 (Assumptions 2.4 and 2.5, equations (2.9)–(2.11), and Theorem 2.6,
`\label{thm_old_convergence}`) from Lindon Roberts and Edward Smyth, *A Simplified Convergence
Theory for Byzantine Resilient Stochastic Gradient Descent* (`arXiv:2208.11879v1`):

1. **Assumption 2.4 (`\label{ass_old_smoothness}`, equation (2.9) `\label{eq_convex_eventually}`)**:
   `OldSmoothnessAssumption` capturing $C^3$ regularity (`ContDiff ℝ 3 F`), global lower
   boundedness (`bddBelow`), and the horizon coercivity condition
   $\|\nabla F(w)\| \ge \epsilon$ and
   $\frac{\langle w, \nabla F(w) \rangle}{\|w\| \cdot \|\nabla F(w)\|} \ge \cos(\beta)$ for all
   $\|w\|^2 \ge D$ with $D, \epsilon \ge 0$ and $\beta \in [0, \pi / 2)$.
2. **Assumption 2.5 (`\label{ass_old_gradients1}`)**:
   `OldGradientAssumption` capturing unbiasedness $\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$ and
   polynomial moment bounds $\mathbb{E}_k[\|G(w_k)\|^r] \le A_r + B_r \|w_k\|^r$ for
   $r \in \{2, 3, 4\}$.
3. **Blanchard et al. variance factor $\eta(m, q)$ and condition (2.10)**
   (`\label{eq_eta_condition}`, equations (2.10)–(2.11)):
   `blanchardEta`, strict positivity `blanchardEta_pos` for $m > 2q + 2$, and the derivation of
   expected smoothness (`HasExpectedSmoothGrad` with $A = 0$,
   $B = 1 + \frac{\sin^2(\alpha)}{\eta(m, q)^2}$, $C = 0$) from unbiasedness and equation (2.10).
4. **Global $L$-smoothness variant of Theorem 2.6 (`\label{thm_old_convergence}`)**:
   `thm_old_convergence_of_lipschitzGrad` proves almost-sure convergence
   $\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$ directly under Assumption 2.2 when $F$ additionally
   has a globally $L$-Lipschitz gradient. See `OldConvergence.lean` for the faithful $C^3$
   Theorem 2.6 (`thm_old_convergence`) without global $L$-smoothness, and
   `OldConvergenceCounterexample.lean` for the counterexample showing why Blanchard et al.'s
   cone-angle condition is required.

## Main declarations

* `Papers.arxiv_2208_11879.OldSmoothnessAssumption`: Assumption 2.4 (equation (2.9)).
* `Papers.arxiv_2208_11879.OldGradientAssumption`: Assumption 2.5.
* `Papers.arxiv_2208_11879.blanchardEta`, `Papers.arxiv_2208_11879.blanchardEta_pos`:
  equation (2.11).
* `Papers.arxiv_2208_11879.hasExpectedSmoothGrad_of_eta_condition`: derivation of Assumption 3.2
  with $A = 0, C = 0$ from Assumption 2.5 and equation (2.10).
* `Papers.arxiv_2208_11879.tendsto_zero_of_summable_abs_sub_of_not_summable`: deterministic
  sequence-convergence helper used in almost-sure convergence proofs.
* `Papers.arxiv_2208_11879.thm_old_convergence_of_lipschitzGrad`: global $L$-smoothness variant
  of Theorem 2.6.

## Source correspondence

From `arXiv:2208.11879v1`, Section 2.3:

* Assumption 2.4 and equation (2.9): `OldSmoothnessAssumption`.
* Assumption 2.5: `OldGradientAssumption`.
* Theorem 2.6 and equations (2.10)–(2.11): `blanchardEta`, `blanchardEta_pos`,
  `hasExpectedSmoothGrad_of_eta_condition`, `thm_old_convergence_of_lipschitzGrad` (and
  `thm_old_convergence` in `OldConvergence.lean`).

## Formalization notes

See `Papers/arxiv_2208_11879/README.md` and `OldConvergenceCounterexample.lean` regarding the
omitted Blanchard et al. (2017) cone-angle condition in quoted Theorem 2.6.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators ENNReal NNReal

/-! ### Assumptions 2.4 and 2.5 and equation (2.11) -/

section ExistingAssumptions

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-- **Assumption 2.4 (Existing Smoothness and Eventual Convexity)** (`\label{ass_old_smoothness}`,
equation (2.9) `\label{eq_convex_eventually}`, lines 294–299):
the objective function $F : \mathbb{R}^d \to \mathbb{R}$ is $C^3$ (`ContDiff ℝ 3 F`), bounded
below by $F_{\mathrm{low}}$, and there exist constants $D, \epsilon \ge 0$ and
$\beta \in [0, \pi / 2)$ such that for all $w \in \mathbb{R}^d$ with $\|w\|^2 \ge D$:
$$\|\nabla F(w)\| \ge \epsilon \quad \text{and} \quad
\frac{\langle w, \nabla F(w) \rangle}{\|w\| \cdot \|\nabla F(w)\|} \ge \cos(\beta).$$ -/
structure OldSmoothnessAssumption (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (F_low D ε β : ℝ) : Prop where
  /-- The objective $F$ is of class $C^3$. -/
  contDiff_three : ContDiff ℝ 3 F
  /-- The objective $F$ is globally bounded below by $F_{\mathrm{low}}$. -/
  bddBelow : ∀ w : EuclideanSpace ℝ (Fin d), F_low ≤ F w
  /-- The horizon threshold $D$ is nonnegative. -/
  d_nonneg : 0 ≤ D
  /-- The gradient lower bound $\epsilon$ outside the horizon is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- The angle bound $\beta$ is nonnegative. -/
  beta_nonneg : 0 ≤ β
  /-- The angle bound satisfies $\beta < \pi / 2$. -/
  beta_lt_pi_div_two : β < Real.pi / 2
  /-- First condition of equation (2.9) (`\label{eq_convex_eventually}`):
  $\|\nabla F(w)\| \ge \epsilon$ whenever $\|w\|^2 \ge D$. -/
  norm_grad_ge : ∀ w : EuclideanSpace ℝ (Fin d), D ≤ ‖w‖ ^ 2 → ε ≤ ‖∇ F w‖
  /-- Second condition of equation (2.9) (`\label{eq_convex_eventually}`):
  $\frac{\langle w, \nabla F(w) \rangle}{\|w\| \cdot \|\nabla F(w)\|} \ge \cos(\beta)$
  whenever $\|w\|^2 \ge D$. -/
  cos_beta_le : ∀ w : EuclideanSpace ℝ (Fin d), D ≤ ‖w‖ ^ 2 →
    Real.cos β ≤ ⟪w, ∇ F w⟫ / (‖w‖ * ‖∇ F w‖)

/-- Combining Assumption 2.4's lower bound (`OldSmoothnessAssumption`) with an $L$-Lipschitz
gradient bound yields Assumption 3.1 (`IsLSmoothBoundedBelow`). -/
theorem OldSmoothnessAssumption.toIsLSmoothBoundedBelow
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low D ε β : ℝ}
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hL : HasLipschitzGrad L F (∇ F)) :
    IsLSmoothBoundedBelow F L F_low :=
  ⟨hL, hsmooth.bddBelow⟩

/-- **Assumption 2.5 (Existing Gradient Moment Bounds)** (`\label{ass_old_gradients1}`,
lines 303–305): the gradient estimator $G(w_k)$ is unbiased ($\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$)
and for all $r \in \{2, 3, 4\}$ there exist nonnegative constants $A_r, B_r \ge 0$ such that
$\mathbb{E}_k[\|G(w_k)\|^r] \le A_r + B_r \|w_k\|^r$ almost everywhere. -/
structure OldGradientAssumption (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (A₂ B₂ A₃ B₃ A₄ B₄ : ℝ) : Prop where
  /-- Unbiasedness $\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$ a.e. -/
  unbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω)
  /-- Nonnegativity of the moment constants $A_r, B_r \ge 0$ for $r \in \{2, 3, 4\}$. -/
  a2_nonneg : 0 ≤ A₂
  b2_nonneg : 0 ≤ B₂
  a3_nonneg : 0 ≤ A₃
  b3_nonneg : 0 ≤ B₃
  a4_nonneg : 0 ≤ A₄
  b4_nonneg : 0 ≤ B₄
  /-- Second-moment growth bound $\mathbb{E}_k[\|G(w_k)\|^2] \le A_2 + B_2 \|w_k\|^2$ a.e. -/
  condExp_norm_sq_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω ≤ A₂ + B₂ * ‖w k ω‖ ^ 2
  /-- Third-moment growth bound $\mathbb{E}_k[\|G(w_k)\|^3] \le A_3 + B_3 \|w_k\|^3$ a.e. -/
  condExp_norm_cube_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖G k ω'‖ ^ 3 | ℱ k] ω ≤ A₃ + B₃ * ‖w k ω‖ ^ 3
  /-- Fourth-moment growth bound $\mathbb{E}_k[\|G(w_k)\|^4] \le A_4 + B_4 \|w_k\|^4$ a.e. -/
  condExp_norm_fourth_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖G k ω'‖ ^ 4 | ℱ k] ω ≤ A₄ + B₄ * ‖w k ω‖ ^ 4

/-- **Equation (2.11)** (Section 2.3, line 318): Blanchard et al.'s variance factor
$$\eta(m, q) := \sqrt{2 \left(m - q + \frac{q(m - q - 2) + q^2(m - q - 1)}{m - 2q - 2}\right)}.$$ -/
def blanchardEta (m q : ℕ) : ℝ :=
  Real.sqrt
    (2 * ((m : ℝ) - (q : ℝ) +
      ((q : ℝ) * ((m : ℝ) - (q : ℝ) - 2) + (q : ℝ) ^ 2 * ((m : ℝ) - (q : ℝ) - 1)) /
        ((m : ℝ) - 2 * (q : ℝ) - 2)))

/-- Defining formula for `blanchardEta` (equation (2.11)). -/
theorem blanchardEta_def (m q : ℕ) :
    blanchardEta m q =
      Real.sqrt
        (2 * ((m : ℝ) - (q : ℝ) +
          ((q : ℝ) * ((m : ℝ) - (q : ℝ) - 2) + (q : ℝ) ^ 2 * ((m : ℝ) - (q : ℝ) - 1)) /
            ((m : ℝ) - 2 * (q : ℝ) - 2))) := rfl

/-- When $m > 2q + 2$, the factor $\eta(m, q)$ is strictly positive ($\eta(m, q) > 0$). -/
theorem blanchardEta_pos {m q : ℕ} (hmq : 2 * q + 2 < m) :
    0 < blanchardEta m q := by
  unfold blanchardEta
  refine Real.sqrt_pos.2 ?_
  have hmq_real : (2 : ℝ) * (q : ℝ) + 2 < (m : ℝ) := by exact_mod_cast hmq
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hdenom_pos : 0 < (m : ℝ) - 2 * (q : ℝ) - 2 := by linarith
  have hmq2_pos : 0 < (m : ℝ) - (q : ℝ) - 2 := by linarith
  have hmq1_pos : 0 < (m : ℝ) - (q : ℝ) - 1 := by linarith
  have hmq_pos : 0 < (m : ℝ) - (q : ℝ) := by linarith
  have hnum_nonneg :
      0 ≤ (q : ℝ) * ((m : ℝ) - (q : ℝ) - 2) + (q : ℝ) ^ 2 * ((m : ℝ) - (q : ℝ) - 1) := by
    positivity
  have hdiv_nonneg :
      0 ≤ ((q : ℝ) * ((m : ℝ) - (q : ℝ) - 2) + (q : ℝ) ^ 2 * ((m : ℝ) - (q : ℝ) - 1)) /
            ((m : ℝ) - 2 * (q : ℝ) - 2) :=
    div_nonneg hnum_nonneg hdenom_pos.le
  linarith

/-- Conditional bias-variance decomposition for an unbiased stochastic gradient estimator on an
adapted BRSGD process:
$$\mathbb{E}_k[\|G(w_k)\|^2] = \|\nabla F(w_k)\|^2 +
\mathbb{E}_k[\|G(w_k) - \nabla F(w_k)\|^2] \quad \text{almost everywhere}.$$ -/
theorem condExp_norm_G_sq_eq_add_var [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hL : HasLipschitzGrad L F (∇ F))
    (hunbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω))
    (k : ℕ) :
    μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ ‖∇ F (w k ω)‖ ^ 2 +
        μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω := by
  let f1 : Ω → ℝ := fun ω ↦ ‖G k ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ (2 : ℝ) • ⟪∇ F (w k ω), G k ω⟫
  let f3 : Ω → ℝ := fun ω ↦ ‖∇ F (w k ω)‖ ^ 2
  have h1 : Integrable f1 μ := hproc.integrable_sq_G k
  have h2 : Integrable f2 μ := (hproc.integrable_inner_grad_G hL k).smul (2 : ℝ)
  have h3 : Integrable f3 μ := hproc.integrable_norm_grad_sq hL k
  have hpt : (fun ω ↦ ‖G k ω - ∇ F (w k ω)‖ ^ 2) = (f1 - f2) + f3 := by
    ext ω
    dsimp [f1, f2, f3]
    rw [norm_sub_sq_real, real_inner_comm]
  have hce_add := condExp_add (h1.sub h2) h3 (ℱ k)
  have hce_sub := condExp_sub h1 h2 (ℱ k)
  have hce_smul : μ[f2 | ℱ k] =ᵐ[μ] (2 : ℝ) • μ[fun ω ↦ ⟪∇ F (w k ω), G k ω⟫ | ℱ k] :=
    condExp_smul (2 : ℝ) (fun ω ↦ ⟪∇ F (w k ω), G k ω⟫) (ℱ k)
  have hce_grad : μ[f3 | ℱ k] = f3 :=
    condExp_of_stronglyMeasurable (ℱ.le k) ((hproc.stronglyMeasurable_grad hL k).norm.pow 2) h3
  have hpull := hproc.condExp_inner_grad_G hL k
  filter_upwards [hce_add, hce_sub, hce_smul, hpull, hunbiased k] with
    ω hω_add hω_sub hω_smul hω_pull hω_unb
  rw [hpt]
  have h_add : μ[(f1 - f2) + f3 | ℱ k] ω = μ[f1 - f2 | ℱ k] ω + μ[f3 | ℱ k] ω := hω_add
  have h_sub : μ[f1 - f2 | ℱ k] ω = μ[f1 | ℱ k] ω - μ[f2 | ℱ k] ω := hω_sub
  have h_smul : μ[f2 | ℱ k] ω = 2 * μ[fun ω' ↦ ⟪∇ F (w k ω'), G k ω'⟫ | ℱ k] ω := hω_smul
  have h_grad : μ[f3 | ℱ k] ω = ‖∇ F (w k ω)‖ ^ 2 := congrFun hce_grad ω
  have h_inner : μ[fun ω' ↦ ⟪∇ F (w k ω'), G k ω'⟫ | ℱ k] ω = ‖∇ F (w k ω)‖ ^ 2 := by
    rw [hω_pull, hω_unb, real_inner_self_eq_norm_sq]
  dsimp [f1] at h_sub
  linarith

/-- Under equation (2.10) (`\label{eq_eta_condition}`, line 314), an unbiased stochastic gradient
estimator on an adapted BRSGD process satisfies Assumption 3.2 (`HasExpectedSmoothGrad`) with
$A = 0$, $B = 1 + \frac{\sin^2(\alpha)}{\eta(m, q)^2}$, and $C = 0$. -/
theorem hasExpectedSmoothGrad_of_eta_condition [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α : ℝ} {m q : ℕ} (hmq : 2 * q + 2 < m)
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hL : HasLipschitzGrad L F (∇ F))
    (hunbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω))
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖) :
    HasExpectedSmoothGrad ℱ μ F F_low w G
      0 (1 + (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2) 0 where
  a_nonneg := le_rfl
  b_nonneg := by positivity
  c_nonneg := le_rfl
  unbiased := hunbiased
  condExp_norm_sq_le k := by
    have heta_pos : 0 < blanchardEta m q := blanchardEta_pos hmq
    have hvar_nonneg : ∀ᵐ ω ∂μ,
        0 ≤ μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω :=
      condExp_nonneg (Eventually.of_forall fun ω' ↦ sq_nonneg _)
    filter_upwards [condExp_norm_G_sq_eq_add_var hproc hL hunbiased k, heta k, hvar_nonneg] with
      ω hdec hη hv0
    have hlhs_nonneg :
        0 ≤ blanchardEta m q *
              Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) :=
      mul_nonneg heta_pos.le (Real.sqrt_nonneg _)
    have hsq_le :
        (blanchardEta m q *
            Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω)) ^ 2 ≤
          (Real.sin α * ‖∇ F (w k ω)‖) ^ 2 :=
      pow_le_pow_left₀ hlhs_nonneg hη 2
    rw [mul_pow, Real.sq_sqrt hv0, mul_pow] at hsq_le
    have hvar_le :
        μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω ≤
          (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2 * ‖∇ F (w k ω)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos heta_pos)]
      exact hsq_le
    linarith

end ExistingAssumptions

/-! ### Proof of Theorem 2.6: Almost-sure convergence -/

section OldConvergenceProof

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-- Tonelli/Beppo-Levi consequence: if $f_k \ge 0$ is a sequence of integrable functions whose
expectations are summable ($\sum_{k=0}^\infty \mathbb{E}[f_k] < \infty$), then
$\sum_{k=0}^\infty f_k(\omega) < \infty$ for almost every $\omega \in \Omega$. -/
private theorem ae_summable_of_summable_integral {f : ℕ → Ω → ℝ}
    (hf_nonneg : ∀ k ω, 0 ≤ f k ω)
    (hf_int : ∀ k, Integrable (f k) μ)
    (hf_sum : Summable (fun k ↦ ∫ ω, f k ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ f k ω) := by
  have hnorm_eq : ∀ k, (∫ ω, ‖f k ω‖ ∂μ) = ∫ ω, f k ω ∂μ := by
    intro k
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact Real.norm_of_nonneg (hf_nonneg k ω)
  have hsum_norm : Summable (fun k ↦ ∫ ω, ‖f k ω‖ ∂μ) := by
    simpa only [hnorm_eq] using hf_sum
  have hlint_eq : ∀ k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ = ‖∫ ω, ‖f k ω‖ ∂μ‖ₑ := by
    intro k
    change ∫⁻ ω, (‖f k ω‖₊ : ℝ≥0∞) ∂μ = (‖∫ ω, ‖f k ω‖ ∂μ‖₊ : ℝ≥0∞)
    have hint_coe : Integrable (fun ω ↦ (‖f k ω‖₊ : ℝ)) μ := by
      simpa only [coe_nnNorm] using (hf_int k).norm
    rw [lintegral_coe_eq_integral (fun ω ↦ ‖f k ω‖₊) hint_coe, ENNReal.coe_nnreal_eq]
    simp only [coe_nnNorm]
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (f k ω))]
  have htsum_ne_top : (∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [funext hlint_eq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hsum_norm.abs
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ ‖f k ω‖ₑ) μ :=
    fun k ↦ (hf_int k).1.eNorm
  have hlint_tsum : (∫⁻ ω, ∑' k, ‖f k ω‖ₑ ∂μ) ≠ ⊤ := by
    rwa [lintegral_tsum hmeas]
  have hae_lt : ∀ᵐ ω ∂μ, (∑' k, ‖f k ω‖ₑ) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas) hlint_tsum
  filter_upwards [hae_lt] with ω hω
  have hne : (∑' k, (‖f k ω‖₊ : ℝ≥0∞)) ≠ ⊤ := hω.ne
  have hsum_nn : Summable (fun k ↦ ‖f k ω‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  have hsum_real : Summable (fun k ↦ ‖f k ω‖) :=
    NNReal.summable_coe.2 hsum_nn
  have heq : (fun k ↦ f k ω) = fun k ↦ ‖f k ω‖ := by
    ext k
    exact (Real.norm_of_nonneg (hf_nonneg k ω)).symm
  rwa [heq]

/-- Deterministic sequence lemma: if $\{y_k\}_{k \in \mathbb{N}}$ is a nonnegative sequence such
that $\sum_{k=0}^\infty |y_{k+1} - y_k| < \infty$ and $\sum_{k=0}^\infty \alpha_k y_k < \infty$
for a positive step sequence $\{\alpha_k\}$ satisfying $\sum_{k=0}^\infty \alpha_k = \infty$, then
$\lim_{k \to \infty} y_k = 0$. -/
theorem tendsto_zero_of_summable_abs_sub_of_not_summable {y step : ℕ → ℝ}
    (hy_nonneg : ∀ k, 0 ≤ y k)
    (hstep_pos : ∀ k, 0 < step k)
    (hstep_div : ¬ Summable step)
    (hsum_step_y : Summable (fun k ↦ step k * y k))
    (hsum_diff : Summable (fun k ↦ |y (k + 1) - y k|)) :
    Tendsto y atTop (nhds 0) := by
  have hsum_signed : Summable (fun k ↦ y (k + 1) - y k) :=
    hsum_diff.of_abs
  let y_lim := y 0 + ∑' k, (y (k + 1) - y k)
  have htele : ∀ K : ℕ, y 0 + (∑ k ∈ Finset.range K, (y (k + 1) - y k)) = y K := by
    intro K
    rw [Finset.sum_range_sub (fun k ↦ y k) K]
    ring
  have hy_tendsto : Tendsto y atTop (nhds y_lim) := by
    have h1 :
        Tendsto (fun K ↦ y 0 + ∑ k ∈ Finset.range K, (y (k + 1) - y k))
          atTop (nhds (y 0 + ∑' k, (y (k + 1) - y k))) :=
      tendsto_const_nhds.add hsum_signed.hasSum.tendsto_sum_nat
    exact h1.congr htele
  have hy_lim_nonneg : 0 ≤ y_lim :=
    ge_of_tendsto' hy_tendsto hy_nonneg
  have hy_lim_zero : y_lim = 0 := by
    by_contra hne
    have hpos : 0 < y_lim := lt_of_le_of_ne hy_lim_nonneg (Ne.symm hne)
    have hhalf_pos : 0 < y_lim / 2 := half_pos hpos
    have hev : ∀ᶠ k in atTop, y_lim / 2 < y k :=
      hy_tendsto.eventually (eventually_gt_nhds (half_lt_self hpos))
    rw [eventually_atTop] at hev
    rcases hev with ⟨K₀, hK₀⟩
    have hsum_shift : Summable (fun k ↦ step (k + K₀) * y (k + K₀)) :=
      (summable_nat_add_iff K₀).2 hsum_step_y
    have hsum_minor : Summable (fun k ↦ step (k + K₀) * (y_lim / 2)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (hstep_pos (k + K₀)).le hhalf_pos.le)
        (fun k ↦ mul_le_mul_of_nonneg_left (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le
          (hstep_pos (k + K₀)).le)
        hsum_shift
    have hsum_step_shift : Summable (fun k ↦ step (k + K₀)) := by
      have h1 := hsum_minor.mul_right (y_lim / 2)⁻¹
      refine h1.congr fun k ↦ ?_
      rw [mul_assoc, mul_inv_cancel₀ hhalf_pos.ne', mul_one]
    exact hstep_div ((summable_nat_add_iff K₀).1 hsum_step_shift)
  rwa [hy_lim_zero] at hy_tendsto

/-- Under $L$-smoothness, lower-boundedness, weak Byzantine resilience, and expected smoothness with
$A = 0$ and $C = 0$, if $\sum_{k=0}^\infty \alpha_k^2 < \infty$, then both
$\sum_{k=0}^\infty \alpha_k \mathbb{E}[\|\nabla F(w_k)\|^2] < \infty$ and
$\sum_{k=0}^\infty \alpha_k \mathbb{E}[\|A_k\|^2] < \infty$. -/
theorem summable_step_mul_expected_grad_sq_of_ac_zero [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E B_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G 0 B_sm 0)
    (hsum_sq : Summable (fun k ↦ (step k) ^ 2)) :
    Summable (fun k ↦ step k * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) ∧
      Summable (fun k ↦ step k * ∫ ω, ‖A k ω‖ ^ 2 ∂μ) ∧
      Summable (fun k ↦ (step k) ^ 2 * ∫ ω, ‖A k ω‖ ^ 2 ∂μ) := by
  have hstep_sq_zero : Tendsto (fun k ↦ (step k) ^ 2) atTop (nhds 0) :=
    hsum_sq.tendsto_atTop_zero
  have hstep_zero : Tendsto step atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt ((step k) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hstep_sq_zero
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun k ↦ ?_
    exact Real.sqrt_sq (hproc.step_pos k).le
  have hsin_pos : 0 < 1 - Real.sin α :=
    one_sub_sin_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two
  have hLB_nonneg : 0 ≤ L * (B_sm * E) :=
    mul_nonneg hF.nonneg_L (mul_nonneg hgrad.b_nonneg hres.e_pos.le)
  have hev_step : ∀ᶠ k in atTop, L * (B_sm * E) * step k ≤ 1 - Real.sin α ∧ step k ≤ 1 := by
    have h1 : ∀ᶠ k in atTop, L * (B_sm * E) * step k < 1 - Real.sin α := by
      have ht : Tendsto (fun k ↦ L * (B_sm * E) * step k) atTop (nhds 0) := by
        simpa [mul_zero] using hstep_zero.const_mul (L * (B_sm * E))
      exact ht.eventually (eventually_lt_nhds hsin_pos)
    have h2 : ∀ᶠ k in atTop, step k < 1 :=
      hstep_zero.eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨hk1.le, hk2.le⟩
  rw [eventually_atTop] at hev_step
  rcases hev_step with ⟨K₀, hK₀⟩
  have hrec : ∀ k : ℕ,
      (1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ) ≤
        expectedSuboptimality μ F F_low w (k + K₀) -
          expectedSuboptimality μ F F_low w (k + 1 + K₀) := by
    intro k
    have hdesc := expectedSuboptimality_succ_le hF hproc hres hgrad (k + K₀)
    simp only [zero_mul, mul_zero, add_zero, one_mul, zero_div] at hdesc
    have hLB_k : L * (B_sm * E) * step (k + K₀) ≤ 1 - Real.sin α :=
      (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1
    have hgrad_nonneg : 0 ≤ ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hcoeff :
        (1 - Real.sin α) / 2 * step (k + K₀) ≤
          step (k + K₀) * (1 - Real.sin α) - L * (step (k + K₀)) ^ 2 * (B_sm * E) / 2 := by
      have hmul :
          step (k + K₀) * (L * (B_sm * E) * step (k + K₀)) ≤
            step (k + K₀) * (1 - Real.sin α) :=
        mul_le_mul_of_nonneg_left hLB_k (hproc.step_pos (k + K₀)).le
      linarith
    have hterm :
        (1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ) ≤
          (step (k + K₀) * (1 - Real.sin α) - L * (step (k + K₀)) ^ 2 * (B_sm * E) / 2) *
            (∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ) := by
      calc
        (1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ)
            = ((1 - Real.sin α) / 2 * step (k + K₀)) *
                ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ := by ring
        _ ≤ (step (k + K₀) * (1 - Real.sin α) - L * (step (k + K₀)) ^ 2 * (B_sm * E) / 2) *
              (∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right hcoeff hgrad_nonneg
    have hadd : k + K₀ + 1 = k + 1 + K₀ := by omega
    rw [← hadd]
    linarith
  have hsum_bdd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
          ((1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ)) ≤
        expectedSuboptimality μ F F_low w K₀ := by
    intro N
    have h1 :
        ∑ k ∈ Finset.range N,
            ((1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ)) ≤
          ∑ k ∈ Finset.range N,
            (expectedSuboptimality μ F F_low w (k + K₀) -
              expectedSuboptimality μ F F_low w (k + 1 + K₀)) :=
      Finset.sum_le_sum fun k _ ↦ hrec k
    rw [Finset.sum_range_sub' (fun k ↦ expectedSuboptimality μ F F_low w (k + K₀)) N,
      zero_add] at h1
    have hdN : 0 ≤ expectedSuboptimality μ F F_low w (N + K₀) :=
      expectedSuboptimality_nonneg hF w (N + K₀)
    linarith
  have hsum_scaled_shift :
      Summable (fun k ↦
        (1 - Real.sin α) / 2 * (step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ)) :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (half_pos hsin_pos).le
        (mul_nonneg (hproc.step_pos (k + K₀)).le
          (integral_nonneg fun ω ↦ sq_nonneg _)))
      hsum_bdd
  have hsum_grad_shift :
      Summable (fun k ↦ step (k + K₀) * ∫ ω, ‖∇ F (w (k + K₀) ω)‖ ^ 2 ∂μ) := by
    have h1 := hsum_scaled_shift.mul_left (((1 - Real.sin α) / 2)⁻¹)
    refine h1.congr fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hsin_pos).ne', one_mul]
  have hsum_grad : Summable (fun k ↦ step k * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) :=
    (summable_nat_add_iff K₀).1 hsum_grad_shift
  have hA_le : ∀ k : ℕ,
      (∫ ω, ‖A k ω‖ ^ 2 ∂μ) ≤ (B_sm * E) * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ := by
    intro k
    have h := integral_norm_A_sq_le hF hproc hres hgrad k
    linarith
  have hsum_A : Summable (fun k ↦ step k * ∫ ω, ‖A k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hproc.step_pos k).le (integral_nonneg fun ω ↦ sq_nonneg _))
      (fun k ↦ ?_)
      (hsum_grad.mul_left (B_sm * E))
    calc
      step k * (∫ ω, ‖A k ω‖ ^ 2 ∂μ)
          ≤ step k * ((B_sm * E) * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (hA_le k) (hproc.step_pos k).le
      _ = (B_sm * E) * (step k * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) := by ring
  have hsum_A_sq_shift :
      Summable (fun k ↦ (step (k + K₀)) ^ 2 * ∫ ω, ‖A (k + K₀) ω‖ ^ 2 ∂μ) := by
    have hsum_A_shift :
        Summable (fun k ↦ step (k + K₀) * ∫ ω, ‖A (k + K₀) ω‖ ^ 2 ∂μ) :=
      (summable_nat_add_iff K₀).2 hsum_A
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _))
      (fun k ↦ ?_)
      hsum_A_shift
    have hle1 : step (k + K₀) ≤ 1 := (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2
    have hsq_le : (step (k + K₀)) ^ 2 ≤ step (k + K₀) := by
      nlinarith [hproc.step_pos (k + K₀)]
    exact mul_le_mul_of_nonneg_right hsq_le (integral_nonneg fun ω ↦ sq_nonneg _)
  have hsum_A_sq : Summable (fun k ↦ (step k) ^ 2 * ∫ ω, ‖A k ω‖ ^ 2 ∂μ) :=
    (summable_nat_add_iff K₀).1 hsum_A_sq_shift
  exact ⟨hsum_grad, hsum_A, hsum_A_sq⟩

/-- Global $L$-smoothness variant of **Theorem 2.6** (`\label{thm_old_convergence}`):
when $F$ additionally has a globally $L$-Lipschitz gradient (`HasLipschitzGrad L F (∇ F)`),
almost-sure convergence $\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$ holds directly under
Assumption 2.2 without needing the Blanchard et al. cone-angle condition
(see `thm_old_convergence` in `OldConvergence.lean` for the $C^3$ + eventual-convexity theorem
without global $L$-smoothness). -/
theorem thm_old_convergence_of_lipschitzGrad [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    {m q : ℕ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hL : HasLipschitzGrad L F (∇ F))
    (hgrad : OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hαβ : α + β < Real.pi / 2)
    (hmq : 2 * q + 2 < m)
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖)
    (hstep_div : ¬ Summable step)
    (hstep_sq : Summable (fun k ↦ (step k) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0) := by
  have hweak_base := hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G
  have hweak : IsWeakByzantineResilient ℱ μ F w A G α (C₁ + C₂) :=
    { hweak_base with alpha_lt_pi_div_two := by linarith [hαβ, hsmooth.beta_nonneg] }
  have hexp_smooth :=
    hasExpectedSmoothGrad_of_eta_condition (F_low := F_low) hmq
      hproc hL hgrad.unbiased heta
  have hF : IsLSmoothBoundedBelow F L F_low := hsmooth.toIsLSmoothBoundedBelow hL
  rcases summable_step_mul_expected_grad_sq_of_ac_zero
      hF hproc hweak hexp_smooth hstep_sq with
    ⟨hsum_grad_exp, hsum_A_exp, hsum_Asq_exp⟩
  have hae_grad : ∀ᵐ ω ∂μ, Summable (fun k ↦ step k * ‖∇ F (w k ω)‖ ^ 2) := by
    refine ae_summable_of_summable_integral
      (fun k ω ↦ mul_nonneg (hproc.step_pos k).le (sq_nonneg _))
      (fun k ↦ (hproc.integrable_norm_grad_sq hL k).const_mul (step k))
      ?_
    simpa only [integral_const_mul] using hsum_grad_exp
  have hae_A : ∀ᵐ ω ∂μ, Summable (fun k ↦ step k * ‖A k ω‖ ^ 2) := by
    refine ae_summable_of_summable_integral
      (fun k ω ↦ mul_nonneg (hproc.step_pos k).le (sq_nonneg _))
      (fun k ↦ (hproc.integrable_sq_A k).const_mul (step k))
      ?_
    simpa only [integral_const_mul] using hsum_A_exp
  have hae_Asq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (step k) ^ 2 * ‖A k ω‖ ^ 2) := by
    refine ae_summable_of_summable_integral
      (fun k ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ (hproc.integrable_sq_A k).const_mul ((step k) ^ 2))
      ?_
    simpa only [integral_const_mul] using hsum_Asq_exp
  filter_upwards [hae_grad, hae_A, hae_Asq] with ω hω_grad hω_A hω_Asq
  let y : ℕ → ℝ := fun k ↦ ‖∇ F (w k ω)‖ ^ 2
  have hdiff_le : ∀ k : ℕ,
      |y (k + 1) - y k| ≤
        L * (step k * ‖∇ F (w k ω)‖ ^ 2) +
          L * (step k * ‖A k ω‖ ^ 2) +
          L ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2) := by
    intro k
    let u := ∇ F (w k ω)
    let v := ∇ F (w (k + 1) ω)
    let Δ := L * step k * ‖A k ω‖
    have hL_nonneg : 0 ≤ L := hL.nonneg
    have hstep_pos : 0 < step k := hproc.step_pos k
    have hlip : ‖v - u‖ ≤ Δ := by
      have h1 := hL.lipschitz (w (k + 1) ω) (w k ω)
      have h2 : ‖w (k + 1) ω - w k ω‖ = step k * ‖A k ω‖ := by
        rw [hproc.sub_iterate_eq k ω, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hstep_pos]
      rw [h2] at h1
      dsimp [v, u, Δ]
      linarith
    have hnorm_v_le : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := norm_le_insert' v u
    have hnorm_u_le : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by
      simpa only [norm_sub_rev] using norm_le_insert' u v
    have habs_diff : |‖v‖ - ‖u‖| ≤ Δ := abs_le.2 ⟨by linarith, by linarith⟩
    have hsum_le : |‖v‖ + ‖u‖| ≤ 2 * ‖u‖ + Δ := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg u))]
      linarith
    have habs_le : |y (k + 1) - y k| ≤ 2 * ‖u‖ * Δ + Δ ^ 2 := by
      have hfac : y (k + 1) - y k = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) := by
        dsimp [y, u, v]
        ring
      rw [hfac, abs_mul]
      calc
        |‖v‖ - ‖u‖| * |‖v‖ + ‖u‖|
            ≤ Δ * (2 * ‖u‖ + Δ) :=
          mul_le_mul habs_diff hsum_le (abs_nonneg _) (by positivity)
        _ = 2 * ‖u‖ * Δ + Δ ^ 2 := by ring
    have hamgm : 2 * ‖u‖ * Δ ≤ L * (step k * ‖u‖ ^ 2) + L * (step k * ‖A k ω‖ ^ 2) := by
      have hsq : 0 ≤ (‖u‖ - ‖A k ω‖) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ L * step k := mul_nonneg hL_nonneg hstep_pos.le
      dsimp [Δ]
      nlinarith
    have hΔ_sq : Δ ^ 2 = L ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2) := by
      dsimp [Δ]
      ring
    linarith
  have hsum_major :
      Summable (fun k ↦
        L * (step k * ‖∇ F (w k ω)‖ ^ 2) +
          L * (step k * ‖A k ω‖ ^ 2) +
          L ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2)) :=
    ((hω_grad.mul_left L).add (hω_A.mul_left L)).add (hω_Asq.mul_left (L ^ 2))
  have hsum_diff : Summable (fun k ↦ |y (k + 1) - y k|) :=
    Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) hdiff_le hsum_major
  have hy_zero : Tendsto y atTop (nhds 0) :=
    tendsto_zero_of_summable_abs_sub_of_not_summable
      (fun k ↦ sq_nonneg _) hproc.step_pos hstep_div hω_grad hsum_diff
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (y k)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hy_zero
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

end OldConvergenceProof

end Papers.arxiv_2208_11879
