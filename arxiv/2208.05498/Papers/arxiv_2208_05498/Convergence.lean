module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v2), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05498.Prelims

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lyapunov Inequality and Convergence Analysis

Formalization under standard Lean axioms of the parameter assumptions, coefficient bounds,
Lyapunov inequality, and convergence theorems from Section 4 of Sadeghi--Banert--Giselsson
(*Incorporating History and Deviations in Forward--Backward Splitting*, `arXiv:2208.05498v2`).

## Main declarations

Unless prefixed by a root namespace, all declarations live in `Papers.arxiv_2208_05498`:

- **Parameter assumptions and identities**: `ParametersAssum`, `parametersAssum_iff`,
  `theta_help_bound`, `htheta_help_bound`, `gamma_le_two_sub_div_beta`,
  `algAlpha_eq_of_parameters`, `algBalpha_eq_of_parameters`, `algTheta_eq_of_parameters`,
  `algHtheta_eq_of_parameters`, `algBtheta_eq_of_parameters`, `algTtheta_eq_of_parameters`,
  `lower_bounds_on_coefficients`, `boundedness_of_coefficients`.
- **Lyapunov inequality**: `inner_sub_inv_mul_metricNorm_sq`, `lyapunov_ineq_elln`,
  `lyapunov_ineq_safeguarded`, `lyapunov_ineq_phin`, `lyapunov_ineq_Vn`, `lyapunov_ineq`,
  `thm_LP_ineq`.
- **Convergence analysis**: `convergence_lyap`, `convergence_ellVec_bound`,
  `convergence_ellVec_tendsto_zero`, `convergence_summable_ell`, `convergence_tendsto_zero`,
  `convergence_summable_phi`, `convergence_summable_sub_sq`, `convergence_weak_of_bddAbove`,
  `convergence_weak_of_const_lam`, `thm_convergence`,
  `erratum_convergence_arbitrary_xs_counterexample`.

## Source correspondence

Anchored to `\label{sec:convergence-analysis}` of `ms_revision1.tex`:
- `\label{eq:mu_def}`, `\label{assum:parameters}`: `ParametersAssum` and its basic API lemmas.
- `\label{rem:Assumption-ii-remark}`: `theta_help_bound`, `htheta_help_bound`,
  `gamma_le_two_sub_div_beta`.
- `\label{eq:parameters_for_quadratic_mu}`: `algAlpha_eq_of_parameters` through
  `algTtheta_eq_of_parameters`.
- `\label{rem:lower-bound-on-coefficients}`: `lower_bounds_on_coefficients` and component bounds.
- `\label{eq:inner_prod_norm_eq}`, `\label{thm:LP-ineq}`: `inner_sub_inv_mul_metricNorm_sq`,
  `lyapunov_ineq_elln`, `lyapunov_ineq_safeguarded`, `lyapunov_ineq_phin`, `lyapunov_ineq_Vn`,
  `lyapunov_ineq`, `thm_LP_ineq`.
- `\label{lem:boundedness-of-coefficients}`: `boundedness_of_coefficients` and explicit bounds.
- `\label{thm:convergence}`: `convergence_lyap` through `convergence_weak_of_const_lam`, and
  `thm_convergence`.

## Formalization Notes

In `ms_revision1.tex` (`arXiv:2208.05498v2`), the final two items of `\label{thm:convergence}`
state `p_n \rightharpoonup x^\star` for the arbitrary solution `x^\star \in \mathrm{zer}(A + C)`
fixed at the start of the theorem. When `\mathrm{zer}(A + C)` has more than one point, weak
convergence holds toward some solution `\bar{x} \in \mathrm{zer}(A + C)` (by Opial's lemma), not
necessarily toward the initially fixed `x^\star`. Here `convergence_weak_of_bddAbove` and
`convergence_weak_of_const_lam` prove `∃ xBar ∈ zeroSet (opAdd A (ofFun C)), ...`, and
`erratum_convergence_arbitrary_xs_counterexample` gives a concrete counterexample to the
arbitrary-`x^\star` conclusion on `ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2208_05498

open Filter MonotoneOperator Topology
open scoped InnerProductSpace

/-! ### Parameter Assumptions, Identities, and Coefficient Bounds -/

section ParameterAssumptions

/-- Standing assumptions on the algorithm parameter sequences `γ`, `lam`, `mu`, `zeta`,
cocoercivity constant `β`, estimate `hbeta`, and slack constants `ε`, `ε₀`, `ε₁`. -/
structure ParametersAssum (β hbeta ε ε₀ ε₁ : ℝ) (γ lam mu zeta : ℕ → ℝ) : Prop where
  eps_pos : 0 < ε
  eps0_nonneg : 0 ≤ ε₀
  eps1_nonneg : 0 ≤ ε₁
  lam0_pos : 0 < lam 0
  beta_nonneg : 0 ≤ β
  mu_eq : ∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n
  zeta_bound : ∀ n : ℕ, 0 ≤ zeta n ∧ zeta n ≤ 1 - ε₀
  gamma_hbeta_bound : ∀ n : ℕ, ε ≤ γ n * hbeta ∧ γ n * hbeta ≤ 4 - 2 * lam 0 - ε
  lam_mono : ∀ n : ℕ, lam n ≤ lam (n + 1)
  gamma_lam_bound : ∀ n : ℕ, γ (n + 1) * lam (n + 1) - γ n * lam n ≤ γ (n + 1) * lam 0 - ε₁
  beta_le_hbeta : β ≤ hbeta

/-- Characterization of `ParametersAssum`. -/
theorem parametersAssum_iff {β hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ} :
    ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta ↔
      0 < ε ∧ 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ 0 < lam 0 ∧ 0 ≤ β ∧
      (∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n) ∧
      (∀ n : ℕ, 0 ≤ zeta n ∧ zeta n ≤ 1 - ε₀) ∧
      (∀ n : ℕ, ε ≤ γ n * hbeta ∧ γ n * hbeta ≤ 4 - 2 * lam 0 - ε) ∧
      (∀ n : ℕ, lam n ≤ lam (n + 1)) ∧
      (∀ n : ℕ, γ (n + 1) * lam (n + 1) - γ n * lam n ≤ γ (n + 1) * lam 0 - ε₁) ∧
      β ≤ hbeta :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

namespace ParametersAssum

variable {β hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}

/-- Under `ParametersAssum`, the cocoercivity estimate `hbeta` is strictly positive. -/
theorem hbeta_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) : 0 < hbeta :=
  lt_of_le_of_ne (h.beta_nonneg.trans h.beta_le_hbeta)
    (Ne.symm (right_ne_zero_of_mul (ne_of_gt (h.eps_pos.trans_le (h.gamma_hbeta_bound 0).1))))

/-- Under `ParametersAssum`, `hbeta` is non-negative. -/
theorem hbeta_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) : 0 ≤ hbeta :=
  h.hbeta_pos.le

/-- Under `ParametersAssum`, the step size `γ n` is strictly positive for all `n`. -/
theorem gamma_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : 0 < γ n :=
  pos_of_mul_pos_left (h.eps_pos.trans_le (h.gamma_hbeta_bound n).1) h.hbeta_nonneg

/-- Under `ParametersAssum`, `γ n ≠ 0` for all `n`. -/
theorem gamma_ne_zero (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : γ n ≠ 0 :=
  (h.gamma_pos n).ne'

/-- Under `ParametersAssum`, `lam 0 ≤ lam n` for all `n`. -/
theorem lam_zero_le (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    lam 0 ≤ lam n := by
  induction n with | zero => exact le_rfl | succ k ih => exact ih.trans (h.lam_mono k)

/-- Under `ParametersAssum`, `lam n` is strictly positive for all `n`. -/
theorem lam_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : 0 < lam n :=
  h.lam0_pos.trans_le (h.lam_zero_le n)

/-- Under `ParametersAssum`, `lam n ≠ 0` for all `n`. -/
theorem lam_ne_zero (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : lam n ≠ 0 :=
  (h.lam_pos n).ne'

/-- Under `ParametersAssum`, `mu n` is non-negative for all `n`. -/
theorem mu_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : 0 ≤ mu n := by
  rw [h.mu_eq n]
  have hdiv : lam n ≤ lam n ^ 2 / lam 0 := by
    rw [le_div_iff₀ h.lam0_pos]; nlinarith [h.lam_zero_le n, h.lam_pos n]
  linarith

/-- Sum identity `lam n + mu n = lam n ^ 2 / lam 0`. -/
theorem lam_add_mu_eq (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    lam n + mu n = lam n ^ 2 / lam 0 := by rw [h.mu_eq n]; ring

/-- Under `ParametersAssum`, `lam n + mu n` is strictly positive for all `n`. -/
theorem lam_add_mu_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 < lam n + mu n := by
  rw [h.lam_add_mu_eq n]; exact div_pos (sq_pos_of_pos (h.lam_pos n)) h.lam0_pos

/-- Under `ParametersAssum`, `lam n + mu n ≠ 0` for all `n`. -/
theorem lam_add_mu_ne_zero (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    lam n + mu n ≠ 0 := (h.lam_add_mu_pos n).ne'

/-- Under `ParametersAssum`, `0 ≤ zeta n`. -/
theorem zeta_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : 0 ≤ zeta n :=
  (h.zeta_bound n).1

/-- Under `ParametersAssum`, `zeta n ≤ 1 - ε₀`. -/
theorem zeta_le_one_sub (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    zeta n ≤ 1 - ε₀ := (h.zeta_bound n).2

/-- Under `ParametersAssum`, `zeta n ≤ 1`. -/
theorem zeta_le_one (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) : zeta n ≤ 1 :=
  (h.zeta_le_one_sub n).trans (by linarith [h.eps0_nonneg])

/-- Under `ParametersAssum`, `ε₀ ≤ 1 - zeta n`. -/
theorem one_sub_zeta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε₀ ≤ 1 - zeta n := by linarith [h.zeta_le_one_sub n]

/-- Under `ParametersAssum`, `0 ≤ 1 - zeta n`. -/
theorem one_sub_zeta_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 ≤ 1 - zeta n := h.eps0_nonneg.trans (h.one_sub_zeta_ge n)

/-- Under `ParametersAssum`, `lam 0 < 2`. -/
theorem lam_zero_lt_two (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) : lam 0 < 2 := by
  linarith [(h.gamma_hbeta_bound 0).1, (h.gamma_hbeta_bound 0).2, h.eps_pos]

/-- Under `ParametersAssum`, `γ n * hbeta < 4` for all `n`. -/
theorem gamma_hbeta_lt_four (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    γ n * hbeta < 4 := by linarith [(h.gamma_hbeta_bound n).2, h.lam0_pos, h.eps_pos]

/-- Step-size lower bound `ε / hbeta ≤ γ n`. -/
theorem gamma_ge_div (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε / hbeta ≤ γ n := (div_le_iff₀ h.hbeta_pos).mpr (h.gamma_hbeta_bound n).1

/-- Step-size upper bound `γ n ≤ (4 - 2 * lam 0 - ε) / hbeta`. -/
theorem gamma_le_div (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    γ n ≤ (4 - 2 * lam 0 - ε) / hbeta := (le_div_iff₀ h.hbeta_pos).mpr (h.gamma_hbeta_bound n).2

/-- Alternative form of the upper step-size bound: `ε ≤ 4 - γ n * hbeta - 2 * lam 0`. -/
theorem theta_help_bound (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε ≤ 4 - γ n * hbeta - 2 * lam 0 := by linarith [(h.gamma_hbeta_bound n).2]

/-- Quadratic relaxation-step bound `γ n * hbeta * lam 0 ≤ 2 - ε * lam 0`. -/
theorem htheta_help_bound (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    γ n * hbeta * lam 0 ≤ 2 - ε * lam 0 := by
  have h1 := mul_le_mul_of_nonneg_right (h.gamma_hbeta_bound n).2 h.lam0_pos.le
  nlinarith [sq_nonneg (lam 0 - 1)]

/-- Rearranged form `ε * lam 0 ≤ 2 - lam 0 * γ n * hbeta`. -/
theorem eps_mul_lam_zero_le (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε * lam 0 ≤ 2 - lam 0 * γ n * hbeta := by linarith [h.htheta_help_bound n]

/-- Positivity `0 < 2 - lam 0 * γ n * hbeta`. -/
theorem two_sub_lam_zero_mul_gamma_hbeta_pos
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 < 2 - lam 0 * γ n * hbeta := (mul_pos h.eps_pos h.lam0_pos).trans_le (h.eps_mul_lam_zero_le n)

/-- Conventional forward--backward step-size upper bound when `lam 0 = 1` and `hbeta = β`:
`γ n ≤ (2 - ε) / β`. -/
theorem gamma_le_two_sub_div_beta (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta)
    (hlam0 : lam 0 = 1) (hhb : hbeta = β) (n : ℕ) : γ n ≤ (2 - ε) / β := by
  have hle := h.gamma_le_div n; rw [hlam0, hhb] at hle
  linarith [hle, show (4 - 2 * (1 : ℝ) - ε) / β = (2 - ε) / β by ring]

/-- Simplified expression for `algAlpha` under `ParametersAssum`. -/
theorem algAlpha_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algAlpha lam mu n = (lam n - lam 0) / lam n := by
  rw [algAlpha_def, h.mu_eq n]; field_simp [h.lam0_pos.ne', h.lam_ne_zero n]; ring

/-- Simplified expression for `algBalpha` under `ParametersAssum`. -/
theorem algBalpha_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algBalpha γ lam mu n = (γ n / prevReal γ n) * ((lam n - lam 0) / lam n) := by
  have hprev : prevReal γ n ≠ 0 := by
    cases n with | zero => exact h.gamma_ne_zero 0 | succ k => exact h.gamma_ne_zero k
  rw [algBalpha_def, h.mu_eq n]; field_simp [hprev, h.lam0_pos.ne', h.lam_ne_zero n]; ring

/-- Quadratic-in-`lam` expression for `algTheta` under `ParametersAssum`. -/
theorem algTheta_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algTheta γ lam mu hbeta n = ((4 - γ n * hbeta - 2 * lam 0) / lam 0) * lam n ^ 2 := by
  rw [algTheta_def, h.lam_add_mu_eq n]; field_simp [h.lam0_pos.ne']

/-- Quadratic-in-`lam` expression for `algHtheta` under `ParametersAssum`. -/
theorem algHtheta_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algHtheta γ lam mu hbeta n = ((2 - lam 0 * γ n * hbeta) / lam 0) * lam n ^ 2 := by
  rw [algHtheta_def, h.mu_eq n]; field_simp [h.lam0_pos.ne']; ring

/-- Quadratic-in-`lam` expression for `algBtheta` under `ParametersAssum`. -/
theorem algBtheta_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algBtheta lam mu n = ((1 - lam 0) / lam 0) * lam n ^ 2 := by
  rw [algBtheta_def, h.mu_eq n]; field_simp [h.lam0_pos.ne']; ring

/-- Quadratic-in-`lam` expression for `algTtheta` under `ParametersAssum`. -/
theorem algTtheta_eq_of_parameters (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algTtheta γ lam mu hbeta n = (γ n * hbeta / lam 0) * lam n ^ 2 := by
  rw [algTtheta_def, h.lam_add_mu_eq n]; field_simp [h.lam0_pos.ne']

/-- Uniform positive lower bound `ε * lam 0 ≤ algTheta γ lam mu hbeta n`. -/
theorem algTheta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε * lam 0 ≤ algTheta γ lam mu hbeta n := by
  rw [h.algTheta_eq_of_parameters n,
    show ε * lam 0 = (ε / lam 0) * lam 0 ^ 2 by field_simp [h.lam0_pos.ne']]
  exact mul_le_mul (div_le_div_of_nonneg_right (h.theta_help_bound n) h.lam0_pos.le)
    (pow_le_pow_left₀ h.lam0_pos.le (h.lam_zero_le n) 2) (sq_nonneg _)
    (div_nonneg (h.eps_pos.le.trans (h.theta_help_bound n)) h.lam0_pos.le)

/-- Strict positivity `0 < algTheta γ lam mu hbeta n`. -/
theorem algTheta_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 < algTheta γ lam mu hbeta n :=
  (mul_pos h.eps_pos h.lam0_pos).trans_le (h.algTheta_ge n)

/-- Nonvanishing `algTheta γ lam mu hbeta n ≠ 0`. -/
theorem algTheta_ne_zero (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algTheta γ lam mu hbeta n ≠ 0 :=
  (h.algTheta_pos n).ne'

/-- Uniform positive lower bound `ε * lam 0 ^ 2 ≤ algHtheta γ lam mu hbeta n`. -/
theorem algHtheta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε * lam 0 ^ 2 ≤ algHtheta γ lam mu hbeta n := by
  rw [h.algHtheta_eq_of_parameters n,
    show ε * lam 0 ^ 2 = ((ε * lam 0) / lam 0) * lam 0 ^ 2 by field_simp [h.lam0_pos.ne']]
  exact mul_le_mul (div_le_div_of_nonneg_right (h.eps_mul_lam_zero_le n) h.lam0_pos.le)
    (pow_le_pow_left₀ h.lam0_pos.le (h.lam_zero_le n) 2) (sq_nonneg _)
    (div_nonneg (h.two_sub_lam_zero_mul_gamma_hbeta_pos n).le h.lam0_pos.le)

/-- Strict positivity `0 < algHtheta γ lam mu hbeta n`. -/
theorem algHtheta_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 < algHtheta γ lam mu hbeta n :=
  (mul_pos h.eps_pos (sq_pos_of_pos h.lam0_pos)).trans_le (h.algHtheta_ge n)

/-- Nonvanishing `algHtheta γ lam mu hbeta n ≠ 0`. -/
theorem algHtheta_ne_zero (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algHtheta γ lam mu hbeta n ≠ 0 :=
  (h.algHtheta_pos n).ne'

/-- Uniform positive lower bound `ε * lam 0 ≤ algTtheta γ lam mu hbeta n`. -/
theorem algTtheta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε * lam 0 ≤ algTtheta γ lam mu hbeta n := by
  rw [h.algTtheta_eq_of_parameters n,
    show ε * lam 0 = (ε / lam 0) * lam 0 ^ 2 by field_simp [h.lam0_pos.ne']]
  exact mul_le_mul (div_le_div_of_nonneg_right (h.gamma_hbeta_bound n).1 h.lam0_pos.le)
    (pow_le_pow_left₀ h.lam0_pos.le (h.lam_zero_le n) 2) (sq_nonneg _)
    (div_nonneg (h.eps_pos.le.trans (h.gamma_hbeta_bound n).1) h.lam0_pos.le)

/-- Strict positivity `0 < algTtheta γ lam mu hbeta n`. -/
theorem algTtheta_pos (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 < algTtheta γ lam mu hbeta n :=
  (mul_pos h.eps_pos h.lam0_pos).trans_le (h.algTtheta_ge n)

/-- Uniform positive lower bound `ε / 2 ≤ algTtheta / algHtheta`. -/
theorem algTtheta_div_algHtheta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε / 2 ≤ algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n := by
  rw [h.algTtheta_eq_of_parameters n, h.algHtheta_eq_of_parameters n,
    show (γ n * hbeta / lam 0 * lam n ^ 2) / ((2 - lam 0 * γ n * hbeta) / lam 0 * lam n ^ 2) =
      γ n * hbeta / (2 - lam 0 * γ n * hbeta) by field_simp [h.lam0_pos.ne', h.lam_ne_zero n]]
  have hden_pos : 0 < 2 - lam 0 * γ n * hbeta := h.two_sub_lam_zero_mul_gamma_hbeta_pos n
  have hden_le : 2 - lam 0 * γ n * hbeta ≤ 2 := by
    linarith [mul_pos h.lam0_pos (h.eps_pos.trans_le (h.gamma_hbeta_bound n).1)]
  exact (div_le_div_of_nonneg_right (h.gamma_hbeta_bound n).1 zero_le_two).trans
    (div_le_div_of_nonneg_left (h.eps_pos.le.trans (h.gamma_hbeta_bound n).1) hden_pos hden_le)

/-- Uniform positive lower bound `lam 0 * ε / 4 ≤ algHtheta / algTheta`. -/
theorem algHtheta_div_algTheta_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    lam 0 * ε / 4 ≤ algHtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n := by
  rw [h.algHtheta_eq_of_parameters n, h.algTheta_eq_of_parameters n,
    show ((2 - lam 0 * γ n * hbeta) / lam 0 * lam n ^ 2) /
        ((4 - γ n * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2) =
      (2 - lam 0 * γ n * hbeta) / (4 - γ n * hbeta - 2 * lam 0) by
      field_simp [h.lam0_pos.ne', h.lam_ne_zero n]]
  have hden_pos : 0 < 4 - γ n * hbeta - 2 * lam 0 := h.eps_pos.trans_le (h.theta_help_bound n)
  have hden_le : 4 - γ n * hbeta - 2 * lam 0 ≤ 4 := by
    linarith [h.eps_pos.trans_le (h.gamma_hbeta_bound n).1, h.lam0_pos]
  have hnum_ge : lam 0 * ε ≤ 2 - lam 0 * γ n * hbeta := by
    simpa [mul_comm] using h.eps_mul_lam_zero_le n
  exact (div_le_div_of_nonneg_right hnum_ge (by norm_num)).trans
    (div_le_div_of_nonneg_left (h.two_sub_lam_zero_mul_gamma_hbeta_pos n).le hden_pos hden_le)

/-- Uniform positive lower bound `ε / lam 0 ≤ algTheta / lam ^ 2`. -/
theorem algTheta_div_lam_sq_ge (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε / lam 0 ≤ algTheta γ lam mu hbeta n / lam n ^ 2 := by
  rw [h.algTheta_eq_of_parameters n,
    show ((4 - γ n * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2) / lam n ^ 2 =
      (4 - γ n * hbeta - 2 * lam 0) / lam 0 by field_simp [h.lam_ne_zero n]]
  exact div_le_div_of_nonneg_right (h.theta_help_bound n) h.lam0_pos.le

/-- Non-negativity `0 ≤ algAlpha lam mu n`. -/
theorem algAlpha_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 ≤ algAlpha lam mu n :=
  div_nonneg (h.mu_nonneg n) (h.lam_add_mu_pos n).le

/-- Upper bound `algAlpha lam mu n ≤ 1`. -/
theorem algAlpha_le_one (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    algAlpha lam mu n ≤ 1 := by
  rw [algAlpha_def, div_le_one (h.lam_add_mu_pos n)]
  linarith [h.lam_pos n]

/-- Non-negativity `0 ≤ algBalpha γ lam mu n`. -/
theorem algBalpha_nonneg (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 ≤ algBalpha γ lam mu n := by
  rw [algBalpha_def]
  have hprev : 0 ≤ prevReal γ n := by
    cases n with
    | zero => exact (h.gamma_pos 0).le
    | succ k => exact (h.gamma_pos k).le
  exact div_nonneg (mul_nonneg (h.gamma_pos n).le (h.mu_nonneg n))
    (mul_nonneg hprev (h.lam_add_mu_pos n).le)

/-- Lower bound `ε₁ ≤ γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1))`. -/
theorem gamma_mul_lam_sub_algBalpha_ge
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    ε₁ ≤ γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) := by
  have heq : γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) =
      γ n * lam n - γ (n + 1) * lam (n + 1) + γ (n + 1) * lam 0 := by
    rw [h.algBalpha_eq_of_parameters (n + 1), prevReal_succ]
    field_simp [h.gamma_ne_zero n, h.lam_ne_zero (n + 1)]; ring
  rw [heq]; linarith [h.gamma_lam_bound n]

/-- Non-negativity `0 ≤ γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1))`. -/
theorem gamma_mul_lam_sub_algBalpha_nonneg
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    0 ≤ γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) :=
  h.eps1_nonneg.trans (h.gamma_mul_lam_sub_algBalpha_ge n)

/-- Uniform positive lower bounds for the coefficient sequences and non-negativity of `algAlpha`
and `γ n * (lam n - algBalpha (n + 1) * lam (n + 1)) - ε₁`. -/
theorem lower_bounds_on_coefficients (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) :
    (∃ c > 0, ∀ n : ℕ, c ≤ algTheta γ lam mu hbeta n) ∧
    (∃ c > 0, ∀ n : ℕ, c ≤ algHtheta γ lam mu hbeta n) ∧
    (∃ c > 0, ∀ n : ℕ, c ≤ algTtheta γ lam mu hbeta n) ∧
    (∃ c > 0, ∀ n : ℕ, c ≤ algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) ∧
    (∃ c > 0, ∀ n : ℕ, c ≤ algHtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) ∧
    (∃ c > 0, ∀ n : ℕ, c ≤ algTheta γ lam mu hbeta n / lam n ^ 2) ∧
    (∀ n : ℕ, 0 ≤ algAlpha lam mu n) ∧
    (∀ n : ℕ, 0 ≤ γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) - ε₁) :=
  ⟨⟨ε * lam 0, mul_pos h.eps_pos h.lam0_pos, h.algTheta_ge⟩,
   ⟨ε * lam 0 ^ 2, mul_pos h.eps_pos (sq_pos_of_pos h.lam0_pos), h.algHtheta_ge⟩,
   ⟨ε * lam 0, mul_pos h.eps_pos h.lam0_pos, h.algTtheta_ge⟩,
   ⟨ε / 2, div_pos h.eps_pos zero_lt_two, h.algTtheta_div_algHtheta_ge⟩,
   ⟨lam 0 * ε / 4, div_pos (mul_pos h.lam0_pos h.eps_pos) (by norm_num),
      h.algHtheta_div_algTheta_ge⟩,
   ⟨ε / lam 0, div_pos h.eps_pos h.lam0_pos, h.algTheta_div_lam_sq_ge⟩,
   h.algAlpha_nonneg,
   fun n ↦ sub_nonneg.mpr (h.gamma_mul_lam_sub_algBalpha_ge n)⟩

/-- Uniform upper bound `|algTtheta / algHtheta| ≤ 4 / (lam 0 * ε)`. -/
theorem abs_algTtheta_div_algHtheta_le
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    |algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n| ≤ 4 / (lam 0 * ε) := by
  rw [h.algTtheta_eq_of_parameters n, h.algHtheta_eq_of_parameters n,
    show (γ n * hbeta / lam 0 * lam n ^ 2) / ((2 - lam 0 * γ n * hbeta) / lam 0 * lam n ^ 2) =
      γ n * hbeta / (2 - lam 0 * γ n * hbeta) by field_simp [h.lam0_pos.ne', h.lam_ne_zero n],
    abs_of_nonneg (div_nonneg (h.eps_pos.le.trans (h.gamma_hbeta_bound n).1)
      (h.two_sub_lam_zero_mul_gamma_hbeta_pos n).le)]
  exact div_le_div₀ (by norm_num) (h.gamma_hbeta_lt_four n).le (mul_pos h.lam0_pos h.eps_pos)
    (by simpa [mul_comm] using h.eps_mul_lam_zero_le n)

/-- Uniform upper bound `|lam ^ 2 / algHtheta| ≤ 1 / ε`. -/
theorem abs_lam_sq_div_algHtheta_le
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    |lam n ^ 2 / algHtheta γ lam mu hbeta n| ≤ 1 / ε := by
  rw [h.algHtheta_eq_of_parameters n,
    show lam n ^ 2 / ((2 - lam 0 * γ n * hbeta) / lam 0 * lam n ^ 2) =
      lam 0 / (2 - lam 0 * γ n * hbeta) by field_simp [h.lam0_pos.ne', h.lam_ne_zero n],
    abs_of_nonneg (div_nonneg h.lam0_pos.le (h.two_sub_lam_zero_mul_gamma_hbeta_pos n).le)]
  exact (div_le_div_of_nonneg_left h.lam0_pos.le (mul_pos h.eps_pos h.lam0_pos)
    (h.eps_mul_lam_zero_le n)).trans_eq (by field_simp [h.lam0_pos.ne'])

/-- Uniform upper bound `|algBtheta / algTheta| ≤ |1 - lam 0| / ε`. -/
theorem abs_algBtheta_div_algTheta_le
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    |algBtheta lam mu n / algTheta γ lam mu hbeta n| ≤ |1 - lam 0| / ε := by
  rw [h.algBtheta_eq_of_parameters n, h.algTheta_eq_of_parameters n,
    show ((1 - lam 0) / lam 0 * lam n ^ 2) /
        ((4 - γ n * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2) =
      (1 - lam 0) / (4 - γ n * hbeta - 2 * lam 0) by
      field_simp [h.lam0_pos.ne', h.lam_ne_zero n],
    abs_div, abs_of_pos (h.eps_pos.trans_le (h.theta_help_bound n))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h.eps_pos (h.theta_help_bound n)

/-- Uniform upper bound `|(2 - γ n * hbeta) * (lam n + mu n) / algTheta| ≤ 2 / ε`. -/
theorem abs_two_sub_mul_div_algTheta_le
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (n : ℕ) :
    |(2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n| ≤ 2 / ε := by
  rw [h.algTheta_eq_of_parameters n, h.lam_add_mu_eq n,
    show (2 - γ n * hbeta) * (lam n ^ 2 / lam 0) /
        ((4 - γ n * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2) =
      (2 - γ n * hbeta) / (4 - γ n * hbeta - 2 * lam 0) by
      field_simp [h.lam0_pos.ne', h.lam_ne_zero n],
    abs_div, abs_of_pos (h.eps_pos.trans_le (h.theta_help_bound n))]
  have hnum_le : |2 - γ n * hbeta| ≤ 2 :=
    abs_le.mpr ⟨by linarith [h.gamma_hbeta_lt_four n],
      by linarith [(h.gamma_hbeta_bound n).1, h.eps_pos]⟩
  exact div_le_div₀ zero_le_two hnum_le h.eps_pos (h.theta_help_bound n)

/-- Boundedness of the four coefficient sequences appearing in the residual convergence analysis. -/
theorem boundedness_of_coefficients (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) :
    BddAbove (Set.range fun n : ℕ ↦
      |algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n|) ∧
    BddAbove (Set.range fun n : ℕ ↦ |lam n ^ 2 / algHtheta γ lam mu hbeta n|) ∧
    BddAbove (Set.range fun n : ℕ ↦ |algBtheta lam mu n / algTheta γ lam mu hbeta n|) ∧
    BddAbove (Set.range fun n : ℕ ↦
      |(2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n|) :=
  ⟨⟨4 / (lam 0 * ε), Set.forall_mem_range.mpr h.abs_algTtheta_div_algHtheta_le⟩,
   ⟨1 / ε, Set.forall_mem_range.mpr h.abs_lam_sq_div_algHtheta_le⟩,
   ⟨|1 - lam 0| / ε, Set.forall_mem_range.mpr h.abs_algBtheta_div_algTheta_le⟩,
   ⟨2 / ε, Set.forall_mem_range.mpr h.abs_two_sub_mul_div_algTheta_le⟩⟩

end ParametersAssum

end ParameterAssumptions

/-! ### Lyapunov Inequality -/

section LyapunovInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Completing-the-square identity in the dual metric `M⁻¹`:
`⟪s, t⟫ - (1 / δ) * ‖s‖_{M⁻¹}^2 = (δ / 4) * ‖t‖_M^2 - (δ / 4) * ‖(2 / δ) • s - M t‖_{M⁻¹}^2`.
-/
theorem inner_sub_inv_mul_metricNorm_sq (hM : IsMetricOperator M lMin lMax) {δ : ℝ} (hδ : 0 < δ)
    (s t : H) :
    ⟪s, t⟫_ℝ - (1 / δ) * metricNorm (metricInv hM) s ^ 2 =
      (δ / 4) * metricNorm M t ^ 2 -
        (δ / 4) * metricNorm (metricInv hM) ((2 / δ) • s - M t) ^ 2 := by
  have hinner : ⟪M t, metricInv hM s⟫_ℝ = ⟪s, t⟫_ℝ := by
    rw [hM.inner_symm, apply_metricInv, real_inner_comm]
  have hcomm : ⟪M t, t⟫_ℝ = ⟪t, M t⟫_ℝ := real_inner_comm _ _
  rw [metricNorm_metricInv_sq_eq hM, metricNorm_metricInv_sq_eq hM, metricNorm_sq hM,
    map_sub, map_smul, metricInv_apply_metric hM, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hinner, hcomm]
  field_simp [hδ.ne']; ring

/-- Quadratic lower bound on `algEll`: for all `n : ℕ`,
`(algTheta γ lam mu hbeta n / 2) * metricNorm M (algEllVec ... n) ^ 2 ≤ algEll ... n`. -/
theorem algEll_ge_half_theta_mul_metricNorm_sq (hM : IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ}
    (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) (n : ℕ) :
    (algTheta γ lam mu hbeta n / 2) *
        metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
      algEll hM A C x₀ γ lam mu hbeta u v n := by
  cases n with
  | zero =>
    have hmu0 : mu 0 = 0 := by rw [h.mu_eq 0]; field_simp [h.lam0_pos.ne']; ring
    rw [algEll_def, hmu0]; simp
  | succ k =>
    set p1 := algP hM A C x₀ γ lam mu hbeta u v (k + 1)
    set p0 := algP hM A C x₀ γ lam mu hbeta u v k
    set z1 := algZ hM A C x₀ γ lam mu hbeta u v (k + 1)
    set z0 := algZ hM A C x₀ γ lam mu hbeta u v k
    set y1 := algY hM A C x₀ γ lam mu hbeta u v (k + 1)
    set y0 := algY hM A C x₀ γ lam mu hbeta u v k
    have hmono := hA.isSetMonotone
      (algP_mem_sub hM hA C x₀ γ lam mu hbeta u v (h.gamma_pos (k + 1)))
      (algP_mem_sub hM hA C x₀ γ lam mu hbeta u v (h.gamma_pos k))
    change 0 ≤ ⟪p1 - p0, ((1 / γ (k + 1)) • M (z1 - p1) - C y1) -
      ((1 / γ k) • M (z0 - p0) - C y0)⟫_ℝ at hmono
    have hdiff : ((1 / γ (k + 1)) • M (z1 - p1) - C y1) - ((1 / γ k) • M (z0 - p0) - C y0) =
        M ((1 / γ (k + 1)) • (z1 - p1) - (1 / γ k) • (z0 - p0)) - (C y1 - C y0) := by
      simp only [map_sub, map_smul]; abel
    rw [hdiff, inner_sub_right, hM.inner_comm, real_inner_comm (C y1 - C y0)] at hmono
    have hrem_nn :
        0 ≤ ⟪(1 / γ (k + 1)) • (z1 - p1) - (1 / γ k) • (z0 - p0), M (p1 - p0)⟫_ℝ +
          (hbeta / 4) * metricNorm M (p1 - y1 - (p0 - y0)) ^ 2 := by
      rcases h.beta_nonneg.eq_or_lt with hβ0 | hβ_pos
      · rw [hC.eq_of_zero hβ0.symm y1 y0, sub_self, inner_zero_left, sub_zero] at hmono
        exact add_nonneg hmono (mul_nonneg (div_nonneg h.hbeta_nonneg (by norm_num)) (sq_nonneg _))
      · have hcoc' : 0 ≤ ⟪C y1 - C y0, y1 - y0⟫_ℝ -
            (1 / β) * metricNorm (metricInv hM) (C y1 - C y0) ^ 2 := by
          have hdiv := (div_le_iff₀' hβ_pos).mpr (hC y1 y0)
          rw [← one_div_mul_eq_div] at hdiv; linarith
        have hcomb : 0 ≤ ⟪(1 / γ (k + 1)) • (z1 - p1) - (1 / γ k) • (z0 - p0), M (p1 - p0)⟫_ℝ +
            (⟪C y1 - C y0, y1 - y0 - (p1 - p0)⟫_ℝ -
              (1 / hbeta) * metricNorm (metricInv hM) (C y1 - C y0) ^ 2) := by
          have hsub : ⟪C y1 - C y0, y1 - y0 - (p1 - p0)⟫_ℝ =
              ⟪C y1 - C y0, y1 - y0⟫_ℝ - ⟪C y1 - C y0, p1 - p0⟫_ℝ := inner_sub_right _ _ _
          have hinv_le := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hβ_pos h.beta_le_hbeta)
            (sq_nonneg (metricNorm (metricInv hM) (C y1 - C y0)))
          linarith
        have hnorm_eq : metricNorm M (y1 - y0 - (p1 - p0)) =
            metricNorm M (p1 - y1 - (p0 - y0)) := by
          rw [show y1 - y0 - (p1 - p0) = -(p1 - y1 - (p0 - y0)) by abel, metricNorm_neg]
        rw [inner_sub_inv_mul_metricNorm_sq hM h.hbeta_pos, hnorm_eq] at hcomb
        linarith [mul_nonneg (div_nonneg h.hbeta_nonneg (by norm_num : (0 : ℝ) ≤ 4))
          (sq_nonneg (metricNorm (metricInv hM)
            ((2 / hbeta) • (C y1 - C y0) - M (y1 - y0 - (p1 - p0)))))]
    have hmul := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (h.mu_nonneg (k + 1)))
      (h.gamma_pos (k + 1)).le) hrem_nn
    rw [mul_add] at hmul
    rw [algEll_def, algZPrev_succ, algPPrev_succ, algYPrev_succ, prevReal_succ]
    change (algTheta γ lam mu hbeta (k + 1) / 2) *
        metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v (k + 1)) ^ 2 ≤
      (algTheta γ lam mu hbeta (k + 1) / 2) *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v (k + 1)) ^ 2 +
        2 * mu (k + 1) * γ (k + 1) *
          ⟪(1 / γ (k + 1)) • (z1 - p1) - (1 / γ k) • (z0 - p0), M (p1 - p0)⟫_ℝ +
        (mu (k + 1) * γ (k + 1) * hbeta / 2) * metricNorm M (p1 - y1 - (p0 - y0)) ^ 2
    linarith [show 2 * mu (k + 1) * γ (k + 1) * ((hbeta / 4) *
        metricNorm M (p1 - y1 - (p0 - y0)) ^ 2) =
      (mu (k + 1) * γ (k + 1) * hbeta / 2) * metricNorm M (p1 - y1 - (p0 - y0)) ^ 2 by ring]

/-- Non-negativity of `algEll` for all `n : ℕ`. -/
theorem algEll_nonneg (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ}
    {γ lam mu zeta : ℕ → ℝ} (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H)
    (n : ℕ) : 0 ≤ algEll hM A C x₀ γ lam mu hbeta u v n :=
  (mul_nonneg (div_nonneg (h.algTheta_pos n).le zero_le_two) (sq_nonneg _)).trans
    (algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v n)

/-- **Lyapunov inequality (i)**: `0 ≤ (zeta (n + 1) * algTheta ... n / 2) * ‖algEllVec ... n‖_M^2
≤ zeta (n + 1) * algEll ... n`. -/
theorem lyapunov_ineq_elln (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) (n : ℕ) :
    0 ≤ (zeta (n + 1) * algTheta γ lam mu hbeta n / 2) *
        metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ∧
      (zeta (n + 1) * algTheta γ lam mu hbeta n / 2) *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
        zeta (n + 1) * algEll hM A C x₀ γ lam mu hbeta u v n := by
  have hz := h.zeta_nonneg (n + 1)
  refine ⟨mul_nonneg (div_nonneg (mul_nonneg hz (h.algTheta_pos n).le) zero_le_two) (sq_nonneg _),
    ?_⟩
  have h2 := mul_le_mul_of_nonneg_left
    (algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v n) hz
  linarith [show zeta (n + 1) * ((algTheta γ lam mu hbeta n / 2) *
      metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2) =
    (zeta (n + 1) * algTheta γ lam mu hbeta n / 2) *
      metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 by ring]

omit [CompleteSpace H] in
/-- **Lyapunov inequality (ii)**: non-negativity of the safeguarded deviation expression at
index `n + 1`. -/
theorem lyapunov_ineq_safeguarded (M : H →L[ℝ] H) {β hbeta ε ε₀ ε₁ : ℝ}
    {γ lam mu zeta : ℕ → ℝ} (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta)
    (u v : ℕ → H) (n : ℕ) :
    0 ≤ (lam (n + 1) + mu (n + 1)) *
      ((algTtheta γ lam mu hbeta (n + 1) / algHtheta γ lam mu hbeta (n + 1)) *
          metricNorm M (u (n + 1)) ^ 2 +
        (algHtheta γ lam mu hbeta (n + 1) / algTheta γ lam mu hbeta (n + 1)) *
          metricNorm M (v (n + 1)) ^ 2) := by
  have h1 := (h.lam_add_mu_pos (n + 1)).le; have h2 := (h.algTtheta_pos (n + 1)).le
  have h3 := (h.algHtheta_pos (n + 1)).le; have h4 := (h.algTheta_pos (n + 1)).le
  positivity

/-- **Lyapunov inequality (iii), positive-cocoercivity case (`0 < β`)**: sharp non-negative lower
bound on `algPhi ... xs n`. -/
theorem lyapunov_ineq_phin_of_pos (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (hβ : 0 < β) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) {xs : H}
    (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    (hbeta / 4) * metricNorm (metricInv hM)
          ((2 / hbeta) • (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) +
            M (algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n)) ^ 2 +
        ((hbeta - β) / (hbeta * β)) *
          metricNorm (metricInv hM) (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) ^ 2 ≤
      algPhi hM A C x₀ γ lam mu hbeta u v xs n := by
  obtain ⟨a, ha, c, hc, hac⟩ := mem_zeroSet_iff.mp hxs
  rw [mem_ofFun_iff] at hc; subst hc
  have hnegC : -C xs ∈ A xs := (eq_neg_of_add_eq_zero_left hac) ▸ ha
  set yn := algY hM A C x₀ γ lam mu hbeta u v n
  set zn := algZ hM A C x₀ γ lam mu hbeta u v n
  set pn := algP hM A C x₀ γ lam mu hbeta u v n
  have hmono := hA.isSetMonotone (algP_mem_sub hM hA C x₀ γ lam mu hbeta u v (h.gamma_pos n)) hnegC
  change 0 ≤ ⟪pn - xs, ((1 / γ n) • M (zn - pn) - C yn) - (-C xs)⟫_ℝ at hmono
  have hdiff : ((1 / γ n) • M (zn - pn) - C yn) - (-C xs) =
      M ((1 / γ n) • (zn - pn)) - (C yn - C xs) := by
    rw [map_smul]; abel
  rw [hdiff, inner_sub_right, hM.inner_comm, real_inner_comm (C yn - C xs)] at hmono
  have hcoc' : 0 ≤ ⟪C yn - C xs, yn - xs⟫_ℝ -
      (1 / β) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 := by
    have hdiv := (div_le_iff₀' hβ).mpr (hC yn xs)
    rw [← one_div_mul_eq_div] at hdiv; linarith
  have hcomb : 0 ≤ ⟪(1 / γ n) • (zn - pn), M (pn - xs)⟫_ℝ +
      (⟪C yn - C xs, yn - pn⟫_ℝ -
        (1 / hbeta) * metricNorm (metricInv hM) (C yn - C xs) ^ 2) -
      ((hbeta - β) / (hbeta * β)) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 := by
    have hsub : ⟪C yn - C xs, yn - xs⟫_ℝ - ⟪C yn - C xs, pn - xs⟫_ℝ =
        ⟪C yn - C xs, yn - pn⟫_ℝ := by
      rw [← inner_sub_right, show yn - xs - (pn - xs) = yn - pn by abel]
    have hsplit : 1 / β = 1 / hbeta + (hbeta - β) / (hbeta * β) := by
      field_simp [h.hbeta_pos.ne', hβ.ne']; ring
    linarith [show (1 / β) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 =
        (1 / hbeta) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 +
          ((hbeta - β) / (hbeta * β)) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 by
      rw [hsplit]; ring]
  have hsign : (2 / hbeta) • (C yn - C xs) - M (yn - pn) =
      (2 / hbeta) • (C yn - C xs) + M (pn - yn) := by
    rw [show yn - pn = -(pn - yn) by abel, map_neg, sub_neg_eq_add]
  rw [inner_sub_inv_mul_metricNorm_sq hM h.hbeta_pos, hsign] at hcomb
  rw [algPhi_def]
  change (hbeta / 4) *
        metricNorm (metricInv hM) ((2 / hbeta) • (C yn - C xs) + M (pn - yn)) ^ 2 +
      ((hbeta - β) / (hbeta * β)) * metricNorm (metricInv hM) (C yn - C xs) ^ 2 ≤
    ⟪(1 / γ n) • (zn - pn), M (pn - xs)⟫_ℝ + (hbeta / 4) * metricNorm M (yn - pn) ^ 2
  linarith

/-- **Lyapunov inequality (iii), constant-operator case (`β = 0`)**:
`(hbeta / 4) * ‖p_n - y_n‖_M^2 ≤ algPhi ... xs n`. -/
theorem lyapunov_ineq_phin_of_zero (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (hβ : β = 0) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) {xs : H}
    (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    (hbeta / 4) *
        metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n -
          algY hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
      algPhi hM A C x₀ γ lam mu hbeta u v xs n := by
  obtain ⟨a, ha, c, hc, hac⟩ := mem_zeroSet_iff.mp hxs
  rw [mem_ofFun_iff] at hc; subst hc
  have hnegC : -C xs ∈ A xs := (eq_neg_of_add_eq_zero_left hac) ▸ ha
  set yn := algY hM A C x₀ γ lam mu hbeta u v n
  set zn := algZ hM A C x₀ γ lam mu hbeta u v n
  set pn := algP hM A C x₀ γ lam mu hbeta u v n
  have hmono := hA.isSetMonotone (algP_mem_sub hM hA C x₀ γ lam mu hbeta u v (h.gamma_pos n)) hnegC
  change 0 ≤ ⟪pn - xs, ((1 / γ n) • M (zn - pn) - C yn) - (-C xs)⟫_ℝ at hmono
  have hdiff : ((1 / γ n) • M (zn - pn) - C yn) - (-C xs) = M ((1 / γ n) • (zn - pn)) := by
    rw [hC.eq_of_zero hβ yn xs, map_smul]; abel
  rw [hdiff, hM.inner_comm] at hmono
  rw [algPhi_def]
  change (hbeta / 4) * metricNorm M (pn - yn) ^ 2 ≤
    ⟪(1 / γ n) • (zn - pn), M (pn - xs)⟫_ℝ + (hbeta / 4) * metricNorm M (yn - pn) ^ 2
  rw [show pn - yn = -(yn - pn) by abel, metricNorm_neg]; linarith

/-- Uniform non-negativity `0 ≤ algPhi ... xs n` for all `β ≥ 0`. -/
theorem algPhi_nonneg (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ}
    {γ lam mu zeta : ℕ → ℝ} (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    0 ≤ algPhi hM A C x₀ γ lam mu hbeta u v xs n := by
  rcases h.beta_nonneg.eq_or_lt with hβ0 | hβ_pos
  · exact (mul_nonneg (div_nonneg h.hbeta_nonneg (by norm_num)) (sq_nonneg _)).trans
      (lyapunov_ineq_phin_of_zero hM hA hC hβ0.symm x₀ h u v hxs n)
  · have hcoeff : 0 ≤ (hbeta - β) / (hbeta * β) :=
      div_nonneg (sub_nonneg.mpr h.beta_le_hbeta) (mul_pos h.hbeta_pos hβ_pos).le
    have hlo := lyapunov_ineq_phin_of_pos hM hA hC hβ_pos x₀ h u v hxs n
    have hb4 := div_nonneg h.hbeta_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    linarith [mul_nonneg hb4 (sq_nonneg (metricNorm (metricInv hM)
        ((2 / hbeta) • (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) +
          M (algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n)))),
      mul_nonneg hcoeff (sq_nonneg (metricNorm (metricInv hM)
        (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs)))]

/-- **Lyapunov inequality (iii)**: non-negativity of `algPhi` together with the sharp lower
bounds in the `0 < β` and `β = 0` cases. -/
theorem lyapunov_ineq_phin (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) {xs : H}
    (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    0 ≤ algPhi hM A C x₀ γ lam mu hbeta u v xs n ∧
      (0 < β →
        (hbeta / 4) * metricNorm (metricInv hM)
              ((2 / hbeta) • (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) +
                M (algP hM A C x₀ γ lam mu hbeta u v n -
                  algY hM A C x₀ γ lam mu hbeta u v n)) ^ 2 +
            ((hbeta - β) / (hbeta * β)) *
              metricNorm (metricInv hM) (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) ^ 2 ≤
          algPhi hM A C x₀ γ lam mu hbeta u v xs n) ∧
      (β = 0 →
        (hbeta / 4) *
            metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n -
              algY hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
          algPhi hM A C x₀ γ lam mu hbeta u v xs n) :=
  ⟨algPhi_nonneg hM hA hC x₀ h u v hxs n,
   fun hβ ↦ lyapunov_ineq_phin_of_pos hM hA hC hβ x₀ h u v hxs n,
   fun hβ ↦ lyapunov_ineq_phin_of_zero hM hA hC hβ x₀ h u v hxs n⟩

/-- **Lyapunov inequality (iv)**: non-negativity of the Lyapunov function `algLyap` for all
`n : ℕ`. -/
theorem lyapunov_ineq_Vn (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) {xs : H}
    (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    0 ≤ algLyap hM A C x₀ γ lam mu hbeta u v xs n := by
  cases n with
  | zero => rw [algLyap_zero]; exact sq_nonneg _
  | succ k =>
    rw [algLyap_succ]
    have := sq_nonneg (metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (k + 1) - xs))
    have := (h.lam_pos (k + 1)).le; have := (h.gamma_pos (k + 1)).le
    have := h.algAlpha_nonneg (k + 1); have := algPhi_nonneg hM hA hC x₀ h u v hxs k
    have := algEll_nonneg hM hA hC x₀ h u v k; positivity

/-- **Lyapunov inequality (v)**: fundamental one-step descent inequality. -/
theorem lyapunov_ineq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    {β hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (xs : H) {n : ℕ}
    (hsafe : algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n) :
    algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) +
        2 * γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) *
          algPhi hM A C x₀ γ lam mu hbeta u v xs n +
        (1 - zeta n) * algEllPrev hM A C x₀ γ lam mu hbeta u v n ≤
      algLyap hM A C x₀ γ lam mu hbeta u v xs n := by
  have hid := lyapunov_identity hM A C x₀ γ lam mu hbeta u v xs (n := n) hu0 hv0
    (h.gamma_ne_zero n) (h.lam_add_mu_ne_zero n) (h.lam_add_mu_ne_zero (n + 1))
    (h.algTheta_ne_zero n) (h.algHtheta_ne_zero n)
  rw [algSafeguardedAt_def] at hsafe; linarith

/-- Combined Lyapunov inequality statement packaging parts (i)--(v). -/
theorem thm_LP_ineq (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ}
    {γ lam mu zeta : ℕ → ℝ} (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta)
    {u v : ℕ → H} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    (0 ≤ (zeta (n + 1) * algTheta γ lam mu hbeta n / 2) *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ∧
        (zeta (n + 1) * algTheta γ lam mu hbeta n / 2) *
            metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
          zeta (n + 1) * algEll hM A C x₀ γ lam mu hbeta u v n) ∧
    (0 ≤ (lam (n + 1) + mu (n + 1)) *
        ((algTtheta γ lam mu hbeta (n + 1) / algHtheta γ lam mu hbeta (n + 1)) *
            metricNorm M (u (n + 1)) ^ 2 +
          (algHtheta γ lam mu hbeta (n + 1) / algTheta γ lam mu hbeta (n + 1)) *
            metricNorm M (v (n + 1)) ^ 2)) ∧
    (0 ≤ algPhi hM A C x₀ γ lam mu hbeta u v xs n ∧
      (0 < β → (hbeta / 4) * metricNorm (metricInv hM)
            ((2 / hbeta) • (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) +
              M (algP hM A C x₀ γ lam mu hbeta u v n -
                algY hM A C x₀ γ lam mu hbeta u v n)) ^ 2 +
          ((hbeta - β) / (hbeta * β)) *
            metricNorm (metricInv hM) (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) ^ 2 ≤
        algPhi hM A C x₀ γ lam mu hbeta u v xs n) ∧
      (β = 0 → (hbeta / 4) * metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n -
          algY hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
        algPhi hM A C x₀ γ lam mu hbeta u v xs n)) ∧
    0 ≤ algLyap hM A C x₀ γ lam mu hbeta u v xs n ∧
    algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) +
        2 * γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) *
          algPhi hM A C x₀ γ lam mu hbeta u v xs n +
        (1 - zeta n) * algEllPrev hM A C x₀ γ lam mu hbeta u v n ≤
      algLyap hM A C x₀ γ lam mu hbeta u v xs n :=
  ⟨lyapunov_ineq_elln hM hA hC x₀ h u v n, lyapunov_ineq_safeguarded M h u v n,
   lyapunov_ineq_phin hM hA hC x₀ h u v hxs n, lyapunov_ineq_Vn hM hA hC x₀ h u v hxs n,
   lyapunov_ineq hM A C x₀ h hu0 hv0 xs (hsafe n)⟩

end LyapunovInequality

/-! ### Convergence Theorems -/

section ConvergenceTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

omit [CompleteSpace H] in
private lemma tendsto_zero_of_tendsto_metricNorm_sq (hM : IsMetricOperator M lMin lMax)
    {w : ℕ → H} (hw : Tendsto (fun n ↦ metricNorm M (w n) ^ 2) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (by simpa using hw.div_const lMin)
    rw [le_div_iff₀' hM.pos_lower, metricNorm_sq hM]; exact hM.lower_le (w n)
  have hnorm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

omit [CompleteSpace H] in
private lemma tendsto_smul_zero_of_bdd_of_tendsto_zero {c : ℕ → ℝ} {w : ℕ → H} {B : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ B) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n ↦ c n • w n) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hw).const_mul B))
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

private lemma algEllPrev_nonneg (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) (u v : ℕ → H) (n : ℕ) :
    0 ≤ algEllPrev hM A C x₀ γ lam mu hbeta u v n := by
  cases n with
  | zero => rw [algEllPrev_zero]
  | succ k => rw [algEllPrev_succ]; exact algEll_nonneg hM hA hC x₀ h u v k

/-- **Convergence theorem (i)**: monotonicity and convergence of the Lyapunov sequence `algLyap`,
together with `algEll ... n ≤ algLyap ... (n + 1) ≤ metricNorm M (x₀ - xs) ^ 2`. -/
theorem convergence_lyap (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) :
    Antitone (algLyap hM A C x₀ γ lam mu hbeta u v xs) ∧
      (∃ L : ℝ, Tendsto (algLyap hM A C x₀ γ lam mu hbeta u v xs) atTop (𝓝 L)) ∧
      (∀ n : ℕ,
        algEll hM A C x₀ γ lam mu hbeta u v n ≤
            algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) ∧
          algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) ≤ metricNorm M (x₀ - xs) ^ 2) := by
  have hanti : Antitone (algLyap hM A C x₀ γ lam mu hbeta u v xs) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hineq := lyapunov_ineq hM A C x₀ h hu0 hv0 xs (hsafe n)
    have hphi_term : 0 ≤ 2 * γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) *
        algPhi hM A C x₀ γ lam mu hbeta u v xs n := by
      rw [mul_assoc 2]
      exact mul_nonneg (mul_nonneg zero_le_two (h.gamma_mul_lam_sub_algBalpha_nonneg n))
        (algPhi_nonneg hM hA hC x₀ h u v hxs n)
    have hzeta_term := mul_nonneg (h.one_sub_zeta_nonneg n) (algEllPrev_nonneg hM hA hC x₀ h u v n)
    linarith
  have hconv : ∃ L : ℝ, Tendsto (algLyap hM A C x₀ γ lam mu hbeta u v xs) atTop (𝓝 L) :=
    ⟨⨅ n, algLyap hM A C x₀ γ lam mu hbeta u v xs n, tendsto_atTop_ciInf hanti
      ⟨0, by rintro _ ⟨n, rfl⟩; exact lyapunov_ineq_Vn hM hA hC x₀ h u v hxs n⟩⟩
  refine ⟨hanti, hconv, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [algLyap_succ]
    have h1 := sq_nonneg (metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xs))
    have := (h.lam_pos (n + 1)).le; have := (h.gamma_pos (n + 1)).le
    have := h.algAlpha_nonneg (n + 1); have := algPhi_nonneg hM hA hC x₀ h u v hxs n
    have h2 : 0 ≤ 2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1) *
        algPhi hM A C x₀ γ lam mu hbeta u v xs n := by positivity
    linarith
  · simpa [algLyap_zero] using hanti (Nat.zero_le (n + 1))

/-- **Convergence theorem (ii), quantitative residual bound**: valid without assuming
`lam n → ∞`. -/
theorem convergence_ellVec_bound (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
      2 * lam 0 * metricNorm M (x₀ - xs) ^ 2 / ((4 - γ n * hbeta - 2 * lam 0) * lam n ^ 2) := by
  have hlyap := (convergence_lyap hM hA hC x₀ h hu0 hv0 hsafe hxs).2.2 n
  have hbd := (algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v n).trans
    (hlyap.1.trans hlyap.2)
  rw [h.algTheta_eq_of_parameters n] at hbd
  rw [le_div_iff₀ (mul_pos (h.eps_pos.trans_le (h.theta_help_bound n))
    (sq_pos_of_pos (h.lam_pos n)))]
  have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg zero_le_two h.lam0_pos.le)
  have heq : 2 * lam 0 * (((4 - γ n * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2 / 2) *
        metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2) =
      metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 *
        ((4 - γ n * hbeta - 2 * lam 0) * lam n ^ 2) := by field_simp [h.lam0_pos.ne']
  linarith

/-- **Convergence theorem (ii), vanishing limit**: when `lam n → ∞`,
`metricNorm M (algEllVec ... n) ^ 2 → 0`. -/
theorem convergence_ellVec_tendsto_zero (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (hlam_top : Tendsto lam atTop atTop) :
    Tendsto (fun n : ℕ ↦ metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2)
      atTop (𝓝 0) := by
  let K : ℝ := 2 * lam 0 * metricNorm M (x₀ - xs) ^ 2 / ε
  have hpow := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlam_top
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop hpow : Tendsto (fun n : ℕ ↦ K / lam n ^ 2) atTop (𝓝 0))
  exact (convergence_ellVec_bound hM hA hC x₀ h hu0 hv0 hsafe hxs n).trans
    ((div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two h.lam0_pos.le) (sq_nonneg _))
      (mul_pos h.eps_pos (sq_pos_of_pos (h.lam_pos n)))
      (mul_le_mul_of_nonneg_right (h.theta_help_bound n) (sq_nonneg _))).trans_eq
      (by dsimp only [K]; ring))

omit [CompleteSpace H] in
private lemma summable_of_mul_const_left {c : ℝ} (hc : c ≠ 0) {f : ℕ → ℝ}
    (hf : Summable fun n : ℕ ↦ c * f n) : Summable f := by
  have h := hf.mul_left c⁻¹
  rwa [show (fun n : ℕ ↦ c⁻¹ * (c * f n)) = f from funext fun n ↦ by field_simp [hc]] at h

/-- **Convergence theorem (iii)**: if `0 < ε₀`, then `algEll` is summable. -/
theorem convergence_summable_ell (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hε₀ : 0 < ε₀) :
    Summable (algEll hM A C x₀ γ lam mu hbeta u v) := by
  obtain ⟨xs, hxs⟩ := hZero
  refine summable_of_mul_const_left hε₀.ne' (summable_of_sum_range_le
    (c := metricNorm M (x₀ - xs) ^ 2)
    (fun n ↦ mul_nonneg hε₀.le (algEll_nonneg hM hA hC x₀ h u v n)) fun N ↦ ?_)
  have hterm : ∀ k : ℕ, ε₀ * algEllPrev hM A C x₀ γ lam mu hbeta u v k ≤
      algLyap hM A C x₀ γ lam mu hbeta u v xs k -
        algLyap hM A C x₀ γ lam mu hbeta u v xs (k + 1) := fun k ↦ by
    have hineq := lyapunov_ineq hM A C x₀ h hu0 hv0 xs (hsafe k)
    have hphi_term : 0 ≤ 2 * γ k * (lam k - algBalpha γ lam mu (k + 1) * lam (k + 1)) *
        algPhi hM A C x₀ γ lam mu hbeta u v xs k := by
      rw [mul_assoc 2]
      exact mul_nonneg (mul_nonneg zero_le_two (h.gamma_mul_lam_sub_algBalpha_nonneg k))
        (algPhi_nonneg hM hA hC x₀ h u v hxs k)
    have hle := mul_le_mul_of_nonneg_right (h.one_sub_zeta_ge k)
      (algEllPrev_nonneg hM hA hC x₀ h u v k)
    linarith
  have hshift :
      ∑ n ∈ Finset.range N, ε₀ * algEll hM A C x₀ γ lam mu hbeta u v n =
        ∑ k ∈ Finset.range (N + 1), ε₀ * algEllPrev hM A C x₀ γ lam mu hbeta u v k := by
    rw [Finset.sum_range_succ', algEllPrev_zero, mul_zero, add_zero]; simp [algEllPrev_succ]
  have htel := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦ hterm k
  rw [Finset.sum_range_sub' (fun k ↦ algLyap hM A C x₀ γ lam mu hbeta u v xs k) (N + 1),
    algLyap_zero] at htel
  linarith [lyapunov_ineq_Vn hM hA hC x₀ h u v hxs (N + 1)]

/-- **Convergence theorem (iv)**: if `0 < ε₀`, then `lam n • u n → 0`, `lam n • v n → 0`, and
`algX ... (n + 1) - algX ... n → 0`. -/
theorem convergence_tendsto_zero (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hε₀ : 0 < ε₀) :
    Tendsto (fun n : ℕ ↦ lam n • u n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lam n • v n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        algX hM A C x₀ γ lam mu hbeta u v (n + 1) -
          algX hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) := by
  have hEll0 := (convergence_summable_ell hM hA hC x₀ h hu0 hv0 hsafe hZero hε₀).tendsto_atTop_zero
  have hsafe_bd : ∀ n : ℕ,
      (ε / (2 * lam 0)) * metricNorm M (lam (n + 1) • u (n + 1)) ^ 2 +
          (ε / 4) * metricNorm M (lam (n + 1) • v (n + 1)) ^ 2 ≤
        algEll hM A C x₀ γ lam mu hbeta u v n := fun n ↦ by
    have hs := hsafe (n + 1); rw [algSafeguardedAt_def, algEllPrev_succ] at hs
    have hzeta_le : zeta (n + 1) * algEll hM A C x₀ γ lam mu hbeta u v n ≤
        algEll hM A C x₀ γ lam mu hbeta u v n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (h.zeta_le_one (n + 1))
        (algEll_nonneg hM hA hC x₀ h u v n)
    have h1 := mul_le_mul_of_nonneg_left (h.algTtheta_div_algHtheta_ge (n + 1))
      (mul_nonneg (div_nonneg (sq_nonneg (lam (n + 1))) h.lam0_pos.le)
        (sq_nonneg (metricNorm M (u (n + 1)))))
    have h2 := mul_le_mul_of_nonneg_left (h.algHtheta_div_algTheta_ge (n + 1))
      (mul_nonneg (div_nonneg (sq_nonneg (lam (n + 1))) h.lam0_pos.le)
        (sq_nonneg (metricNorm M (v (n + 1)))))
    rw [metricNorm_smul, mul_pow, sq_abs, metricNorm_smul, mul_pow, sq_abs]
    have hlu := h.lam_add_mu_eq (n + 1)
    have hc1 : (ε / (2 * lam 0)) * (lam (n + 1) ^ 2 * metricNorm M (u (n + 1)) ^ 2) =
        lam (n + 1) ^ 2 / lam 0 * metricNorm M (u (n + 1)) ^ 2 * (ε / 2) := by
      field_simp [h.lam0_pos.ne']
    have hc2 : (ε / 4) * (lam (n + 1) ^ 2 * metricNorm M (v (n + 1)) ^ 2) =
        lam (n + 1) ^ 2 / lam 0 * metricNorm M (v (n + 1)) ^ 2 * (lam 0 * ε / 4) := by
      field_simp [h.lam0_pos.ne']
    have hc3 : (lam (n + 1) + mu (n + 1)) *
          ((algTtheta γ lam mu hbeta (n + 1) / algHtheta γ lam mu hbeta (n + 1)) *
              metricNorm M (u (n + 1)) ^ 2 +
            (algHtheta γ lam mu hbeta (n + 1) / algTheta γ lam mu hbeta (n + 1)) *
              metricNorm M (v (n + 1)) ^ 2) =
        lam (n + 1) ^ 2 / lam 0 * metricNorm M (u (n + 1)) ^ 2 *
            (algTtheta γ lam mu hbeta (n + 1) / algHtheta γ lam mu hbeta (n + 1)) +
          lam (n + 1) ^ 2 / lam 0 * metricNorm M (v (n + 1)) ^ 2 *
            (algHtheta γ lam mu hbeta (n + 1) / algTheta γ lam mu hbeta (n + 1)) := by
      rw [hlu]; ring
    linarith
  have hu_tend : Tendsto (fun n : ℕ ↦ lam n • u n) atTop (𝓝 0) := by
    have hcpos : 0 < ε / (2 * lam 0) := div_pos h.eps_pos (mul_pos zero_lt_two h.lam0_pos)
    refine tendsto_zero_of_tendsto_metricNorm_sq hM ((tendsto_add_atTop_iff_nat 1).mp
      (squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa using hEll0.div_const (ε / (2 * lam 0)))))
    rw [le_div_iff₀' hcpos]
    have hv_nn : 0 ≤ (ε / 4) * metricNorm M (lam (n + 1) • v (n + 1)) ^ 2 := by
      have := h.eps_pos.le; positivity
    linarith [hsafe_bd n]
  have hv_tend : Tendsto (fun n : ℕ ↦ lam n • v n) atTop (𝓝 0) := by
    have hcpos : 0 < ε / 4 := div_pos h.eps_pos (by norm_num)
    refine tendsto_zero_of_tendsto_metricNorm_sq hM ((tendsto_add_atTop_iff_nat 1).mp
      (squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (by simpa using hEll0.div_const (ε / 4))))
    rw [le_div_iff₀' hcpos]
    have hu_nn : 0 ≤ (ε / (2 * lam 0)) * metricNorm M (lam (n + 1) • u (n + 1)) ^ 2 := by
      have := h.eps_pos.le; have := h.lam0_pos.le; positivity
    linarith [hsafe_bd n]
  refine ⟨hu_tend, hv_tend, ?_⟩
  have hellVec_tend :
      Tendsto (fun n : ℕ ↦ lam n • algEllVec hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) := by
    have hcpos : 0 < ε / (2 * lam 0) := div_pos h.eps_pos (mul_pos zero_lt_two h.lam0_pos)
    refine tendsto_zero_of_tendsto_metricNorm_sq hM (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (by simpa using hEll0.div_const (ε / (2 * lam 0))))
    rw [le_div_iff₀' hcpos, metricNorm_smul, mul_pow, sq_abs]
    have hmul := mul_le_mul_of_nonneg_right (h.algTheta_div_lam_sq_ge n)
      (mul_nonneg (div_nonneg (sq_nonneg (lam n)) zero_le_two)
        (sq_nonneg (metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n))))
    have heq1 : ε / lam 0 * (lam n ^ 2 / 2 *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2) =
        (ε / (2 * lam 0)) * (lam n ^ 2 *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2) := by
      field_simp [h.lam0_pos.ne']
    have heq2 : algTheta γ lam mu hbeta n / lam n ^ 2 * (lam n ^ 2 / 2 *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2) =
        (algTheta γ lam mu hbeta n / 2) *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 := by
      field_simp [h.lam_ne_zero n]
    linarith [algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v n]
  have hx_eq : ∀ n : ℕ,
      algX hM A C x₀ γ lam mu hbeta u v (n + 1) - algX hM A C x₀ γ lam mu hbeta u v n =
        lam n • algEllVec hM A C x₀ γ lam mu hbeta u v n -
          (algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • (lam n • u n) -
          ((2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) • (lam n • v n) :=
    fun n ↦ by
      have hsm := congrArg (fun z : H ↦ lam n • z)
        (lemma_ell_n_eq_iii hM A C x₀ γ lam mu hbeta u v (h.lam_ne_zero n)
          (h.algTheta_ne_zero n) (h.algHtheta_ne_zero n))
      rw [smul_add, smul_add, smul_smul, mul_one_div_cancel (h.lam_ne_zero n), one_smul,
        smul_comm (lam n), smul_comm (lam n)] at hsm
      rw [hsm]; abel
  have hterm1 := tendsto_smul_zero_of_bdd_of_tendsto_zero h.abs_algTtheta_div_algHtheta_le hu_tend
  have hterm2 := tendsto_smul_zero_of_bdd_of_tendsto_zero h.abs_two_sub_mul_div_algTheta_le hv_tend
  have ht : Tendsto (fun n : ℕ ↦ lam n • algEllVec hM A C x₀ γ lam mu hbeta u v n -
      (algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • (lam n • u n) -
      ((2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) •
        (lam n • v n)) atTop (𝓝 0) := by
    simpa only [sub_zero] using (hellVec_tend.sub hterm1).sub hterm2
  exact ht.congr fun n ↦ (hx_eq n).symm

/-- **Convergence theorem (v)**: if `0 < ε₁`, then `algPhi ... xs` is summable. -/
theorem convergence_summable_phi (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (hε₁ : 0 < ε₁) :
    Summable (algPhi hM A C x₀ γ lam mu hbeta u v xs) := by
  have h2ε₁ : 0 < 2 * ε₁ := mul_pos zero_lt_two hε₁
  refine summable_of_mul_const_left h2ε₁.ne' (summable_of_sum_range_le
    (c := metricNorm M (x₀ - xs) ^ 2)
    (fun n ↦ mul_nonneg h2ε₁.le (algPhi_nonneg hM hA hC x₀ h u v hxs n)) fun N ↦ ?_)
  have hterm : ∀ k : ℕ, (2 * ε₁) * algPhi hM A C x₀ γ lam mu hbeta u v xs k ≤
      algLyap hM A C x₀ γ lam mu hbeta u v xs k -
        algLyap hM A C x₀ γ lam mu hbeta u v xs (k + 1) := fun k ↦ by
    have hineq := lyapunov_ineq hM A C x₀ h hu0 hv0 xs (hsafe k)
    have hzeta_term := mul_nonneg (h.one_sub_zeta_nonneg k) (algEllPrev_nonneg hM hA hC x₀ h u v k)
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.gamma_mul_lam_sub_algBalpha_ge k) zero_le_two)
      (algPhi_nonneg hM hA hC x₀ h u v hxs k)
    linarith
  have htel := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hterm k
  rw [Finset.sum_range_sub' (fun k ↦ algLyap hM A C x₀ γ lam mu hbeta u v xs k) N, algLyap_zero]
    at htel
  linarith [lyapunov_ineq_Vn hM hA hC x₀ h u v hxs N]

/-- **Convergence theorem (vi)**: if `0 < ε₁` and `β < hbeta`, then
`metricNorm M (algY ... n - algP ... n) ^ 2` is summable. -/
theorem convergence_summable_sub_sq (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hε₁ : 0 < ε₁) (hβ_lt : β < hbeta) :
    Summable (fun n : ℕ ↦
      metricNorm M (algY hM A C x₀ γ lam mu hbeta u v n -
        algP hM A C x₀ γ lam mu hbeta u v n) ^ 2) := by
  obtain ⟨xs, hxs⟩ := hZero
  have hΦ := convergence_summable_phi hM hA hC x₀ h hu0 hv0 hsafe hxs hε₁
  rcases h.beta_nonneg.eq_or_lt with hβ0 | hβ_pos
  · have hcpos : 0 < hbeta / 4 := div_pos h.hbeta_pos (by norm_num)
    refine summable_of_mul_const_left hcpos.ne' (Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg hcpos.le (sq_nonneg _)) (fun n ↦ ?_) hΦ)
    have hlo := lyapunov_ineq_phin_of_zero hM hA hC hβ0.symm x₀ h u v hxs n
    rwa [show algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n =
        -(algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) by abel,
      metricNorm_neg] at hlo
  · let a : ℕ → H := fun n ↦
      (2 / hbeta) • (C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs) +
        M (algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n)
    let b : ℕ → H := fun n ↦ C (algY hM A C x₀ γ lam mu hbeta u v n) - C xs
    have hc1 : 0 < hbeta / 4 := div_pos h.hbeta_pos (by norm_num)
    have hc2 : 0 < (hbeta - β) / (hbeta * β) :=
      div_pos (sub_pos.mpr hβ_lt) (mul_pos h.hbeta_pos hβ_pos)
    have ha_sum : Summable (fun n : ℕ ↦ metricNorm (metricInv hM) (a n) ^ 2) :=
      summable_of_mul_const_left hc1.ne' (Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg hc1.le (sq_nonneg (metricNorm (metricInv hM) (a n))))
        (fun n ↦ by
          have hlo := lyapunov_ineq_phin_of_pos hM hA hC hβ_pos x₀ h u v hxs n
          linarith [mul_nonneg hc2.le (sq_nonneg (metricNorm (metricInv hM) (b n)))]) hΦ)
    have hb_sum : Summable (fun n : ℕ ↦ metricNorm (metricInv hM) (b n) ^ 2) :=
      summable_of_mul_const_left hc2.ne' (Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg hc2.le (sq_nonneg (metricNorm (metricInv hM) (b n))))
        (fun n ↦ by
          have hlo := lyapunov_ineq_phin_of_pos hM hA hC hβ_pos x₀ h u v hxs n
          linarith [mul_nonneg hc1.le (sq_nonneg (metricNorm (metricInv hM) (a n)))]) hΦ)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((ha_sum.mul_left 2).add (hb_sum.mul_left (2 * (2 / hbeta) ^ 2)))
    have hnorm_eq : metricNorm M (algY hM A C x₀ γ lam mu hbeta u v n -
          algP hM A C x₀ γ lam mu hbeta u v n) =
        metricNorm (metricInv hM) (a n - (2 / hbeta) • b n) := by
      rw [show a n - (2 / hbeta) • b n = M (algP hM A C x₀ γ lam mu hbeta u v n -
            algY hM A C x₀ γ lam mu hbeta u v n) by dsimp only [a, b]; abel,
        metricNorm_metricInv_apply_metric hM,
        show algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n =
          -(algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n) by abel,
        metricNorm_neg]
    have htri : metricNorm (metricInv hM) (a n - (2 / hbeta) • b n) ≤
        metricNorm (metricInv hM) (a n) + (2 / hbeta) * metricNorm (metricInv hM) (b n) := by
      rw [metricNorm_metricInv_eq_metricNorm_apply hM, map_sub, map_smul,
        metricNorm_metricInv_eq_metricNorm_apply hM, metricNorm_metricInv_eq_metricNorm_apply hM,
        sub_eq_add_neg]
      calc metricNorm M (metricInv hM (a n) + -((2 / hbeta) • metricInv hM (b n)))
          ≤ metricNorm M (metricInv hM (a n)) +
              metricNorm M (-((2 / hbeta) • metricInv hM (b n))) := metricNorm_add_le hM _ _
        _ = metricNorm M (metricInv hM (a n)) +
              (2 / hbeta) * metricNorm M (metricInv hM (b n)) := by
            rw [metricNorm_neg, metricNorm_smul, abs_of_pos (div_pos zero_lt_two h.hbeta_pos)]
    rw [hnorm_eq]
    have hsq1 := pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2
    nlinarith [sq_nonneg (metricNorm (metricInv hM) (a n) -
      (2 / hbeta) * metricNorm (metricInv hM) (b n))]

/-- **Convergence theorem (vii)**: weak convergence of `algP` to some solution in
`zeroSet (opAdd A (ofFun C))` when `lam` is bounded above and the residual differences vanish. -/
theorem convergence_weak_of_bddAbove (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hlam_bdd : BddAbove (Set.range lam))
    (hpx : Tendsto (fun n : ℕ ↦
      algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0))
    (hyp : Tendsto (fun n : ℕ ↦
      algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0))
    (hzp : Tendsto (fun n : ℕ ↦
      algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0)) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (algP hM A C x₀ γ lam mu hbeta u v n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hEll0 := (convergence_summable_ell hM hA hC x₀ h hu0 hv0 hsafe hZero hε₀).tendsto_atTop_zero
  obtain ⟨Λ, hΛ⟩ := hlam_bdd
  have hlim : ∀ z ∈ zeroSet (opAdd A (ofFun C)), ∃ l : ℝ, Tendsto (fun n : ℕ ↦
      metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n - z)) atTop (𝓝 l) := by
    intro z hz
    obtain ⟨_, ⟨L, hL⟩, _⟩ := convergence_lyap hM hA hC x₀ h hu0 hv0 hsafe hz
    have hΦ0 := (convergence_summable_phi hM hA hC x₀ h hu0 hv0 hsafe hz hε₁).tendsto_atTop_zero
    let B := 2 * Λ * ((4 - 2 * lam 0 - ε) / hbeta)
    have hphi_prod : Tendsto (fun n : ℕ ↦
        2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1) *
          algPhi hM A C x₀ γ lam mu hbeta u v z n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by
          have := (h.lam_pos (n + 1)).le; have := (h.gamma_pos (n + 1)).le
          have := h.algAlpha_nonneg (n + 1); have := algPhi_nonneg hM hA hC x₀ h u v hz n
          positivity)
        (fun n ↦ mul_le_mul_of_nonneg_right (by
          have hlam_nn := (h.lam_pos (n + 1)).le; have hgam_nn := (h.gamma_pos (n + 1)).le
          have hlam_le := hΛ (Set.mem_range_self (n + 1))
          calc 2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1)
              ≤ 2 * lam (n + 1) * γ (n + 1) * 1 :=
                mul_le_mul_of_nonneg_left (h.algAlpha_le_one (n + 1)) (by positivity)
            _ ≤ B := by
                rw [mul_one]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_le zero_le_two)
                  (h.gamma_le_div (n + 1)) hgam_nn (mul_nonneg zero_le_two (hlam_nn.trans hlam_le)))
          (algPhi_nonneg hM hA hC x₀ h u v hz n)) (by simpa using hΦ0.const_mul B)
    have hlyap_diff : Tendsto (fun n : ℕ ↦
        algLyap hM A C x₀ γ lam mu hbeta u v z (n + 1) - 2 * lam (n + 1) * γ (n + 1) *
          algAlpha lam mu (n + 1) * algPhi hM A C x₀ γ lam mu hbeta u v z n -
          algEll hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 L) := by
      simpa only [sub_zero] using (((tendsto_add_atTop_iff_nat 1).mpr hL).sub hphi_prod).sub hEll0
    have hx_sq_succ : Tendsto (fun n : ℕ ↦
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - z) ^ 2) atTop (𝓝 L) :=
      hlyap_diff.congr fun n ↦ by rw [algLyap_succ]; ring
    have hx_sq : Tendsto (fun n : ℕ ↦
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v n - z) ^ 2) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mp hx_sq_succ
    have hx_norm : Tendsto (fun n : ℕ ↦
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v n - z)) atTop (𝓝 (Real.sqrt L)) :=
      ((Real.continuous_sqrt.tendsto L).comp hx_sq).congr fun n ↦
        Real.sqrt_sq (metricNorm_nonneg M _)
    have hpx_m : Tendsto (fun n : ℕ ↦ metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n -
        algX hM A C x₀ γ lam mu hbeta u v n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((continuous_metricNorm M).tendsto 0).comp hpx
    have hdiff_m : Tendsto (fun n : ℕ ↦
        metricNorm M (algP hM A C x₀ γ lam mu hbeta u v n - z) -
          metricNorm M (algX hM A C x₀ γ lam mu hbeta u v n - z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hpx_m
      rw [Real.norm_eq_abs, abs_le]
      have h1 := metricNorm_add_le hM
        (algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n)
        (algX hM A C x₀ γ lam mu hbeta u v n - z)
      have h2 := metricNorm_add_le hM
        (algX hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n)
        (algP hM A C x₀ γ lam mu hbeta u v n - z)
      rw [sub_add_sub_cancel] at h1 h2
      rw [show algX hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n =
          -(algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n) by abel,
        metricNorm_neg] at h2
      constructor <;> linarith
    exact ⟨Real.sqrt L, by simpa only [zero_add, sub_add_cancel] using hdiff_m.add hx_norm⟩
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xBar : H,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (algP hM A C x₀ γ lam mu hbeta u v (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) → xBar ∈ zeroSet (opAdd A (ofFun C)) := by
    intro φ hφ xBar hpφ
    let w : ℕ → H := fun k ↦ (1 / γ (φ k)) • M (algZ hM A C x₀ γ lam mu hbeta u v (φ k) -
        algP hM A C x₀ γ lam mu hbeta u v (φ k)) +
      (C (algP hM A C x₀ γ lam mu hbeta u v (φ k)) - C (algY hM A C x₀ γ lam mu hbeta u v (φ k)))
    have hw_mem : ∀ k : ℕ, w k ∈ opAdd A (ofFun C) (algP hM A C x₀ γ lam mu hbeta u v (φ k)) :=
      fun k ↦ ⟨(1 / γ (φ k)) • M (algZ hM A C x₀ γ lam mu hbeta u v (φ k) -
            algP hM A C x₀ γ lam mu hbeta u v (φ k)) -
          C (algY hM A C x₀ γ lam mu hbeta u v (φ k)),
        algP_mem_sub hM hA C x₀ γ lam mu hbeta u v (h.gamma_pos (φ k)),
        C (algP hM A C x₀ γ lam mu hbeta u v (φ k)), rfl, by dsimp only [w]; abel⟩
    have hw1 : Tendsto (fun k : ℕ ↦ (1 / γ (φ k)) • M (algZ hM A C x₀ γ lam mu hbeta u v (φ k) -
        algP hM A C x₀ γ lam mu hbeta u v (φ k))) atTop (𝓝 0) := by
      have hM_tend : Tendsto (fun k : ℕ ↦ M (algZ hM A C x₀ γ lam mu hbeta u v (φ k) -
          algP hM A C x₀ γ lam mu hbeta u v (φ k))) atTop (𝓝 0) := by
        have ht := (M.continuous.tendsto 0).comp (hzp.comp hφ.tendsto_atTop); rwa [map_zero] at ht
      refine tendsto_smul_zero_of_bdd_of_tendsto_zero (B := hbeta / ε) (fun k ↦ ?_) hM_tend
      rw [abs_of_pos (one_div_pos.mpr (h.gamma_pos (φ k)))]
      exact (one_div_le_one_div_of_le (div_pos h.eps_pos h.hbeta_pos)
        (h.gamma_ge_div (φ k))).trans_eq (one_div_div ε hbeta)
    have hw2 : Tendsto (fun k : ℕ ↦ C (algP hM A C x₀ γ lam mu hbeta u v (φ k)) -
        C (algY hM A C x₀ γ lam mu hbeta u v (φ k))) atTop (𝓝 0) := by
      have hnorm0 := tendsto_zero_iff_norm_tendsto_zero.mp (hyp.comp hφ.tendsto_atTop)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (by simpa using hnorm0.const_mul (Real.toNNReal (β * lMax) : ℝ)))
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (algY ..) (algP ..)]
      exact (hC.lipschitzWith h.beta_nonneg).dist_le_mul _ _
    have hmax := isMaximalMonotone_opAdd_ofFun_of_isDualMetricCocoercive hM h.beta_nonneg hA hC
    exact hmax.mem_of_tendsto_toWeakSpace_of_tendsto hpφ
      (by simpa only [add_zero] using hw1.add hw2) hw_mem
  obtain ⟨xBar, hxBar, -⟩ := opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub hM hZero hlim
    hcluster
  exact ⟨xBar, hxBar⟩

/-- **Convergence theorem (viii)**: weak convergence of `algP` to some solution in
`zeroSet (opAdd A (ofFun C))` when `lam` is constant. -/
theorem convergence_weak_of_const_lam (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hlam_const : ∀ n : ℕ, lam n = lam 0) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (algP hM A C x₀ γ lam mu hbeta u v n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hlam_bdd : BddAbove (Set.range lam) :=
    ⟨lam 0, Set.forall_mem_range.mpr fun n ↦ (hlam_const n).le⟩
  have hmu0 : ∀ n : ℕ, mu n = 0 := fun n ↦ by
    rw [h.mu_eq n, hlam_const n]; field_simp [h.lam0_pos.ne']; ring
  have halpha0 : ∀ n : ℕ, algAlpha lam mu n = 0 := fun n ↦ by
    rw [algAlpha_def, hmu0 n, zero_div]
  have hbalpha0 : ∀ n : ℕ, algBalpha γ lam mu n = 0 := fun n ↦ by
    rw [algBalpha_def, hmu0 n, mul_zero, zero_div]
  obtain ⟨hu_lam, hv_lam, hx_diff⟩ :=
    convergence_tendsto_zero hM hA hC x₀ h hu0 hv0 hsafe hZero hε₀
  have hu0_tend : Tendsto u atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / lam 0) • (lam n • u n)) atTop (𝓝 0) := by
      simpa only [smul_zero] using hu_lam.const_smul (1 / lam 0)
    exact ht.congr fun n ↦ by
      rw [smul_smul, hlam_const n, one_div_mul_cancel h.lam0_pos.ne', one_smul]
  have hv0_tend : Tendsto v atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / lam 0) • (lam n • v n)) atTop (𝓝 0) := by
      simpa only [smul_zero] using hv_lam.const_smul (1 / lam 0)
    exact ht.congr fun n ↦ by
      rw [smul_smul, hlam_const n, one_div_mul_cancel h.lam0_pos.ne', one_smul]
  have hEll0 := (convergence_summable_ell hM hA hC x₀ h hu0 hv0 hsafe hZero hε₀).tendsto_atTop_zero
  have hellVec0 : Tendsto (algEllVec hM A C x₀ γ lam mu hbeta u v) atTop (𝓝 0) := by
    have hcpos : 0 < ε * lam 0 / 2 := div_pos (mul_pos h.eps_pos h.lam0_pos) zero_lt_two
    refine tendsto_zero_of_tendsto_metricNorm_sq hM (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (by simpa using hEll0.div_const (ε * lam 0 / 2)))
    rw [le_div_iff₀' hcpos]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.algTheta_ge n) zero_le_two)
      (sq_nonneg _)).trans (algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v n)
  have hpx : Tendsto (fun n : ℕ ↦
      algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n =
          algEllVec hM A C x₀ γ lam mu hbeta u v n -
            (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n +
            (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n := fun n ↦ by
      rw [algEllVec_def, halpha0 n, zero_smul, add_zero]; abel
    have hbdd_u : ∀ n : ℕ, |γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n| ≤ 4 / ε :=
      fun n ↦ by
        rw [show γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n =
            (γ n * hbeta) * (lam n ^ 2 / algHtheta γ lam mu hbeta n) by ring, abs_mul]
        have h1 : |γ n * hbeta| ≤ 4 := by
          rw [abs_of_pos (h.eps_pos.trans_le (h.gamma_hbeta_bound n).1)]
          exact (h.gamma_hbeta_lt_four n).le
        exact (mul_le_mul h1 (h.abs_lam_sq_div_algHtheta_le n) (abs_nonneg _)
          zero_le_four).trans_eq (by ring)
    have hbdd_v : ∀ n : ℕ,
        |2 * algBtheta lam mu n / algTheta γ lam mu hbeta n| ≤ 2 * |1 - lam 0| / ε :=
      fun n ↦ by
        rw [show 2 * algBtheta lam mu n / algTheta γ lam mu hbeta n =
            2 * (algBtheta lam mu n / algTheta γ lam mu hbeta n) by ring, abs_mul,
          abs_of_pos zero_lt_two, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h.abs_algBtheta_div_algTheta_le n) zero_le_two
    have hu_sm := tendsto_smul_zero_of_bdd_of_tendsto_zero hbdd_u hu0_tend
    have hv_sm := tendsto_smul_zero_of_bdd_of_tendsto_zero hbdd_v hv0_tend
    have ht : Tendsto (fun n : ℕ ↦ algEllVec hM A C x₀ γ lam mu hbeta u v n -
        (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n +
        (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n) atTop (𝓝 0) := by
      simpa only [sub_zero, add_zero] using (hellVec0.sub hu_sm).add hv_sm
    exact ht.congr fun n ↦ (heq n).symm
  have hzp : Tendsto (fun n : ℕ ↦
      algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ -(1 / lam 0) •
        (algX hM A C x₀ γ lam mu hbeta u v (n + 1) -
          algX hM A C x₀ γ lam mu hbeta u v n)) atTop (𝓝 0) := by
      simpa only [smul_zero] using hx_diff.const_smul (-(1 / lam 0))
    exact ht.congr fun n ↦ by
      rw [algX_succ, hbalpha0 n, zero_mul, zero_smul, add_zero, add_sub_cancel_left,
        hlam_const n, neg_smul, smul_smul, one_div_mul_cancel h.lam0_pos.ne', one_smul, neg_sub]
  have hyp : Tendsto (fun n : ℕ ↦
      algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ u n -
        (algP hM A C x₀ γ lam mu hbeta u v n -
          algX hM A C x₀ γ lam mu hbeta u v n)) atTop (𝓝 0) := by
      simpa only [sub_zero] using hu0_tend.sub hpx
    exact ht.congr fun n ↦ by rw [algY_eq, halpha0 n, zero_smul, add_zero]; abel
  exact convergence_weak_of_bddAbove hM hA hC x₀ h hu0 hv0 hsafe hZero hε₀ hε₁ hlam_bdd hpx
    hyp hzp

/-- Combined convergence theorem packaging parts (i)--(viii) (with parts (vii) and (viii)
repaired to yield weak convergence to an existentially quantified solution in
`zeroSet (opAdd A (ofFun C))`). -/
theorem thm_convergence (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta) {u v : ℕ → H} (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (hsafe : ∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) :
    (Antitone (algLyap hM A C x₀ γ lam mu hbeta u v xs) ∧
      (∃ L : ℝ, Tendsto (algLyap hM A C x₀ γ lam mu hbeta u v xs) atTop (𝓝 L)) ∧
      (∀ n : ℕ, algEll hM A C x₀ γ lam mu hbeta u v n ≤
          algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) ∧
        algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) ≤ metricNorm M (x₀ - xs) ^ 2)) ∧
    ((∀ n : ℕ, metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 ≤
        2 * lam 0 * metricNorm M (x₀ - xs) ^ 2 / ((4 - γ n * hbeta - 2 * lam 0) * lam n ^ 2)) ∧
      (Tendsto lam atTop atTop →
        Tendsto (fun n : ℕ ↦ metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2)
          atTop (𝓝 0))) ∧
    (0 < ε₀ → Summable (algEll hM A C x₀ γ lam mu hbeta u v)) ∧
    (0 < ε₀ → Tendsto (fun n : ℕ ↦ lam n • u n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lam n • v n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ algX hM A C x₀ γ lam mu hbeta u v (n + 1) -
        algX hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0)) ∧
    (0 < ε₁ → Summable (algPhi hM A C x₀ γ lam mu hbeta u v xs)) ∧
    (0 < ε₁ → β < hbeta → Summable (fun n : ℕ ↦
      metricNorm M (algY hM A C x₀ γ lam mu hbeta u v n -
        algP hM A C x₀ γ lam mu hbeta u v n) ^ 2)) ∧
    (0 < ε₀ → 0 < ε₁ → BddAbove (Set.range lam) →
      Tendsto (fun n : ℕ ↦ algP hM A C x₀ γ lam mu hbeta u v n -
        algX hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ algY hM A C x₀ γ lam mu hbeta u v n -
        algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ algZ hM A C x₀ γ lam mu hbeta u v n -
        algP hM A C x₀ γ lam mu hbeta u v n) atTop (𝓝 0) →
      ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
        Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (algP hM A C x₀ γ lam mu hbeta u v n)) atTop
          (𝓝 (toWeakSpace ℝ H xBar))) ∧
    (0 < ε₀ → 0 < ε₁ → (∀ n : ℕ, lam n = lam 0) →
      ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
        Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (algP hM A C x₀ γ lam mu hbeta u v n)) atTop
          (𝓝 (toWeakSpace ℝ H xBar))) :=
  ⟨convergence_lyap hM hA hC x₀ h hu0 hv0 hsafe hxs,
   ⟨fun n ↦ convergence_ellVec_bound hM hA hC x₀ h hu0 hv0 hsafe hxs n,
    fun htop ↦ convergence_ellVec_tendsto_zero hM hA hC x₀ h hu0 hv0 hsafe hxs htop⟩,
   fun hε₀ ↦ convergence_summable_ell hM hA hC x₀ h hu0 hv0 hsafe ⟨xs, hxs⟩ hε₀,
   fun hε₀ ↦ convergence_tendsto_zero hM hA hC x₀ h hu0 hv0 hsafe ⟨xs, hxs⟩ hε₀,
   fun hε₁ ↦ convergence_summable_phi hM hA hC x₀ h hu0 hv0 hsafe hxs hε₁,
   fun hε₁ hβ_lt ↦ convergence_summable_sub_sq hM hA hC x₀ h hu0 hv0 hsafe ⟨xs, hxs⟩ hε₁ hβ_lt,
   fun hε₀ hε₁ hbdd hpx hyp hzp ↦ convergence_weak_of_bddAbove hM hA hC x₀ h hu0 hv0 hsafe
     ⟨xs, hxs⟩ hε₀ hε₁ hbdd hpx hyp hzp,
   fun hε₀ hε₁ hconst ↦ convergence_weak_of_const_lam hM hA hC x₀ h hu0 hv0 hsafe
     ⟨xs, hxs⟩ hε₀ hε₁ hconst⟩

private lemma trivial_algP_eq_zero (n : ℕ) :
    algP (isMetricOperator_id (H := ℝ)) (ofFun (0 : ℝ → ℝ)) (fun _ ↦ 0) 0
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 (fun _ ↦ 0) (fun _ ↦ 0) n = 0 := by
  let hM := isMetricOperator_id (H := ℝ); let A := ofFun (0 : ℝ → ℝ)
  let C : ℝ → ℝ := fun _ ↦ 0; let γ : ℕ → ℝ := fun _ ↦ 1
  let mu : ℕ → ℝ := fun _ ↦ 0; let u : ℕ → ℝ := fun _ ↦ 0
  have hstate : ∀ k : ℕ, algX hM A C 0 γ γ mu 1 u u k = 0 ∧
      algYPrev hM A C 0 γ γ mu 1 u u k = 0 ∧ algZPrev hM A C 0 γ γ mu 1 u u k = 0 ∧
      algPPrev hM A C 0 γ γ mu 1 u u k = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨algX_zero .., algYPrev_zero .., algZPrev_zero .., algPPrev_zero ..⟩
    | succ m ih =>
      have hy : algY hM A C 0 γ γ mu 1 u u m = 0 := by rw [algY_eq, ih.1, ih.2.1]; simp [u]
      have hz : algZ hM A C 0 γ γ mu 1 u u m = 0 := by
        rw [algZ_eq, ih.1, ih.2.2.1, ih.2.2.2]; simp [u]
      have hp0 : (0 : ℝ) = precondResolvent (ContinuousLinearMap.id ℝ ℝ) A 1 0 :=
        (isMaximalMonotone_zero.eq_precondResolvent_iff hM zero_lt_one).mpr (by simp)
      have hp : algP hM A C 0 γ γ mu 1 u u m = 0 := by
        rw [algP_eq, hy, hz]; simpa [C, γ] using hp0.symm
      have hx : algX hM A C 0 γ γ mu 1 u u (m + 1) = 0 := by
        rw [algX_succ, ih.1, ih.2.2.1, ih.2.2.2, hp, hz]; simp [γ]
      exact ⟨hx, (algYPrev_succ ..).trans hy, (algZPrev_succ ..).trans hz,
        (algPPrev_succ ..).trans hp⟩
  exact (algPPrev_succ ..).symm.trans (hstate (n + 1)).2.2.2

/-- Counterexample witnessing why parts (vii) and (viii) of the convergence theorem require an
existential limit `xBar ∈ zeroSet (opAdd A (ofFun C))` rather than an arbitrary fixed solution
`xs`: on `H = ℝ` with `M = id`, `A = 0`, `C = 0`, `x₀ = 0`, and `xs = 1 ∈ zeroSet (A + C) = ℝ`,
all hypotheses hold with constant `lam = 1` and `ε₀ = ε₁ = 1 / 2 > 0`, yet `algP ... n = 0`
for all `n`, so `algP` does not converge weakly to `xs = 1`. -/
theorem erratum_convergence_arbitrary_xs_counterexample :
    ∃ (M : ℝ →L[ℝ] ℝ) (lMin lMax : ℝ) (hM : IsMetricOperator M lMin lMax)
      (A : ℝ → Set ℝ) (C : ℝ → ℝ) (β hbeta ε ε₀ ε₁ : ℝ) (γ lam mu zeta : ℕ → ℝ)
      (x₀ : ℝ) (u v : ℕ → ℝ) (xs : ℝ),
      IsMaximalMonotone A ∧ IsDualMetricCocoercive hM β C ∧
      ParametersAssum β hbeta ε ε₀ ε₁ γ lam mu zeta ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
      (∀ n : ℕ, lam n = lam 0) ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ n : ℕ, algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n) ∧
      xs ∈ zeroSet (opAdd A (ofFun C)) ∧ (∀ n : ℕ, algP hM A C x₀ γ lam mu hbeta u v n = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ toWeakSpace ℝ ℝ (algP hM A C x₀ γ lam mu hbeta u v n)) atTop
        (𝓝 (toWeakSpace ℝ ℝ xs)) := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, 1, 1, isMetricOperator_id, ofFun (0 : ℝ → ℝ),
    (fun _ ↦ 0), 0, 1, 1 / 2, 1 / 2, 1 / 2, (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 0),
    (fun _ ↦ 0), 0, (fun _ ↦ 0), (fun _ ↦ 0), 1,
    isMaximalMonotone_zero, fun _ _ ↦ by simp,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num, by norm_num⟩,
    by norm_num, by norm_num, fun _ ↦ rfl, rfl, rfl, fun _ ↦ by simp [algSafeguardedAt_def],
    ⟨0, rfl, 0, rfl, add_zero 0⟩, trivial_algP_eq_zero, ?_⟩
  intro htend
  have hp : (fun n : ℕ ↦ toWeakSpace ℝ ℝ (algP (isMetricOperator_id (H := ℝ))
      (ofFun (0 : ℝ → ℝ)) (fun _ ↦ 0) 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1
      (fun _ ↦ 0) (fun _ ↦ 0) n)) = fun _ ↦ toWeakSpace ℝ ℝ (0 : ℝ) := by
    ext n; rw [trivial_algP_eq_zero n]
  rw [hp] at htend
  have h01 := (toWeakSpace ℝ ℝ).injective (tendsto_nhds_unique htend tendsto_const_nhds)
  norm_num at h01

end ConvergenceTheorem

end Papers.arxiv_2208_05498
