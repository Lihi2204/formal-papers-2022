module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.StochasticComplexity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linesearch Inexact Newton-CG with Controllable Function Noise (Section 4.1)

Formalizes Section 4.1 of Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`):
- Armijo condition (eq. (31)), **Algorithm 4.1** step-size
  update `decreasingNoiseStepUpdate`, and unit-step bridge `decreasingNoiseStepUpdate_unit_eq`;
- **Lemma 4.1**, **Lemma 4.2**, **Lemma 4.3**, and **Theorem 4.4** (`main.tex:767-813`, eq. (33))
  instantiated on the Algorithm 4.1 process (`theorem4_4_expected_hitting_time`,
  `theorem4_4_expected_hitting_time_gridfree`, `theorem4_4_expected_hitting_time_integral`)
  with log-base and grid identities;
- Counterexamples (including `erratum_tbar_gt_tau_tmax_violates_item_ii`) and joint non-vacuity
  witness.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2205_06710

section Algorithm4_1

variable {n : ℕ}

/-- Hyperparameters of **Algorithm 4.1** (`main.tex:655, 662-663, 682`):
`c, η_bar, τ ∈ (0, 1)`, `θ > 0` with `2 * θ < c` and `c + 2 * θ < 1`, and `t_max > 0`. -/
structure DecreasingNoiseParams where
  /-- Armijo sufficient-decrease slope constant `c ∈ (0, 1)`. -/
  c : ℝ
  /-- Upper bound `η_bar ∈ (0, 1)` on the inexact-Newton forcing term `η_k`. -/
  etaBar : ℝ
  /-- Backtracking contraction factor `τ ∈ (0, 1)`. -/
  tau : ℝ
  /-- Controllable function-noise factor `θ > 0` satisfying `2 * θ < c` and `c + 2 * θ < 1`. -/
  theta : ℝ
  /-- Maximum admissible step size `t_max > 0`. -/
  tMax : ℝ
  hc_pos : 0 < c
  hc_lt : c < 1
  heta_pos : 0 < etaBar
  heta_lt : etaBar < 1
  htau_pos : 0 < tau
  htau_lt : tau < 1
  htheta_pos : 0 < theta
  htheta_lt : 2 * theta < c
  htheta_sum : c + 2 * theta < 1
  htmax_pos : 0 < tMax

/-- Armijo condition on noisy function evaluations (eq. (31)):
`ftilde (x + t • s) ≤ ftilde x + c * t * ⟪s, g⟫_ℝ`. -/
@[expose] def decreasingNoiseArmijo (params : DecreasingNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ) (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ

theorem decreasingNoiseArmijo_def (params : DecreasingNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ) (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    decreasingNoiseArmijo params ftilde x g s t ↔
      ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ :=
  show (ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ) ↔ _ from Iff.rfl

/-- Step 4 iterate and step-size update of **Algorithm 4.1** (`main.tex:670-672`),
using `min params.tMax (params.tau⁻¹ * t)` so `t_{k+1} ∈ (0, t_max]`. -/
noncomputable def decreasingNoiseStepUpdate (params : DecreasingNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  if ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ then
    (x + t • s, min params.tMax (params.tau⁻¹ * t))
  else (x, params.tau * t)

theorem decreasingNoiseStepUpdate_succ (params : DecreasingNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ} {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hsuff : decreasingNoiseArmijo params ftilde x g s t) :
    decreasingNoiseStepUpdate params ftilde x g s t =
      (x + t • s, min params.tMax (params.tau⁻¹ * t)) := by
  have h : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ := hsuff
  simp [decreasingNoiseStepUpdate, h]

theorem decreasingNoiseStepUpdate_fail (params : DecreasingNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ} {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hfail : ¬ decreasingNoiseArmijo params ftilde x g s t) :
    decreasingNoiseStepUpdate params ftilde x g s t = (x, params.tau * t) := by
  have h : ¬ ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ := hfail
  simp [decreasingNoiseStepUpdate, h]

/-- Step-size invariant `t_{k+1} ∈ (0, t_max]` preserved by `decreasingNoiseStepUpdate`. -/
theorem decreasingNoiseStepUpdate_stepsize_mem (params : DecreasingNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ) (x g s : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ params.tMax) :
    0 < (decreasingNoiseStepUpdate params ftilde x g s t).2 ∧
      (decreasingNoiseStepUpdate params ftilde x g s t).2 ≤ params.tMax := by
  by_cases hsuff : decreasingNoiseArmijo params ftilde x g s t
  · rw [decreasingNoiseStepUpdate_succ params hsuff]
    exact ⟨lt_min params.htmax_pos (mul_pos (inv_pos.mpr params.htau_pos) ht_pos), min_le_left _ _⟩
  · rw [decreasingNoiseStepUpdate_fail params hsuff]
    exact ⟨mul_pos params.htau_pos ht_pos,
      (mul_le_mul params.htau_lt.le ht_le ht_pos.le zero_le_one).trans_eq (one_mul _)⟩

/-- When `t ≤ τ * t_max` and the step succeeds, `min t_max (τ⁻¹ * t) = τ⁻¹ * t`. -/
theorem decreasingNoiseStepUpdate_stepsize_eq_inv_mul (params : DecreasingNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ} {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht_le : t ≤ params.tau * params.tMax)
    (hsuff : decreasingNoiseArmijo params ftilde x g s t) :
    (decreasingNoiseStepUpdate params ftilde x g s t).2 = params.tau⁻¹ * t := by
  rw [decreasingNoiseStepUpdate_succ params hsuff]
  refine min_eq_right ?_; rw [inv_mul_eq_div, div_le_iff₀ params.htau_pos]; linarith

/-- When `t_max = 1` and `t = 1`, an accepted step preserves the unit step size `1`
(connecting **Algorithm 4.1** to `LocalConvergence.lean`). -/
theorem decreasingNoiseStepUpdate_unit_eq (params : DecreasingNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ} {x g s : EuclideanSpace ℝ (Fin n)}
    (htmax : params.tMax = 1) (hsuff : decreasingNoiseArmijo params ftilde x g s 1) :
    decreasingNoiseStepUpdate params ftilde x g s 1 = (x + (1 : ℝ) • s, 1) := by
  rw [decreasingNoiseStepUpdate_succ params hsuff, htmax, mul_one,
    min_eq_left ((one_le_inv₀ params.htau_pos).mpr params.htau_lt.le)]

end Algorithm4_1

section DecreasingNoiseComplexity

variable {n : ℕ}

/-- Sufficient-decrease threshold
`t_bar = 2 * lam1 * ((1 - η_bar) / lamN) * (1 - c - 2 * θ) / (((1 - η_bar) / lamN) * lamN + 2)` in
**Lemma 4.1**. -/
@[expose] noncomputable def decreasingNoiseTBar
    (params : DecreasingNoiseParams) (lam1 lamN : ℝ) : ℝ :=
  2 * lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c - 2 * params.theta) /
    (((1 - params.etaBar) / lamN) * lamN + 2)

theorem decreasingNoiseTBar_pos (params : DecreasingNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) : 0 < decreasingNoiseTBar params lam1 lamN := by
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have h1c2θ : 0 < 1 - params.c - 2 * params.theta := by linarith [params.htheta_sum]
  unfold decreasingNoiseTBar; positivity

/-- **Lemma 4.1** (`main.tex:679-706`): if iteration `k` is true
(`IsTrueGradientStep`) and `t ≤ decreasingNoiseTBar`, then Armijo (eq. (31)) holds. -/
theorem lemma4_1_sufficient_decrease_threshold
    (params : DecreasingNoiseParams) {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN η_k t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x g r : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hnoise : HasControllableFunctionNoise f ftilde x g (H.cgIterate (-g) 0 m) t params.theta)
    (hH : HasLoewnerBounds H lam1 lamN) (_hη_pos : 0 < η_k) (hη_lt : η_k < params.etaBar)
    (hcg : IsInexactNewtonStep H g (H.cgIterate (-g) 0 m) r η_k)
    (htrue : IsTrueGradientStep grad x g t η_k)
    (ht_pos : 0 < t) (ht_le : t ≤ decreasingNoiseTBar params lam1 lamN) :
    decreasingNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t := by
  set s := H.cgIterate (-g) 0 m
  have hlam1 := hf.lam1_pos; have hlamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have hκ1_pos : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  obtain ⟨_, hn0, hn1⟩ := hasControllableFunctionNoise_def.mp hnoise
  obtain ⟨κ₁', _, _, _, _, _, hκ1_ge, _, _, _, _, _, _, hcg_all⟩ :=
    lemma2_1_cg_step_bounds (n := n) hlam1 hf.lam1_le_lamn params.heta_pos params.heta_lt
  obtain ⟨hs_low, _, _, _, _⟩ := hcg_all H η_k hH hη_lt g r m hcg
  have hbeta_direct : lam1 * ‖s‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by
    rw [real_inner_comm]
    linarith [(cgIterate_zero_inner_self (hH.posDef hlam1) g m).symm, hH.le_inner_self s]
  have hquad := hf.quadratic_upper_bound (x + t • s) x
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    show ⟪grad x, s⟫_ℝ = ⟪grad x - g, s⟫_ℝ + ⟪g, s⟫_ℝ from by
      rw [← inner_add_left, sub_add_cancel]] at hquad
  have hgrad_err : ⟪grad x - g, s⟫_ℝ ≤ (t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2 := by
    have htrue' : ‖grad x - g‖ ≤ t * η_k * ‖g‖ := by
      rw [norm_sub_rev]; exact isTrueGradientStep_def.mp htrue
    have hg_le := (mul_le_mul_of_nonneg_right hκ1_ge (norm_nonneg g)).trans hs_low
    have h1 : t * η_k * ‖g‖ ≤ t * ‖g‖ := by
      have := mul_le_mul_of_nonneg_left (hη_lt.le.trans params.heta_lt.le) ht_pos.le
      nlinarith [norm_nonneg g]
    have h2 : t * ‖g‖ ≤ (t / ((1 - params.etaBar) / lamN)) * ‖s‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ1_pos]; nlinarith [hg_le, ht_pos]
    calc ⟪grad x - g, s⟫_ℝ ≤ ‖grad x - g‖ * ‖s‖ := real_inner_le_norm (grad x - g) s
      _ ≤ (t / ((1 - params.etaBar) / lamN)) * ‖s‖ * ‖s‖ :=
          mul_le_mul_of_nonneg_right (htrue'.trans (h1.trans h2)) (norm_nonneg s)
      _ = (t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2 := by ring
  have hgs_comm : ⟪s, g⟫_ℝ = ⟪g, s⟫_ℝ := real_inner_comm g s
  have hnoise1 := (abs_le.mp hn1).1; have hnoise2 := (abs_le.mp hn0).2
  rw [hgs_comm] at hnoise1 hnoise2
  have ht_bound : t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) ≤
      (1 - params.c - 2 * params.theta) * lam1 := by
    have ht_mul := (le_div_iff₀ (by positivity : 0 < ((1 - params.etaBar) / lamN) * lamN + 2)).mp
      ht_le
    have hid1 : (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) *
        (2 * ((1 - params.etaBar) / lamN)) = ((1 - params.etaBar) / lamN) * lamN + 2 := by
      field_simp [hκ1_pos.ne', (sub_pos.mpr params.heta_lt).ne']
    exact le_of_mul_le_mul_right (by rw [mul_assoc, hid1]; linarith only [ht_mul])
      (by positivity : 0 < 2 * ((1 - params.etaBar) / lamN))
  have hdescent : (1 - params.c - 2 * params.theta) * lam1 * ‖s‖ ^ 2 ≤
      -(1 - params.c - 2 * params.theta) * ⟪g, s⟫_ℝ := by
    linarith only [mul_le_mul_of_nonneg_left hbeta_direct (sub_pos.mpr params.htheta_sum).le]
  have hquad_t := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ht_bound (sq_nonneg ‖s‖)).trans hdescent) ht_pos.le
  have hsq_eq : (lamN / 2) * (t * ‖s‖) ^ 2 +
      t * ((t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) =
      t * (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) := by
    field_simp [hκ1_pos.ne', (sub_pos.mpr params.heta_lt).ne']
  rw [decreasingNoiseArmijo_def, hgs_comm]
  linarith only [hnoise1, hnoise2, hquad, mul_le_mul_of_nonneg_left hgrad_err ht_pos.le,
    hsq_eq, hquad_t]

/-- Progress function `h(t) = -log(1 - 2 * lam1 * ((1 - η_bar) / lamN) ^ 2 * lam1 * (c - 2 * θ) *
t / (1 + t_max) ^ 2)` (eq. (32) / eq. (33)). -/
@[expose] noncomputable def decreasingNoiseH
    (params : DecreasingNoiseParams) (lam1 lamN t : ℝ) : ℝ :=
  -Real.log (1 - 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    (params.c - 2 * params.theta) * t / (1 + params.tMax) ^ 2)

/-- Contraction factor `M = 2 * (c - 2 * θ) * lam1 * ((1 - η_bar) / lamN) ^ 2 * lam1 * t_bar /
(1 + t_max) ^ 2` in **Theorem 4.4** (eq. (33), `main.tex:774`). -/
@[expose] noncomputable def decreasingNoiseM
    (params : DecreasingNoiseParams) (lam1 lamN : ℝ) : ℝ :=
  2 * (params.c - 2 * params.theta) * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    decreasingNoiseTBar params lam1 lamN / (1 + params.tMax) ^ 2

/-- Automatic positivity bound for `decreasingNoiseH` at `t = t_max` (`< 1 / 2`, hence `< 1`). -/
theorem decreasingNoiseH_max_arg_pos (params : DecreasingNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * params.tMax / (1 + params.tMax) ^ 2 < 1 := by
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hratio_sq : (lam1 / lamN) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff₀ (div_nonneg hlam1.le hlamN.le)]; exact (div_le_one hlamN).mpr hlam1N
  have h1m_sq : (1 - params.etaBar) ^ 2 < 1 := by nlinarith [params.heta_pos, params.heta_lt]
  have hc2θ_pos : 0 < params.c - 2 * params.theta := sub_pos.mpr params.htheta_lt
  have hc2θ_lt : params.c - 2 * params.theta < 1 := by linarith [params.hc_lt, params.htheta_pos]
  have htmax_pos := params.htmax_pos
  have htmax_frac : params.tMax / (1 + params.tMax) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (1 - params.tMax)]
  rw [show 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * params.tMax / (1 + params.tMax) ^ 2 =
      2 * (lam1 / lamN) ^ 2 * (1 - params.etaBar) ^ 2 * (params.c - 2 * params.theta) *
        (params.tMax / (1 + params.tMax) ^ 2) from by field_simp [hlamN.ne']]
  have h1 : (lam1 / lamN) ^ 2 * (1 - params.etaBar) ^ 2 < 1 := by
    nlinarith [sq_nonneg (lam1 / lamN)]
  have h2 : (lam1 / lamN) ^ 2 * (1 - params.etaBar) ^ 2 * (params.c - 2 * params.theta) < 1 := by
    nlinarith
  have hfrac_pos : 0 < params.tMax / (1 + params.tMax) ^ 2 := by positivity [htmax_pos]
  nlinarith

theorem decreasingNoiseH_pos (params : DecreasingNoiseParams) {lam1 lamN t : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht_pos : 0 < t)
    (harg_pos : 0 < 1 - 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * t / (1 + params.tMax) ^ 2) :
    0 < decreasingNoiseH params lam1 lamN t := by
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc2θ : 0 < params.c - 2 * params.theta := sub_pos.mpr params.htheta_lt
  have htmax := params.htmax_pos
  have hterm : 0 < 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * t / (1 + params.tMax) ^ 2 := by positivity
  unfold decreasingNoiseH; rw [Right.neg_pos_iff]; exact Real.log_neg harg_pos (by linarith)

theorem decreasingNoiseH_monotone (params : DecreasingNoiseParams) {lam1 lamN t1 t2 : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht12 : t1 ≤ t2)
    (harg2_pos : 0 < 1 - 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * t2 / (1 + params.tMax) ^ 2) :
    decreasingNoiseH params lam1 lamN t1 ≤ decreasingNoiseH params lam1 lamN t2 := by
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc2θ : 0 < params.c - 2 * params.theta := sub_pos.mpr params.htheta_lt
  have htmax := params.htmax_pos
  have hcoeff : 0 ≤ 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) / (1 + params.tMax) ^ 2 := by positivity
  unfold decreasingNoiseH; refine neg_le_neg (Real.log_le_log harg2_pos ?_)
  have h1 : ∀ s : ℝ, 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * s / (1 + params.tMax) ^ 2 =
      (2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
        (params.c - 2 * params.theta) / (1 + params.tMax) ^ 2) * s := fun s ↦ by ring
  rw [h1 t1, h1 t2]; linarith [mul_le_mul_of_nonneg_left ht12 hcoeff]

/-- Log-base rewrite: `decreasingNoiseH params lam1 lamN (decreasingNoiseTBar params lam1 lamN) =
Real.log (1 / (1 - decreasingNoiseM params lam1 lamN))`. -/
theorem decreasingNoiseH_tbar_eq_log_one_div (params : DecreasingNoiseParams) (lam1 lamN : ℝ) :
    decreasingNoiseH params lam1 lamN (decreasingNoiseTBar params lam1 lamN) =
      Real.log (1 / (1 - decreasingNoiseM params lam1 lamN)) := by
  rw [decreasingNoiseH, decreasingNoiseM, one_div, Real.log_inv]; congr 2; ring

/-- Log-base identity relating `Z_ε / h(t_bar)` to `log_{1/(1-M)}((f x0 - f xstar) / ε)`. -/
theorem logProgressTarget_div_decreasingNoiseH_eq
    (params : DecreasingNoiseParams) {α : Type*} (f : α → ℝ) (xstar x0 : α) (lam1 lamN eps : ℝ) :
    logProgressTarget f xstar x0 eps /
        decreasingNoiseH params lam1 lamN (decreasingNoiseTBar params lam1 lamN) =
      Real.log ((f x0 - f xstar) / eps) /
        Real.log (1 / (1 - decreasingNoiseM params lam1 lamN)) := by
  rw [logProgressTarget_def, decreasingNoiseH_tbar_eq_log_one_div]

/-- Grid identity on `t_0 = τ⁻¹ ^ m₀ * t_bar` with `t_bar ≤ t_0`:
`(upCount τ t_bar t_0 : ℝ) = Real.log (t_bar / t_0) / Real.log τ`. -/
theorem upCount_grid_eq_log_div_of_le {τ t_bar t_0 : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht_le : t_bar ≤ t_0)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar) :
    (upCount τ t_bar t_0 : ℝ) = Real.log (t_bar / t_0) / Real.log τ := by
  obtain ⟨m₀, rfl⟩ := h0_grid
  have hm₀_nonneg : 0 ≤ m₀ := by
    by_contra hlt; push Not at hlt
    have hgt := one_lt_zpow₀ ((one_lt_inv₀ hτ0).mpr hτ1) (by omega : 0 < -m₀)
    rw [zpow_neg] at hgt
    linarith [mul_lt_mul_of_pos_right ((one_lt_inv₀ (zpow_pos (by positivity) _)).mp hgt) ht_bar]
  lift m₀ to ℕ using hm₀_nonneg
  simpa [zpow_natCast] using upCount_grid_eq_log_div hτ0 hτ1 ht_bar m₀

/-- **Lemma 4.2** (eq. (32), `main.tex:712-742`): on every true and successful
iteration `k < N_ε` (`0 < f x - f xstar`), `Z_{k+1} ≥ Z_k + h(t_k)`. -/
theorem lemma4_2_true_successful_progress
    (params : DecreasingNoiseParams) {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN η_k t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x0 x xstar g r : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasControllableFunctionNoise f ftilde x g (H.cgIterate (-g) 0 m) t params.theta)
    (hH : HasLoewnerBounds H lam1 lamN) (hη_pos : 0 < η_k) (hη_lt : η_k < params.etaBar)
    (hcg : IsInexactNewtonStep H g (H.cgIterate (-g) 0 m) r η_k)
    (htrue : IsTrueGradientStep grad x g t η_k) (ht_pos : 0 < t) (ht_le : t ≤ params.tMax)
    (hsuff : decreasingNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t)
    (hx0_gt : 0 < f x0 - f xstar) (hx_gt : 0 < f x - f xstar)
    (hxnext_gt : 0 < f (x + t • H.cgIterate (-g) 0 m) - f xstar) :
    let Xseq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ if j = 0 then x0 else if j = 1 then x else x + t • H.cgIterate (-g) 0 m
    logProgress f xstar Xseq 1 + decreasingNoiseH params lam1 lamN t ≤
      logProgress f xstar Xseq 2 := by
  intro Xseq; set s := H.cgIterate (-g) 0 m
  have hlam1 := hf.lam1_pos; have hlamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have hκ1_pos : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc2θ_pos : 0 < params.c - 2 * params.theta := sub_pos.mpr params.htheta_lt
  obtain ⟨_, hn0, hn1⟩ := hasControllableFunctionNoise_def.mp hnoise
  have h1tη : 0 < 1 + t * η_k := by positivity
  have h1tmax : 1 + t * η_k ≤ 1 + params.tMax := by
    have := mul_le_mul_of_nonneg_left (hη_lt.le.trans params.heta_lt.le) ht_pos.le
    linarith only [ht_le, this]
  have hg_sq : 2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar) ≤ ‖g‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htrue.norm_grad_le 2
    have h2 : 2 * lam1 * (f x - f xstar) ≤ ‖grad x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hf.suboptimality_bounds hxstar x).2
        (by positivity : (0 : ℝ) ≤ 2 * lam1)
      rw [show 2 * lam1 * (1 / (2 * lam1) * ‖grad x‖ ^ 2) = ‖grad x‖ ^ 2
        by field_simp [hlam1.ne']] at this
      exact this
    calc 2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar) =
          (2 * lam1 * (f x - f xstar)) / (1 + t * η_k) ^ 2 := by rw [one_div_pow]; ring
      _ ≤ ((1 + t * η_k) * ‖g‖) ^ 2 / (1 + t * η_k) ^ 2 :=
          div_le_div_of_nonneg_right (h2.trans h1) (sq_nonneg _)
      _ = ‖g‖ ^ 2 := by rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1tη.ne')]
  have hbeta_g : lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by
    obtain ⟨κ₁', _, β', _, _, _, hκ1_ge, _, _, hβ_ge, _, _, _, hcg_all⟩ :=
      lemma2_1_cg_step_bounds (n := n) hlam1 hf.lam1_le_lamn params.heta_pos params.heta_lt
    obtain ⟨_, _, _, hbg, _⟩ := hcg_all H η_k hH hη_lt g r m hcg
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hβ_ge
      (pow_le_pow_left₀ hκ1_pos.le hκ1_ge 2) (sq_nonneg _) (le_trans hlam1.le hβ_ge))
      (sq_nonneg ‖g‖)).trans hbg
  have hgs : ⟪g, s⟫_ℝ = ⟪s, g⟫_ℝ := real_inner_comm s g
  have hdiff_f : -(params.c - 2 * params.theta) * t * ⟪g, s⟫_ℝ ≤ f x - f (x + t • s) := by
    have h1 := (abs_le.mp hn1).2; have h2 := (abs_le.mp hn0).1; rw [← hgs] at h1 h2
    have hsuff' : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪g, s⟫_ℝ := by rwa [hgs]
    linarith only [h1, h2, hsuff']
  have hdrop := mul_le_mul_of_nonneg_left hbeta_g (mul_nonneg hc2θ_pos.le ht_pos.le)
  set α : ℝ := 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    (params.c - 2 * params.theta) * (t / (1 + t * η_k) ^ 2)
  set α_max : ℝ := 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    (params.c - 2 * params.theta) * t / (1 + params.tMax) ^ 2
  have hdrop2 : α * (f x - f xstar) ≤
      (params.c - 2 * params.theta) * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2) := by
    calc α * (f x - f xstar)
        = ((params.c - 2 * params.theta) * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2)) *
            (2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar)) := by
          unfold α; rw [one_div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg_sq (by positivity)
      _ = _ := by ring
  have hα_max_le : α_max ≤ α := by
    simpa only [α, α_max, mul_div_assoc] using mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left ht_pos.le (sq_pos_of_pos h1tη) (pow_le_pow_left₀ h1tη.le h1tmax 2))
      (by positivity : 0 ≤ 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
        (params.c - 2 * params.theta))
  have hstep_gap : f (x + t • s) - f xstar ≤ (1 - α_max) * (f x - f xstar) :=
    (by linarith only [hdiff_f, hdrop, hdrop2] :
      f (x + t • s) - f xstar ≤ (1 - α) * (f x - f xstar)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hα_max_le]) hx_gt.le)
  have h1α_pos : 0 < 1 - α_max := by
    by_contra hle; push Not at hle
    linarith only [hxnext_gt, hstep_gap, mul_nonpos_of_nonpos_of_nonneg hle hx_gt.le]
  rw [logProgress_def, logProgress_def, show Xseq 0 = x0 from rfl, show Xseq 1 = x from rfl,
    show Xseq 2 = x + t • s from rfl, decreasingNoiseH]
  have hratio_le : (f x0 - f xstar) / (f x - f xstar) * (1 - α_max)⁻¹ ≤
      (f x0 - f xstar) / (f (x + t • s) - f xstar) := by
    rw [show (f x0 - f xstar) / (f x - f xstar) * (1 - α_max)⁻¹ =
        (f x0 - f xstar) / ((f x - f xstar) * (1 - α_max))
        by field_simp [hx_gt.ne', h1α_pos.ne']]
    exact div_le_div_of_nonneg_left hx0_gt.le hxnext_gt (by linarith only [hstep_gap])
  have hlog_mono := Real.log_le_log (by positivity) hratio_le
  rwa [Real.log_mul (by positivity) (inv_ne_zero h1α_pos.ne'), Real.log_inv] at hlog_mono

/-- **Lemma 4.3** (`main.tex:744-763`, first part): on every successful iteration
(even if false) with `0 < f x - f xstar` and `0 < f (x + t • s) - f xstar`, `Z_{k+1} ≥ Z_k`. -/
theorem lemma4_3_false_successful_progress
    (params : DecreasingNoiseParams) {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam1 lamN t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x0 x xstar g : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hlam1 : 0 < lam1) (_hlam1N : lam1 ≤ lamN)
    (hnoise : HasControllableFunctionNoise f ftilde x g (H.cgIterate (-g) 0 m) t params.theta)
    (hH : HasLoewnerBounds H lam1 lamN) (ht_pos : 0 < t)
    (hsuff : decreasingNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t)
    (hx0_gt : 0 < f x0 - f xstar) (_hx_gt : 0 < f x - f xstar)
    (hxnext_gt : 0 < f (x + t • H.cgIterate (-g) 0 m) - f xstar) :
    let Xseq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ if j = 0 then x0 else if j = 1 then x else x + t • H.cgIterate (-g) 0 m
    logProgress f xstar Xseq 1 ≤ logProgress f xstar Xseq 2 := by
  intro Xseq; set s := H.cgIterate (-g) 0 m
  obtain ⟨_, hn0, hn1⟩ := hasControllableFunctionNoise_def.mp hnoise
  have hsg_nonpos : ⟪s, g⟫_ℝ ≤ 0 := by
    linarith [(cgIterate_zero_inner_self (hH.posDef hlam1) g m).symm,
      le_trans (mul_nonneg hlam1.le (sq_nonneg ‖s‖)) (hH.le_inner_self s)]
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_pos.mpr params.htheta_lt).le ht_pos.le) hsg_nonpos
  have hstep_le : f (x + t • s) - f xstar ≤ f x - f xstar := by
    have hArm : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ := hsuff
    linarith only [(abs_le.mp hn1).2, (abs_le.mp hn0).1, hArm, hneg]
  rw [logProgress_def, logProgress_def, show Xseq 0 = x0 from rfl, show Xseq 1 = x from rfl,
    show Xseq 2 = x + t • s from rfl]
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hx0_gt.le hxnext_gt hstep_le)

/-- **Lemma 4.3** (`main.tex:744-763`, second part): on any unsuccessful iteration
(`X (k + 1) = X k`), `Z_{k+1} = Z_k`. -/
theorem lemma4_3_unsuccessful_progress
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xstar : EuclideanSpace ℝ (Fin n))
    (X : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (hunchanged : X (k + 1) = X k) :
    logProgress f xstar X (k + 1) = logProgress f xstar X k := by
  rw [logProgress_def, logProgress_def, hunchanged]

private lemma decreasingNoiseH_arg_pos_of_le (params : DecreasingNoiseParams) {lam1 lamN t : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht_le : t ≤ params.tMax) :
    0 < 1 - 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * t / (1 + params.tMax) ^ 2 := by
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc2θ : 0 < params.c - 2 * params.theta := sub_pos.mpr params.htheta_lt
  have htmax := params.htmax_pos
  have hcoeff : 0 ≤ 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) / (1 + params.tMax) ^ 2 := by positivity
  have h1 : ∀ s : ℝ, 2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      (params.c - 2 * params.theta) * s / (1 + params.tMax) ^ 2 =
      (2 * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
        (params.c - 2 * params.theta) / (1 + params.tMax) ^ 2) * s := fun s ↦ by ring
  have hle := mul_le_mul_of_nonneg_left ht_le hcoeff
  rw [← h1 t, ← h1 params.tMax] at hle
  linarith only [decreasingNoiseH_max_arg_pos params hlam1 hlam1N, hle]

private theorem decreasingNoise_process_facts (params : DecreasingNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x0 xstar : EuclideanSpace ℝ (Fin n)} {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {eta T : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ}
    {lam1 lamN eps t_0 : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : ∀ ω k, HasControllableFunctionNoise f ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (heps_pos : 0 < eps) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_0_le : t_0 ≤ params.tMax)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) :
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let t_bar : ℝ := decreasingNoiseTBar params lam1 lamN
    let Z : ℕ → Ω → ℝ := fun k ω ↦ logProgress f xstar (fun j ↦ X j ω) k
    let I : ℕ → Ω → Prop := fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)
    let S : ℕ → Ω → Prop := fun k ω ↦ decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)
    let h : ℝ → ℝ := fun t ↦ decreasingNoiseH params lam1 lamN (min t params.tMax)
    (∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω}) ∧
    (∀ ω k, 0 < T k ω ∧ T k ω ≤ params.tMax) ∧
    (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → T (k + 1) ω = min params.tMax (params.tau⁻¹ * T k ω)) ∧
      (¬ S k ω → T (k + 1) ω = params.tau * T k ω)) ∧
    (∀ ω, Z 0 ω = 0) ∧
    (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < logProgressTarget f xstar x0 eps) ∧
    Monotone h ∧ (∀ t ∈ Set.Ioc 0 params.tMax, 0 < h t) ∧
    (∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω)) ∧
    (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω) ∧
    (∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) := by
  intro N t_bar Z I S h
  have hlam1 := hf.lam1_pos; have hlam1N := hf.lam1_le_lamn
  have hh_mono : Monotone h := fun _ t2 ht12 ↦
    decreasingNoiseH_monotone params hlam1 hlam1N (min_le_min_right params.tMax ht12)
      (decreasingNoiseH_arg_pos_of_le params hlam1 hlam1N (min_le_right _ _))
  have hh_pos : ∀ t ∈ Set.Ioc 0 params.tMax, 0 < h t := fun t ht ↦ by
    change 0 < decreasingNoiseH params lam1 lamN (min t params.tMax); rw [min_eq_left ht.2]
    exact decreasingNoiseH_pos params hlam1 hlam1N ht.1
      (decreasingNoiseH_arg_pos_of_le params hlam1 hlam1N ht.2)
  have hN_stop := measurableSet_lt_hittingTimeSubopt ℱ hf.contDiff.continuous.measurable xstar
    hX_meas eps
  have hT_bounds : ∀ ω k, 0 < T k ω ∧ T k ω ≤ params.tMax := fun ω k ↦ by
    induction k with
    | zero => rw [hT0 ω]; exact ⟨ht_0_pos, ht_0_le⟩
    | succ k ih =>
      have hT1 : T (k + 1) ω =
          (decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
            ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)).2 :=
        congrArg Prod.snd (hstep ω k)
      rw [hT1]; exact decreasingNoiseStepUpdate_stepsize_mem params ftilde _ _ _ ih.1 ih.2
  have hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → T (k + 1) ω = min params.tMax (params.tau⁻¹ * T k ω)) ∧
      (¬ S k ω → T (k + 1) ω = params.tau * T k ω) := by
    intro ω k _
    have hT1 : T (k + 1) ω =
        (decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)).2 :=
      congrArg Prod.snd (hstep ω k)
    refine ⟨fun hSk ↦ ?_, fun hnSk ↦ ?_⟩
    · rw [hT1]; exact congrArg Prod.snd (decreasingNoiseStepUpdate_succ params hSk)
    · rw [hT1]; exact congrArg Prod.snd (decreasingNoiseStepUpdate_fail params hnSk)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦
    logProgress_zero (by rw [hX0 ω]; exact (lt_trans heps_pos hx0_gt).ne')
  have hZ_lt : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < logProgressTarget f xstar x0 eps :=
    fun ω k hk ↦ by
      have hx0' : eps < f ((fun j ↦ X j ω) 0) - f xstar := by
        change eps < f (X 0 ω) - f xstar; rw [hX0 ω]; exact hx0_gt
      simpa [Z, hX0 ω] using logProgress_lt_logProgressTarget heps_pos hx0' hk
  have hsucc_gap : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω → S k ω →
      X (k + 1) ω = X k ω + T k ω • ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) ∧
      0 < f (X 0 ω) - f xstar ∧ 0 < f (X k ω) - f xstar ∧
      0 < f (X k ω + T k ω • ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω))) - f xstar := by
    intro ω k hk1 hSk
    have hk := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk1
    have hX_succ : X (k + 1) ω =
        X k ω + T k ω • ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) := by
      have h1 := congrArg Prod.fst (hstep ω k)
      rwa [decreasingNoiseStepUpdate_succ params hSk] at h1
    exact ⟨hX_succ, by rw [hX0 ω]; exact lt_trans heps_pos hx0_gt,
      lt_trans heps_pos (subopt_gt_of_lt_hittingTimeSubopt hk),
      by rw [← hX_succ]; exact lt_trans heps_pos (subopt_gt_of_lt_hittingTimeSubopt hk1)⟩
  have h_i : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) := fun ω k hk1 hIk hSk ↦ by
    obtain ⟨hX_succ, hx0_pos, hx_pos, hxnext_pos⟩ := hsucc_gap ω k hk1 hSk
    have hlem := lemma4_2_true_successful_progress params hf hxstar (hnoise ω k)
      ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) (hη_pos ω k) (hη_lt ω k)
      (hcg ω k) hIk (hT_bounds ω k).1 (hT_bounds ω k).2 hSk hx0_pos hx_pos hxnext_pos
    dsimp only at hlem
    change Z k ω + decreasingNoiseH params lam1 lamN (min (T k ω) params.tMax) ≤ Z (k + 1) ω
    rw [min_eq_left (hT_bounds ω k).2]; simpa [Z, logProgress_def, hX_succ] using hlem
  have h_ii_imp : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω :=
    fun ω k _ hle hIk ↦ lemma4_1_sufficient_decrease_threshold params hf (hnoise ω k)
      ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) (hη_pos ω k) (hη_lt ω k)
      (hcg ω k) hIk (hT_bounds ω k).1 hle
  have h_iii : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω) := fun ω k hk1 ↦ by
    refine ⟨fun hSk ↦ ?_, fun hnSk ↦ ?_⟩
    · obtain ⟨hX_succ, hx0_pos, hx_pos, hxnext_pos⟩ := hsucc_gap ω k hk1 hSk
      have hlem := lemma4_3_false_successful_progress params hlam1 hlam1N (hnoise ω k)
        ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) (hT_bounds ω k).1
        hSk hx0_pos hx_pos hxnext_pos
      dsimp only at hlem; simpa [Z, logProgress_def, hX_succ] using hlem
    · have hX_succ : X (k + 1) ω = X k ω := by
        have h1 := congrArg Prod.fst (hstep ω k)
        rwa [decreasingNoiseStepUpdate_fail params hnSk] at h1
      exact (lemma4_3_unsuccessful_progress f xstar (fun j ↦ X j ω) k hX_succ).symm.le
  exact ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩

/-- **Theorem 4.4** (eq. (33), `main.tex:767-813`, with final-step `+ h(t_bar)` repair):
instantiates **Lemma 4.1**, **Lemma 4.2**, **Lemma 4.3**, and
`cartis_scheinberg_expected_hitting_time` directly on the **Algorithm 4.1** stochastic process. -/
theorem theorem4_4_expected_hitting_time (params : DecreasingNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x0 xstar : EuclideanSpace ℝ (Fin n)} {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {eta T : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ}
    {lam1 lamN eps t_0 δ_g : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : ∀ ω k, HasControllableFunctionNoise f ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hδ_lt : δ_g < 1 / 2) (heps_pos : 0 < eps) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_bar_le_t0 : decreasingNoiseTBar params lam1 lamN ≤ t_0)
    (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le : decreasingNoiseTBar params lam1 lamN ≤ params.tau * params.tMax)
    (h0_grid : ∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * decreasingNoiseTBar params lam1 lamN)
    (hmax_grid : ∃ m_max : ℤ, params.tMax =
      params.tau⁻¹ ^ m_max * decreasingNoiseTBar params lam1 lamN)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let t_bar : ℝ := decreasingNoiseTBar params lam1 lamN
    let Z_eps : ℝ := logProgressTarget f xstar x0 eps
    let h_tbar : ℝ := decreasingNoiseH params lam1 lamN t_bar
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * (Z_eps + h_tbar) / h_tbar + (upCount params.tau t_bar t_0 : ℝ))) := by
  classical
  intro N t_bar Z_eps h_tbar
  have htbar_pos := decreasingNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn
  have htbar_le_tmax : t_bar ≤ params.tMax :=
    ht_bar_le.trans (mul_le_of_le_one_left params.htmax_pos.le params.htau_lt.le)
  have hh_tbar : decreasingNoiseH params lam1 lamN (min t_bar params.tMax) = h_tbar := by
    simp [h_tbar, min_eq_left htbar_le_tmax]
  obtain ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩ :=
    decreasingNoise_process_facts params hf hxstar hnoise hH_unif heps_pos hx0_gt ht_0_pos
      ht_0_le hX0 hT0 hη_pos hη_lt hcg hstep hX_meas
  have h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar →
      IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω) →
      decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) ∧
        T (k + 1) ω = params.tau⁻¹ * T k ω := fun ω k hk hle hIk ↦ by
    have hSk := h_ii_imp ω k hk hle hIk
    have hT1 := congrArg Prod.snd (hstep ω k)
    rw [decreasingNoiseStepUpdate_stepsize_eq_inv_mul params (hle.trans ht_bar_le) hSk] at hT1
    exact ⟨hSk, hT1⟩
  rw [← hh_tbar]
  exact cartis_scheinberg_expected_hitting_time
    (h := fun t ↦ decreasingNoiseH params lam1 lamN (min t params.tMax))
    hI_meas hS_meas hT_meas hN_stop htbar_pos ht_bar_le_t0 params.htau_pos params.htau_lt
    ht_bar_le h0_grid hmax_grid hδ_lt (logProgressTarget_nonneg heps_pos hx0_gt.le) hh_mono hh_pos
    hI_acc hT0 hZ0 hZ_lt (fun ω k _ ↦ (hT_bounds ω k).1)
    (fun ω k hk ↦ by
      split_ifs with hSk <;> [exact (hT_succ ω k hk).1 hSk; exact (hT_succ ω k hk).2 hSk])
    h_i h_ii h_iii

/-- Grid-free variant of **Theorem 4.4** (eq. (33), `main.tex:767-813`): removes `t_0, t_max ∈
τ^ℤ * t_bar` and weakens `t_bar ≤ τ * t_max` to `t_bar ≤ t_max`, replacing `h(t_bar)` with
`h(τ * t_bar)`. -/
theorem theorem4_4_expected_hitting_time_gridfree (params : DecreasingNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x0 xstar : EuclideanSpace ℝ (Fin n)} {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {eta T : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ}
    {lam1 lamN eps t_0 δ_g : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : ∀ ω k, HasControllableFunctionNoise f ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hδ_lt : δ_g < 1 / 2) (heps_pos : 0 < eps) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_bar_le_t0 : decreasingNoiseTBar params lam1 lamN ≤ t_0)
    (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le_max : decreasingNoiseTBar params lam1 lamN ≤ params.tMax)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let t_bar : ℝ := decreasingNoiseTBar params lam1 lamN
    let Z_eps : ℝ := logProgressTarget f xstar x0 eps
    let h_τtbar : ℝ := decreasingNoiseH params lam1 lamN (params.tau * t_bar)
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * (Z_eps + h_τtbar) / h_τtbar + (upCount params.tau t_bar t_0 : ℝ))) := by
  classical
  intro N t_bar Z_eps h_τtbar
  have htbar_pos := decreasingNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn
  have hτt_le : params.tau * t_bar ≤ params.tMax :=
    (mul_le_of_le_one_left htbar_pos.le params.htau_lt.le).trans ht_bar_le_max
  have hh_τtbar : decreasingNoiseH params lam1 lamN (min (params.tau * t_bar) params.tMax) =
      h_τtbar := by simp [h_τtbar, min_eq_left hτt_le]
  obtain ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩ :=
    decreasingNoise_process_facts params hf hxstar hnoise hH_unif heps_pos hx0_gt ht_0_pos
      ht_0_le hX0 hT0 hη_pos hη_lt hcg hstep hX_meas
  rw [← hh_τtbar]
  exact cartis_scheinberg_expected_hitting_time_gridfree
    (h := fun t ↦ decreasingNoiseH params lam1 lamN (min t params.tMax))
    hI_meas hS_meas hT_meas hN_stop htbar_pos
    ht_bar_le_t0 params.htau_pos params.htau_lt ht_bar_le_max hδ_lt
    (logProgressTarget_nonneg heps_pos hx0_gt.le) hh_mono hh_pos hI_acc hT0 hZ0 hZ_lt
    (fun ω k _ ↦ (hT_bounds ω k).1)
    (fun ω k hk ↦ by
      split_ifs with hSk <;> [exact (hT_succ ω k hk).1 hSk; exact (hT_succ ω k hk).2 hSk])
    h_i h_ii_imp h_iii

/-- Almost-sure finiteness, integrability, and Bochner expectation bound for **Theorem 4.4**
(eq. (33), `main.tex:767-813`, with the final-step `+ 1` repair and explicit log-base RHS). -/
theorem theorem4_4_expected_hitting_time_integral (params : DecreasingNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x0 xstar : EuclideanSpace ℝ (Fin n)} {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {eta T : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ}
    {lam1 lamN eps t_0 δ_g : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : ∀ ω k, HasControllableFunctionNoise f ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hδ_lt : δ_g < 1 / 2) (heps_pos : 0 < eps) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_bar_le_t0 : decreasingNoiseTBar params lam1 lamN ≤ t_0)
    (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le : decreasingNoiseTBar params lam1 lamN ≤ params.tau * params.tMax)
    (h0_grid : ∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * decreasingNoiseTBar params lam1 lamN)
    (hmax_grid : ∃ m_max : ℤ, params.tMax =
      params.tau⁻¹ ^ m_max * decreasingNoiseTBar params lam1 lamN)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let t_bar : ℝ := decreasingNoiseTBar params lam1 lamN
    let M : ℝ := decreasingNoiseM params lam1 lamN
    (∀ᵐ ω ∂P, N ω ≠ ⊤) ∧ Integrable (fun ω ↦ ((N ω).toNat : ℝ)) P ∧
      ∫ ω, ((N ω).toNat : ℝ) ∂P ≤
        (2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
          (2 * (Real.log ((f x0 - f xstar) / eps) / Real.log (1 / (1 - M)) + 1) +
            Real.log (t_bar / t_0) / Real.log params.tau) := by
  intro N t_bar M
  have hlam1 := hf.lam1_pos; have hlam1N := hf.lam1_le_lamn
  have htbar_pos := decreasingNoiseTBar_pos params hlam1 hlam1N
  have hN_meas := measurable_of_lt_sets
    (measurableSet_lt_hittingTimeSubopt ℱ hf.contDiff.continuous.measurable xstar hX_meas eps)
  have hmain := theorem4_4_expected_hitting_time params hf hxstar hnoise hH_unif hδ_lt heps_pos
    hx0_gt ht_0_pos ht_bar_le_t0 ht_0_le ht_bar_le h0_grid hmax_grid hX0 hT0 hη_pos hη_lt hcg
    hstep hX_meas hT_meas hI_meas hS_meas hI_acc
  dsimp only at hmain
  have hh_pos := decreasingNoiseH_pos params hlam1 hlam1N htbar_pos
    (decreasingNoiseH_arg_pos_of_le params hlam1 hlam1N
      (ht_bar_le.trans (mul_le_of_le_one_left params.htmax_pos.le params.htau_lt.le)))
  have hZ_nonneg := logProgressTarget_nonneg heps_pos hx0_gt.le
  have hδ_pos := (isProbAccurateGradient_def.mp hI_acc).1
  have hC_nonneg : 0 ≤ (2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
      (2 * (logProgressTarget f xstar x0 eps + decreasingNoiseH params lam1 lamN t_bar) /
        decreasingNoiseH params lam1 lamN t_bar + (upCount params.tau t_bar t_0 : ℝ)) := by
    positivity [show (0 : ℝ) < 1 - δ_g by linarith, show (0 : ℝ) < 1 - 2 * δ_g by linarith]
  refine ⟨ae_ne_top_of_lintegral_toENNReal_le hN_meas hmain, ?_⟩
  have hint := integral_toNat_le_of_lintegral_toENNReal_le hN_meas hC_nonneg hmain
  rwa [show 2 * (logProgressTarget f xstar x0 eps + decreasingNoiseH params lam1 lamN t_bar) /
        decreasingNoiseH params lam1 lamN t_bar =
      2 * (Real.log ((f x0 - f xstar) / eps) / Real.log (1 / (1 - M)) + 1) by
    dsimp only [M, t_bar]; rw [mul_div_assoc, add_div, div_self hh_pos.ne',
      logProgressTarget_div_decreasingNoiseH_eq],
    show (upCount params.tau (decreasingNoiseTBar params lam1 lamN) t_0 : ℝ) =
      Real.log (t_bar / t_0) / Real.log params.tau from
      upCount_grid_eq_log_div_of_le params.htau_pos params.htau_lt htbar_pos ht_bar_le_t0 h0_grid]
    at hint

end DecreasingNoiseComplexity

section CounterexamplesAndWitness

private lemma loewner_one_one : HasLoewnerBounds (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 :=
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : ℝ) • 1 = 0 := by rw [one_smul, sub_self]
  have h2 : (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = 0 := by rw [one_smul, sub_self]
  hasLoewnerBounds_def.mpr ⟨Matrix.isSymm_one,
    h1 ▸ Matrix.PosSemidef.zero, h2 ▸ Matrix.PosSemidef.zero⟩

private lemma printed_h_tbar_lb (params : DecreasingNoiseParams)
    (hc : params.c = 1 / 2) (heta : params.etaBar = 1 / 2)
    (htheta : params.theta = 1 / 8) (htmax : params.tMax = 1) :
    1 / 320 ≤ decreasingNoiseH params 1 1 (1 / 10) := by
  have harg : 1 - 2 * (1 : ℝ) * ((1 - params.etaBar) / 1) ^ 2 * 1 *
      (params.c - 2 * params.theta) * (1 / 10) / (1 + params.tMax) ^ 2 = 319 / 320 := by
    rw [hc, heta, htheta, htmax]; norm_num
  have hexp : (319 / 320 : ℝ) ≤ Real.exp (-(1 / 320)) :=
    (by norm_num : (319 / 320 : ℝ) ≤ -(1 / 320) + 1).trans (Real.add_one_le_exp (-(1 / 320)))
  have hlog_le := (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp _)
  change 1 / 320 ≤ -Real.log (1 - 2 * (1 : ℝ) * ((1 - params.etaBar) / 1) ^ 2 * 1 *
      (params.c - 2 * params.theta) * (1 / 10) / (1 + params.tMax) ^ 2)
  rw [harg]; exact le_neg.mp (by simpa using hlog_le)

private lemma controllableNoise_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {t θ : ℝ}
    (hθ : 0 < θ) (ht : 0 < t) (hH : H = 1) :
    HasControllableFunctionNoise f f x g (H.cgIterate (-g) 0 m) t θ := by
  subst hH
  have horth : -⟪(1 : Matrix (Fin n) (Fin n) ℝ).cgIterate (-g) 0 m, g⟫_ℝ =
      ‖(1 : Matrix (Fin n) (Fin n) ℝ).cgIterate (-g) 0 m‖ ^ 2 := by
    rw [(cgIterate_zero_inner_self Matrix.PosDef.one g m).symm]; simp [Matrix.toEuclideanLin]
  refine hasControllableFunctionNoise_def.mpr ⟨hθ, ?_, ?_⟩ <;>
    · simp only [sub_self, abs_zero]
      nlinarith [mul_nonneg hθ.le ht.le,
        (horth ▸ sq_nonneg _ :
          0 ≤ -⟪(1 : Matrix (Fin n) (Fin n) ℝ).cgIterate (-g) 0 m, g⟫_ℝ)]

private lemma quadratic_fin_one_obj : SmoothStronglyConvexObjective
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖x‖ ^ 2) id (fun _ ↦ 1) 1 1 := by
  have h_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
  refine ⟨h_eq ▸ contDiff_const.mul (contDiff_id.inner ℝ contDiff_id), fun x ↦ ?_, fun x ↦ ?_,
    fun _ ↦ loewner_one_one, by norm_num, by norm_num⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ) using 1
    · ext y; simp
    · ext v; simp only [id_eq, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm v x]; ring
  · convert hasFDerivAt_id x using 1; ext v; simp

private lemma cgIterate_one_eq_neg {n : ℕ} (m : ℕ) (hm : n ≤ m)
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).cgIterate (-v) 0 m = -v := by
  rw [Matrix.cgIterate_eq_of_card_le Matrix.PosDef.one (-v) 0 (by simpa using hm)]
  simp [Matrix.toEuclideanLin]

private lemma fin1_armijo_quadratic (params : DecreasingNoiseParams)
    (hc : params.c = 1 / 2) {x0 : EuclideanSpace ℝ (Fin 1)} (hx0 : ‖x0‖ ^ 2 = 1)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 10) :
    decreasingNoiseArmijo params (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖x‖ ^ 2)
      x0 x0 ((1 : Matrix (Fin 1) (Fin 1) ℝ).cgIterate (-x0) 0 1) t := by
  rw [decreasingNoiseArmijo_def, cgIterate_one_eq_neg 1 le_rfl]
  have hadd : x0 + t • (-x0) = (1 - t) • x0 := by rw [smul_neg, sub_smul, one_smul]; abel
  have hnorm : ‖(1 - t) • x0‖ ^ 2 = (1 - t) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hx0, mul_one]
  have hinner : ⟪-x0, x0⟫_ℝ = -1 := by rw [inner_neg_left, real_inner_self_eq_norm_sq, hx0]
  change (1 / 2 : ℝ) * ‖x0 + t • (-x0)‖ ^ 2 ≤ (1 / 2) * ‖x0‖ ^ 2 + params.c * t * ⟪-x0, x0⟫_ℝ
  rw [hadd, hnorm, hx0, hinner, hc]; nlinarith

/-- Counterexample: `θ < c / 2` (`0 < c < 1`, `0 < θ`, `2 * θ < c`) does not imply
`1 - c - 2 * θ > 0`; for `c = 4 / 5`, `θ = 1 / 5`, the **Lemma 4.1** threshold is `< 0`. -/
theorem erratum_theta_lt_c_div_two_tbar_neg :
    let c : ℝ := 4 / 5
    let θ : ℝ := 1 / 5
    0 < c ∧ c < 1 ∧ 0 < θ ∧ 2 * θ < c ∧ 1 - c - 2 * θ < 0 ∧
      ∀ {lam1 lamN η_bar : ℝ}, 0 < lam1 → lam1 ≤ lamN → 0 < η_bar → η_bar < 1 →
        2 * lam1 * ((1 - η_bar) / lamN) * (1 - c - 2 * θ) /
          (((1 - η_bar) / lamN) * lamN + 2) < 0 := by
  intro c θ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro lam1 lamN η_bar hlam1 hlam1N _ hη_lt
  have hlamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - η_bar) / lamN := div_pos (sub_pos.mpr hη_lt) hlamN
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (by norm_num [c, θ])) (by positivity [hκ1, hlamN])

/-- Counterexample showing why `t_bar ≤ τ * t_max` is necessary for **Theorem 4.4** item (ii)
(`T (k + 1) = τ⁻¹ * T k` whenever `T k ≤ t_bar` and `I k` holds): when `t_bar = t_max = 1 / 10`
(`τ = 1 / 10`), `0 < t_bar ≤ t_max` holds, yet `τ * t_max < t_bar` and an accepted true step at
`t_0 = t_bar` yields `T 1 = t_max ≠ τ⁻¹ * t_bar`. -/
theorem erratum_tbar_gt_tau_tmax_violates_item_ii :
  let params : DecreasingNoiseParams :=
    { c := 1 / 2, etaBar := 1 / 2, tau := 1 / 10, theta := 1 / 8, tMax := 1 / 10,
      hc_pos := by norm_num, hc_lt := by norm_num, heta_pos := by norm_num, heta_lt := by norm_num,
      htau_pos := by norm_num, htau_lt := by norm_num, htheta_pos := by norm_num,
      htheta_lt := by norm_num, htheta_sum := by norm_num, htmax_pos := by norm_num }
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let t_bar : ℝ := decreasingNoiseTBar params 1 1
    let s := (1 : Matrix (Fin 1) (Fin 1) ℝ).cgIterate (-x0) 0 1
    0 < t_bar ∧ t_bar ≤ params.tMax ∧ params.tau * params.tMax < t_bar ∧
      decreasingNoiseArmijo params f x0 x0 s t_bar ∧
      (decreasingNoiseStepUpdate params f x0 x0 s t_bar).2 = params.tMax ∧
      (decreasingNoiseStepUpdate params f x0 x0 s t_bar).2 ≠ params.tau⁻¹ * t_bar := by
  intro params f x0 t_bar s
  have htbar_eq : t_bar = 1 / 10 := by
    change 2 * 1 * ((1 - (1 / 2 : ℝ)) / 1) * (1 - 1 / 2 - 2 * (1 / 8)) /
      (((1 - (1 / 2 : ℝ)) / 1) * 1 + 2) = 1 / 10; norm_num
  have hx0 : ‖x0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x0]
  have hsuff := fin1_armijo_quadratic params rfl hx0 (t := t_bar)
    (by rw [htbar_eq]; norm_num) (by rw [htbar_eq])
  have ht1 : (decreasingNoiseStepUpdate params f x0 x0 s t_bar).2 = params.tMax := by
    rw [congrArg Prod.snd (decreasingNoiseStepUpdate_succ params hsuff), min_eq_left]
    rw [htbar_eq]; change (1 / 10 : ℝ) ≤ (1 / 10 : ℝ)⁻¹ * (1 / 10); norm_num
  refine ⟨by rw [htbar_eq]; norm_num, by rw [htbar_eq],
    by rw [htbar_eq]; change (1 / 10 : ℝ) * (1 / 10) < 1 / 10; norm_num, hsuff, ht1, ?_⟩
  rw [ht1, htbar_eq]; change (1 / 10 : ℝ) ≠ (1 / 10 : ℝ)⁻¹ * (1 / 10); norm_num

/-- Counterexample showing why the final-step `+ h(t_bar)` repair in **Theorem 4.4** is
necessary: on `EuclideanSpace ℝ (Fin 1)` with `f x = (1 / 2) * ‖x‖ ^ 2`, `ftilde = f`,
`x_0 = WithLp.toLp 2 ![1]`, `eps = 10000 / 20001`, `t_0 = t_bar = 1 / 10`, `t_max = 1`,
`δ_g = 1 / 100`, deterministic exact gradient `G = grad`, and `N ≡ 1`, ALL standing and
Theorem 4.4 hypotheses hold, yet `∫⁻ ω, ENat.toENNReal (N ω) ∂P = 1` strictly exceeds the
uncorrected printed RHS. -/
theorem erratum_printed_hitting_time_bound_fails_small_Zeps :
    let params : DecreasingNoiseParams :=
      { c := 1 / 2, etaBar := 1 / 2, tau := 1 / 10, theta := 1 / 8, tMax := 1,
        hc_pos := by norm_num, hc_lt := by norm_num, heta_pos := by norm_num,
        heta_lt := by norm_num, htau_pos := by norm_num, htau_lt := by norm_num,
        htheta_pos := by norm_num, htheta_lt := by norm_num, htheta_sum := by norm_num,
        htmax_pos := by norm_num }
    let Ω := Bool
    let P : Measure Ω := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let hess : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xstar : EuclideanSpace ℝ (Fin 1) := 0; let eps : ℝ := 10000 / 20001; let δ_g : ℝ := 1 / 100
    let t_0 : ℝ := decreasingNoiseTBar params 1 1
    let stepPair : ℕ → Ω → EuclideanSpace ℝ (Fin 1) × ℝ := Nat.rec (fun _ ↦ (x0, t_0))
      (fun _ prev ω ↦ let p := prev ω; decreasingNoiseStepUpdate params f p.1 (grad p.1)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).cgIterate (-grad p.1) 0 1) p.2)
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ (stepPair k ω).1
    let T : ℕ → Ω → ℝ := fun k ω ↦ (stepPair k ω).2
    let G : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ grad (X k ω)
    let H_mat : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let eta : ℕ → Ω → ℝ := fun _ _ ↦ 1 / 4; let m_cg : ℕ → Ω → ℕ := fun _ _ ↦ 1
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let Z_eps : ℝ := logProgressTarget f xstar x0 eps
    let h_tbar : ℝ := decreasingNoiseH params 1 1 t_0
    IsProbabilityMeasure P ∧ SmoothStronglyConvexObjective f grad hess 1 1 ∧
      IsMinOn f Set.univ xstar ∧ (∀ ω k, HasControllableFunctionNoise f f (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta) ∧
      (∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) 1 1) ∧
      δ_g < 1 / 2 ∧ 0 < eps ∧ eps < f x0 - f xstar ∧ t_0 = 1 / 10 ∧
      IsProbAccurateGradient P ℱ
        (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g ∧
      (∀ ω, N ω = 1) ∧ ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * Z_eps / h_tbar + Real.log (t_0 / t_0) / Real.log params.tau)) <
        ∫⁻ ω, ENat.toENNReal (N ω) ∂P := by
  intro params Ω P ℱ f grad hess x0 xstar eps δ_g t_0 stepPair X T G H_mat eta m_cg N Z_eps h_tbar
  have huniv : P Set.univ = 1 := by simp [P, ENNReal.inv_two_add_inv_two]
  have hprob : IsProbabilityMeasure P := ⟨huniv⟩
  have ht0_eq : t_0 = 1 / 10 := by
    change 2 * 1 * ((1 - (1 / 2 : ℝ)) / 1) * (1 - 1 / 2 - 2 * (1 / 8)) /
      (((1 - (1 / 2 : ℝ)) / 1) * 1 + 2) = 1 / 10; norm_num
  have hxstar : IsMinOn f Set.univ xstar := fun x _ ↦ by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2; simp
  have hx0_norm : ‖x0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x0]
  have hfx0 : f x0 - f xstar = 1 / 2 := by simp [f, xstar, hx0_norm]
  have hT_bounds : ∀ ω k, 0 < T k ω ∧ T k ω ≤ params.tMax := fun ω k ↦ by
    induction k with
    | zero =>
      change 0 < t_0 ∧ t_0 ≤ params.tMax; rw [ht0_eq]; change _ ∧ (1 / 10 : ℝ) ≤ 1; norm_num
    | succ k ih => exact decreasingNoiseStepUpdate_stepsize_mem params f _ _ _ ih.1 ih.2
  have hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g := by
    refine isProbAccurateGradient_def.mpr ⟨by norm_num [δ_g], by norm_num [δ_g], fun k ↦ ?_⟩
    have hset : {ω' : Ω | IsTrueGradientStep grad (X k ω') (G k ω') (T k ω') (eta k ω')} =
        Set.univ := by
      ext ω'; simp only [mem_ofPred_eq, mem_univ, iff_true, isTrueGradientStep_def, G, sub_self,
        norm_zero]
      exact mul_nonneg (mul_nonneg (hT_bounds ω' k).1.le (by norm_num [eta])) (norm_nonneg _)
    rw [hset, Set.indicator_univ, condExp_const (ℱ.le k) (1 : ℝ)]
    exact Filter.Eventually.of_forall fun _ ↦ by norm_num [δ_g]
  have hN_eq_one : ∀ ω, N ω = 1 := fun ω ↦ by
    have hsuff0 := fin1_armijo_quadratic params rfl hx0_norm (t := t_0)
      (by rw [ht0_eq]; norm_num) (by rw [ht0_eq])
    have hX1_eq : X 1 ω = (1 - t_0) • x0 := by
      have h1 := congrArg Prod.fst (decreasingNoiseStepUpdate_succ params hsuff0)
      change X 1 ω = x0 + t_0 • ((1 : Matrix (Fin 1) (Fin 1) ℝ).cgIterate (-x0) 0 1) at h1
      rw [h1, cgIterate_one_eq_neg 1 le_rfl, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
    have h1_le : f (X 1 ω) - f xstar ≤ eps := by
      have hnorm : ‖(1 - t_0) • x0‖ ^ 2 = (1 - t_0) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by rw [ht0_eq]; norm_num), mul_pow, hx0_norm, mul_one]
      change (1 / 2 : ℝ) * ‖X 1 ω‖ ^ 2 - (1 / 2) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ eps
      rw [hX1_eq, hnorm, norm_zero, ht0_eq]; norm_num [eps]
    have hle1 : N ω ≤ 1 := hittingTimeSubopt_le_iff.mpr ⟨1, le_rfl, h1_le⟩
    have hgt0 : (0 : ℕ∞) < N ω := lt_hittingTimeSubopt_iff.mpr fun j hj ↦ by
      rw [Nat.le_zero.mp hj]; change eps < f x0 - f xstar; rw [hfx0]; norm_num [eps]
    by_cases htop : N ω = ⊤
    · simp [htop] at hle1
    · lift N ω to ℕ using htop with m hm
      exact congrArg Nat.cast (by have := Nat.cast_le.mp hle1; have := Nat.cast_lt.mp hgt0; omega)
  have hZ_ub : Z_eps ≤ 1 / 20000 := by
    rw [show Z_eps = Real.log ((f x0 - f xstar) / eps) from rfl, hfx0,
      show (1 / 2 : ℝ) / eps = 20001 / 20000 from by norm_num [eps]]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20001 / 20000)]
  have hh_lb : 1 / 320 ≤ h_tbar := by
    change 1 / 320 ≤ decreasingNoiseH params 1 1 t_0; rw [ht0_eq]
    exact printed_h_tbar_lb params rfl rfl rfl rfl
  have hprinted_lt : (2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
      (2 * Z_eps / h_tbar + Real.log (t_0 / t_0) / Real.log params.tau) < 1 := by
    rw [div_self (by rw [ht0_eq]; norm_num), Real.log_one, zero_div, add_zero]
    have hZ_nonneg : 0 ≤ Z_eps :=
      logProgressTarget_nonneg (by norm_num [eps]) (by rw [hfx0]; norm_num [eps])
    have hdiv_ub : 2 * Z_eps / h_tbar ≤ 2 * (1 / 20000) / (1 / 320) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hh_lb
    exact (mul_le_mul (by norm_num [δ_g] : 2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2 ≤ 3)
      hdiv_ub (by positivity [hZ_nonneg]) (by norm_num)).trans_lt (by norm_num)
  refine ⟨hprob, quadratic_fin_one_obj, hxstar,
    fun ω k ↦ controllableNoise_self f params.htheta_pos (hT_bounds ω k).1 rfl,
    fun _ ↦ hasUniformlyBoundedSPDModel_def.mpr ⟨by norm_num, le_rfl, fun _ ↦ loewner_one_one⟩,
    by norm_num [δ_g], by norm_num [eps], by rw [hfx0]; norm_num [eps],
    ht0_eq, hI_acc, hN_eq_one, ?_⟩
  simp_rw [hN_eq_one, ENat.toENNReal_one, lintegral_const, huniv, mul_one]
  exact ENNReal.ofReal_lt_one.mpr hprinted_lt

/-- Counterexample showing why `t_bar ≤ t_0` (or `downCount`) is required in **Theorem 4.4**:
when `0 < t_0 < t_bar` (`t_0 = τ * t_bar`),
`2 * Z_eps / h(t_bar) + Real.log (t_bar / t_0) / Real.log τ < 0` even for `Z_eps > 0`. -/
theorem erratum_printed_hitting_time_bound_neg_when_t0_lt_tbar :
    let params : DecreasingNoiseParams :=
      { c := 1 / 2, etaBar := 1 / 2, tau := 1 / 10, theta := 1 / 8, tMax := 1,
        hc_pos := by norm_num, hc_lt := by norm_num, heta_pos := by norm_num,
        heta_lt := by norm_num, htau_pos := by norm_num, htau_lt := by norm_num,
        htheta_pos := by norm_num, htheta_lt := by norm_num, htheta_sum := by norm_num,
        htmax_pos := by norm_num }
    let t_bar : ℝ := decreasingNoiseTBar params 1 1; let t_0 : ℝ := 1 / 100
    let Z_eps : ℝ := Real.log (2001 / 2000)
    0 < t_0 ∧ t_0 < t_bar ∧ 0 < Z_eps ∧ 2 * Z_eps / decreasingNoiseH params 1 1 t_bar +
        Real.log (t_bar / t_0) / Real.log params.tau < 0 := by
  intro params t_bar t_0 Z_eps
  have htbar_eq : t_bar = 1 / 10 := by
    change 2 * 1 * ((1 - (1 / 2 : ℝ)) / 1) * (1 - 1 / 2 - 2 * (1 / 8)) /
      (((1 - (1 / 2 : ℝ)) / 1) * 1 + 2) = 1 / 10; norm_num
  have hZ_ub : Z_eps ≤ 1 / 2000 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2001 / 2000)).trans (by norm_num)
  have hh_lb : 1 / 320 ≤ decreasingNoiseH params 1 1 t_bar := by
    rw [htbar_eq]; exact printed_h_tbar_lb params rfl rfl rfl rfl
  have hlog_neg_one : Real.log (t_bar / t_0) / Real.log params.tau = -1 := by
    rw [show t_bar / t_0 = params.tau⁻¹ by rw [htbar_eq]; change _ = (1 / 10 : ℝ)⁻¹; norm_num [t_0],
      Real.log_inv, neg_div, div_self (Real.log_neg params.htau_pos params.htau_lt).ne]
  have hdiv_ub : 2 * Z_eps / decreasingNoiseH params 1 1 t_bar ≤ 2 * (1 / 2000) / (1 / 320) :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hh_lb
  refine ⟨by norm_num [t_0], by rw [htbar_eq]; norm_num [t_0], Real.log_pos (by norm_num), ?_⟩
  rw [hlog_neg_one]; linarith

private noncomputable def dnWitnessParams : DecreasingNoiseParams :=
  { c := 1 / 2, etaBar := 1 / 2, tau := 1 / 2, theta := 1 / 8, tMax := 1 / 20,
    hc_pos := by norm_num, hc_lt := by norm_num, heta_pos := by norm_num, heta_lt := by norm_num,
    htau_pos := by norm_num, htau_lt := by norm_num, htheta_pos := by norm_num,
    htheta_lt := by norm_num, htheta_sum := by norm_num, htmax_pos := by norm_num }

private noncomputable def dnWitnessF : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ (1 / 2) * (x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2) - (1 / 100) * Real.cos (x.ofLp 0)

private noncomputable def dnWitnessGrad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![x.ofLp 0 + (1 / 100) * Real.sin (x.ofLp 0), 2 * x.ofLp 1]

private noncomputable def dnWitnessHess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun x ↦ Matrix.diagonal ![1 + (1 / 100) * Real.cos (x.ofLp 0), 2]

private noncomputable def dnWitnessFTilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ dnWitnessF x + (1 / 100000 : ℝ) * ‖dnWitnessGrad x‖ ^ 2

private lemma dnWitness_smoothStronglyConvex :
    SmoothStronglyConvexObjective dnWitnessF dnWitnessGrad dnWitnessHess (1 / 2) 2 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcd : ContDiff ℝ 2 dnWitnessF :=
    (contDiff_const.mul ((p0.contDiff.pow 2).add (contDiff_const.mul (p1.contDiff.pow 2)))).sub
      (contDiff_const.mul ((Real.contDiff_cos (n := 2)).comp p0.contDiff))
  have hgrad : ∀ x, HasGradientAt dnWitnessF (dnWitnessGrad x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun y ↦ p0 y ^ 2) ((2 * p0 x) • p0) x := by
      simpa [pow_one, mul_comm] using (p0.hasFDerivAt (x := x)).pow 2
    have h1 : HasFDerivAt (fun y ↦ 2 * p1 y ^ 2) ((2 : ℝ) • ((2 * p1 x) • p1)) x := by
      simpa [pow_one, mul_comm] using ((p1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
    have hcos : HasFDerivAt (fun y ↦ Real.cos (p0 y)) ((-Real.sin (p0 x)) • p0) x := by
      convert (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)) using 1
      ext v; simp
    rw [← show (fun y ↦ (1 / 2 : ℝ) * (p0 y ^ 2 + 2 * p1 y ^ 2) - (1 / 100) * Real.cos (p0 y)) =
      dnWitnessF by ext y; simp [dnWitnessF, p0, p1]]
    convert ((h0.add h1).const_mul (1 / 2 : ℝ)).sub (hcos.const_mul (1 / 100 : ℝ)) using 1
    ext v; simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, add_apply,
      smul_eq_mul]
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dnWitnessGrad, p0, p1, PiLp.proj_apply, star_trivial, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hhess : ∀ x, HasFDerivAt dnWitnessGrad
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dnWitnessHess x)) x := fun x ↦ by
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hsin : HasFDerivAt (fun y ↦ Real.sin (p0 y)) ((Real.cos (p0 x)) • p0) x := by
      convert (Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)) using 1
      ext v; simp
    have hc0 := (p0.hasFDerivAt (x := x)).add (hsin.const_mul (1 / 100 : ℝ))
    convert (hc0.smul_const e0).add (((p1.hasFDerivAt (x := x)).const_mul (2 : ℝ)).smul_const e1)
      using 1
    · ext y i; fin_cases i <;> simp [dnWitnessGrad, p0, p1, e0, e1]
    · ext v i; fin_cases i <;> simp [dnWitnessHess, p0, p1, e0, e1, Matrix.mulVec, dotProduct]
      ring
  have hloew : ∀ x, HasLoewnerBounds (dnWitnessHess x) (1 / 2) 2 := fun x ↦ by
    have hcos_lo := Real.neg_one_le_cos (p0 x); have hcos_hi := Real.cos_le_one (p0 x)
    refine hasLoewnerBounds_def.mpr ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
    · rw [show dnWitnessHess x - (1 / 2 : ℝ) • 1 = Matrix.diagonal
          ![1 / 2 + (1 / 100) * Real.cos (p0 x), 3 / 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [dnWitnessHess, p0] <;> ring]
      exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by dsimp; linarith, by norm_num⟩)
    · rw [show (2 : ℝ) • 1 - dnWitnessHess x = Matrix.diagonal
          ![1 - (1 / 100) * Real.cos (p0 x), 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [dnWitnessHess, p0]; ring]
      exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by dsimp; linarith, by norm_num⟩)
  exact ⟨hcd, hgrad, hhess, hloew, by norm_num, by norm_num⟩

private lemma dnWitness_isMinOn : IsMinOn dnWitnessF Set.univ 0 := fun x _ ↦ by
  change dnWitnessF 0 ≤ dnWitnessF x
  simp only [dnWitnessF, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, Real.cos_zero, mul_one, zero_sub]
  linarith [Real.cos_le_one (x.ofLp 0), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

private lemma dnWitness_hess_ne :
    dnWitnessHess 0 ≠ dnWitnessHess (WithLp.toLp 2 ![1, 0]) := fun h ↦ by
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [dnWitnessHess, PiLp.zero_apply, Real.cos_zero, mul_one, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero] at h00
  exact one_ne_zero ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])).mp (by linarith))

private lemma dnWitness_hH_loew1 : HasLoewnerBounds (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 2 :=
  hasLoewnerBounds_def.mpr ⟨Matrix.isSymm_one,
    (show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1 = Matrix.diagonal ![1 / 2, 1 / 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num) ▸
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩),
    (show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = Matrix.diagonal ![1, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num) ▸
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)⟩

private noncomputable def dnWitnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable def dnWitnessStepPair : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  Nat.rec (fun _ ↦ (dnWitnessX0, (1 / 40 : ℝ))) fun k prev ω ↦
    let p := prev ω; let g := if k = 0 ∧ ω = 0 then -dnWitnessGrad p.1 else dnWitnessGrad p.1
    decreasingNoiseStepUpdate dnWitnessParams dnWitnessFTilde p.1 g
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-g) 0 2) p.2

private noncomputable def dnWitnessX (k : ℕ) (ω : Fin 4) := (dnWitnessStepPair k ω).1
private noncomputable def dnWitnessT (k : ℕ) (ω : Fin 4) := (dnWitnessStepPair k ω).2
private noncomputable def dnWitnessG (k : ℕ) (ω : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 ∧ ω = 0 then -dnWitnessGrad (dnWitnessX k ω) else dnWitnessGrad (dnWitnessX k ω)

private lemma dnWitness_grad_x0_lb : (1 / 2 : ℝ) ≤ ‖dnWitnessGrad dnWitnessX0‖ := by
  have h1 := (dnWitness_smoothStronglyConvex.grad_norm_bounds dnWitness_isMinOn dnWitnessX0).1
  rwa [(show ‖dnWitnessX0 - 0‖ = 1 from by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [dnWitnessX0]), mul_one] at h1

private lemma dnWitness_fx0_sub_f0_ge : (1 / 2 : ℝ) ≤ dnWitnessF dnWitnessX0 - dnWitnessF 0 := by
  have hcos : Real.cos 1 ≤ 1 := Real.cos_le_one 1
  simp only [dnWitnessF, dnWitnessX0, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.cos_zero]; linarith

private lemma dnWitness_grad_step_sq_le {x s : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hs : ‖s‖ = ‖dnWitnessGrad x‖) (ht_nonneg : 0 ≤ t) (ht_hi : t ≤ 1 / 20) :
    ‖dnWitnessGrad (x + t • s)‖ ^ 2 ≤ (121 / 100 : ℝ) * ‖dnWitnessGrad x‖ ^ 2 := by
  have hlip := dnWitness_smoothStronglyConvex.lipschitz_grad (x + t • s) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nonneg, hs] at hlip
  have htri : ‖dnWitnessGrad (x + t • s)‖ ≤ (11 / 10 : ℝ) * ‖dnWitnessGrad x‖ := by
    have hadd := norm_add_le (dnWitnessGrad (x + t • s) - dnWitnessGrad x) (dnWitnessGrad x)
    rw [sub_add_cancel] at hadd; nlinarith [norm_nonneg (dnWitnessGrad x)]
  nlinarith [htri, norm_nonneg (dnWitnessGrad (x + t • s))]

private lemma dnWitness_controllableNoise {x g : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hg : g = dnWitnessGrad x ∨ g = -dnWitnessGrad x) (ht_lo : (1 / 80 : ℝ) ≤ t)
    (ht_hi : t ≤ 1 / 20) : HasControllableFunctionNoise dnWitnessF dnWitnessFTilde x g
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-g) 0 2) t dnWitnessParams.theta := by
  set s := (1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-g) 0 2
  have hs : s = -g := cgIterate_one_eq_neg 2 le_rfl g
  have hgs : ⟪s, g⟫_ℝ = -‖g‖ ^ 2 := by rw [hs, inner_neg_left, real_inner_self_eq_norm_sq]
  have hnorm_g : ‖g‖ = ‖dnWitnessGrad x‖ := by rcases hg with rfl | rfl <;> simp
  have hrhs : (1 / 640 : ℝ) * ‖dnWitnessGrad x‖ ^ 2 ≤ -dnWitnessParams.theta * t * ⟪s, g⟫_ℝ := by
    rw [show dnWitnessParams.theta = 1 / 8 from rfl, hgs, hnorm_g]
    nlinarith [sq_nonneg ‖dnWitnessGrad x‖]
  have hsq := dnWitness_grad_step_sq_le (x := x) (s := s) (by rw [hs, norm_neg, hnorm_g])
    (by linarith) ht_hi
  have hdiff : ∀ z, |dnWitnessF z - dnWitnessFTilde z| =
      (1 / 100000 : ℝ) * ‖dnWitnessGrad z‖ ^ 2 := fun z ↦ by
    rw [show dnWitnessF z - dnWitnessFTilde z = -((1 / 100000 : ℝ) * ‖dnWitnessGrad z‖ ^ 2)
      by simp [dnWitnessFTilde], abs_neg, abs_of_nonneg (by positivity)]
  refine hasControllableFunctionNoise_def.mpr ⟨dnWitnessParams.htheta_pos, ?_, ?_⟩ <;>
    · rw [hdiff]; linarith [sq_nonneg ‖dnWitnessGrad x‖]

private lemma dnWitness_armijo_true (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht_lo : (1 / 80 : ℝ) ≤ t) (ht_hi : t ≤ 1 / 20) : decreasingNoiseArmijo dnWitnessParams
      dnWitnessFTilde x (dnWitnessGrad x)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessGrad x) 0 2) t := by
  rw [decreasingNoiseArmijo_def, cgIterate_one_eq_neg 2 le_rfl]
  have hquad := dnWitness_smoothStronglyConvex.quadratic_upper_bound (x + t • (-dnWitnessGrad x)) x
  rw [add_sub_cancel_left, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)] at hquad
  have hsq := dnWitness_grad_step_sq_le (norm_neg (dnWitnessGrad x)) (by linarith) ht_hi
  have hmul := mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith : -(1 / 2 : ℝ) * t + t ^ 2 + (121 / 10000000 : ℝ) ≤ 0)
    (sq_nonneg ‖dnWitnessGrad x‖)
  change dnWitnessF (x + t • (-dnWitnessGrad x)) +
      (1 / 100000 : ℝ) * ‖dnWitnessGrad (x + t • (-dnWitnessGrad x))‖ ^ 2 ≤
    dnWitnessF x + (1 / 100000 : ℝ) * ‖dnWitnessGrad x‖ ^ 2 +
      dnWitnessParams.c * t * ⟪-dnWitnessGrad x, dnWitnessGrad x⟫_ℝ
  rw [show dnWitnessParams.c = 1 / 2 from rfl, show ⟪-dnWitnessGrad x, dnWitnessGrad x⟫_ℝ =
    -‖dnWitnessGrad x‖ ^ 2 by rw [inner_neg_left, real_inner_self_eq_norm_sq]]
  have hid : (2 : ℝ) / 2 * (t * ‖dnWitnessGrad x‖) ^ 2 = t ^ 2 * ‖dnWitnessGrad x‖ ^ 2 := by ring
  linarith [hquad, hid, hsq, hmul, sq_nonneg ‖dnWitnessGrad x‖]

private lemma dnWitness_armijo_false : ¬ decreasingNoiseArmijo dnWitnessParams dnWitnessFTilde
    (dnWitnessX 0 0) (dnWitnessG 0 0)
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessG 0 0) 0 2) (dnWitnessT 0 0) := by
  intro h
  change dnWitnessFTilde (dnWitnessX0 + (1 / 40 : ℝ) •
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-(-dnWitnessGrad dnWitnessX0)) 0 2)) ≤
    dnWitnessFTilde dnWitnessX0 + dnWitnessParams.c * (1 / 40 : ℝ) *
      ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-(-dnWitnessGrad dnWitnessX0)) 0 2,
        -dnWitnessGrad dnWitnessX0⟫_ℝ at h
  rw [cgIterate_one_eq_neg 2 le_rfl (-dnWitnessGrad dnWitnessX0), neg_neg] at h
  have htan := dnWitness_smoothStronglyConvex.tangent_lower_bound
    (dnWitnessX0 + (1 / 40 : ℝ) • dnWitnessGrad dnWitnessX0) dnWitnessX0
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at htan
  change dnWitnessF (dnWitnessX0 + (1 / 40 : ℝ) • dnWitnessGrad dnWitnessX0) + (1 / 100000 : ℝ) *
      ‖dnWitnessGrad (dnWitnessX0 + (1 / 40 : ℝ) • dnWitnessGrad dnWitnessX0)‖ ^ 2 ≤
    dnWitnessF dnWitnessX0 + (1 / 100000 : ℝ) * ‖dnWitnessGrad dnWitnessX0‖ ^ 2 +
      dnWitnessParams.c * (1 / 40 : ℝ) *
        ⟪dnWitnessGrad dnWitnessX0, -dnWitnessGrad dnWitnessX0⟫_ℝ at h
  rw [show dnWitnessParams.c = 1 / 2 from rfl, show ⟪dnWitnessGrad dnWitnessX0,
    -dnWitnessGrad dnWitnessX0⟫_ℝ = -‖dnWitnessGrad dnWitnessX0‖ ^ 2 by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]] at h
  have hg_pos : 0 < ‖dnWitnessGrad dnWitnessX0‖ ^ 2 := by nlinarith [dnWitness_grad_x0_lb]
  linarith [sq_nonneg ‖(1 / 40 : ℝ) • dnWitnessGrad dnWitnessX0‖,
    sq_nonneg ‖dnWitnessGrad (dnWitnessX0 + (1 / 40 : ℝ) • dnWitnessGrad dnWitnessX0)‖]

private lemma dnWitness_T1_0 : dnWitnessT 1 0 = 1 / 80 := by
  have hupd : dnWitnessT 1 0 = dnWitnessParams.tau * dnWitnessT 0 0 :=
    congrArg Prod.snd (decreasingNoiseStepUpdate_fail dnWitnessParams dnWitness_armijo_false)
  rw [hupd]; change (1 / 2 : ℝ) * (1 / 40) = 1 / 80; norm_num

private lemma dnWitnessT_bounds (ω : Fin 4) (k : ℕ) :
    (1 / 80 : ℝ) ≤ dnWitnessT k ω ∧ dnWitnessT k ω ≤ 1 / 20 := by
  induction k with
  | zero => change (1 / 80 : ℝ) ≤ 1 / 40 ∧ (1 / 40 : ℝ) ≤ 1 / 20; norm_num
  | succ k ih =>
    by_cases h0 : k = 0 ∧ ω = 0
    · rcases h0 with ⟨rfl, rfl⟩; rw [dnWitness_T1_0]; norm_num
    · have hsuff : decreasingNoiseArmijo dnWitnessParams dnWitnessFTilde (dnWitnessX k ω)
          (dnWitnessG k ω) ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessG k ω) 0 2)
          (dnWitnessT k ω) := by
        rw [show dnWitnessG k ω = dnWitnessGrad (dnWitnessX k ω) by simp [dnWitnessG, h0]]
        exact dnWitness_armijo_true (dnWitnessX k ω) ih.1 ih.2
      have hupd : dnWitnessT (k + 1) ω =
          min dnWitnessParams.tMax (dnWitnessParams.tau⁻¹ * dnWitnessT k ω) :=
        congrArg Prod.snd (decreasingNoiseStepUpdate_succ dnWitnessParams hsuff)
      rw [hupd]; change (1 / 80 : ℝ) ≤ min (1 / 20) ((1 / 2 : ℝ)⁻¹ * dnWitnessT k ω) ∧
        min (1 / 20) ((1 / 2 : ℝ)⁻¹ * dnWitnessT k ω) ≤ 1 / 20
      exact ⟨le_min (by norm_num) (by linarith [ih.1]), min_le_left _ _⟩

/-- Joint non-vacuity and non-degeneracy witness for **Theorem 4.4**: constructs
a concrete **Algorithm 4.1** stochastic process on `EuclideanSpace ℝ (Fin 2)` with a non-quadratic
$C^2$ strongly convex objective `f` (`lam1 = 1 / 2 < 2 = lamN`, non-constant `hess`), nontrivial
controllable function noise `ftilde ≠ f`, uniform probability space `Ω = Fin 4`, nontrivial
filtration `ℱ 0 = ⊥ ≠ ⊤ = ℱ 1`, positive-probability false gradient step at `k = 0, ω = 0`
causing an Armijo failure (`T 1 0 < T 0 0`, `hittingTimeSubopt > 1`), `t_max = 2 * t_bar`, and
`t_0 = t_bar`, explicitly certifying every hypothesis, non-degeneracy condition, and the expected
hitting-time bound of `theorem4_4_expected_hitting_time`. -/
theorem decreasingNoise_expected_hitting_time_witness :
    let params : DecreasingNoiseParams :=
      { c := 1 / 2, etaBar := 1 / 2, tau := 1 / 2, theta := 1 / 8, tMax := 1 / 20,
        hc_pos := by norm_num, hc_lt := by norm_num, heta_pos := by norm_num,
        heta_lt := by norm_num, htau_pos := by norm_num, htau_lt := by norm_num,
        htheta_pos := by norm_num, htheta_lt := by norm_num, htheta_sum := by norm_num,
        htmax_pos := by norm_num }
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 / 2) * (p0 x ^ 2 + 2 * p1 x ^ 2) - (1 / 100) * Real.cos (p0 x)
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 ![p0 x + (1 / 100) * Real.sin (p0 x), 2 * p1 x]
    let hess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.diagonal ![1 + (1 / 100) * Real.cos (p0 x), 2]
    let ftilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      f x + (1 / 100000 : ℝ) * ‖grad x‖ ^ 2
    let P : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac 2 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 3
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) :=
      ⟨fun k ↦ if k = 0 then ⊥ else ⊤, fun i j hij ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [bot_le]
        · simp [hi.ne', show j ≠ 0 by omega],
        fun k ↦ by rcases k with _ | k <;> [exact bot_le; exact le_top]⟩
    ∃ (x0 xstar : EuclideanSpace ℝ (Fin 2)) (X G r_cg : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H_mat : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
      (eta T : ℕ → Fin 4 → ℝ) (m_cg : ℕ → Fin 4 → ℕ) (lam1 lamN eps t_0 δ_g : ℝ),
      IsProbabilityMeasure P ∧ ℱ 0 ≠ ℱ 1 ∧
      SmoothStronglyConvexObjective f grad hess lam1 lamN ∧ IsMinOn f Set.univ xstar ∧
      lam1 < lamN ∧ (∃ x y, hess x ≠ hess y) ∧
      ftilde ≠ f ∧ (∃ ω k, ftilde (X k ω) ≠ f (X k ω)) ∧
      (∀ ω k, HasControllableFunctionNoise f ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) params.theta) ∧
      (∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN) ∧
      δ_g < 1 / 2 ∧ 0 < eps ∧ eps < f x0 - f xstar ∧
      0 < t_0 ∧ t_0 = decreasingNoiseTBar params lam1 lamN ∧
      params.tMax = 2 * decreasingNoiseTBar params lam1 lamN ∧
      t_0 ≤ params.tMax ∧ decreasingNoiseTBar params lam1 lamN ≤ params.tau * params.tMax ∧
      (∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * decreasingNoiseTBar params lam1 lamN) ∧
      (∃ m_max : ℤ, params.tMax =
        params.tau⁻¹ ^ m_max * decreasingNoiseTBar params lam1 lamN) ∧
      (∀ ω, X 0 ω = x0) ∧ (∀ ω, T 0 ω = t_0) ∧
      (∀ ω k, 0 < eta k ω) ∧ (∀ ω k, eta k ω < params.etaBar) ∧
      (∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω)) ∧
      (∀ ω k, (X (k + 1) ω, T (k + 1) ω) = decreasingNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)) ∧
      (∀ j, Measurable[ℱ j] (X j)) ∧ (∀ k, StronglyMeasurable[ℱ k] (T k)) ∧
      (∀ k, MeasurableSet[ℱ (k + 1)]
        {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)}) ∧
      (∀ k, MeasurableSet[ℱ (k + 1)]
        {ω | decreasingNoiseArmijo params ftilde (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)}) ∧
      IsProbAccurateGradient P ℱ (fun k ω ↦
        IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g ∧
      ¬ IsTrueGradientStep grad (X 0 0) (G 0 0) (T 0 0) (eta 0 0) ∧
      0 < P.real {ω | ¬ IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)} ∧
      (∃ ω, (1 : ℕ∞) < hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) ∧
      (∃ ω, T 1 ω < T 0 ω) ∧
      ∫⁻ ω, ENat.toENNReal (hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) ∂P ≤
        ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
          (2 * (logProgressTarget f xstar x0 eps +
              decreasingNoiseH params lam1 lamN (decreasingNoiseTBar params lam1 lamN)) /
            decreasingNoiseH params lam1 lamN (decreasingNoiseTBar params lam1 lamN) +
            (upCount params.tau (decreasingNoiseTBar params lam1 lamN) t_0 : ℝ))) := by
  intro params p0 p1 f grad hess ftilde P ℱ
  have hf_eq : f = dnWitnessF := rfl; have hgrad_eq : grad = dnWitnessGrad := rfl
  have hhess_eq : hess = dnWitnessHess := rfl
  have hftilde_eq : ftilde = dnWitnessFTilde := rfl
  have hparams_eq : params = dnWitnessParams := rfl
  have huniv : P Set.univ = 1 :=
    (ENNReal.toReal_eq_toReal_iff' (by simp [P]) ENNReal.one_ne_top).mp
      (by simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]; norm_num)
  have hprob : IsProbabilityMeasure P := ⟨huniv⟩
  have hℱ_ne : ℱ 0 ≠ ℱ 1 := fun h ↦ by
    have hm : MeasurableSet[⊥] ({0} : Set (Fin 4)) := by
      change MeasurableSet[ℱ 0] ({0} : Set (Fin 4)); rw [h]; exact .of_discrete
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h0 | h1
    · exact Set.singleton_ne_empty (0 : Fin 4) h0
    · have : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h1.symm ▸ Set.mem_univ 1; simp at this
  have hf : SmoothStronglyConvexObjective f grad hess (1 / 2) 2 :=
    hf_eq ▸ hgrad_eq ▸ hhess_eq ▸ dnWitness_smoothStronglyConvex
  have hxstar : IsMinOn f Set.univ 0 := hf_eq ▸ dnWitness_isMinOn
  have hhess_ne : ∃ x y, hess x ≠ hess y :=
    hhess_eq ▸ ⟨0, WithLp.toLp 2 ![1, 0], dnWitness_hess_ne⟩
  have hftilde_x0 : ftilde (dnWitnessX 0 0) ≠ f (dnWitnessX 0 0) := by
    rw [hftilde_eq, hf_eq]
    change dnWitnessF dnWitnessX0 + (1 / 100000 : ℝ) * ‖dnWitnessGrad dnWitnessX0‖ ^ 2 ≠
      dnWitnessF dnWitnessX0
    intro h; nlinarith [dnWitness_grad_x0_lb]
  have hftilde_ne : ftilde ≠ f := fun h ↦ hftilde_x0 (congr_fun h (dnWitnessX 0 0))
  have heta : params.etaBar = 1 / 2 := rfl; have htau : params.tau = 1 / 2 := rfl
  have htmax : params.tMax = 1 / 20 := rfl
  have htbar_eq : decreasingNoiseTBar params (1 / 2) 2 = 1 / 40 := by
    change 2 * (1 / 2) * ((1 - (1 / 2 : ℝ)) / 2) * (1 - 1 / 2 - 2 * (1 / 8)) /
      (((1 - (1 / 2 : ℝ)) / 2) * 2 + 2) = 1 / 40; norm_num
  have hx0_gt : (1 / 8 : ℝ) < f dnWitnessX0 - f 0 := by
    rw [hf_eq]; linarith [dnWitness_fx0_sub_f0_ge]
  have hnoise : ∀ ω k, HasControllableFunctionNoise f ftilde (dnWitnessX k ω) (dnWitnessG k ω)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessG k ω) 0 2)
      (dnWitnessT k ω) params.theta := fun ω k ↦ by
    rw [hf_eq, hftilde_eq, hparams_eq]
    refine dnWitness_controllableNoise ?_ (dnWitnessT_bounds ω k).1 (dnWitnessT_bounds ω k).2
    by_cases h0 : k = 0 ∧ ω = 0 <;> simp [dnWitnessG, h0]
  have hH_unif : ∀ _ : Fin 4,
      HasUniformlyBoundedSPDModel (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 / 2) 2 :=
    fun _ ↦ hasUniformlyBoundedSPDModel_def.mpr
      ⟨by norm_num, by norm_num, fun _ ↦ dnWitness_hH_loew1⟩
  have hcg : ∀ ω k, IsInexactNewtonStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (dnWitnessG k ω)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessG k ω) 0 2) 0 (1 / 4) := fun _ _ ↦
    isInexactNewtonStep_def.mpr ⟨by simp [cgIterate_one_eq_neg 2 le_rfl],
      by simp only [norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)⟩
  have hstep : ∀ ω k, (dnWitnessX (k + 1) ω, dnWitnessT (k + 1) ω) =
      decreasingNoiseStepUpdate params ftilde (dnWitnessX k ω) (dnWitnessG k ω)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (-dnWitnessG k ω) 0 2) (dnWitnessT k ω) :=
    fun _ _ ↦ by rw [hparams_eq, hftilde_eq]; rfl
  have hX_meas : ∀ j, Measurable[ℱ j] (dnWitnessX j) := fun j ↦ by
    rcases j with _ | j <;> [exact measurable_const; exact fun _ _ ↦ trivial]
  have hT_meas : ∀ k, StronglyMeasurable[ℱ k] (dnWitnessT k) := fun k ↦ by
    rcases k with _ | k <;> [exact stronglyMeasurable_const;
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial]
  have hfalse0 : ¬ IsTrueGradientStep grad (dnWitnessX 0 0) (dnWitnessG 0 0)
      (dnWitnessT 0 0) (1 / 4) := fun htrue ↦ by
    rw [hgrad_eq] at htrue; have h0 := isTrueGradientStep_def.mp htrue
    change ‖-dnWitnessGrad dnWitnessX0 - dnWitnessGrad dnWitnessX0‖ ≤
      (1 / 40 : ℝ) * (1 / 4) * ‖-dnWitnessGrad dnWitnessX0‖ at h0
    rw [show -dnWitnessGrad dnWitnessX0 - dnWitnessGrad dnWitnessX0 =
        (-2 : ℝ) • dnWitnessGrad dnWitnessX0 by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num), norm_neg] at h0
    linarith [dnWitness_grad_x0_lb]
  have hI0_set : {ω' : Fin 4 | IsTrueGradientStep grad (dnWitnessX 0 ω')
      (dnWitnessG 0 ω') (dnWitnessT 0 ω') (1 / 4)} = ({0} : Set (Fin 4))ᶜ := by
    ext ω'; simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    by_cases hω : ω' = 0
    · subst hω; simp only [not_true_eq_false, iff_false]; exact hfalse0
    · simp only [hω, not_false_eq_true, iff_true, isTrueGradientStep_def, hgrad_eq, dnWitnessG,
        and_false, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith [(dnWitnessT_bounds ω' 0).1]) (by norm_num))
        (norm_nonneg _)
  have hP0 : P.real {0} = 1 / 4 := by simp [P, Measure.real, ENNReal.toReal_inv]
  have hP_fail_pos : 0 < P.real {ω | ¬ IsTrueGradientStep grad (dnWitnessX 0 ω)
      (dnWitnessG 0 ω) (dnWitnessT 0 ω) (1 / 4)} := by
    have hnot : {ω' : Fin 4 | ¬ IsTrueGradientStep grad (dnWitnessX 0 ω')
        (dnWitnessG 0 ω') (dnWitnessT 0 ω') (1 / 4)} = ({0} : Set (Fin 4)) := by
      ext ω'; simpa [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff] using
        not_congr (Set.ext_iff.mp hI0_set ω')
    rw [hnot, hP0]; norm_num
  have hI_acc : IsProbAccurateGradient P ℱ (fun k ω ↦ IsTrueGradientStep grad
      (dnWitnessX k ω) (dnWitnessG k ω) (dnWitnessT k ω) (1 / 4)) (1 / 4) := by
    refine isProbAccurateGradient_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    cases k with
    | zero =>
      rw [hI0_set, show P[Set.indicator ({0}ᶜ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) | ℱ 0] =
          fun _ ↦ (3 / 4 : ℝ) by
        change P[Set.indicator ({0}ᶜ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) | ⊥] = _
        rw [MeasureTheory.condExp_bot]; ext _
        rw [MeasureTheory.integral_indicator_const (1 : ℝ) .of_discrete, smul_eq_mul, mul_one,
          MeasureTheory.measureReal_compl .of_discrete,
          show P.real Set.univ = 1 by simp [Measure.real, huniv], hP0]; norm_num]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    | succ k =>
      have hset : {ω' : Fin 4 | IsTrueGradientStep grad (dnWitnessX (k + 1) ω')
          (dnWitnessG (k + 1) ω') (dnWitnessT (k + 1) ω') (1 / 4)} = Set.univ := by
        ext ω'; simp only [mem_ofPred_eq, mem_univ, iff_true, isTrueGradientStep_def, hgrad_eq,
          dnWitnessG, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
          sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith [(dnWitnessT_bounds ω' (k + 1)).1])
          (by norm_num)) (norm_nonneg _)
      rw [hset, Set.indicator_univ, condExp_const (ℱ.le (k + 1)) (1 : ℝ)]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hhit_gt_one : ∃ ω, (1 : ℕ∞) < hittingTimeSubopt f 0 (fun j ↦ dnWitnessX j ω) (1 / 8) :=
    ⟨0, lt_hittingTimeSubopt_iff.mpr fun j hj ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact hx0_gt
      · rwa [show dnWitnessX 1 0 = dnWitnessX0 from congrArg Prod.fst
          (decreasingNoiseStepUpdate_fail dnWitnessParams dnWitness_armijo_false)]⟩
  have hT_dec : ∃ ω, dnWitnessT 1 ω < dnWitnessT 0 ω :=
    ⟨0, by rw [dnWitness_T1_0]; change (1 / 80 : ℝ) < 1 / 40; norm_num⟩
  have ht0_le : (1 / 40 : ℝ) ≤ params.tMax := by rw [htmax]; norm_num
  have htbar_le : decreasingNoiseTBar params (1 / 2) 2 ≤ params.tau * params.tMax := by
    rw [htbar_eq, htau, htmax]; norm_num
  have h0_grid : ∃ m₀ : ℤ,
      (1 / 40 : ℝ) = params.tau⁻¹ ^ m₀ * decreasingNoiseTBar params (1 / 2) 2 :=
    ⟨0, by rw [htbar_eq]; norm_num⟩
  have hmax_grid : ∃ m_max : ℤ,
      params.tMax = params.tau⁻¹ ^ m_max * decreasingNoiseTBar params (1 / 2) 2 :=
    ⟨1, by rw [htbar_eq, htau, htmax]; norm_num⟩
  have hmain := @theorem4_4_expected_hitting_time 2 params (Fin 4) inferInstance P hprob ℱ
    f ftilde grad hess dnWitnessX0 0 dnWitnessX dnWitnessG (fun _ _ ↦ 0)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 4) dnWitnessT (fun _ _ ↦ 2) (1 / 2) 2 (1 / 8) (1 / 40) (1 / 4)
    hf hxstar hnoise hH_unif (by norm_num) (by norm_num) hx0_gt (by norm_num) (by rw [htbar_eq])
    ht0_le htbar_le h0_grid hmax_grid (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by rw [heta]; norm_num) hcg hstep hX_meas hT_meas (fun _ ↦ trivial)
    (fun _ ↦ trivial) hI_acc
  exact ⟨dnWitnessX0, 0, dnWitnessX, dnWitnessG, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1 / 4,
    dnWitnessT, fun _ _ ↦ 2, 1 / 2, 2, 1 / 8, 1 / 40, 1 / 4, hprob, hℱ_ne, hf, hxstar,
    by norm_num, hhess_ne, hftilde_ne, ⟨0, 0, hftilde_x0⟩, hnoise, hH_unif, by norm_num,
    by norm_num, hx0_gt, by norm_num, htbar_eq.symm, by rw [htbar_eq, htmax]; norm_num, ht0_le,
    htbar_le, h0_grid, hmax_grid, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by rw [heta]; norm_num, hcg, hstep, hX_meas, hT_meas, fun _ ↦ trivial,
    fun _ ↦ trivial, hI_acc, hfalse0, hP_fail_pos, hhit_gt_one, hT_dec, hmain⟩

end CounterexamplesAndWitness

end Papers.arxiv_2205_06710
