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

/-!
# Linesearch Inexact Newton-CG with Bounded Function Noise (Section 3)

Formalizes Section 3 of Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`):
- Non-monotone Armijo sufficient-decrease condition (eq. (21)) and
  **Algorithm 3.1** (`main.tex:400-412`) step-size update `boundedNoiseStepUpdate`
  (using `min t_max (τ⁻¹ * t)` so `t_{k+1} ∈ (0, t_max]`);
- **Lemma 3.1** (`main.tex:426-472`): sufficient-decrease threshold
  `t_bar = 2 * β * κ₁ * (1 - c) / (κ₁ * lamN + 2)` (`κ₁ = (1 - η_bar) / lamN`, `β = lam1`)
  guaranteeing acceptance on true iterations;
- **Assumption 3.4** (eq. (26)): minimum achievable target accuracy `ε` in the
  presence of bounded function noise `ε_f > 0`;
- **Lemma 3.5** (eq. (27), `main.tex:547-589`) and **Lemma 3.6** (`main.tex:593-618`):
  one-step Lyapunov progress bounds on true/successful, false/successful, and unsuccessful steps;
- Section 3 expected iteration complexity bound (`main.tex:636-640`) via **Theorem 3.3**
  (`berahas_cao_scheinberg_expected_hitting_time` on the `τ`-grid and grid-free
  `berahas_cao_scheinberg_expected_hitting_time_gridfree`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2205_06710

section Algorithm3_1

variable {n : ℕ}

/-- Hyperparameters of **Algorithm 3.1** (`main.tex:402`):
`c, η_bar, τ ∈ (0, 1)`, `t_max > 0`, and deterministic noise bound `ε_f > 0`. -/
structure BoundedNoiseParams where
  /-- Armijo sufficient-decrease slope constant `c ∈ (0, 1)`. -/
  c : ℝ
  /-- Upper bound `η_bar ∈ (0, 1)` on the inexact-Newton forcing term `η_k`. -/
  etaBar : ℝ
  /-- Backtracking contraction factor `τ ∈ (0, 1)`. -/
  tau : ℝ
  /-- Maximum admissible step size `t_max > 0`. -/
  tMax : ℝ
  /-- Deterministic function-noise upper bound `ε_f > 0`. -/
  epsF : ℝ
  hc_pos : 0 < c
  hc_lt : c < 1
  heta_pos : 0 < etaBar
  heta_lt : etaBar < 1
  htau_pos : 0 < tau
  htau_lt : tau < 1
  htmax_pos : 0 < tMax
  hepsf_pos : 0 < epsF

example : Nonempty BoundedNoiseParams :=
  ⟨BoundedNoiseParams.mk (1 / 2) (1 / 2) (1 / 2) 1 (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-monotone Armijo condition (eq. (21)):
`ftilde (x + t • s) ≤ ftilde x + c * t * ⟪s, g⟫_ℝ + 2 * ε_f`. -/
@[expose] def boundedNoiseArmijo (params : BoundedNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF

theorem boundedNoiseArmijo_def (params : BoundedNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    boundedNoiseArmijo params ftilde x g s t ↔
      ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF :=
  show (ftilde (x + t • s) ≤
      ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF) ↔ _ from Iff.rfl

/-- Step 3 iterate and step-size update of **Algorithm 3.1** (`main.tex:408-410`),
using `min params.tMax (params.tau⁻¹ * t)` so `t_{k+1} ∈ (0, t_max]`. -/
noncomputable def boundedNoiseStepUpdate (params : BoundedNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF then
    (x + t • s, min params.tMax (params.tau⁻¹ * t))
  else
    (x, params.tau * t)

theorem boundedNoiseStepUpdate_succ (params : BoundedNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hsuff : boundedNoiseArmijo params ftilde x g s t) :
    boundedNoiseStepUpdate params ftilde x g s t =
      (x + t • s, min params.tMax (params.tau⁻¹ * t)) := by
  have h : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF := hsuff
  simp [boundedNoiseStepUpdate, h]

theorem boundedNoiseStepUpdate_fail (params : BoundedNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hfail : ¬ boundedNoiseArmijo params ftilde x g s t) :
    boundedNoiseStepUpdate params ftilde x g s t = (x, params.tau * t) := by
  have h : ¬ ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF := hfail
  simp [boundedNoiseStepUpdate, h]

/-- Step-size invariant `t_{k+1} ∈ (0, t_max]` preserved by `boundedNoiseStepUpdate`. -/
theorem boundedNoiseStepUpdate_stepsize_mem (params : BoundedNoiseParams)
    (ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ params.tMax) :
    0 < (boundedNoiseStepUpdate params ftilde x g s t).2 ∧
      (boundedNoiseStepUpdate params ftilde x g s t).2 ≤ params.tMax := by
  by_cases hsuff : boundedNoiseArmijo params ftilde x g s t
  · rw [boundedNoiseStepUpdate_succ params hsuff]
    exact ⟨lt_min params.htmax_pos (mul_pos (inv_pos.mpr params.htau_pos) ht_pos), min_le_left _ _⟩
  · rw [boundedNoiseStepUpdate_fail params hsuff]
    refine ⟨mul_pos params.htau_pos ht_pos, ?_⟩
    calc
      params.tau * t ≤ 1 * params.tMax :=
        mul_le_mul params.htau_lt.le ht_le ht_pos.le zero_le_one
      _ = params.tMax := one_mul _

/-- When `t ≤ τ * t_max` and the step succeeds, `min t_max (τ⁻¹ * t) = τ⁻¹ * t`. -/
theorem boundedNoiseStepUpdate_stepsize_eq_inv_mul (params : BoundedNoiseParams)
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht_le : t ≤ params.tau * params.tMax)
    (hsuff : boundedNoiseArmijo params ftilde x g s t) :
    (boundedNoiseStepUpdate params ftilde x g s t).2 = params.tau⁻¹ * t := by
  rw [boundedNoiseStepUpdate_succ params hsuff]
  refine min_eq_right ?_
  rw [inv_mul_eq_div, div_le_iff₀ params.htau_pos]
  linarith

end Algorithm3_1

section BoundedNoiseLemmas

variable {n : ℕ}

/-- Sufficient-decrease step-size threshold
`t_bar = 2 * lam1 * ((1 - η_bar) / lamN) * (1 - c) / (((1 - η_bar) / lamN) * lamN + 2)` in
**Lemma 3.1**. -/
@[expose] noncomputable def boundedNoiseTBar
    (params : BoundedNoiseParams) (lam1 lamN : ℝ) : ℝ :=
  2 * lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) /
    (((1 - params.etaBar) / lamN) * lamN + 2)

theorem boundedNoiseTBar_pos (params : BoundedNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    0 < boundedNoiseTBar params lam1 lamN := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have h1c : 0 < 1 - params.c := sub_pos.mpr params.hc_lt
  unfold boundedNoiseTBar
  positivity

/-- **Lemma 3.1** (`main.tex:426-472`): under Assumptions 2.2, 2.3, 2.5, and 2.6,
if iteration `k` is true (`IsTrueGradientStep`) and `t ≤ boundedNoiseTBar params lam1 lamN`,
then the non-monotone Armijo condition (eq. (21)) holds. -/
theorem lemma3_1_sufficient_decrease_threshold
    (params : BoundedNoiseParams)
    {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN η_k t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x g r : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH : HasLoewnerBounds H lam1 lamN)
    (hη_pos : 0 < η_k) (hη_lt : η_k < params.etaBar)
    (hcg : IsInexactNewtonStep H g (H.cgIterate (-g) 0 m) r η_k)
    (htrue : IsTrueGradientStep grad x g t η_k)
    (ht_pos : 0 < t) (ht_le : t ≤ boundedNoiseTBar params lam1 lamN) :
    boundedNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t := by
  set s := H.cgIterate (-g) 0 m
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have hκ1_pos : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have _ := hη_pos
  obtain ⟨_, hnoise_all⟩ := hasBoundedFunctionNoise_def.mp hnoise
  obtain ⟨κ₁', _, _, _, _, _, hκ1_ge, _, _, _, _, _, _, hcg_all⟩ :=
    lemma2_1_cg_step_bounds (n := n) hlam1 hf.lam1_le_lamn params.heta_pos params.heta_lt
  obtain ⟨hs_low, _, _, _, _⟩ := hcg_all H η_k hH hη_lt g r m hcg
  have hbeta_direct : lam1 * ‖s‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by
    have h2 : -⟪g, s⟫_ℝ = ⟪s, H.toEuclideanLin s⟫_ℝ := by
      rw [real_inner_comm]
      exact (cgIterate_zero_inner_self (hH.posDef hlam1) g m).symm
    rw [h2]
    exact hH.le_inner_self s
  have hquad := hf.quadratic_upper_bound (x + t • s) x
  have hdiff : (x + t • s) - x = t • s := add_sub_cancel_left x (t • s)
  rw [hdiff, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hquad
  have hgrad_split : ⟪grad x, s⟫_ℝ = ⟪grad x - g, s⟫_ℝ + ⟪g, s⟫_ℝ := by
    rw [← inner_add_left, sub_add_cancel]
  have hgrad_err : ⟪grad x - g, s⟫_ℝ ≤ (t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2 := by
    have hcs : ⟪grad x - g, s⟫_ℝ ≤ ‖grad x - g‖ * ‖s‖ := real_inner_le_norm (grad x - g) s
    have htrue' : ‖grad x - g‖ ≤ t * η_k * ‖g‖ := by
      rw [norm_sub_rev]
      exact isTrueGradientStep_def.mp htrue
    have hη_le_one : η_k ≤ 1 := le_trans hη_lt.le params.heta_lt.le
    have hg_le : ((1 - params.etaBar) / lamN) * ‖g‖ ≤ ‖s‖ :=
      (mul_le_mul_of_nonneg_right hκ1_ge (norm_nonneg g)).trans hs_low
    have h1 : t * η_k * ‖g‖ ≤ t * ‖g‖ := by
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le_one ht_pos.le)
        (norm_nonneg g)
      linarith [hle, hη_pos]
    have h2 : t * ‖g‖ ≤ (t / ((1 - params.etaBar) / lamN)) * ‖s‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ1_pos]
      calc
        t * ‖g‖ * ((1 - params.etaBar) / lamN) =
            t * (((1 - params.etaBar) / lamN) * ‖g‖) := by ring
        _ ≤ t * ‖s‖ := mul_le_mul_of_nonneg_left hg_le ht_pos.le
    have h3 : ‖grad x - g‖ * ‖s‖ ≤ ((t / ((1 - params.etaBar) / lamN)) * ‖s‖) * ‖s‖ :=
      mul_le_mul_of_nonneg_right (htrue'.trans (h1.trans h2)) (norm_nonneg s)
    calc
      ⟪grad x - g, s⟫_ℝ ≤ ‖grad x - g‖ * ‖s‖ := hcs
      _ ≤ ((t / ((1 - params.etaBar) / lamN)) * ‖s‖) * ‖s‖ := h3
      _ = (t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2 := by ring
  have hnoise1 : ftilde (x + t • s) - params.epsF ≤ f (x + t • s) := by
    have := (abs_le.mp (hnoise_all (x + t • s))).1
    linarith only [this]
  have hnoise2 : f x ≤ ftilde x + params.epsF := by
    have := (abs_le.mp (hnoise_all x)).2
    linarith only [this]
  have ht_bound : t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) ≤
      (1 - params.c) * lam1 := by
    have hden_pos : 0 < ((1 - params.etaBar) / lamN) * lamN + 2 := by positivity
    have ht_mul : t * (((1 - params.etaBar) / lamN) * lamN + 2) ≤
        2 * lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) :=
      (le_div_iff₀ hden_pos).mp ht_le
    have hid1 : (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) *
        (2 * ((1 - params.etaBar) / lamN)) =
        ((1 - params.etaBar) / lamN) * lamN + 2 := by
      have h1m : 1 - params.etaBar ≠ 0 := (sub_pos.mpr params.heta_lt).ne'
      field_simp [hκ1_pos.ne', h1m]
    have hid2 : (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN))) *
        (2 * ((1 - params.etaBar) / lamN)) ≤
        ((1 - params.c) * lam1) * (2 * ((1 - params.etaBar) / lamN)) := by
      calc
        (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN))) *
            (2 * ((1 - params.etaBar) / lamN)) =
            t * (((1 - params.etaBar) / lamN) * lamN + 2) := by
          rw [mul_assoc, hid1]
        _ ≤ 2 * lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) := ht_mul
        _ = ((1 - params.c) * lam1) * (2 * ((1 - params.etaBar) / lamN)) := by ring
    exact le_of_mul_le_mul_right hid2 (by positivity)
  have h1c_pos : 0 < 1 - params.c := sub_pos.mpr params.hc_lt
  have hdescent : (1 - params.c) * lam1 * ‖s‖ ^ 2 ≤ -(1 - params.c) * ⟪g, s⟫_ℝ := by
    calc
      (1 - params.c) * lam1 * ‖s‖ ^ 2 = (1 - params.c) * (lam1 * ‖s‖ ^ 2) := by ring
      _ ≤ (1 - params.c) * (-⟪g, s⟫_ℝ) := mul_le_mul_of_nonneg_left hbeta_direct h1c_pos.le
      _ = -(1 - params.c) * ⟪g, s⟫_ℝ := by ring
  have hquad_t : t * (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) ≤
      t * (-(1 - params.c) * ⟪g, s⟫_ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    exact (mul_le_mul_of_nonneg_right ht_bound (sq_nonneg ‖s‖)).trans hdescent
  have hsq_eq : (lamN / 2) * (t * ‖s‖) ^ 2 +
      t * ((t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) =
      t * (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) := by
    have h1m : 1 - params.etaBar ≠ 0 := (sub_pos.mpr params.heta_lt).ne'
    field_simp [hκ1_pos.ne', h1m]
  rw [boundedNoiseArmijo_def, real_inner_comm g s]
  calc
    ftilde (x + t • s) ≤ f (x + t • s) + params.epsF := by linarith only [hnoise1]
    _ ≤ (f x + t * ⟪grad x, s⟫_ℝ + (lamN / 2) * (t * ‖s‖) ^ 2) + params.epsF := by
        linarith only [hquad]
    _ = f x + t * (⟪grad x - g, s⟫_ℝ + ⟪g, s⟫_ℝ) + (lamN / 2) * (t * ‖s‖) ^ 2 + params.epsF := by
        rw [hgrad_split]
    _ ≤ f x + t * ((t / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2 + ⟪g, s⟫_ℝ) +
        (lamN / 2) * (t * ‖s‖) ^ 2 + params.epsF := by
        have := mul_le_mul_of_nonneg_left hgrad_err ht_pos.le
        linarith only [this]
    _ = f x + t * (t * (lamN / 2 + 1 / ((1 - params.etaBar) / lamN)) * ‖s‖ ^ 2) +
        t * ⟪g, s⟫_ℝ + params.epsF := by
        linarith only [hsq_eq]
    _ ≤ (ftilde x + params.epsF) + t * (-(1 - params.c) * ⟪g, s⟫_ℝ) +
        t * ⟪g, s⟫_ℝ + params.epsF := by
        linarith only [hnoise2, hquad_t]
    _ = ftilde x + params.c * t * ⟪g, s⟫_ℝ + 2 * params.epsF := by ring

/-- Constant `M = c * lam1 * ((1 - η_bar) / lamN) ^ 2 * lam1 * t_bar / (1 + t_max) ^ 2` in
**Assumption 3.4** (eq. (26)). -/
@[expose] noncomputable def boundedNoiseM
    (params : BoundedNoiseParams) (lam1 lamN : ℝ) : ℝ :=
  params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    boundedNoiseTBar params lam1 lamN / (1 + params.tMax) ^ 2

theorem boundedNoiseM_pos (params : BoundedNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    0 < boundedNoiseM params lam1 lamN := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have htbar : 0 < boundedNoiseTBar params lam1 lamN := boundedNoiseTBar_pos params hlam1 hlam1N
  have hc : 0 < params.c := params.hc_pos
  have htmax : 0 < params.tMax := params.htmax_pos
  unfold boundedNoiseM
  positivity

theorem boundedNoiseM_lt_half (params : BoundedNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    boundedNoiseM params lam1 lamN < 1 / 2 := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have h1η : 0 < 1 - params.etaBar := sub_pos.mpr params.heta_lt
  have h1η_lt : 1 - params.etaBar < 1 := by linarith [params.heta_pos]
  have h1c : 0 < 1 - params.c := sub_pos.mpr params.hc_lt
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos h1η hlamN
  have hc : 0 < params.c := params.hc_pos
  have htmax : 0 < params.tMax := params.htmax_pos
  have htbar_le : boundedNoiseTBar params lam1 lamN ≤
      lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) := by
    have hden_gt : 2 < ((1 - params.etaBar) / lamN) * lamN + 2 := by
      have : 0 < ((1 - params.etaBar) / lamN) * lamN := mul_pos hκ1 hlamN
      linarith
    calc
      boundedNoiseTBar params lam1 lamN
          ≤ 2 * lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_gt.le
      _ = lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c) := by ring
  have hc_prod : params.c * (1 - params.c) ≤ 1 / 4 := by
    have := sq_nonneg (params.c - 1 / 2); linarith
  have hnum_lt : params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      boundedNoiseTBar params lam1 lamN < 1 / 4 := by
    calc
      params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
          boundedNoiseTBar params lam1 lamN
          ≤ params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
              (lam1 * ((1 - params.etaBar) / lamN) * (1 - params.c)) :=
            mul_le_mul_of_nonneg_left htbar_le (by positivity)
      _ = params.c * (1 - params.c) * (lam1 / lamN) ^ 3 * (1 - params.etaBar) ^ 3 := by
            field_simp [hlamN.ne']
      _ ≤ (1 / 4) * 1 ^ 3 * (1 - params.etaBar) ^ 3 := by
            have h1 := mul_le_mul hc_prod
              (pow_le_pow_left₀ (div_pos hlam1 hlamN).le ((div_le_one hlamN).mpr hlam1N) 3)
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < (1 / 4) * 1 ^ 3 * 1 ^ 3 := by
            have := pow_lt_pow_left₀ h1η_lt h1η.le (by norm_num : 3 ≠ 0); linarith
      _ = 1 / 4 := by norm_num
  have hden_gt : 1 < (1 + params.tMax) ^ 2 := by nlinarith
  calc
    boundedNoiseM params lam1 lamN
        < (1 / 4) / (1 + params.tMax) ^ 2 := div_lt_div_of_pos_right hnum_lt (by positivity)
    _ ≤ (1 / 4) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hden_gt.le
    _ < 1 / 2 := by norm_num

theorem boundedNoiseH_max_arg_pos (params : BoundedNoiseParams) {lam1 lamN : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    0 < 1 - params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * params.tMax /
      (1 + params.tMax) ^ 2 := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have h1η : 0 < 1 - params.etaBar := sub_pos.mpr params.heta_lt
  have h1η_lt : 1 - params.etaBar < 1 := by linarith [params.heta_pos]
  have hc : 0 < params.c := params.hc_pos
  have htmax : 0 < params.tMax := params.htmax_pos
  have htmax_bound : params.tMax / (1 + params.tMax) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - params.tMax)]
  have heq : params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * params.tMax /
      (1 + params.tMax) ^ 2 =
      params.c * (lam1 / lamN) ^ 2 * (1 - params.etaBar) ^ 2 *
        (params.tMax / (1 + params.tMax) ^ 2) := by field_simp [hlamN.ne']
  have h1 : params.c * (lam1 / lamN) ^ 2 ≤ params.c * 1 ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos hlam1 hlamN).le ((div_le_one hlamN).mpr hlam1N) 2) hc.le
  have h2 : params.c * (lam1 / lamN) ^ 2 * (1 - params.etaBar) ^ 2 ≤
      params.c * 1 ^ 2 * 1 ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ h1η.le h1η_lt.le 2) (by positivity) (by positivity)
  have h3 := mul_le_mul h2 htmax_bound (by positivity) (by positivity)
  linarith [params.hc_lt]

/-- **Assumption 3.4** (eq. (26)): target accuracy `ε` is sufficiently large
relative to the noise level `ε_f`, with `ε > 4 * ε_f / ((1 - M) ^ (-γ) - 1)`. -/
def BoundedNoiseAccuracyAssumption
    (params : BoundedNoiseParams) (lam1 lamN eps γ : ℝ) : Prop :=
  0 < eps ∧ 0 < γ ∧ γ < 1 ∧
    4 * params.epsF / ((1 - boundedNoiseM params lam1 lamN) ^ (-γ) - 1) < eps

theorem boundedNoiseAccuracyAssumption_def
    {params : BoundedNoiseParams} {lam1 lamN eps γ : ℝ} :
    BoundedNoiseAccuracyAssumption params lam1 lamN eps γ ↔
      0 < eps ∧ 0 < γ ∧ γ < 1 ∧
        4 * params.epsF / ((1 - boundedNoiseM params lam1 lamN) ^ (-γ) - 1) < eps :=
  Iff.rfl

theorem BoundedNoiseAccuracyAssumption.four_eps_f_lt
    {params : BoundedNoiseParams} {lam1 lamN eps γ : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ) :
    4 * params.epsF < eps := by
  obtain ⟨heps, hγ0, hγ1, hratio⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  set M : ℝ := boundedNoiseM params lam1 lamN
  have hM_pos : 0 < M := boundedNoiseM_pos params hlam1 hlam1N
  have hM_half : M < 1 / 2 := boundedNoiseM_lt_half params hlam1 hlam1N
  have h1M_pos : 0 < 1 - M := by linarith
  have h1M_lt : 1 - M < 1 := by linarith
  have hpow_ge : 1 - M ≤ (1 - M) ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h1M_pos h1M_lt.le hγ1.le
  have hpow_lt : (1 - M) ^ γ < 1 := Real.rpow_lt_one h1M_pos.le h1M_lt hγ0
  have hpow_pos : 0 < (1 - M) ^ γ := Real.rpow_pos_of_pos h1M_pos γ
  have hrpow_gt : 1 < (1 - M) ^ (-γ) := by
    rw [Real.rpow_neg h1M_pos.le, one_lt_inv₀ hpow_pos]; exact hpow_lt
  have hrpow_lt : (1 - M) ^ (-γ) < 2 := by
    rw [Real.rpow_neg h1M_pos.le, inv_lt_comm₀ hpow_pos (by norm_num)]; linarith
  have hmul : 4 * params.epsF < eps * ((1 - M) ^ (-γ) - 1) :=
    (div_lt_iff₀ (sub_pos.mpr hrpow_gt)).mp hratio
  have hmul2 : eps * ((1 - M) ^ (-γ) - 1) < eps * 1 :=
    mul_lt_mul_of_pos_left (by linarith) heps
  linarith

/-- Progress function `h(t) = -log(1 - c * lam1 * ((1 - η_bar) / lamN) ^ 2 * lam1 * t /
(1 + t_max) ^ 2)` (eq. (30)). -/
@[expose] noncomputable def boundedNoiseH
    (params : BoundedNoiseParams) (lam1 lamN t : ℝ) : ℝ :=
  -Real.log (1 - params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t /
    (1 + params.tMax) ^ 2)

/-- Noise residual function `r(ε_f) = log(1 + 4 * ε_f / ε)` (eq. (30)). -/
@[expose] noncomputable def boundedNoiseR
    (params : BoundedNoiseParams) (eps : ℝ) : ℝ :=
  Real.log (1 + 4 * params.epsF / eps)

theorem boundedNoiseR_nonneg (params : BoundedNoiseParams) {eps : ℝ} (heps : 0 < eps) :
    0 ≤ boundedNoiseR params eps := by
  refine Real.log_nonneg ?_
  have : 0 ≤ 4 * params.epsF / eps := div_nonneg (by linarith [params.hepsf_pos]) heps.le
  linarith

/-- Item (iv) of Theorem 3.3: under **Assumption 3.4**, `r(ε_f) ≤ γ * h(t_bar)`. -/
theorem boundedNoiseR_le_gamma_mul_boundedNoiseH
    (params : BoundedNoiseParams) {lam1 lamN eps γ : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ) :
    boundedNoiseR params eps ≤
      γ * boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) := by
  obtain ⟨heps, hγ0, _, hratio⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  have hepsf : 0 < params.epsF := params.hepsf_pos
  set M : ℝ := boundedNoiseM params lam1 lamN
  have hM0 : 0 < M := boundedNoiseM_pos params hlam1 hlam1N
  have hM_half : M < 1 / 2 := boundedNoiseM_lt_half params hlam1 hlam1N
  have h1M_pos : 0 < 1 - M := by linarith
  have h1M_lt : 1 - M < 1 := by linarith
  have hrpow_gt_one : 1 < (1 - M) ^ (-γ) := by
    rw [Real.rpow_neg h1M_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos h1M_pos γ)]
    exact Real.rpow_lt_one h1M_pos.le h1M_lt hγ0
  have hden_pos : 0 < (1 - M) ^ (-γ) - 1 := sub_pos.mpr hrpow_gt_one
  have hmul : 4 * params.epsF < eps * ((1 - M) ^ (-γ) - 1) :=
    (div_lt_iff₀ hden_pos).mp hratio
  have hdiv_lt : 4 * params.epsF / eps < (1 - M) ^ (-γ) - 1 :=
    (div_lt_iff₀ heps).mpr (by linarith)
  have harg_le : 1 + 4 * params.epsF / eps ≤ (1 - M) ^ (-γ) := by linarith
  have hlog_le : boundedNoiseR params eps ≤ Real.log ((1 - M) ^ (-γ)) :=
    Real.log_le_log (by positivity) harg_le
  have hlog_rpow : Real.log ((1 - M) ^ (-γ)) =
      γ * boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) := by
    have hH_eq : boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) =
        -Real.log (1 - M) := rfl
    rw [Real.log_rpow h1M_pos, hH_eq]
    ring
  linarith

private lemma boundedNoiseH_tau_tbar_eq (params : BoundedNoiseParams) (lam1 lamN : ℝ) :
    boundedNoiseH params lam1 lamN (params.tau * boundedNoiseTBar params lam1 lamN) =
      -Real.log (1 - params.tau * boundedNoiseM params lam1 lamN) := by
  unfold boundedNoiseH boundedNoiseM; congr 2; ring

/-- The grid-free residual-to-progress condition at `τ * t_bar` implies
`BoundedNoiseAccuracyAssumption`. -/
theorem boundedNoiseAccuracyAssumption_of_tau
    (params : BoundedNoiseParams) {lam1 lamN eps γ : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN)
    (heps : 0 < eps) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr_lt : 4 * params.epsF / ((1 - params.tau * boundedNoiseM params lam1 lamN) ^ (-γ) - 1) <
      eps) :
    BoundedNoiseAccuracyAssumption params lam1 lamN eps γ := by
  set M : ℝ := boundedNoiseM params lam1 lamN
  have hM0 : 0 < M := boundedNoiseM_pos params hlam1 hlam1N
  have hM_half : M < 1 / 2 := boundedNoiseM_lt_half params hlam1 hlam1N
  have h1M_pos : 0 < 1 - M := by linarith
  have h1τM_lt : 1 - params.tau * M < 1 := by
    have : 0 < params.tau * M := mul_pos params.htau_pos hM0
    linarith
  have hM_lt : 1 - M < 1 - params.tau * M := by
    have : params.tau * M < 1 * M := mul_lt_mul_of_pos_right params.htau_lt hM0
    linarith
  have hpow_lt : (1 - M) ^ γ < (1 - params.tau * M) ^ γ :=
    Real.rpow_lt_rpow h1M_pos.le hM_lt hγ0
  have hpow_pos : 0 < (1 - M) ^ γ := Real.rpow_pos_of_pos h1M_pos γ
  have hpowτ_lt_one : (1 - params.tau * M) ^ γ < 1 :=
    Real.rpow_lt_one (by linarith) h1τM_lt hγ0
  have hpowτ_pos : 0 < (1 - params.tau * M) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
  have hneg_lt : (1 - params.tau * M) ^ (-γ) < (1 - M) ^ (-γ) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg h1M_pos.le]
    exact inv_strictAnti₀ hpow_pos hpow_lt
  have hdenτ_pos : 0 < (1 - params.tau * M) ^ (-γ) - 1 := by
    rw [Real.rpow_neg (by linarith), sub_pos, one_lt_inv₀ hpowτ_pos]; exact hpowτ_lt_one
  have hdiv_le : 4 * params.epsF / ((1 - M) ^ (-γ) - 1) ≤
      4 * params.epsF / ((1 - params.tau * M) ^ (-γ) - 1) :=
    div_le_div_of_nonneg_left (by linarith [params.hepsf_pos]) hdenτ_pos (by linarith)
  exact boundedNoiseAccuracyAssumption_def.mpr ⟨heps, hγ0, hγ1, hdiv_le.trans_lt hr_lt⟩

/-- Grid-free item (iv): `r(ε_f) ≤ γ * h(τ * t_bar)` whenever
`4 * ε_f / ((1 - τ * M) ^ (-γ) - 1) < ε`. -/
theorem boundedNoiseR_le_gamma_mul_boundedNoiseH_tau
    (params : BoundedNoiseParams) {lam1 lamN eps γ : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN)
    (heps : 0 < eps) (hγ0 : 0 < γ)
    (hr_lt : 4 * params.epsF / ((1 - params.tau * boundedNoiseM params lam1 lamN) ^ (-γ) - 1) <
      eps) :
    boundedNoiseR params eps ≤
      γ * boundedNoiseH params lam1 lamN (params.tau * boundedNoiseTBar params lam1 lamN) := by
  have hepsf : 0 < params.epsF := params.hepsf_pos
  set M : ℝ := boundedNoiseM params lam1 lamN
  have hM0 : 0 < M := boundedNoiseM_pos params hlam1 hlam1N
  have hM_half : M < 1 / 2 := boundedNoiseM_lt_half params hlam1 hlam1N
  have h1τM_pos : 0 < 1 - params.tau * M := by
    have : params.tau * M < 1 * M := mul_lt_mul_of_pos_right params.htau_lt hM0
    linarith
  have h1τM_lt : 1 - params.tau * M < 1 := by
    have : 0 < params.tau * M := mul_pos params.htau_pos hM0
    linarith
  have hrpow_gt_one : 1 < (1 - params.tau * M) ^ (-γ) := by
    rw [Real.rpow_neg h1τM_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos h1τM_pos γ)]
    exact Real.rpow_lt_one h1τM_pos.le h1τM_lt hγ0
  have hden_pos : 0 < (1 - params.tau * M) ^ (-γ) - 1 := sub_pos.mpr hrpow_gt_one
  have hmul : 4 * params.epsF < eps * ((1 - params.tau * M) ^ (-γ) - 1) :=
    (div_lt_iff₀ hden_pos).mp hr_lt
  have hdiv_lt : 4 * params.epsF / eps < (1 - params.tau * M) ^ (-γ) - 1 :=
    (div_lt_iff₀ heps).mpr (by linarith)
  have harg_le : 1 + 4 * params.epsF / eps ≤ (1 - params.tau * M) ^ (-γ) := by linarith
  have hlog_le : boundedNoiseR params eps ≤ Real.log ((1 - params.tau * M) ^ (-γ)) :=
    Real.log_le_log (by positivity) harg_le
  rw [boundedNoiseH_tau_tbar_eq, Real.log_rpow h1τM_pos] at *
  linarith

theorem boundedNoiseH_pos (params : BoundedNoiseParams) {lam1 lamN t : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht_pos : 0 < t)
    (harg_pos : 0 < 1 - params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t /
      (1 + params.tMax) ^ 2) :
    0 < boundedNoiseH params lam1 lamN t := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc : 0 < params.c := params.hc_pos
  have htmax : 0 < params.tMax := params.htmax_pos
  have hterm : 0 < params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t /
      (1 + params.tMax) ^ 2 := by positivity
  unfold boundedNoiseH
  rw [Right.neg_pos_iff]
  exact Real.log_neg harg_pos (by linarith)

theorem boundedNoiseH_monotone (params : BoundedNoiseParams) {lam1 lamN t1 t2 : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht12 : t1 ≤ t2)
    (harg2_pos : 0 < 1 - params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
      t2 / (1 + params.tMax) ^ 2) :
    boundedNoiseH params lam1 lamN t1 ≤ boundedNoiseH params lam1 lamN t2 := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc : 0 < params.c := params.hc_pos
  have htmax : 0 < params.tMax := params.htmax_pos
  have hcoeff : 0 ≤ params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 /
      (1 + params.tMax) ^ 2 := by positivity
  unfold boundedNoiseH
  refine neg_le_neg (Real.log_le_log harg2_pos ?_)
  have h1 : params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t1 /
      (1 + params.tMax) ^ 2 ≤
      params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t2 /
      (1 + params.tMax) ^ 2 := by
    have : ∀ s : ℝ, params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * s /
        (1 + params.tMax) ^ 2 =
        (params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 /
          (1 + params.tMax) ^ 2) * s := fun s ↦ by ring
    rw [this t1, this t2]
    exact mul_le_mul_of_nonneg_left ht12 hcoeff
  linarith

/-- **Lemma 3.5** (eq. (27), `main.tex:547-589`): on every true and successful
iteration `k < N_ε` (`ε < f x - fstar`), the Lyapunov progress
`Z_k = log((f x_0 - f^*)/(f x_k - f^*))` satisfies `Z_{k+1} ≥ Z_k + h(t_k) - r(ε_f)`. -/
theorem lemma3_5_true_successful_progress
    (params : BoundedNoiseParams)
    {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ η_k t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x0 x xstar g r : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH : HasLoewnerBounds H lam1 lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ)
    (hη_pos : 0 < η_k) (hη_lt : η_k < params.etaBar)
    (hcg : IsInexactNewtonStep H g (H.cgIterate (-g) 0 m) r η_k)
    (htrue : IsTrueGradientStep grad x g t η_k)
    (ht_pos : 0 < t) (ht_le : t ≤ params.tMax)
    (hsuff : boundedNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t)
    (hx0_gt : 0 < f x0 - f xstar)
    (hx_gt_eps : eps < f x - f xstar)
    (hxnext_gt : 0 < f (x + t • H.cgIterate (-g) 0 m) - f xstar) :
    let Xseq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ if j = 0 then x0 else if j = 1 then x else x + t • H.cgIterate (-g) 0 m
    logProgress f xstar Xseq 1 +
        boundedNoiseH params lam1 lamN t - boundedNoiseR params eps ≤
      logProgress f xstar Xseq 2 := by
  intro Xseq
  set s := H.cgIterate (-g) 0 m
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have hc : 0 < params.c := params.hc_pos
  have hepsf : 0 < params.epsF := params.hepsf_pos
  have hκ1_pos : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  obtain ⟨heps, _, _, _⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  have h4epsf_lt : 4 * params.epsF < eps := hrapp.four_eps_f_lt hlam1 hf.lam1_le_lamn
  obtain ⟨_, hnoise_all⟩ := hasBoundedFunctionNoise_def.mp hnoise
  have hsub := (hf.suboptimality_bounds hxstar x).2
  have htrue_norm := htrue.norm_grad_le
  have hη_le_one : η_k ≤ 1 := le_trans hη_lt.le params.heta_lt.le
  have h1tη : 0 < 1 + t * η_k := by positivity
  have h1tmax : 1 + t * η_k ≤ 1 + params.tMax := by
    have : t * η_k ≤ t * 1 := mul_le_mul_of_nonneg_left hη_le_one ht_pos.le
    linarith only [ht_le, this]
  have hg_sq : 2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar) ≤ ‖g‖ ^ 2 := by
    have h1 : ‖grad x‖ ^ 2 ≤ ((1 + t * η_k) * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htrue_norm 2
    have h2 : 2 * lam1 * (f x - f xstar) ≤ ‖grad x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * lam1)
      have hcancel : 2 * lam1 * (1 / (2 * lam1) * ‖grad x‖ ^ 2) = ‖grad x‖ ^ 2 := by
        field_simp [hlam1.ne']
      linarith only [this, hcancel]
    have hdiv : (2 * lam1 * (f x - f xstar)) / (1 + t * η_k) ^ 2 ≤
        ((1 + t * η_k) * ‖g‖) ^ 2 / (1 + t * η_k) ^ 2 :=
      div_le_div_of_nonneg_right (h2.trans h1) (sq_nonneg _)
    calc
      2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar) =
          (2 * lam1 * (f x - f xstar)) / (1 + t * η_k) ^ 2 := by
        rw [one_div_pow]; ring
      _ ≤ ((1 + t * η_k) * ‖g‖) ^ 2 / (1 + t * η_k) ^ 2 := hdiv
      _ = ‖g‖ ^ 2 := by
        rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1tη.ne')]
  have hbeta_g : lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by
    obtain ⟨κ₁', _, β', _, _, _, hκ1_ge, _, _, hβ_ge, _, _, _, hcg_all⟩ :=
      lemma2_1_cg_step_bounds (n := n) hlam1 hf.lam1_le_lamn params.heta_pos params.heta_lt
    obtain ⟨_, _, _, hbg, _⟩ := hcg_all H η_k hH hη_lt g r m hcg
    have h1 : lam1 * ((1 - params.etaBar) / lamN) ^ 2 ≤ β' * κ₁' ^ 2 :=
      mul_le_mul hβ_ge
        (pow_le_pow_left₀ hκ1_pos.le hκ1_ge 2) (sq_nonneg _) (le_trans hlam1.le hβ_ge)
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g‖)).trans hbg
  have harm : f (x + t • s) - f xstar ≤
      (1 - 2 * params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
        (t / (1 + t * η_k) ^ 2)) * (f x - f xstar) + 4 * params.epsF := by
    have hn1 : f (x + t • s) - params.epsF ≤ ftilde (x + t • s) := by
      have := (abs_le.mp (hnoise_all (x + t • s))).2
      linarith only [this]
    have hn2 : ftilde x - params.epsF ≤ f x := by
      have := (abs_le.mp (hnoise_all x)).1
      linarith only [this]
    have hgs : ⟪g, s⟫_ℝ = ⟪s, g⟫_ℝ := real_inner_comm s g
    have hsuff' : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪g, s⟫_ℝ + 2 * params.epsF := by
      rw [hgs]; exact hsuff
    have hdrop : params.c * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2) ≤
        -params.c * t * ⟪g, s⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hbeta_g (mul_nonneg hc.le ht_pos.le)
      linarith only [this]
    have hdrop2 : 2 * params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
        (t / (1 + t * η_k) ^ 2) * (f x - f xstar) ≤
        params.c * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2) := by
      calc
        2 * params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
            (t / (1 + t * η_k) ^ 2) * (f x - f xstar) =
            (params.c * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2)) *
              (2 * lam1 * (1 / (1 + t * η_k)) ^ 2 * (f x - f xstar)) := by
          rw [one_div_pow]; ring
        _ ≤ (params.c * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2)) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hg_sq (by positivity)
        _ = params.c * t * (lam1 * ((1 - params.etaBar) / lamN) ^ 2 * ‖g‖ ^ 2) := by ring
    linarith only [hn1, hn2, hsuff', hdrop, hdrop2]
  have hα_max_le :
      params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t / (1 + params.tMax) ^ 2 ≤
      params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * (t / (1 + t * η_k) ^ 2) := by
    have hsq_le : (1 + t * η_k) ^ 2 ≤ (1 + params.tMax) ^ 2 :=
      pow_le_pow_left₀ h1tη.le h1tmax 2
    have hdiv_le : t / (1 + params.tMax) ^ 2 ≤ t / (1 + t * η_k) ^ 2 :=
      div_le_div_of_nonneg_left ht_pos.le (sq_pos_of_pos h1tη) hsq_le
    calc
      params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t / (1 + params.tMax) ^ 2 =
          (params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1) *
            (t / (1 + params.tMax) ^ 2) := by ring
      _ ≤ (params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1) *
            (t / (1 + t * η_k) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  have hx_pos : 0 < f x - f xstar := lt_trans heps hx_gt_eps
  have h4eps_le : 4 * params.epsF ≤ (4 * params.epsF / eps) * (f x - f xstar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heps]
    exact mul_le_mul_of_nonneg_left hx_gt_eps.le (by positivity)
  have h4eps_lt_one : 4 * params.epsF / eps < 1 := (div_lt_one heps).mpr h4epsf_lt
  set α : ℝ := params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
    (t / (1 + t * η_k) ^ 2)
  set α_max : ℝ := params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t /
    (1 + params.tMax) ^ 2
  have hα_nonneg : 0 ≤ α := by unfold α; positivity
  have hprod_bound : f (x + t • s) - f xstar ≤
      (1 - α_max) * (1 + 4 * params.epsF / eps) * (f x - f xstar) := by
    have hstep1 : 1 - 2 * α + 4 * params.epsF / eps ≤
        (1 - α) * (1 + 4 * params.epsF / eps) := by
      nlinarith only [hα_nonneg, h4eps_lt_one]
    have hstep2 : (1 - α) * (1 + 4 * params.epsF / eps) ≤
        (1 - α_max) * (1 + 4 * params.epsF / eps) := by
      have : 0 ≤ 1 + 4 * params.epsF / eps := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith only [hα_max_le]) this
    have harm' : f (x + t • s) - f xstar ≤ (1 - 2 * α) * (f x - f xstar) + 4 * params.epsF := by
      have : 2 * α = 2 * params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 *
          (t / (1 + t * η_k) ^ 2) := by unfold α; ring
      linarith only [harm, this]
    have hlin : (1 - 2 * α) * (f x - f xstar) + 4 * params.epsF ≤
        (1 - 2 * α + 4 * params.epsF / eps) * (f x - f xstar) := by
      linarith only [h4eps_le]
    calc
      f (x + t • s) - f xstar ≤ (1 - 2 * α) * (f x - f xstar) + 4 * params.epsF := harm'
      _ ≤ (1 - 2 * α + 4 * params.epsF / eps) * (f x - f xstar) := hlin
      _ ≤ ((1 - α_max) * (1 + 4 * params.epsF / eps)) * (f x - f xstar) :=
          mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hx_pos.le
      _ = (1 - α_max) * (1 + 4 * params.epsF / eps) * (f x - f xstar) := by ring
  have h1α_pos : 0 < 1 - α_max := by
    by_contra hle
    push Not at hle
    have h1r : 0 < 1 + 4 * params.epsF / eps := by positivity
    have hnonpos : (1 - α_max) * (1 + 4 * params.epsF / eps) * (f x - f xstar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hle h1r.le) hx_pos.le
    linarith only [hxnext_gt, hprod_bound, hnonpos]
  have hX0 : Xseq 0 = x0 := rfl
  have hX1 : Xseq 1 = x := rfl
  have hX2 : Xseq 2 = x + t • s := rfl
  rw [logProgress_def, logProgress_def, hX0, hX1, hX2, boundedNoiseH, boundedNoiseR]
  have h1r_pos : 0 < 1 + 4 * params.epsF / eps := by positivity
  have hratio_le : (f x0 - f xstar) / (f x - f xstar) *
      ((1 - α_max)⁻¹ * (1 + 4 * params.epsF / eps)⁻¹) ≤
      (f x0 - f xstar) / (f (x + t • s) - f xstar) := by
    have hden_le : f (x + t • s) - f xstar ≤
        (f x - f xstar) * (1 - α_max) * (1 + 4 * params.epsF / eps) := by
      linarith only [hprod_bound]
    have heq_lhs : (f x0 - f xstar) / (f x - f xstar) *
        ((1 - α_max)⁻¹ * (1 + 4 * params.epsF / eps)⁻¹) =
        (f x0 - f xstar) / ((f x - f xstar) * (1 - α_max) * (1 + 4 * params.epsF / eps)) := by
      field_simp [hx_pos.ne', h1α_pos.ne', h1r_pos.ne']
    rw [heq_lhs]
    exact div_le_div_of_nonneg_left hx0_gt.le hxnext_gt hden_le
  have hlog_mono := Real.log_le_log (by positivity) hratio_le
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (inv_ne_zero h1α_pos.ne') (inv_ne_zero h1r_pos.ne'),
    Real.log_inv, Real.log_inv] at hlog_mono
  change Real.log ((f x0 - f xstar) / (f x - f xstar)) +
      (-Real.log (1 - α_max) + -Real.log (1 + 4 * params.epsF / eps)) ≤
    Real.log ((f x0 - f xstar) / (f (x + t • s) - f xstar)) at hlog_mono
  linarith only [hlog_mono]

/-- **Lemma 3.6** (`main.tex:593-618`, first part): on every successful iteration
(even if false) with `ε < f x - fstar`, `Z_{k+1} ≥ Z_k - r(ε_f)`. -/
theorem lemma3_6_false_successful_progress
    (params : BoundedNoiseParams)
    {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam1 lamN eps t : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x0 x xstar g : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH : HasLoewnerBounds H lam1 lamN)
    (ht_pos : 0 < t)
    (hsuff : boundedNoiseArmijo params ftilde x g (H.cgIterate (-g) 0 m) t)
    (heps : 0 < eps) (hx0_gt : 0 < f x0 - f xstar)
    (hx_gt_eps : eps < f x - f xstar)
    (hxnext_gt : 0 < f (x + t • H.cgIterate (-g) 0 m) - f xstar) :
    let Xseq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ if j = 0 then x0 else if j = 1 then x else x + t • H.cgIterate (-g) 0 m
    logProgress f xstar Xseq 1 - boundedNoiseR params eps ≤ logProgress f xstar Xseq 2 := by
  intro Xseq
  set s := H.cgIterate (-g) 0 m
  have hepsf : 0 < params.epsF := params.hepsf_pos
  obtain ⟨_, hnoise_all⟩ := hasBoundedFunctionNoise_def.mp hnoise
  have hsg_nonpos : ⟪s, g⟫_ℝ ≤ 0 := by
    have horth := cgIterate_zero_inner_self (hH.posDef hlam1) g m
    have hnonneg : 0 ≤ ⟪s, H.toEuclideanLin s⟫_ℝ :=
      le_trans (mul_nonneg hlam1.le (sq_nonneg ‖s‖)) (hH.le_inner_self s)
    linarith only [horth, hnonneg]
  have hn1 : f (x + t • s) - params.epsF ≤ ftilde (x + t • s) := by
    have := (abs_le.mp (hnoise_all (x + t • s))).2
    linarith only [this]
  have hn2 : ftilde x - params.epsF ≤ f x := by
    have := (abs_le.mp (hnoise_all x)).1
    linarith only [this]
  have hArm : ftilde (x + t • s) ≤ ftilde x + params.c * t * ⟪s, g⟫_ℝ + 2 * params.epsF := hsuff
  have hstep_le : f (x + t • s) - f xstar ≤ (f x - f xstar) + 4 * params.epsF := by
    have : params.c * t * ⟪s, g⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg params.hc_pos.le ht_pos.le) hsg_nonpos
    linarith only [hn1, hn2, hArm, this]
  have hx_pos : 0 < f x - f xstar := lt_trans heps hx_gt_eps
  have hlamN_pos : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have h4eps_le : 4 * params.epsF ≤ (4 * params.epsF / eps) * (f x - f xstar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heps]
    exact mul_le_mul_of_nonneg_left hx_gt_eps.le (by positivity [hlamN_pos])
  have hprod : f (x + t • s) - f xstar ≤ (1 + 4 * params.epsF / eps) * (f x - f xstar) := by
    linarith only [hstep_le, h4eps_le]
  have hX0 : Xseq 0 = x0 := rfl
  have hX1 : Xseq 1 = x := rfl
  have hX2 : Xseq 2 = x + t • s := rfl
  rw [logProgress_def, logProgress_def, hX0, hX1, hX2, boundedNoiseR]
  have h1r_pos : 0 < 1 + 4 * params.epsF / eps := by positivity
  have hratio_le : (f x0 - f xstar) / (f x - f xstar) * (1 + 4 * params.epsF / eps)⁻¹ ≤
      (f x0 - f xstar) / (f (x + t • s) - f xstar) := by
    have heq : (f x0 - f xstar) / (f x - f xstar) * (1 + 4 * params.epsF / eps)⁻¹ =
        (f x0 - f xstar) / ((1 + 4 * params.epsF / eps) * (f x - f xstar)) := by
      field_simp [hx_pos.ne', h1r_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left hx0_gt.le hxnext_gt hprod
  have hlog_mono := Real.log_le_log (by positivity) hratio_le
  rw [Real.log_mul (by positivity) (inv_ne_zero h1r_pos.ne'), Real.log_inv] at hlog_mono
  linarith only [hlog_mono]

/-- **Lemma 3.6** (`main.tex:593-618`, second part): on any unsuccessful iteration
(`x_{k+1} = x_k`), `Z_{k+1} = Z_k`. -/
theorem lemma3_6_unsuccessful_progress
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xstar : EuclideanSpace ℝ (Fin n))
    (X : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (hunchanged : X (k + 1) = X k) :
    logProgress f xstar X (k + 1) = logProgress f xstar X k := by
  rw [logProgress_def, logProgress_def, hunchanged]

/-- Log-base identity (`main.tex:638`):
`Z_ε / h(t_bar) = log((f x_0 - f^*) / ε) / log(1 / (1 - M))`. -/
theorem boundedNoiseH_eq_log_inv
    (params : BoundedNoiseParams) {α : Type*} (f : α → ℝ) (xstar x0 : α)
    (lam1 lamN eps : ℝ) :
    logProgressTarget f xstar x0 eps /
        boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) =
      Real.log ((f x0 - f xstar) / eps) /
        Real.log (1 / (1 - boundedNoiseM params lam1 lamN)) := by
  rw [logProgressTarget_def, one_div, Real.log_inv,
    show boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) =
      -Real.log (1 - boundedNoiseM params lam1 lamN) from rfl]

private lemma boundedNoiseH_arg_pos_of_le (params : BoundedNoiseParams) {lam1 lamN t : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (ht : t ≤ params.tMax) :
    0 < 1 - params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * t /
      (1 + params.tMax) ^ 2 := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  have hκ1 : 0 < (1 - params.etaBar) / lamN := div_pos (sub_pos.mpr params.heta_lt) hlamN
  have hc : 0 < params.c := params.hc_pos
  have hcoeff : 0 ≤ params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 /
      (1 + params.tMax) ^ 2 := by positivity
  have h1 : ∀ s : ℝ, params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 * s /
      (1 + params.tMax) ^ 2 = (params.c * lam1 * ((1 - params.etaBar) / lamN) ^ 2 * lam1 /
        (1 + params.tMax) ^ 2) * s := fun s ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left ht hcoeff
  linarith only [boundedNoiseH_max_arg_pos params hlam1 hlam1N, h1 params.tMax, h1 t, hmul]

private theorem boundedNoise_process_facts
    (params : BoundedNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ t_0 : ℝ} {x0 xstar : EuclideanSpace ℝ (Fin n)}
    {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {T : ℕ → Ω → ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ)
    (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_0_le : t_0 ≤ params.tMax)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) :
    let t_bar := boundedNoiseTBar params lam1 lamN
    let I : ℕ → Ω → Prop := fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)
    let S : ℕ → Ω → Prop := fun k ω ↦ boundedNoiseArmijo params ftilde (X k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)
    let Z : ℕ → Ω → ℝ := fun k ω ↦ logProgress f xstar (fun j ↦ X j ω) k
    let N : Ω → ℕ∞ := fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps
    let h : ℝ → ℝ := fun t ↦ boundedNoiseH params lam1 lamN (min t params.tMax)
    (∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω}) ∧
    (∀ ω k, 0 < T k ω ∧ T k ω ≤ params.tMax) ∧
    (∀ ω (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → T (k + 1) ω = min params.tMax (params.tau⁻¹ * T k ω)) ∧
      (¬ S k ω → T (k + 1) ω = params.tau * T k ω)) ∧
    (∀ ω, Z 0 ω = 0) ∧
    (∀ ω (k : ℕ), (k : ℕ∞) < N ω → Z k ω < logProgressTarget f xstar x0 eps) ∧
    Monotone h ∧ (∀ t ∈ Set.Ioc 0 params.tMax, 0 < h t) ∧
    (∀ ω (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) - boundedNoiseR params eps) ∧
    (∀ ω (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω) ∧
    (∀ ω (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω - boundedNoiseR params eps) ∧
      (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) := by
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have hlam1N : lam1 ≤ lamN := hf.lam1_le_lamn
  obtain ⟨heps, _, _, _⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  intro t_bar I S Z N h
  have hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω} :=
    measurableSet_lt_hittingTimeSubopt ℱ hf.contDiff.continuous.measurable xstar hX_meas eps
  have hT_bounds : ∀ ω (k : ℕ), 0 < T k ω ∧ T k ω ≤ params.tMax := fun ω k ↦ by
    induction k with
    | zero => rw [hT0 ω]; exact ⟨ht_0_pos, ht_0_le⟩
    | succ k ih =>
      have hT1 : T (k + 1) ω = (boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)).2 :=
        congrArg Prod.snd (hstep ω k)
      rw [hT1]
      exact boundedNoiseStepUpdate_stepsize_mem params ftilde _ _ _ ih.1 ih.2
  have hT_succ : ∀ ω (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → T (k + 1) ω = min params.tMax (params.tau⁻¹ * T k ω)) ∧
      (¬ S k ω → T (k + 1) ω = params.tau * T k ω) := by
    intro ω k _
    have hT1 : T (k + 1) ω = (boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)).2 :=
      congrArg Prod.snd (hstep ω k)
    refine ⟨fun hSk ↦ ?_, fun hnSk ↦ ?_⟩
    · rw [hT1]; exact congrArg Prod.snd (boundedNoiseStepUpdate_succ params hSk)
    · rw [hT1]; exact congrArg Prod.snd (boundedNoiseStepUpdate_fail params hnSk)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦
    logProgress_zero (by rw [hX0 ω]; exact (lt_trans heps hx0_gt).ne')
  have hZ_lt : ∀ ω (k : ℕ), (k : ℕ∞) < N ω → Z k ω < logProgressTarget f xstar x0 eps := by
    intro ω k hk; rw [← hX0 ω]
    exact logProgress_lt_logProgressTarget heps (by rw [hX0 ω]; exact hx0_gt) hk
  have hh_mono : Monotone h := fun _ t2 ht12 ↦ boundedNoiseH_monotone params hlam1 hlam1N
    (min_le_min_right params.tMax ht12)
    (boundedNoiseH_arg_pos_of_le params hlam1 hlam1N (min_le_right t2 params.tMax))
  have hh_pos : ∀ t ∈ Set.Ioc 0 params.tMax, 0 < h t := fun t ht ↦ by
    change 0 < boundedNoiseH params lam1 lamN (min t params.tMax)
    rw [min_eq_left ht.2]
    exact boundedNoiseH_pos params hlam1 hlam1N ht.1
      (boundedNoiseH_arg_pos_of_le params hlam1 hlam1N ht.2)
  have h_i : ∀ ω (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω → I k ω → S k ω →
      Z (k + 1) ω ≥ Z k ω + h (T k ω) - boundedNoiseR params eps := by
    intro ω k hk hIk hSk
    have hk_lt : (k : ℕ∞) < N ω := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
    have hX1 : X (k + 1) ω =
        X k ω + T k ω • ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) := by
      have hfst := congrArg Prod.fst (hstep ω k)
      rwa [boundedNoiseStepUpdate_succ params hSk] at hfst
    have hlem := lemma3_5_true_successful_progress params hf hxstar hnoise
      ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) hrapp (hη_pos ω k) (hη_lt ω k)
      (hcg ω k) hIk (hT_bounds ω k).1 (hT_bounds ω k).2 hSk (lt_trans heps hx0_gt)
      (subopt_gt_of_lt_hittingTimeSubopt hk_lt)
      (by rw [← hX1]; exact lt_trans heps (subopt_gt_of_lt_hittingTimeSubopt hk))
    dsimp only at hlem
    change Z k ω + boundedNoiseH params lam1 lamN (min (T k ω) params.tMax) -
      boundedNoiseR params eps ≤ Z (k + 1) ω
    rw [min_eq_left (hT_bounds ω k).2]
    simpa [Z, logProgress_def, hX0 ω, hX1] using hlem
  have h_ii_imp : ∀ ω (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω :=
    fun ω k _ hle hIk ↦ lemma3_1_sufficient_decrease_threshold params hf hnoise
      ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) (hη_pos ω k) (hη_lt ω k)
      (hcg ω k) hIk (hT_bounds ω k).1 hle
  have h_iii : ∀ ω (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω - boundedNoiseR params eps) ∧
      (¬ S k ω → Z (k + 1) ω ≥ Z k ω) := fun ω k hk ↦ by
    have hk_lt : (k : ℕ∞) < N ω := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
    refine ⟨fun hSk ↦ ?_, fun hnSk ↦ ?_⟩
    · have hX1 : X (k + 1) ω =
          X k ω + T k ω • ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) := by
        have hfst := congrArg Prod.fst (hstep ω k)
        rwa [boundedNoiseStepUpdate_succ params hSk] at hfst
      have hlem := lemma3_6_false_successful_progress params hlam1 hlam1N hnoise
        ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k) (hT_bounds ω k).1 hSk heps
        (lt_trans heps hx0_gt) (subopt_gt_of_lt_hittingTimeSubopt hk_lt)
        (by rw [← hX1]; exact lt_trans heps (subopt_gt_of_lt_hittingTimeSubopt hk))
      dsimp only at hlem
      simpa [Z, logProgress_def, hX0 ω, hX1] using hlem
    · have hX1 : X (k + 1) ω = X k ω := by
        have hfst := congrArg Prod.fst (hstep ω k)
        rwa [boundedNoiseStepUpdate_fail params hnSk] at hfst
      exact (lemma3_6_unsuccessful_progress f xstar (fun j ↦ X j ω) k hX1).ge
  exact ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩

/-- Section 3 expected iteration complexity bound (`main.tex:636-640`): combines
**Lemma 3.1**, **Assumption 3.4**, **Lemma 3.5**, **Lemma 3.6**, and **Theorem 3.3**
(`berahas_cao_scheinberg_expected_hitting_time`) on the Algorithm 3.1 stochastic process. -/
theorem boundedNoise_expected_hitting_time
    (params : BoundedNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ t_0 δ_g : ℝ} {x0 xstar : EuclideanSpace ℝ (Fin n)}
    {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {T : ℕ → Ω → ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le : boundedNoiseTBar params lam1 lamN ≤ params.tau * params.tMax)
    (h0_grid : ∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * boundedNoiseTBar params lam1 lamN)
    (hmax_grid : ∃ m_max : ℤ,
      params.tMax = params.tau⁻¹ ^ m_max * boundedNoiseTBar params lam1 lamN)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | boundedNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    ∫⁻ ω, ENat.toENNReal (hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * (logProgressTarget f xstar x0 eps +
          boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN)) /
            boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) +
          (1 - γ) * (upCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ) +
          (downCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ))) := by
  classical
  obtain ⟨heps, hγ_pos, hγ_lt_one, _⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  obtain ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩ :=
    boundedNoise_process_facts params hf hxstar hnoise hH_unif hrapp hx0_gt ht_0_pos ht_0_le
      hX0 hT0 hη_pos hη_lt hcg hstep hX_meas
  let t_bar : ℝ := boundedNoiseTBar params lam1 lamN
  have htbar_pos := boundedNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn
  have htbar_le_tmax : t_bar ≤ params.tMax :=
    ht_bar_le.trans (mul_le_of_le_one_left params.htmax_pos.le params.htau_lt.le)
  have hh_tbar : boundedNoiseH params lam1 lamN (min t_bar params.tMax) =
      boundedNoiseH params lam1 lamN t_bar := by simp [min_eq_left htbar_le_tmax]
  have h_ii : ∀ ω (k : ℕ), (k : ℕ∞) < hittingTimeSubopt f xstar (fun j ↦ X j ω) eps →
      T k ω ≤ t_bar → IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω) →
      boundedNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω) ∧
        T (k + 1) ω = params.tau⁻¹ * T k ω := fun ω k hk hle hIk ↦ by
    have hSk := h_ii_imp ω k hk hle hIk
    have hsnd := congrArg Prod.snd (hstep ω k)
    rw [boundedNoiseStepUpdate_stepsize_eq_inv_mul params (hle.trans ht_bar_le) hSk] at hsnd
    exact ⟨hSk, hsnd⟩
  rw [← hh_tbar]
  exact berahas_cao_scheinberg_expected_hitting_time
    (h := fun t ↦ boundedNoiseH params lam1 lamN (min t params.tMax))
    hI_meas hS_meas hT_meas hN_stop
    htbar_pos ht_0_pos params.htau_pos params.htau_lt ht_bar_le h0_grid hmax_grid hγ_pos hγ_lt_one
    hδ_lt (logProgressTarget_nonneg heps hx0_gt.le) hh_mono hh_pos
    (boundedNoiseR_nonneg params heps)
    (hh_tbar ▸ boundedNoiseR_le_gamma_mul_boundedNoiseH params hf.lam1_pos hf.lam1_le_lamn hrapp)
    hI_acc hT0 hZ0 hZ_lt (fun ω k _ ↦ (hT_bounds ω k).1)
    (fun ω k hk ↦ by
      split_ifs with hSk <;> [exact (hT_succ ω k hk).1 hSk; exact (hT_succ ω k hk).2 hSk])
    h_i h_ii h_iii

/-- Grid-free Section 3 expected iteration complexity bound (`main.tex:636-640`): removes the
`τ`-grid assumptions on `t_0` and `t_max` and weakens `t_bar ≤ τ * t_max` to `t_bar ≤ t_max`,
evaluating the progress function at `τ * t_bar`. -/
theorem boundedNoise_expected_hitting_time_gridfree
    (params : BoundedNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ t_0 δ_g : ℝ} {x0 xstar : EuclideanSpace ℝ (Fin n)}
    {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {T : ℕ → Ω → ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (heps_pos : 0 < eps) (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hr_lt : 4 * params.epsF / ((1 - params.tau * boundedNoiseM params lam1 lamN) ^ (-γ) - 1) <
      eps)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le_max : boundedNoiseTBar params lam1 lamN ≤ params.tMax)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | boundedNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    ∫⁻ ω, ENat.toENNReal (hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * (logProgressTarget f xstar x0 eps +
          boundedNoiseH params lam1 lamN (params.tau * boundedNoiseTBar params lam1 lamN)) /
            boundedNoiseH params lam1 lamN (params.tau * boundedNoiseTBar params lam1 lamN) +
          (1 - γ) * (upCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ) +
          (max 0 (-stepLevel params.tau (boundedNoiseTBar params lam1 lamN) t_0) : ℝ))) := by
  classical
  have hrapp := boundedNoiseAccuracyAssumption_of_tau params hf.lam1_pos hf.lam1_le_lamn
    heps_pos hγ_pos hγ_lt_one hr_lt
  obtain ⟨hN_stop, hT_bounds, hT_succ, hZ0, hZ_lt, hh_mono, hh_pos, h_i, h_ii_imp, h_iii⟩ :=
    boundedNoise_process_facts params hf hxstar hnoise hH_unif hrapp hx0_gt ht_0_pos ht_0_le
      hX0 hT0 hη_pos hη_lt hcg hstep hX_meas
  let t_bar : ℝ := boundedNoiseTBar params lam1 lamN
  have htbar_pos := boundedNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn
  have hτt_le : params.tau * t_bar ≤ params.tMax :=
    (mul_le_of_le_one_left htbar_pos.le params.htau_lt.le).trans ht_bar_le_max
  have hh_τtbar : boundedNoiseH params lam1 lamN (min (params.tau * t_bar) params.tMax) =
      boundedNoiseH params lam1 lamN (params.tau * t_bar) := by
    simp [min_eq_left hτt_le]
  rw [← hh_τtbar]
  exact berahas_cao_scheinberg_expected_hitting_time_gridfree
    (h := fun t ↦ boundedNoiseH params lam1 lamN (min t params.tMax))
    hI_meas hS_meas hT_meas hN_stop
    htbar_pos params.htau_pos params.htau_lt ht_bar_le_max hγ_pos hγ_lt_one hδ_lt
    (logProgressTarget_nonneg heps_pos hx0_gt.le) hh_mono hh_pos
    (boundedNoiseR_nonneg params heps_pos)
    (hh_τtbar ▸ boundedNoiseR_le_gamma_mul_boundedNoiseH_tau params hf.lam1_pos hf.lam1_le_lamn
      heps_pos hγ_pos hr_lt)
    hI_acc hT0 hZ0 hZ_lt (fun ω k _ ↦ (hT_bounds ω k).1)
    (fun ω k hk ↦ by
      split_ifs with hSk <;> [exact (hT_succ ω k hk).1 hSk; exact (hT_succ ω k hk).2 hSk])
    h_i h_ii_imp h_iii

/-- Finite a.s. hitting time and Bochner expectation bound for `boundedNoise_expected_hitting_time`
via `ae_ne_top_of_lintegral_toENNReal_le` and `integral_toNat_le_of_lintegral_toENNReal_le`. -/
theorem boundedNoise_expected_hitting_time_integral
    (params : BoundedNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ t_0 δ_g : ℝ} {x0 xstar : EuclideanSpace ℝ (Fin n)}
    {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {T : ℕ → Ω → ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le : boundedNoiseTBar params lam1 lamN ≤ params.tau * params.tMax)
    (h0_grid : ∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * boundedNoiseTBar params lam1 lamN)
    (hmax_grid : ∃ m_max : ℤ,
      params.tMax = params.tau⁻¹ ^ m_max * boundedNoiseTBar params lam1 lamN)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | boundedNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    (∀ᵐ ω ∂P, hittingTimeSubopt f xstar (fun j ↦ X j ω) eps ≠ ⊤) ∧
      Integrable (fun ω ↦ ((hittingTimeSubopt f xstar (fun j ↦ X j ω) eps).toNat : ℝ)) P ∧
      ∫ ω, ((hittingTimeSubopt f xstar (fun j ↦ X j ω) eps).toNat : ℝ) ∂P ≤
        (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
          (2 * (logProgressTarget f xstar x0 eps +
            boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN)) /
              boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) +
            (1 - γ) * (upCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ) +
            (downCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ)) := by
  have hN_meas : Measurable (fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) :=
    measurable_of_lt_sets
      (measurableSet_lt_hittingTimeSubopt ℱ hf.contDiff.continuous.measurable xstar hX_meas eps)
  have hle := boundedNoise_expected_hitting_time params hf hxstar hnoise hH_unif hrapp hδ_lt
    hx0_gt ht_0_pos ht_0_le ht_bar_le h0_grid hmax_grid hX0 hT0 hη_pos hη_lt hcg hstep hX_meas
    hT_meas hI_meas hS_meas hI_acc
  obtain ⟨heps, hγ_pos, hγ_lt_one, _⟩ := boundedNoiseAccuracyAssumption_def.mp hrapp
  have htbar_le_tmax : boundedNoiseTBar params lam1 lamN ≤ params.tMax :=
    ht_bar_le.trans (mul_le_of_le_one_left params.htmax_pos.le params.htau_lt.le)
  have hh_pos := boundedNoiseH_pos params hf.lam1_pos hf.lam1_le_lamn
    (boundedNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn)
    (boundedNoiseH_arg_pos_of_le params hf.lam1_pos hf.lam1_le_lamn htbar_le_tmax)
  have hZ_nonneg : 0 ≤ logProgressTarget f xstar x0 eps := logProgressTarget_nonneg heps hx0_gt.le
  have hδ_pos : 0 < δ_g := (isProbAccurateGradient_def.mp hI_acc).1
  have hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - γ := by
    have h1 : Real.sqrt γ < 1 - 2 * δ_g := by linarith
    have h2 : Real.sqrt γ ^ 2 < (1 - 2 * δ_g) ^ 2 := by nlinarith [Real.sqrt_nonneg γ]
    rw [Real.sq_sqrt hγ_pos.le] at h2; linarith
  have hC_nonneg : 0 ≤ (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
      (2 * (logProgressTarget f xstar x0 eps +
        boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN)) /
          boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) +
        (1 - γ) * (upCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ) +
        (downCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ)) := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_lt_one.le
    have h1δ : 0 ≤ 1 - δ_g := by have := Real.sqrt_pos.mpr hγ_pos; linarith
    positivity
  exact ⟨ae_ne_top_of_lintegral_toENNReal_le hN_meas hle,
    integral_toNat_le_of_lintegral_toENNReal_le hN_meas hC_nonneg hle⟩

/-- Log-base Bochner expectation bound for Section 3 (`main.tex:636-640`, with final-step `+ 1`
repair) when `t_bar ≤ t_0` on the `τ`-grid. -/
theorem boundedNoise_expected_hitting_time_integral_log
    (params : BoundedNoiseParams)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN eps γ t_0 δ_g : ℝ} {x0 xstar : EuclideanSpace ℝ (Fin n)}
    {X G r_cg : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {H_mat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {T : ℕ → Ω → ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hnoise : HasBoundedFunctionNoise f ftilde params.epsF)
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN)
    (hrapp : BoundedNoiseAccuracyAssumption params lam1 lamN eps γ)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2) (hx0_gt : eps < f x0 - f xstar)
    (ht_0_pos : 0 < t_0) (ht_bar_le_t0 : boundedNoiseTBar params lam1 lamN ≤ t_0)
    (ht_0_le : t_0 ≤ params.tMax)
    (ht_bar_le : boundedNoiseTBar params lam1 lamN ≤ params.tau * params.tMax)
    (h0_grid : ∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * boundedNoiseTBar params lam1 lamN)
    (hmax_grid : ∃ m_max : ℤ,
      params.tMax = params.tau⁻¹ ^ m_max * boundedNoiseTBar params lam1 lamN)
    (hX0 : ∀ ω, X 0 ω = x0) (hT0 : ∀ ω, T 0 ω = t_0)
    (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < params.etaBar)
    (hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω))
    (hstep : ∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
      boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω))
    (hX_meas : ∀ j, Measurable[ℱ j] (X j)) (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | boundedNoiseArmijo params ftilde (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) δ_g) :
    let t_bar := boundedNoiseTBar params lam1 lamN
    let M := boundedNoiseM params lam1 lamN
    (∀ᵐ ω ∂P, hittingTimeSubopt f xstar (fun j ↦ X j ω) eps ≠ ⊤) ∧
      Integrable (fun ω ↦ ((hittingTimeSubopt f xstar (fun j ↦ X j ω) eps).toNat : ℝ)) P ∧
      ∫ ω, ((hittingTimeSubopt f xstar (fun j ↦ X j ω) eps).toNat : ℝ) ∂P ≤
        (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
          (2 * (Real.log ((f x0 - f xstar) / eps) / Real.log (1 / (1 - M)) + 1) +
            (1 - γ) * (Real.log (t_bar / t_0) / Real.log params.tau)) := by
  intro t_bar M
  obtain ⟨hae, hint, hle⟩ := boundedNoise_expected_hitting_time_integral params hf hxstar hnoise
    hH_unif hrapp hδ_lt hx0_gt ht_0_pos ht_0_le ht_bar_le h0_grid hmax_grid hX0 hT0 hη_pos hη_lt
    hcg hstep hX_meas hT_meas hI_meas hS_meas hI_acc
  have htbar_pos := boundedNoiseTBar_pos params hf.lam1_pos hf.lam1_le_lamn
  have htbar_le_tmax : t_bar ≤ params.tMax :=
    ht_bar_le.trans (mul_le_of_le_one_left params.htmax_pos.le params.htau_lt.le)
  have hh_pos := boundedNoiseH_pos params hf.lam1_pos hf.lam1_le_lamn htbar_pos
    (boundedNoiseH_arg_pos_of_le params hf.lam1_pos hf.lam1_le_lamn htbar_le_tmax)
  have hup_eq : (upCount params.tau t_bar t_0 : ℝ) =
      Real.log (t_bar / t_0) / Real.log params.tau := by
    obtain ⟨m₀, rfl⟩ := h0_grid
    have hm₀_nonneg : 0 ≤ m₀ := by
      by_contra hlt; push Not at hlt
      have hgt := one_lt_zpow₀ ((one_lt_inv₀ params.htau_pos).mpr params.htau_lt)
        (by omega : 0 < -m₀)
      rw [zpow_neg] at hgt
      have hpow_pos : 0 < params.tau⁻¹ ^ m₀ := zpow_pos (inv_pos.mpr params.htau_pos) _
      linarith [mul_lt_mul_of_pos_right ((one_lt_inv₀ hpow_pos).mp hgt) htbar_pos]
    lift m₀ to ℕ using hm₀_nonneg
    simpa [zpow_natCast] using upCount_grid_eq_log_div params.htau_pos params.htau_lt htbar_pos m₀
  have hdown_eq : (downCount params.tau t_bar t_0 : ℝ) = 0 := by
    rw [downCount_eq_zero_of_ge params.htau_pos params.htau_lt htbar_pos ht_bar_le_t0,
      Nat.cast_zero]
  have hterm : 2 * (logProgressTarget f xstar x0 eps + boundedNoiseH params lam1 lamN t_bar) /
      boundedNoiseH params lam1 lamN t_bar =
      2 * (Real.log ((f x0 - f xstar) / eps) / Real.log (1 / (1 - M)) + 1) := by
    rw [mul_div_assoc, add_div, div_self hh_pos.ne',
      boundedNoiseH_eq_log_inv params f xstar x0 lam1 lamN eps]
  refine ⟨hae, hint, ?_⟩
  rwa [show boundedNoiseTBar params lam1 lamN = t_bar from rfl, hterm, hup_eq, hdown_eq,
    add_zero] at hle

/-- Non-vacuity witness for `boundedNoise_expected_hitting_time` on `EuclideanSpace ℝ (Fin 2)` and
`Ω = Fin 4` with a nontrivial false-gradient event `ω = 0` of measure `1 / 4` at `k = 0`. -/
theorem boundedNoise_expected_hitting_time_witness :
    ∃ (params : BoundedNoiseParams) (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)))
      (f ftilde : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam1 lamN eps γ t_0 δ_g : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin 2))
      (X G r_cg : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H_mat : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
      (eta : ℕ → Fin 4 → ℝ) (m_cg : ℕ → Fin 4 → ℕ) (T : ℕ → Fin 4 → ℝ),
      let I : ℕ → Fin 4 → Prop :=
        fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)
      let S : ℕ → Fin 4 → Prop :=
        fun k ω ↦ boundedNoiseArmijo params ftilde (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)
      SmoothStronglyConvexObjective f grad hess lam1 lamN ∧ IsMinOn f Set.univ xstar ∧
      HasBoundedFunctionNoise f ftilde params.epsF ∧
      (∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) lam1 lamN) ∧
      BoundedNoiseAccuracyAssumption params lam1 lamN eps γ ∧
      δ_g < 1 / 2 - Real.sqrt γ / 2 ∧ eps < f x0 - f xstar ∧
      0 < t_0 ∧ t_0 ≤ params.tMax ∧
      boundedNoiseTBar params lam1 lamN ≤ params.tau * params.tMax ∧
      (∃ m₀ : ℤ, t_0 = params.tau⁻¹ ^ m₀ * boundedNoiseTBar params lam1 lamN) ∧
      (∃ m_max : ℤ, params.tMax = params.tau⁻¹ ^ m_max * boundedNoiseTBar params lam1 lamN) ∧
      (∀ ω, X 0 ω = x0) ∧ (∀ ω, T 0 ω = t_0) ∧
      (∀ ω k, 0 < eta k ω) ∧ (∀ ω k, eta k ω < params.etaBar) ∧
      (∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω)) ∧
      (∀ ω k, (X (k + 1) ω, T (k + 1) ω) =
        boundedNoiseStepUpdate params ftilde (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)) ∧
      (∀ j, Measurable[ℱ j] (X j)) ∧ (∀ k, StronglyMeasurable[ℱ k] (T k)) ∧
      (∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω}) ∧
      (∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω}) ∧
      IsProbAccurateGradient P ℱ I δ_g ∧ ¬ I 0 0 ∧ P {ω | ¬ I 0 ω} = 1 / 4 ∧
      ∫⁻ ω, ENat.toENNReal (hittingTimeSubopt f xstar (fun j ↦ X j ω) eps) ∂P ≤
        ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
          (2 * (logProgressTarget f xstar x0 eps +
            boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN)) /
              boundedNoiseH params lam1 lamN (boundedNoiseTBar params lam1 lamN) +
            (1 - γ) * (upCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ) +
            (downCount params.tau (boundedNoiseTBar params lam1 lamN) t_0 : ℝ))) := by
  obtain ⟨f, grad, hess, hf, _, hxstar⟩ := smoothStronglyConvexObjective_witness_fin_two
  let params : BoundedNoiseParams := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 5, 1 / 10000,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  let P : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, smul_eq_mul, Measure.count_univ, show (ENat.card (Fin 4) : ℝ≥0∞) = 4
      from by simp]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) :=
    { seq := fun k ↦ if k = 0 then ⊥ else inferInstance
      mono' := fun i j hij ↦ by rcases i with _ | i <;> rcases j with _ | j <;> simp_all [bot_le]
      le' := fun k ↦ by rcases k with _ | k <;> [exact bot_le; exact le_rfl] }
  let t_0 : ℝ := boundedNoiseTBar params 1 2
  have htbar_eq : t_0 = 1 / 10 := by unfold t_0 boundedNoiseTBar; norm_num
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let XT : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Nat.rec (fun _ ↦ (x0, t_0)) fun k prev ω ↦
      let x := (prev ω).1; let g := if k = 0 ∧ ω = 0 then 0 else grad x
      boundedNoiseStepUpdate params f x g ((hess x).cgIterate (-g) 0 2) (prev ω).2
  let X : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ (XT k ω).1
  let T : ℕ → Fin 4 → ℝ := fun k ω ↦ (XT k ω).2
  let G : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ if k = 0 ∧ ω = 0 then 0 else grad (X k ω)
  let H_mat : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun k ω ↦ hess (X k ω)
  let eta : ℕ → Fin 4 → ℝ := fun _ _ ↦ 1 / 4
  let m_cg : ℕ → Fin 4 → ℕ := fun _ _ ↦ 2
  let r_cg : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hnoise : HasBoundedFunctionNoise f f params.epsF :=
    hasBoundedFunctionNoise_def.mpr ⟨params.hepsf_pos, fun x ↦ by simp [params.hepsf_pos.le]⟩
  have hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H_mat k ω) 1 2 := fun ω ↦
    hasUniformlyBoundedSPDModel_def.mpr ⟨by norm_num, by norm_num, fun k ↦ hf.hess_loewner (X k ω)⟩
  have hrapp : BoundedNoiseAccuracyAssumption params 1 2 5 (1 / 16) := by
    rw [boundedNoiseAccuracyAssumption_def]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    have hM_eq : boundedNoiseM params 1 2 = 5 / 2304 := by
      unfold boundedNoiseM boundedNoiseTBar; norm_num
    have hpow_lt : (1 + 1 / 10000 : ℝ) ^ (16 : ℕ) < (1 - 5 / 2304 : ℝ)⁻¹ := by norm_num
    have hrpow := Real.rpow_lt_rpow (by positivity) hpow_lt (by norm_num : (0 : ℝ) < 1 / 16)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((16 : ℕ) : ℝ) * (1 / 16) = 1 from by norm_num, Real.rpow_one,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at hrpow
    have hdiv : 4 * (1 / 10000 : ℝ) / ((1 - 5 / 2304 : ℝ) ^ (-(1 / 16 : ℝ)) - 1) <
        4 * (1 / 10000 : ℝ) / (1 / 10000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    rw [hM_eq, show params.epsF = 1 / 10000 from rfl]; linarith
  have hδ_lt : (1 / 4 : ℝ) < 1 / 2 - Real.sqrt (1 / 16) / 2 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hx0_gt : (5 : ℝ) < f x0 - f 0 := by
    have hsub := (hf.suboptimality_bounds hxstar x0).1
    have : ‖x0 - 0‖ ^ 2 = 100 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [x0, Fin.sum_univ_two]; norm_num
    linarith
  have hT_pos : ∀ ω k, 0 < T k ω := fun ω k ↦ by
    induction k with
    | zero => rw [show T 0 ω = t_0 from rfl, htbar_eq]; norm_num
    | succ k ih =>
      change 0 < (boundedNoiseStepUpdate params f (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 2) (T k ω)).2
      by_cases hsuff : boundedNoiseArmijo params f (X k ω) (G k ω)
          ((H_mat k ω).cgIterate (-G k ω) 0 2) (T k ω)
      · rw [boundedNoiseStepUpdate_succ params hsuff]
        exact lt_min params.htmax_pos (mul_pos (inv_pos.mpr params.htau_pos) ih)
      · rw [boundedNoiseStepUpdate_fail params hsuff]; exact mul_pos params.htau_pos ih
  have hcg : ∀ ω k, IsInexactNewtonStep (H_mat k ω) (G k ω)
      ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r_cg k ω) (eta k ω) := fun ω k ↦ by
    have hpd : (H_mat k ω).PosDef := (hf.hess_loewner (X k ω)).posDef (by norm_num)
    refine isInexactNewtonStep_def.mpr ⟨?_, ?_⟩
    · rw [show m_cg k ω = 2 from rfl, show r_cg k ω = 0 from rfl, add_zero,
        Matrix.cgIterate_eq_of_card_le hpd (-G k ω) 0 (by simp), Matrix.toEuclideanCLM_apply]
      have hdet : IsUnit (H_mat k ω).det := (H_mat k ω).isUnit_iff_isUnit_det.mp hpd.isUnit
      simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv (H_mat k ω) hdet]
    · rw [show r_cg k ω = 0 from rfl, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  have hI_false : ¬ IsTrueGradientStep grad (X 0 0) (G 0 0) (T 0 0) (eta 0 0) := by
    rw [isTrueGradientStep_def, show G 0 0 = 0 from rfl, show X 0 0 = x0 from rfl, zero_sub,
      norm_neg, norm_zero, mul_zero, not_le]
    have hlb := (hf.grad_norm_bounds hxstar x0).1
    have : ‖x0 - 0‖ = 10 := by rw [sub_zero, EuclideanSpace.norm_eq]; simp [x0, Fin.sum_univ_two]
    linarith
  have hI0_set : {ω : Fin 4 | IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)} =
      ({0} : Set (Fin 4))ᶜ := by
    ext ω; by_cases hω : ω = 0
    · subst hω; simp [hI_false]
    · simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, hω, not_false_eq_true, iff_true,
        isTrueGradientStep_def,
        show G 0 ω = grad (X 0 ω) from ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hω),
        sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (hT_pos ω 0).le (by norm_num)) (norm_nonneg _)
  have hP_false : P {ω | ¬ IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)} = 1 / 4 := by
    have hset : {ω : Fin 4 | ¬ IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)} =
        ({0} : Set (Fin 4)) := by
      rw [show {ω : Fin 4 | ¬ IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)} =
          {ω : Fin 4 | IsTrueGradientStep grad (X 0 ω) (G 0 ω) (T 0 ω) (eta 0 ω)}ᶜ from rfl,
        hI0_set, compl_compl]
    rw [hset]; dsimp only [P]; rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  have hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)) (1 / 4) := by
    refine isProbAccurateGradient_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    rcases k with _ | k
    · rw [hI0_set, show ℱ 0 = ⊥ from rfl, MeasureTheory.condExp_bot,
        MeasureTheory.integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete,
        smul_eq_mul, mul_one, MeasureTheory.measureReal_compl MeasurableSet.of_discrete,
        probReal_univ]
      have : P.real ({0} : Set (Fin 4)) = 1 / 4 := by simp [MeasureTheory.measureReal_def, P]
      exact Filter.Eventually.of_forall fun _ ↦ by linarith
    · have hset_univ : {ω : Fin 4 | IsTrueGradientStep grad (X (k + 1) ω) (G (k + 1) ω)
          (T (k + 1) ω) (eta (k + 1) ω)} = Set.univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, isTrueGradientStep_def,
          show G (k + 1) ω = grad (X (k + 1) ω) from ite_eq_right_iff.mpr (fun h ↦ by omega),
          sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (hT_pos ω (k + 1)).le (by norm_num)) (norm_nonneg _)
      rw [hset_univ, Set.indicator_univ, MeasureTheory.condExp_const (ℱ.le (k + 1)) (1 : ℝ)]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  have htau_eq : params.tau = 1 / 2 := rfl; have htmax_eq : params.tMax = 1 / 5 := rfl
  have heta_eq : params.etaBar = 1 / 2 := rfl
  have ht0_pos : 0 < t_0 := by rw [htbar_eq]; norm_num
  have ht0_le : t_0 ≤ params.tMax := by rw [htbar_eq, htmax_eq]; norm_num
  have htbar_le : boundedNoiseTBar params 1 2 ≤ params.tau * params.tMax := by
    rw [show boundedNoiseTBar params 1 2 = t_0 from rfl, htbar_eq, htau_eq, htmax_eq]; norm_num
  have h0_grid : ∃ m₀ : ℤ,
      t_0 = params.tau⁻¹ ^ m₀ * boundedNoiseTBar params 1 2 := ⟨0, by simp [t_0]⟩
  have hmax_grid : ∃ m_max : ℤ,
      params.tMax = params.tau⁻¹ ^ m_max * boundedNoiseTBar params 1 2 :=
    ⟨1, by rw [htmax_eq, htau_eq, show boundedNoiseTBar params 1 2 = t_0 from rfl, htbar_eq]
           norm_num⟩
  have hX_meas : ∀ j, Measurable[ℱ j] (X j) := fun j ↦ by
    rcases j with _ | j <;> [exact measurable_const; exact fun _ _ ↦ trivial]
  have hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k) := fun k ↦ by
    rcases k with _ | k <;> [exact stronglyMeasurable_const;
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial]
  have hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) (T k ω) (eta k ω)} := fun _ ↦ trivial
  have hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | boundedNoiseArmijo params f (X k ω) (G k ω)
        ((H_mat k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (T k ω)} := fun _ ↦ trivial
  exact ⟨params, P, hP_prob, ℱ, f, f, grad, hess, 1, 2, 5, 1 / 16, t_0, 1 / 4, x0, 0,
    X, G, r_cg, H_mat, eta, m_cg, T, hf, hxstar, hnoise, hH_unif, hrapp, hδ_lt, hx0_gt, ht0_pos,
    ht0_le, htbar_le, h0_grid, hmax_grid, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by rw [heta_eq]; norm_num, hcg, fun _ _ ↦ rfl, hX_meas, hT_meas, hI_meas, hS_meas,
    hI_acc, hI_false, hP_false,
    boundedNoise_expected_hitting_time (P := P) (ℱ := ℱ) params hf hxstar hnoise hH_unif hrapp
      hδ_lt hx0_gt ht0_pos ht0_le htbar_le h0_grid hmax_grid (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by rw [heta_eq]; norm_num) hcg (fun _ _ ↦ rfl)
      hX_meas hT_meas hI_meas hS_meas hI_acc⟩

end BoundedNoiseLemmas

end Papers.arxiv_2205_06710
