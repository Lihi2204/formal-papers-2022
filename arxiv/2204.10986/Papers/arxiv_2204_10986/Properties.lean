module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_10986.Defs

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Positivity
import Papers.arxiv_2204_10986.DriftLemma

/-!
# Auxiliary Properties of the Online Proximal Method of Multipliers (OPMM)

This module establishes the auxiliary estimates for trajectories of the Online Proximal Method of
Multipliers (OPMM) with quadratic approximations: the Slater-margin comparison with the constraint
norm bound, cumulative constraint violation and primal step-length bounds, one-step dual
multiplier Lipschitz increments, multi-step negative drift of the dual multiplier norm above the
threshold `vartheta`, and the resulting uniform dual multiplier bound `psi`.

## Main declarations

- **Slater margin and constraint norm comparison**: `sqrt_mul_eps0_le_nu_g`,
  `eps0_le_nu_g`.
- **Cumulative constraint violation and primal step-length estimates**:
  `sum_constraint_le`, `sum_step_norm_sq_le`,
  `sum_constraint_le_combined`.
- **Dual multiplier increment and drift bounds**: `norm_lam_sub_le`,
  `abs_norm_lam_sub_le`, `norm_lam_step_bounds`,
  `norm_lam_drift_le`, `norm_lam_le_psi`.

## Source correspondence

Anchored to `arXiv:2204.10986v2` (`PMM_Nonconvex_Online_v2.tex`, Section 2):
- Remark after Assumption A3: `sqrt_mul_eps0_le_nu_g`, `eps0_le_nu_g`.
- Lemma 1: `sum_constraint_le`.
- Lemma 2: `sum_step_norm_sq_le`.
- Proposition 3: `sum_constraint_le_combined`.
- Lemma 4: `norm_lam_sub_le`, `abs_norm_lam_sub_le`, `norm_lam_step_bounds`.
- Lemma 5 (Eqs. (9) and (10)): `abs_norm_lam_sub_le`, `norm_lam_drift_le`.
- Proposition 7: `norm_lam_le_psi`.
-/

namespace Papers.arxiv_2204_10986

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

public section

/-! ### Private algebraic and Euclidean helpers -/

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Θ.toEuclideanLin u, u⟫_ℝ := by
  rw [real_inner_comm]
  change 0 ≤ ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Θ u⟫_ℝ
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hΘ.dotProduct_mulVec_nonneg u.ofLp

private lemma div_two_mul_norm_add_smul_sq {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    (1 / (2 * σ)) * ‖u + σ • v‖ ^ 2 =
      (1 / (2 * σ)) * ‖u‖ ^ 2 + ⟪u, v⟫_ℝ + (σ / 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp [hσne]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, v i ^ 2 ≤ (∑ i ∈ s, v i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ v a := hv a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, v i :=
      Finset.sum_nonneg fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_le_sum_of_nonneg {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    (hv : ∀ i : Fin p, 0 ≤ v i) :
    ‖v‖ ≤ ∑ i : Fin p, v i := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin p, v i := Finset.sum_nonneg fun i _ ↦ hv i
  refine (sq_le_sq₀ (norm_nonneg v) hsum_nonneg).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∑ i : Fin p, ‖v i‖ ^ 2 = ∑ i : Fin p, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ (fun i ↦ v i) (fun i _ ↦ hv i)

private lemma inner_constraintVec_le_neg_mul_norm {n p : ℕ}
    {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin p)} {ε₀ : ℝ}
    (hlam : ∀ i : Fin p, 0 ≤ lam i) (hε₀ : 0 ≤ ε₀) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀) :
    ⟪lam, constraintVec g xHat⟫_ℝ ≤ -ε₀ * ‖lam‖ := by
  have h1 : ⟪lam, constraintVec g xHat⟫_ℝ ≤ ∑ i : Fin p, (-ε₀) * lam i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, constraintVec_apply]
    exact mul_le_mul_of_nonneg_right (hslater i) (hlam i)
  rw [← Finset.mul_sum] at h1
  have hnorm : ‖lam‖ ≤ ∑ i : Fin p, lam i := norm_le_sum_of_nonneg hlam
  nlinarith

private lemma sum_range_cast (s : ℕ) :
    ∑ k ∈ Finset.range s, (k : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma nu_g_le_beta0 {p : ℕ} {ν_g κ_g κ_q D₀ : ℝ}
    (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hD₀ : 0 ≤ D₀) :
    ν_g ≤ beta0 p ν_g κ_g κ_q D₀ := by
  rw [beta0_def]
  have hterm : 0 ≤ Real.sqrt p * (κ_g * D₀ + (1 / 2) * κ_q * D₀ ^ 2) := by positivity
  linarith

private lemma half_eps0_sigma_mul_le_vartheta (p : ℕ) {s : ℕ} {ε₀ ν_g κ_f κ_g κ_q D₀ σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hε₀ : 0 < ε₀) (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (hν_g : 0 ≤ ν_g) (hD₀ : 0 ≤ D₀) (hs : 0 < s) :
    ε₀ * σ * (s : ℝ) / 2 ≤ vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s := by
  rw [vartheta_def]
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have hbeta : 0 ≤ beta0 p ν_g κ_g κ_q D₀ := hν_g.trans (nu_g_le_beta0 hκ_g hκ_q hD₀)
  have h1 : 0 ≤ beta0 p ν_g κ_g κ_q D₀ * σ * ((s : ℝ) - 1) := by positivity
  have h2 : 0 ≤ α * D₀ ^ 2 / (ε₀ * (s : ℝ)) := by positivity
  have h3 : 0 ≤ (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀ := by positivity
  have h4 : 0 ≤ σ * ν_g ^ 2 / ε₀ := by positivity
  linarith

private lemma norm_lam_add_ge_of_step {p t s : ℕ} {lam : ℕ → EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hstep : ∀ k < s, ‖lam (t + k)‖ - B ≤ ‖lam (t + k + 1)‖) :
    ∀ k ≤ s, ‖lam t‖ - B * (k : ℝ) ≤ ‖lam (t + k)‖ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < s := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hk_lt)
    have h1 := hstep k hk_lt
    rw [Nat.add_assoc] at h1
    push_cast
    linarith

/-! ### Slater margin and constraint norm comparison -/

/-- Under the Slater condition `g i xHat ≤ -ε₀` (`0 ≤ ε₀`) at `xHat ∈ C` and the uniform
constraint norm bound `‖constraintVec g x‖ ≤ ν_g` on `C`, we have `Real.sqrt p * ε₀ ≤ ν_g`. -/
theorem sqrt_mul_eps0_le_nu_g {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    {ν_g ε₀ : ℝ} (hxHat : xHat ∈ C) (hg_bd : ∀ x ∈ C, ‖constraintVec g x‖ ≤ ν_g)
    (hε₀ : 0 ≤ ε₀) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀) :
    Real.sqrt p * ε₀ ≤ ν_g := by
  have hnorm_le : ‖constraintVec g xHat‖ ≤ ν_g := hg_bd xHat hxHat
  have hsqrt_le : Real.sqrt p * ε₀ ≤ ‖constraintVec g xHat‖ := by
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hε₀) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), norm_constraintVec_sq]
    have hsum : (p : ℝ) * ε₀ ^ 2 = ∑ _i : Fin p, ε₀ ^ 2 := by simp
    rw [hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : g i xHat ≤ -ε₀ := hslater i
    nlinarith
  exact hsqrt_le.trans hnorm_le

/-- When `0 < p`, the Slater margin `ε₀` (`0 ≤ ε₀`) at `xHat ∈ C` is bounded above by the
uniform constraint norm bound `ν_g` on `C`. -/
theorem eps0_le_nu_g {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    {ν_g ε₀ : ℝ} (hp : 0 < p) (hxHat : xHat ∈ C)
    (hg_bd : ∀ x ∈ C, ‖constraintVec g x‖ ≤ ν_g) (hε₀ : 0 ≤ ε₀)
    (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀) :
    ε₀ ≤ ν_g := by
  have h1 : (1 : ℝ) ≤ Real.sqrt p := by
    rw [Real.one_le_sqrt]
    exact Nat.one_le_cast.mpr hp
  have h2 : ε₀ ≤ Real.sqrt p * ε₀ := by nlinarith
  exact h2.trans (sqrt_mul_eps0_le_nu_g hxHat hg_bd hε₀ hslater)

/-! ### Cumulative constraint violation and primal step-length bounds -/

/-- Cumulative constraint violation upper bound for an OPMM trajectory in terms of the terminal
dual multiplier `lam T i` and cumulative squared primal step lengths. -/
theorem sum_constraint_le {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α γ κ_g κ_q : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hσ : 0 < σ) (hγ : 0 < γ)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam) (i : Fin p)
    (hdiff_g : ∀ t < T, DifferentiableAt ℝ (g i) (x t))
    (hlip_g : ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hΘ_bd : ∀ t < T, ‖Θ t i‖ ≤ κ_q) :
    ∑ t ∈ Finset.range T, g i (x t) ≤
      (1 / σ) * lam T i + γ * κ_g ^ 2 * (T : ℝ) +
        (1 / (4 * γ) + κ_q / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by
  obtain ⟨hlam0, _, hstep_traj⟩ := (isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj
  have hterm : ∀ t ∈ Finset.range T,
      g i (x t) ≤
        (1 / σ) * (lam (t + 1) i - lam t i) + γ * κ_g ^ 2 +
          (1 / (4 * γ) + κ_q / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hupd : lam (t + 1) i =
        max 0 (lam t i + σ * quadApprox (g i) (Θ t i) (x t) (x (t + 1))) := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) (hstep_traj t).2.2
      simpa only [posPartVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        quadApproxVec_apply] using h
    have hlam_ge : lam t i + σ * quadApprox (g i) (Θ t i) (x t) (x (t + 1)) ≤ lam (t + 1) i := by
      rw [hupd]
      exact le_max_right 0 _
    have hgrad_bd : |⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ| ≤ κ_g * ‖x (t + 1) - x t‖ :=
      abs_inner_grad_sub_le_of_lipschitzOn hC (htraj.mem_C t) (htraj.mem_C (t + 1))
        (htraj.mem_C t) (hdiff_g t ht).hasGradientAt hlip_g
    have hquad_bd : |⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ| ≤
        κ_q * ‖x (t + 1) - x t‖ ^ 2 := by
      have h1 := abs_inner_toEuclideanLin_le (Θ t i) (x (t + 1) - x t) (x (t + 1) - x t)
      have h2 : ‖Θ t i‖ * ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ =
          ‖Θ t i‖ * ‖x (t + 1) - x t‖ ^ 2 := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hΘ_bd t ht) (sq_nonneg _))
    have hyoung : κ_g * ‖x (t + 1) - x t‖ ≤
        γ * κ_g ^ 2 + (1 / (4 * γ)) * ‖x (t + 1) - x t‖ ^ 2 := by
      have hsq : 0 ≤ (2 * γ * κ_g - ‖x (t + 1) - x t‖) ^ 2 := sq_nonneg _
      have h4γ : 0 < 4 * γ := by positivity
      have hmul : (4 * γ) * (κ_g * ‖x (t + 1) - x t‖) ≤
          (4 * γ) * (γ * κ_g ^ 2 + (1 / (4 * γ)) * ‖x (t + 1) - x t‖ ^ 2) := by
        have hrhs : (4 * γ) * (γ * κ_g ^ 2 + (1 / (4 * γ)) * ‖x (t + 1) - x t‖ ^ 2) =
            4 * γ ^ 2 * κ_g ^ 2 + ‖x (t + 1) - x t‖ ^ 2 := by
          field_simp [hγ.ne']
        rw [hrhs]
        nlinarith
      exact le_of_mul_le_mul_left hmul h4γ
    have hq_lower : g i (x t) - γ * κ_g ^ 2 - (1 / (4 * γ) + κ_q / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
        quadApprox (g i) (Θ t i) (x t) (x (t + 1)) := by
      rw [quadApprox_def]
      have h1 := (abs_le.mp hgrad_bd).1
      have h2 := (abs_le.mp hquad_bd).1
      linarith
    have hdiv : quadApprox (g i) (Θ t i) (x t) (x (t + 1)) ≤
        (1 / σ) * (lam (t + 1) i - lam t i) := by
      have hmul : σ * quadApprox (g i) (Θ t i) (x t) (x (t + 1)) ≤ lam (t + 1) i - lam t i := by
        linarith
      have hmul' : σ * quadApprox (g i) (Θ t i) (x t) (x (t + 1)) ≤
          σ * ((1 / σ) * (lam (t + 1) i - lam t i)) := by
        have hcancel : σ * ((1 / σ) * (lam (t + 1) i - lam t i)) = lam (t + 1) i - lam t i := by
          field_simp [hσ.ne']
        rwa [hcancel]
      exact le_of_mul_le_mul_left hmul' hσ
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele : ∑ t ∈ Finset.range T, (lam (t + 1) i - lam t i) = lam T i := by
    rw [Finset.sum_range_sub (fun t ↦ lam t i) T, hlam0]
    simp
  have hrhs_eq :
      ∑ t ∈ Finset.range T,
          ((1 / σ) * (lam (t + 1) i - lam t i) + γ * κ_g ^ 2 +
            (1 / (4 * γ) + κ_q / 2) * ‖x (t + 1) - x t‖ ^ 2) =
        (1 / σ) * lam T i + γ * κ_g ^ 2 * (T : ℝ) +
          (1 / (4 * γ) + κ_q / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, htele]
    ring
  linarith

/-- Cumulative squared primal step-length upper bound for an OPMM trajectory in terms of the
cumulative dual multiplier norms `∑ t ∈ Finset.range T, ‖lam t‖`. -/
theorem sum_step_norm_sq_le {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_f ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hσ : 0 < σ) (hα : 0 < α)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ t < T, DifferentiableAt ℝ (f t) (x t))
    (hlip_f : ∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hpsd : ∀ t < T, (Θ₀ t).PosSemidef) :
    ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (4 / α) * ((T : ℝ) / α * κ_f ^ 2 + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
        (σ / 2) * ν_g ^ 2 * (T : ℝ)) := by
  obtain ⟨hlam0, _, hstep_traj⟩ := (isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj
  have hterm : ∀ t ∈ Finset.range T,
      (α / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤
        (1 / α) * κ_f ^ 2 + (1 / (2 * σ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
          ν_g * ‖lam t‖ + (σ / 2) * ν_g ^ 2 := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hmin :
        opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t) (x (t + 1)) ≤
          opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t) (x t) :=
      (hstep_traj t).2.1 (htraj.mem_C t)
    have hupd := (hstep_traj t).2.2
    rw [opmmSubproblemObj_def, opmmSubproblemObj_def, augLagrangian_def, augLagrangian_def,
      quadApprox_self, quadApproxVec_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, ← hupd, quadApprox_def] at hmin
    have hpen_le :
        (1 / (2 * σ)) * ‖posPartVec (lam t + σ • constraintVec g (x t))‖ ^ 2 ≤
          (1 / (2 * σ)) * ‖lam t‖ ^ 2 + ⟪lam t, constraintVec g (x t)⟫_ℝ +
            (σ / 2) * ‖constraintVec g (x t)‖ ^ 2 := by
      have h1 : ‖posPartVec (lam t + σ • constraintVec g (x t))‖ ^ 2 ≤
          ‖lam t + σ • constraintVec g (x t)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_posPartVec_le _) 2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * σ))
      rwa [div_two_mul_norm_add_smul_sq hσ] at h2
    have hgx_bd : ‖constraintVec g (x t)‖ ≤ ν_g := hg_bd (x t) (htraj.mem_C t)
    have hinner_g : ⟪lam t, constraintVec g (x t)⟫_ℝ ≤ ν_g * ‖lam t‖ := by
      calc ⟪lam t, constraintVec g (x t)⟫_ℝ
          ≤ ‖lam t‖ * ‖constraintVec g (x t)‖ := real_inner_le_norm _ _
        _ ≤ ‖lam t‖ * ν_g := mul_le_mul_of_nonneg_left hgx_bd (norm_nonneg _)
        _ = ν_g * ‖lam t‖ := mul_comm _ _
    have hgx_sq : (σ / 2) * ‖constraintVec g (x t)‖ ^ 2 ≤ (σ / 2) * ν_g ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgx_bd 2) (by positivity)
    have hpsd_nn : 0 ≤ ⟪(Θ₀ t).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef (hpsd t ht) (x (t + 1) - x t)
    have hgrad_bd : |⟪gradient (f t) (x t), x (t + 1) - x t⟫_ℝ| ≤ κ_f * ‖x (t + 1) - x t‖ :=
      abs_inner_grad_sub_le_of_lipschitzOn hC (htraj.mem_C t) (htraj.mem_C (t + 1))
        (htraj.mem_C t) (hdiff_f t ht).hasGradientAt (hlip_f t ht)
    have hyoung : κ_f * ‖x (t + 1) - x t‖ - (α / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤
        (1 / α) * κ_f ^ 2 := by
      have hsq : 0 ≤ (κ_f - (α / 2) * ‖x (t + 1) - x t‖) ^ 2 := sq_nonneg _
      have hmul : α * (κ_f * ‖x (t + 1) - x t‖ - (α / 4) * ‖x (t + 1) - x t‖ ^ 2) ≤
          α * ((1 / α) * κ_f ^ 2) := by
        have hrhs : α * ((1 / α) * κ_f ^ 2) = κ_f ^ 2 := by field_simp [hα.ne']
        rw [hrhs]
        nlinarith
      exact le_of_mul_le_mul_left hmul hα
    have hgrad_neg : -⟪gradient (f t) (x t), x (t + 1) - x t⟫_ℝ ≤ κ_f * ‖x (t + 1) - x t‖ := by
      linarith [(abs_le.mp hgrad_bd).1]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele : ∑ t ∈ Finset.range T, (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) = -‖lam T‖ ^ 2 := by
    have h1 := Finset.sum_range_sub (fun t ↦ ‖lam t‖ ^ 2) T
    have h2 : ∑ t ∈ Finset.range T, (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) =
        -(∑ t ∈ Finset.range T, (‖lam (t + 1)‖ ^ 2 - ‖lam t‖ ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h2, h1, hlam0, norm_zero, zero_pow two_ne_zero, sub_zero]
  have htele_nonpos : (1 / (2 * σ)) * (-‖lam T‖ ^ 2) ≤ 0 := by
    have hpos : (0 : ℝ) ≤ 1 / (2 * σ) := by positivity
    nlinarith [sq_nonneg ‖lam T‖]
  have hsum_simp :
      (α / 4) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
        (T : ℝ) / α * κ_f ^ 2 + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
          (σ / 2) * ν_g ^ 2 * (T : ℝ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, htele] at hsum
    have hT_eq : (T : ℝ) * ((1 / α) * κ_f ^ 2) = (T : ℝ) / α * κ_f ^ 2 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_simp (by positivity : (0 : ℝ) ≤ 4 / α)
  have hcancel : (4 / α) * ((α / 4) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2) =
      ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

/-- Combined cumulative constraint violation upper bound for an OPMM trajectory in terms of the
terminal dual multiplier `lam T i` and cumulative dual norms `∑ t ∈ Finset.range T, ‖lam t‖`. -/
theorem sum_constraint_le_combined {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α γ κ_f κ_g κ_q ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam) (i : Fin p)
    (hdiff_f : ∀ t < T, DifferentiableAt ℝ (f t) (x t))
    (hdiff_g : ∀ t < T, DifferentiableAt ℝ (g i) (x t))
    (hlip_f : ∀ t < T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖)
    (hlip_g : ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hpsd : ∀ t < T, (Θ₀ t).PosSemidef)
    (hΘ_bd : ∀ t < T, ‖Θ t i‖ ≤ κ_q) :
    ∑ t ∈ Finset.range T, g i (x t) ≤
      (1 / σ) * lam T i + γ * κ_g ^ 2 * (T : ℝ) +
        (1 / α) * (1 / γ + 2 * κ_q) *
          (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
            (σ / 2) * ν_g ^ 2 * (T : ℝ)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hlam0 := ((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).1
    simp [hlam0]
  · have hκ_q : 0 ≤ κ_q := (norm_nonneg _).trans (hΘ_bd 0 hT)
    have h1 := sum_constraint_le hC hσ hγ htraj i hdiff_g hlip_g hΘ_bd
    have h2 := sum_step_norm_sq_le hC hσ hα htraj hdiff_f hlip_f hg_bd hpsd
    have hcoef_nn : 0 ≤ 1 / (4 * γ) + κ_q / 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hcoef_nn
    have hcoef_eq : (1 / (4 * γ) + κ_q / 2) * (4 / α) = (1 / α) * (1 / γ + 2 * κ_q) := by
      field_simp [hγ.ne', hα.ne']
      ring
    have hrhs_eq :
        (1 / (4 * γ) + κ_q / 2) *
            ((4 / α) * ((T : ℝ) / α * κ_f ^ 2 + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
              (σ / 2) * ν_g ^ 2 * (T : ℝ))) =
          (1 / α) * (1 / γ + 2 * κ_q) *
            (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
              (σ / 2) * ν_g ^ 2 * (T : ℝ)) := by
      rw [← mul_assoc, hcoef_eq]
      congr 1
      ring
    linarith

/-! ### Dual multiplier one-step bounds, multi-step drift, and uniform bound -/

/-- One-step Euclidean norm bound on the dual multiplier increment of an OPMM trajectory:
`‖lam (t + 1) - lam t‖ ≤ σ * beta0 p ν_g κ_g κ_q (Metric.diam C)`. -/
theorem norm_lam_sub_le {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_g κ_q ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_g : ∀ i : Fin p, DifferentiableAt ℝ (g i) (x t))
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hΘ_bd : ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    ‖lam (t + 1) - lam t‖ ≤ σ * beta0 p ν_g κ_g κ_q (Metric.diam C) := by
  have hupd := (((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).2.2 t).2.2
  have hlam_pos : posPartVec (lam t) = lam t := posPartVec_eq_self_of_nonneg (htraj.lam_nonneg t)
  set q := quadApproxVec g (Θ t) (x t) (x (t + 1))
  set gx := constraintVec g (x t)
  set D₀ := Metric.diam C
  have hstep1 : ‖lam (t + 1) - lam t‖ ≤ σ * ‖q‖ := by
    calc ‖lam (t + 1) - lam t‖
        = ‖posPartVec (lam t + σ • q) - posPartVec (lam t)‖ := by rw [hupd, hlam_pos]
      _ ≤ ‖(lam t + σ • q) - lam t‖ := norm_posPartVec_sub_posPartVec_le _ _
      _ = ‖σ • q‖ := by rw [add_sub_cancel_left]
      _ = σ * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
  have hd_le : ‖x (t + 1) - x t‖ ≤ D₀ :=
    norm_sub_le_diam_of_isCompact hC_compact (htraj.mem_C (t + 1)) (htraj.mem_C t)
  have hD₀ : 0 ≤ D₀ := (norm_nonneg _).trans hd_le
  have hq_tri : ‖q‖ ≤ ‖gx‖ + ‖q - gx‖ := by
    simpa [add_sub_cancel] using norm_add_le gx (q - gx)
  have hgx_le : ‖gx‖ ≤ ν_g := hg_bd (x t) (htraj.mem_C t)
  set M : ℝ := κ_g * D₀ + (1 / 2) * κ_q * D₀ ^ 2
  have hM : 0 ≤ M := by positivity
  have hcoord : ∀ i : Fin p, |(q - gx) i| ≤ M := by
    intro i
    have hi_eq : (q - gx) i =
        ⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ := by
      simp only [PiLp.sub_apply, q, gx, quadApproxVec_apply, constraintVec_apply, quadApprox_def]
      ring
    have hgrad_bd : |⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ| ≤ κ_g * D₀ := by
      have h1 := abs_inner_grad_sub_le_of_lipschitzOn hC (htraj.mem_C t) (htraj.mem_C (t + 1))
        (htraj.mem_C t) (hdiff_g i).hasGradientAt (hlip_g i)
      exact h1.trans (mul_le_mul_of_nonneg_left hd_le hκ_g)
    have hquad_bd : |⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ| ≤
        κ_q * D₀ ^ 2 := by
      have h1 := abs_inner_toEuclideanLin_le (Θ t i) (x (t + 1) - x t) (x (t + 1) - x t)
      have h2 : ‖Θ t i‖ * ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ =
          ‖Θ t i‖ * ‖x (t + 1) - x t‖ ^ 2 := by ring
      rw [h2] at h1
      have h3 : ‖Θ t i‖ * ‖x (t + 1) - x t‖ ^ 2 ≤ κ_q * ‖x (t + 1) - x t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hΘ_bd i) (sq_nonneg _)
      have h4 : κ_q * ‖x (t + 1) - x t‖ ^ 2 ≤ κ_q * D₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_le 2) hκ_q
      exact h1.trans (h3.trans h4)
    rw [hi_eq]
    have htri := abs_add_le ⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ
      ((1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    dsimp only [M]
    linarith
  have hdiff_le : ‖q - gx‖ ≤ Real.sqrt p * M := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have hsum : (p : ℝ) * M ^ 2 = ∑ _i : Fin p, M ^ 2 := by simp
    rw [hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  have hq_le : ‖q‖ ≤ beta0 p ν_g κ_g κ_q D₀ := by
    rw [beta0_def]
    dsimp only [M] at hdiff_le
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left hq_le hσ.le)

/-- One-step absolute norm difference bound for dual multipliers of an OPMM trajectory:
`|‖lam (t + 1)‖ - ‖lam t‖| ≤ σ * beta0 p ν_g κ_g κ_q (Metric.diam C)`. -/
theorem abs_norm_lam_sub_le {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_g κ_q ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_g : ∀ i : Fin p, DifferentiableAt ℝ (g i) (x t))
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hΘ_bd : ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    |‖lam (t + 1)‖ - ‖lam t‖| ≤ σ * beta0 p ν_g κ_g κ_q (Metric.diam C) :=
  (abs_norm_sub_norm_le (lam (t + 1)) (lam t)).trans
    (norm_lam_sub_le hC hC_compact hσ hκ_g hκ_q htraj hdiff_g hlip_g hg_bd hΘ_bd)

/-- Two-sided one-step bound on the dual multiplier norm `‖lam (t + 1)‖` of an OPMM trajectory. -/
theorem norm_lam_step_bounds {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_g κ_q ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_g : ∀ i : Fin p, DifferentiableAt ℝ (g i) (x t))
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hΘ_bd : ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    ‖lam t‖ - σ * beta0 p ν_g κ_g κ_q (Metric.diam C) ≤ ‖lam (t + 1)‖ ∧
      ‖lam (t + 1)‖ ≤ ‖lam t‖ + σ * beta0 p ν_g κ_g κ_q (Metric.diam C) := by
  have h := abs_le.mp
    (abs_norm_lam_sub_le hC hC_compact hσ hκ_g hκ_q htraj hdiff_g hlip_g hg_bd hΘ_bd)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma norm_lam_sq_step_le {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {σ α κ_f κ_q ν_g : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)} {l : ℕ}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hα : 0 < α)
    (hκ_f : 0 ≤ κ_f) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : DifferentiableAt ℝ (f l) (x l))
    (hlip_f : ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C)
    (hpsd : (Θ₀ l).PosSemidef)
    (hq : ∀ i : Fin p, quadApprox (g i) (Θ l i) (x l) xHat ≤ g i xHat)
    (hΘ₀_bd : ‖Θ₀ l‖ ≤ κ_q)
    (hconv : ConvexOn ℝ C (fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l))) :
    (1 / (2 * σ)) * (‖lam (l + 1)‖ ^ 2 - ‖lam l‖ ^ 2) ≤
      κ_f * Metric.diam C + (1 / 2) * κ_q * Metric.diam C ^ 2 +
        ⟪lam l, constraintVec g xHat⟫_ℝ + (σ / 2) * ν_g ^ 2 +
        (α / 2) * (‖xHat - x l‖ ^ 2 - ‖xHat - x (l + 1)‖ ^ 2) := by
  have hstep_l := ((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).2.2 l
  have hmin_eq : opmmSubproblemObj (f l) g (Θ₀ l) (Θ l) σ α (x l) (lam l) =
      fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l) + (α / 2) * ‖y - x l‖ ^ 2 :=
    funext fun y ↦ opmmSubproblemObj_def _ _ _ _ _ _ _ _ y
  have hprox := prox_isMinOn_ineq hC hconv hα.le (htraj.mem_C (l + 1))
    (hmin_eq ▸ hstep_l.2.1) hxHat
  rw [augLagrangian_def, augLagrangian_def, ← hstep_l.2.2, quadApprox_def, quadApprox_def] at hprox
  have hq_pos : ‖posPartVec (lam l + σ • quadApproxVec g (Θ l) (x l) xHat)‖ ≤
      ‖lam l + σ • constraintVec g xHat‖ := by
    have hcoord : ∀ i : Fin p,
        (lam l + σ • quadApproxVec g (Θ l) (x l) xHat) i ≤
          (lam l + σ • constraintVec g xHat) i := by
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quadApproxVec_apply,
        constraintVec_apply]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq i) hσ.le)
    exact (norm_posPartVec_le_norm_posPartVec_of_le hcoord).trans (norm_posPartVec_le _)
  have hpen_le :
      (1 / (2 * σ)) * ‖posPartVec (lam l + σ • quadApproxVec g (Θ l) (x l) xHat)‖ ^ 2 ≤
        (1 / (2 * σ)) * ‖lam l‖ ^ 2 + ⟪lam l, constraintVec g xHat⟫_ℝ +
          (σ / 2) * ‖constraintVec g xHat‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq_pos 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / (2 * σ))
    rwa [div_two_mul_norm_add_smul_sq hσ] at hmul
  have hg_sq : (σ / 2) * ‖constraintVec g xHat‖ ^ 2 ≤ (σ / 2) * ν_g ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg_bd xHat hxHat) 2)
      (by positivity)
  have hpsd_nn : 0 ≤ ⟪(Θ₀ l).toEuclideanLin (x (l + 1) - x l), x (l + 1) - x l⟫_ℝ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hpsd (x (l + 1) - x l)
  have hprox_nn : 0 ≤ (α / 2) * ‖x (l + 1) - x l‖ ^ 2 := by positivity
  have hinner_diff :
      ⟪gradient (f l) (x l), xHat - x l⟫_ℝ - ⟪gradient (f l) (x l), x (l + 1) - x l⟫_ℝ =
        ⟪gradient (f l) (x l), xHat - x (l + 1)⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hd1 : ‖xHat - x (l + 1)‖ ≤ Metric.diam C :=
    norm_sub_le_diam_of_isCompact hC_compact hxHat (htraj.mem_C (l + 1))
  have hd2 : ‖xHat - x l‖ ≤ Metric.diam C :=
    norm_sub_le_diam_of_isCompact hC_compact hxHat (htraj.mem_C l)
  have hgrad_le : ⟪gradient (f l) (x l), xHat - x (l + 1)⟫_ℝ ≤ κ_f * Metric.diam C := by
    have h1 := abs_inner_grad_sub_le_of_lipschitzOn hC (htraj.mem_C l) hxHat
      (htraj.mem_C (l + 1)) hdiff_f.hasGradientAt hlip_f
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hd1 hκ_f))
  have hquad_le : ⟪(Θ₀ l).toEuclideanLin (xHat - x l), xHat - x l⟫_ℝ ≤
      κ_q * Metric.diam C ^ 2 := by
    have h1 := abs_inner_toEuclideanLin_le (Θ₀ l) (xHat - x l) (xHat - x l)
    have h2 : ‖Θ₀ l‖ * ‖xHat - x l‖ * ‖xHat - x l‖ = ‖Θ₀ l‖ * ‖xHat - x l‖ ^ 2 := by ring
    rw [h2] at h1
    have h3 : ‖Θ₀ l‖ * ‖xHat - x l‖ ^ 2 ≤ κ_q * ‖xHat - x l‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hΘ₀_bd (sq_nonneg _)
    have h4 : κ_q * ‖xHat - x l‖ ^ 2 ≤ κ_q * Metric.diam C ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd2 2) hκ_q
    exact (le_abs_self _).trans (h1.trans (h3.trans h4))
  linarith

/-- Multi-step negative drift of the dual multiplier norm for an OPMM trajectory: whenever
`‖lam t‖ ≥ vartheta p ε₀ ν_g κ_f κ_g κ_q (Metric.diam C) σ α s`, the `s`-step change satisfies
`‖lam (t + s)‖ - ‖lam t‖ ≤ -(s : ℝ) * (σ * ε₀ / 2)`. -/
theorem norm_lam_drift_le {n p t s : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {σ α ε₀ κ_f κ_g κ_q ν_g : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hα : 0 < α) (hε₀ : 0 < ε₀)
    (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hs : 0 < s)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ l ∈ Finset.Ico t (t + s), DifferentiableAt ℝ (f l) (x l))
    (hdiff_g : ∀ l ∈ Finset.Ico t (t + s), ∀ i : Fin p, DifferentiableAt ℝ (g i) (x l))
    (hlip_f : ∀ l ∈ Finset.Ico t (t + s), ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀)
    (hpsd : ∀ l ∈ Finset.Ico t (t + s), (Θ₀ l).PosSemidef)
    (hq : ∀ l ∈ Finset.Ico t (t + s), ∀ i : Fin p,
      quadApprox (g i) (Θ l i) (x l) xHat ≤ g i xHat)
    (hΘ₀_bd : ∀ l ∈ Finset.Ico t (t + s), ‖Θ₀ l‖ ≤ κ_q)
    (hΘ_bd : ∀ l ∈ Finset.Ico t (t + s), ∀ i : Fin p, ‖Θ l i‖ ≤ κ_q)
    (hconv : ∀ l ∈ Finset.Ico t (t + s),
      ConvexOn ℝ C (fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l)))
    (hge : vartheta p ε₀ ν_g κ_f κ_g κ_q (Metric.diam C) σ α s ≤ ‖lam t‖) :
    ‖lam (t + s)‖ - ‖lam t‖ ≤ -(s : ℝ) * (σ * ε₀ / 2) := by
  set D₀ : ℝ := Metric.diam C
  set B : ℝ := beta0 p ν_g κ_g κ_q D₀
  set θ : ℝ := vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s
  have hν_g : 0 ≤ ν_g := (norm_nonneg _).trans (hg_bd xHat hxHat)
  have hD₀ : 0 ≤ D₀ := (norm_nonneg (xHat - x t)).trans
    (norm_sub_le_diam_of_isCompact hC_compact hxHat (htraj.mem_C t))
  have hstep_lam : ∀ k < s, ‖lam (t + k)‖ - σ * B ≤ ‖lam (t + k + 1)‖ := by
    intro k hk
    have hmem : t + k ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact (norm_lam_step_bounds hC hC_compact hσ hκ_g hκ_q htraj
      (hdiff_g (t + k) hmem) hlip_g hg_bd (hΘ_bd (t + k) hmem)).1
  have hlam_lower := norm_lam_add_ge_of_step hstep_lam
  have hterm : ∀ k ∈ Finset.range s,
      (1 / (2 * σ)) * (‖lam (t + (k + 1))‖ ^ 2 - ‖lam (t + k)‖ ^ 2) ≤
        (κ_f * D₀ + (1 / 2) * κ_q * D₀ ^ 2) + (σ / 2) * ν_g ^ 2 +
          (-ε₀ * (‖lam t‖ - σ * B * (k : ℝ))) +
          (α / 2) * (‖xHat - x (t + k)‖ ^ 2 - ‖xHat - x (t + (k + 1))‖ ^ 2) := by
    intro k hk_mem
    have hk : k < s := Finset.mem_range.mp hk_mem
    have hmem : t + k ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h8 := norm_lam_sq_step_le hC hC_compact hσ hα hκ_f hκ_q htraj
      (hdiff_f (t + k) hmem) (hlip_f (t + k) hmem) hg_bd hxHat (hpsd (t + k) hmem)
      (hq (t + k) hmem) (hΘ₀_bd (t + k) hmem) (hconv (t + k) hmem)
    rw [Nat.add_assoc] at h8
    have hlinq : ⟪lam (t + k), constraintVec g xHat⟫_ℝ ≤ -ε₀ * ‖lam (t + k)‖ :=
      inner_constraintVec_le_neg_mul_norm (htraj.lam_nonneg (t + k)) hε₀.le hslater
    have hlow := hlam_lower k (Nat.le_of_lt hk)
    have hneg_le : -ε₀ * ‖lam (t + k)‖ ≤ -ε₀ * (‖lam t‖ - σ * B * (k : ℝ)) := by nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele_lam :
      ∑ k ∈ Finset.range s, (‖lam (t + (k + 1))‖ ^ 2 - ‖lam (t + k)‖ ^ 2) =
        ‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2 := by
    simpa [Nat.add_zero] using Finset.sum_range_sub (fun k ↦ ‖lam (t + k)‖ ^ 2) s
  have htele_prox :
      ∑ k ∈ Finset.range s, (‖xHat - x (t + k)‖ ^ 2 - ‖xHat - x (t + (k + 1))‖ ^ 2) ≤ D₀ ^ 2 := by
    have h1 := Finset.sum_range_sub (fun k ↦ ‖xHat - x (t + k)‖ ^ 2) s
    have h2 : ∑ k ∈ Finset.range s, (‖xHat - x (t + k)‖ ^ 2 - ‖xHat - x (t + (k + 1))‖ ^ 2) =
        -(∑ k ∈ Finset.range s, (‖xHat - x (t + (k + 1))‖ ^ 2 - ‖xHat - x (t + k)‖ ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2, h1, Nat.add_zero]
    have hd_t : ‖xHat - x t‖ ≤ D₀ :=
      norm_sub_le_diam_of_isCompact hC_compact hxHat (htraj.mem_C t)
    have hsq_t : ‖xHat - x t‖ ^ 2 ≤ D₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_t 2
    linarith [sq_nonneg ‖xHat - x (t + s)‖]
  have hsum_linear :
      ∑ k ∈ Finset.range s, (-ε₀ * (‖lam t‖ - σ * B * (k : ℝ))) =
        ε₀ * σ * B * ((s : ℝ) * ((s : ℝ) - 1) / 2) - ε₀ * (s : ℝ) * ‖lam t‖ := by
    have hsplit : ∀ k ∈ Finset.range s,
        -ε₀ * (‖lam t‖ - σ * B * (k : ℝ)) = -ε₀ * ‖lam t‖ + (ε₀ * σ * B) * (k : ℝ) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast]
    ring
  have hhalf_le :
      (1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
        (κ_f * D₀ + (1 / 2) * κ_q * D₀ ^ 2) * (s : ℝ) + (σ / 2) * ν_g ^ 2 * (s : ℝ) +
          (α / 2) * D₀ ^ 2 + ε₀ * σ * B * ((s : ℝ) * ((s : ℝ) - 1) / 2) -
          ε₀ * (s : ℝ) * ‖lam t‖ := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htele_lam, hsum_linear,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hprox_scaled := mul_le_mul_of_nonneg_left htele_prox (by positivity : (0 : ℝ) ≤ α / 2)
    linarith
  have hmul2σ := mul_le_mul_of_nonneg_left hhalf_le (by positivity : (0 : ℝ) ≤ 2 * σ)
  have hcancel : (2 * σ) * ((1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2)) =
      ‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2 := by
    field_simp [hσ.ne']
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have halg :
      ‖lam t‖ ^ 2 + (2 * σ) *
          ((κ_f * D₀ + (1 / 2) * κ_q * D₀ ^ 2) * (s : ℝ) + (σ / 2) * ν_g ^ 2 * (s : ℝ) +
            (α / 2) * D₀ ^ 2 + ε₀ * σ * B * ((s : ℝ) * ((s : ℝ) - 1) / 2) -
            ε₀ * (s : ℝ) * ‖lam t‖) =
        (‖lam t‖ - ε₀ * σ * (s : ℝ) / 2) ^ 2 - (3 * ε₀ ^ 2 * σ ^ 2 * (s : ℝ) ^ 2) / 4 +
          ε₀ * σ * (s : ℝ) * (θ - ‖lam t‖) := by
    have hθ_eq : θ = ε₀ * σ * (s : ℝ) / 2 + B * σ * ((s : ℝ) - 1) + α * D₀ ^ 2 / (ε₀ * (s : ℝ)) +
        (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀ + σ * ν_g ^ 2 / ε₀ := vartheta_def ..
    rw [hθ_eq]
    field_simp [hε₀.ne', hs_pos.ne']
    ring
  have hsq_le : ‖lam (t + s)‖ ^ 2 ≤ (‖lam t‖ - ε₀ * σ * (s : ℝ) / 2) ^ 2 := by
    have hterm1 : 0 ≤ (3 * ε₀ ^ 2 * σ ^ 2 * (s : ℝ) ^ 2) / 4 := by positivity
    have hterm2 : ε₀ * σ * (s : ℝ) * (θ - ‖lam t‖) ≤ 0 := by
      have hpos : 0 ≤ ε₀ * σ * (s : ℝ) := by positivity
      nlinarith
    linarith
  have hrhs_nn : 0 ≤ ‖lam t‖ - ε₀ * σ * (s : ℝ) / 2 := by
    have hθ_ge := half_eps0_sigma_mul_le_vartheta p hσ hα hε₀ hκ_f hκ_g hκ_q hν_g hD₀ hs
    linarith
  have hnorm_le : ‖lam (t + s)‖ ≤ ‖lam t‖ - ε₀ * σ * (s : ℝ) / 2 :=
    (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_le
  linarith

/-- Uniform upper bound on the dual multiplier norms along an OPMM trajectory: for every round
`t : ℕ` and positive integer horizon `s`,
`‖lam t‖ ≤ psi p ε₀ ν_g κ_f κ_g κ_q (Metric.diam C) σ α s`. -/
theorem norm_lam_le_psi {n p s : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {σ α ε₀ κ_f κ_g κ_q ν_g : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hp : 0 < p) (hC : Convex ℝ C) (hC_compact : IsCompact C) (hσ : 0 < σ) (hα : 0 < α)
    (hε₀ : 0 < ε₀) (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hs : 0 < s)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ l : ℕ, DifferentiableAt ℝ (f l) (x l))
    (hdiff_g : ∀ l : ℕ, ∀ i : Fin p, DifferentiableAt ℝ (g i) (x l))
    (hlip_f : ∀ l : ℕ, ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀)
    (hpsd : ∀ l : ℕ, (Θ₀ l).PosSemidef)
    (hq : ∀ l : ℕ, ∀ i : Fin p, quadApprox (g i) (Θ l i) (x l) xHat ≤ g i xHat)
    (hΘ₀_bd : ∀ l : ℕ, ‖Θ₀ l‖ ≤ κ_q)
    (hΘ_bd : ∀ l : ℕ, ∀ i : Fin p, ‖Θ l i‖ ≤ κ_q)
    (hconv : ∀ l : ℕ,
      ConvexOn ℝ C (fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l)))
    (t : ℕ) :
    ‖lam t‖ ≤ psi p ε₀ ν_g κ_f κ_g κ_q (Metric.diam C) σ α s := by
  set D₀ : ℝ := Metric.diam C
  set B : ℝ := beta0 p ν_g κ_g κ_q D₀
  set θ : ℝ := vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s
  set δ_max : ℝ := σ * B
  set ζ : ℝ := σ * ε₀ / 2
  have hD₀ : 0 ≤ D₀ := (norm_nonneg (xHat - xHat)).trans
    (norm_sub_le_diam_of_isCompact hC_compact hxHat hxHat)
  have hε₀_le_νg : ε₀ ≤ ν_g := eps0_le_nu_g hp hxHat hg_bd hε₀.le hslater
  have hν_g : 0 < ν_g := lt_of_lt_of_le hε₀ hε₀_le_νg
  have hνg_le_B : ν_g ≤ B := nu_g_le_beta0 hκ_g hκ_q hD₀
  have hB_pos : 0 < B := lt_of_lt_of_le hν_g hνg_le_B
  have hZ0 : ‖lam 0‖ = 0 := by
    rw [((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).1, norm_zero]
  have hθ_nn : 0 ≤ θ := by
    have h1 := half_eps0_sigma_mul_le_vartheta p hσ hα hε₀ hκ_f hκ_g hκ_q hν_g.le hD₀ hs
    have h2 : 0 ≤ ε₀ * σ * (s : ℝ) / 2 := by positivity
    linarith
  have hδ_pos : 0 < δ_max := mul_pos hσ hB_pos
  have hζ_pos : 0 < ζ := by positivity
  have hζ_le : ζ ≤ δ_max := by
    have h1 : ε₀ / 2 ≤ B := by linarith
    dsimp [ζ, δ_max]
    nlinarith
  have hstep : ∀ k : ℕ, |‖lam (k + 1)‖ - ‖lam k‖| ≤ δ_max := fun k ↦
    abs_norm_lam_sub_le hC hC_compact hσ hκ_g hκ_q htraj (hdiff_g k) hlip_g hg_bd (hΘ_bd k)
  have hdrift : ∀ k : ℕ, θ ≤ ‖lam k‖ → ‖lam (k + s)‖ - ‖lam k‖ ≤ -(s : ℝ) * ζ := fun k hge ↦
    norm_lam_drift_le hC hC_compact hσ hα hε₀ hκ_f hκ_g hκ_q hs htraj
      (fun l _ ↦ hdiff_f l) (fun l _ ↦ hdiff_g l) (fun l _ ↦ hlip_f l) hlip_g hg_bd hxHat hslater
      (fun l _ ↦ hpsd l) (fun l _ ↦ hq l) (fun l _ ↦ hΘ₀_bd l) (fun l _ ↦ hΘ_bd l)
      (fun l _ ↦ hconv l) hge
  have hbound := drift_seq_le (Z := fun k ↦ ‖lam k‖) hZ0 hs hθ_nn hδ_pos hζ_pos hζ_le hstep hdrift t
  have hrhs_eq :
      θ + (s : ℝ) * δ_max +
          (s : ℝ) * (4 * δ_max ^ 2 / ζ) * Real.log (8 * δ_max ^ 2 / ζ ^ 2) =
        psi p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s := by
    rw [psi_def]
    have hlog_arg : 8 * δ_max ^ 2 / ζ ^ 2 = 32 * B ^ 2 / ε₀ ^ 2 := by
      dsimp [δ_max, ζ]
      field_simp [hσ.ne', hε₀.ne']
      ring
    have hcoef : (s : ℝ) * (4 * δ_max ^ 2 / ζ) = 8 * B ^ 2 / ε₀ * σ * (s : ℝ) := by
      dsimp [δ_max, ζ]
      field_simp [hσ.ne', hε₀.ne']
      ring
    rw [hlog_arg, hcoef]
    dsimp [δ_max, θ]
    ring
  linarith

end

end Papers.arxiv_2204_10986
