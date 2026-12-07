module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v2), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_10154.FourierRepresentation
public import Papers.arxiv_2209_10154.RadialIntegrals

/-!
# Asymptotic Profiles in the Subcritical and Critical Cases (`0 < μ ≤ 2`)

This module establishes the large-time `L²` asymptotic profile approximations for the wave equation
with critical logarithmic damping `u_tt - Δu + μ log(I + (-Δ)^{1/2}) u_t = 0` in the oscillatory
regime `0 < μ ≤ 2`:

1. `nuOscProfile`: the oscillatory spectral leading profile for `0 < μ ≤ 2`, matching
   `(odeSol1 μ ‖ξ‖ t : ℂ) * P₁`.
2. `chiProfile`: the simplified constant-frequency asymptotic profile for `0 < μ < 2` with
   dispersion frequency `√(4 - μ²) / 2`, together with the mean-value remainder estimate
   `norm_nuOscProfile_sub_chiProfile_le`, Lemma 2.3 (`lemma23_subcritical_profile_error`), and
   **Theorem 1.1** (`theorem_1_1_subcritical_profile`).
3. `nuCritProfile`: the critical-damping oscillatory profile for `μ = 2` and **Theorem 1.5**
   (`theorem_1_5_critical_profile`), together with the high-frequency decay bounds needed in
   `OptimalDecay.lean`.

## Main declarations

- `Papers.arxiv_2209_10154.pow_mul_exp_neg_le_of_nonneg`,
  `Papers.arxiv_2209_10154.rpow_mul_exp_neg_le_rpow`,
  `Papers.arxiv_2209_10154.log_one_add_le_ratio_mul_of_le`,
  `Papers.arxiv_2209_10154.one_sub_ratio_sq_mul_sq_le_two_sub_log_sq`,
  `Papers.arxiv_2209_10154.integrable_of_closedBall_union_exterior`,
  `Papers.arxiv_2209_10154.integral_univ_eq_closedBall_add_exterior`,
  `Papers.arxiv_2209_10154.integrableOn_and_setIntegral_le_combo`,
  `Papers.arxiv_2209_10154.integrableOn_and_setIntegral_le_mul`,
  `Papers.arxiv_2209_10154.radial_one_add_rpow_ball_and_ext`.
- `Papers.arxiv_2209_10154.nuOscProfile`, `Papers.arxiv_2209_10154.nuOscProfile_def`,
  `Papers.arxiv_2209_10154.nuOscProfile_eq_odeSol1`.
- `Papers.arxiv_2209_10154.chiProfile`, `Papers.arxiv_2209_10154.chiProfile_def`,
  `Papers.arxiv_2209_10154.memLp_chiProfile`,
  `Papers.arxiv_2209_10154.norm_nuOscProfile_sub_chiProfile_le`,
  `Papers.arxiv_2209_10154.lemma23_subcritical_profile_error`,
  `Papers.arxiv_2209_10154.theorem_1_1_subcritical_profile`.
- `Papers.arxiv_2209_10154.nuCritProfile`, `Papers.arxiv_2209_10154.nuCritProfile_def`,
  `Papers.arxiv_2209_10154.nuCritProfile_eq_nuOscProfile`,
  `Papers.arxiv_2209_10154.memLp_nuCritProfile`,
  `Papers.arxiv_2209_10154.theorem_1_5_critical_profile`.

## Source correspondence

From `arXiv:2209.10154v2` (`main.tex`):
- Section 2: `nuOscProfile`, `chiProfile`,
  `norm_nuOscProfile_sub_chiProfile_le`, `lemma23_subcritical_profile_error`.
- Section 1 & Section 2.1 (`\label{theorem-2}`, Theorem 1.1): `theorem_1_1_subcritical_profile`.
- Section 1 & Section 2.2 (`\label{theorem-ike-1}`, Theorem 1.5): `nuCritProfile`,
  `theorem_1_5_critical_profile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal Real BesselPotentialSpace

/-! ### Exponential-vs-polynomial decay helpers and logarithm tail bounds -/

/-- For `m : ℕ` and `α > 0`, `t ^ m * Real.exp (-α * t) ≤ m ! / α ^ m` for all `t ≥ 0`. -/
theorem pow_mul_exp_neg_le_of_nonneg (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    t ^ m * Real.exp (-α * t) ≤ (m.factorial : ℝ) / α ^ m := by
  have hpoly : (α * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (α * t) :=
    Real.pow_div_factorial_le_exp (α * t) (mul_nonneg hα.le ht) m
  have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos (pow_pos hα m)]
  have hmul : (α * t) ^ m ≤ (m.factorial : ℝ) * Real.exp (α * t) := by
    rw [mul_comm (m.factorial : ℝ)]; rwa [div_le_iff₀ hfac_pos] at hpoly
  calc
    t ^ m * α ^ m = (α * t) ^ m := by rw [mul_pow]; ring
    _ ≤ (m.factorial : ℝ) * Real.exp (α * t) := hmul

/-- For `k ≥ 0`, `p ≥ 0`, and `α > 0`, `(t ^ k * Real.exp (-α * t)) ≤ C * t ^ (-p)` for `t ≥ 1`. -/
theorem rpow_mul_exp_neg_le_rpow {k p α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ), t ^ k * Real.exp (-α * t) ≤ C * t ^ (-p) := by
  let m : ℕ := Nat.ceil (max (k + p) 0) + 1
  have hm_ge : k + p ≤ m := by
    have h1 : k + p ≤ max (k + p) 0 := le_max_left _ _
    have h2 : max (k + p) 0 ≤ (Nat.ceil (max (k + p) 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max (k + p) 0) : ℝ) ≤ m := by simp [m]
    linarith
  let C : ℝ := (m.factorial : ℝ) / α ^ m
  have hC : 0 < C := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hα m)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpow := pow_mul_exp_neg_le_of_nonneg m hα ht0.le
  have hkp : t ^ (k + p) ≤ t ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hm_ge
  rw [← Real.rpow_natCast t m] at hpow
  have h1 : t ^ (k + p) * Real.exp (-α * t) ≤ C :=
    (mul_le_mul_of_nonneg_right hkp (Real.exp_pos _).le).trans hpow
  have hmul : t ^ k * Real.exp (-α * t) = (t ^ (k + p) * Real.exp (-α * t)) * t ^ (-p) := by
    rw [mul_assoc, mul_comm (Real.exp (-α * t)) (t ^ (-p)), ← mul_assoc, ← Real.rpow_add ht0]
    congr 2; ring
  rw [hmul]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)

/-- On `Set.Ici η` (`η > 0`), `Real.log (1 + r) ≤ (Real.log (1 + η) / η) * r`,
with ratio in `(0, 1)`. -/
theorem log_one_add_le_ratio_mul_of_le {η r : ℝ} (hη : 0 < η) (hr : η ≤ r) :
    Real.log (1 + r) ≤ (Real.log (1 + η) / η) * r ∧
      0 < Real.log (1 + η) / η ∧ Real.log (1 + η) / η < 1 := by
  let q : ℝ := Real.log (1 + η) / η
  have hq_pos : 0 < q := div_pos (Real.log_pos (by linarith)) hη
  have hq_lt1 : q < 1 := (div_lt_one hη).mpr (log_one_add_lt_self hη)
  have hinv_lt_q : (1 + η)⁻¹ < q := by
    have hneg : Real.log (1 + η)⁻¹ < (1 + η)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith)) (by
        intro h
        have h1 : (1 + η)⁻¹ * (1 + η) = 1 := inv_mul_cancel₀ (by linarith)
        rw [h, one_mul] at h1; linarith)
    rw [Real.log_inv] at hneg
    have hdiv : η / (1 + η) < Real.log (1 + η) := by
      have : -((1 + η)⁻¹ - 1) = η / (1 + η) := by field_simp; ring
      linarith
    rw [div_lt_iff₀ (by linarith)] at hdiv; dsimp only [q]
    rw [lt_div_iff₀ hη, inv_mul_eq_div, div_lt_iff₀ (by linarith)]; linarith
  let g : ℝ → ℝ := fun x ↦ q * x - Real.log (1 + x)
  have hd : ∀ x ∈ Set.Ici η, HasDerivAt g (q - (1 + x)⁻¹) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    exact (((hasDerivAt_id x).const_mul q).sub hlog).congr_deriv (by rw [one_div]; ring)
  have hmono : MonotoneOn g (Set.Ici η) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici η)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ by
        have hxη : η ≤ x := interior_subset hx
        have hinv_le : (1 + x)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        linarith
  have hg_η : g η = 0 := by dsimp only [g, q]; rw [div_mul_cancel₀ _ hη.ne', sub_self]
  have h0 : 0 ≤ g r := hg_η ▸ hmono (mem_Ici.mpr le_rfl) hr hr
  exact ⟨by dsimp only [g] at h0; linarith, hq_pos, hq_lt1⟩

/-- Uniform spectral lower bound on `r ^ 2 - (Real.log (1 + r)) ^ 2` for `r ≥ η > 0`. -/
theorem one_sub_ratio_sq_mul_sq_le_two_sub_log_sq {η r : ℝ} (hη : 0 < η) (hr : η ≤ r) :
    let q := Real.log (1 + η) / η
    0 < 1 - q ^ 2 ∧ (1 - q ^ 2) * r ^ 2 ≤ r ^ 2 - (Real.log (1 + r)) ^ 2 := by
  obtain ⟨hlog_le, hq_pos, hq_lt1⟩ := log_one_add_le_ratio_mul_of_le hη hr
  set q := Real.log (1 + η) / η
  have h1q : 0 < 1 - q ^ 2 := by nlinarith
  have hr0 : 0 ≤ r := hη.le.trans hr
  have hlog0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (1 + r)) ^ 2 ≤ (q * r) ^ 2 := pow_le_pow_left₀ hlog0 hlog_le 2
  refine ⟨h1q, ?_⟩; nlinarith [sq_nonneg r]

/-! ### Oscillatory and Critical Profile Definitions -/

/-- Oscillatory leading Fourier-space profile for `0 < μ ≤ 2`:
`ν_osc(μ, t, P₁, ξ) = (1 + r)^{-tμ/2} * (2 / (r √(4 - (μ log(1+r)/r)²))) * sin(r √(...) t / 2) * P₁`
for `r = ‖ξ‖ > 0`, and `t * P₁` at `ξ = 0`. -/
def nuOscProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  let r := ‖ξ‖
  if r = 0 then (t : ℂ) * P₁
  else
    let ω := r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2) / 2
    (((1 + r) ^ (-(t * μ / 2)) * (Real.sin (ω * t) / ω) : ℝ) : ℂ) * P₁

theorem nuOscProfile_def {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    nuOscProfile μ t P₁ ξ = if ‖ξ‖ = 0 then (t : ℂ) * P₁ else
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (Real.sin (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2 * t) /
          (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2)) : ℝ) : ℂ) * P₁ := by
  rfl

/-- Off-origin formula for `nuOscProfile μ t P₁ ξ` when `0 < ‖ξ‖`. -/
theorem nuOscProfile_eq_of_pos {n : ℕ} (μ t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 0 < ‖ξ‖) :
    nuOscProfile μ t P₁ ξ =
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
        Real.sin (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2 * t) : ℝ) : ℂ) *
        P₁ := by
  rw [nuOscProfile_def]; simp only [hξ.ne', ite_false]; congr 1; congr 1
  set S := ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)
  have hinv : (S / 2)⁻¹ = 2 / S := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]; ring
  rw [div_eq_mul_inv _ (S / 2), hinv]; ring

/-- For `0 ≤ μ ≤ 2`, `nuOscProfile μ t P₁ ξ` equals `(odeSol1 μ ‖ξ‖ t : ℂ) * P₁` everywhere. -/
theorem nuOscProfile_eq_odeSol1 {n : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) (t : ℝ) (P₁ : ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    nuOscProfile μ t P₁ ξ = (odeSol1 μ ‖ξ‖ t : ℂ) * P₁ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [nuOscProfile_def]; simp [← h0, odeSol1_def]
  · rw [nuOscProfile_eq_of_pos μ t P₁ hpos]
    have hosc : μ * Real.log (1 + ‖ξ‖) < 2 * ‖ξ‖ := by
      linarith [mu_log_sub_two_mul_neg_of_le_two hμ2 hpos]
    rw [odeSol1_eq_osc hμ0 hpos hosc]

/-- Simplified oscillatory profile for `0 < μ < 2`:
`χ(t, ξ) = (1 + r)^{-tμ/2} * (2 / (r √(4 - (μ log(1+r)/r)²))) * sin(r √(4 - μ²) t / 2) * P₁`
for `r = ‖ξ‖ > 0`, and `t * P₁` at `ξ = 0`. -/
def chiProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  let r := ‖ξ‖
  if r = 0 then (t : ℂ) * P₁
  else
    (((1 + r) ^ (-(t * μ / 2)) *
      (2 / (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2))) *
      Real.sin (r * Real.sqrt (4 - μ ^ 2) / 2 * t) : ℝ) : ℂ) * P₁

theorem chiProfile_def {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    chiProfile μ t P₁ ξ = if ‖ξ‖ = 0 then (t : ℂ) * P₁ else
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
        Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) : ℝ) : ℂ) * P₁ := by
  rfl

/-- Off-origin formula for `chiProfile μ t P₁ ξ` when `0 < ‖ξ‖`. -/
theorem chiProfile_eq_of_pos {n : ℕ} (μ t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 0 < ‖ξ‖) :
    chiProfile μ t P₁ ξ =
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
        Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) : ℝ) : ℂ) * P₁ := by
  rw [chiProfile_def]; simp [hξ.ne']

/-- Critical-damping asymptotic profile for `μ = 2`:
`ν_crit(t, ξ) = (1 + r)^{-t} * (1 / √(r² - log²(1+r))) * sin(t √(r² - log²(1+r))) * P₁`
for `r = ‖ξ‖ > 0`, and `t * P₁` at `ξ = 0`. -/
def nuCritProfile {n : ℕ} (t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  let r := ‖ξ‖
  if r = 0 then (t : ℂ) * P₁
  else
    (((1 + r) ^ (-t) *
      (1 / Real.sqrt (r ^ 2 - (Real.log (1 + r)) ^ 2)) *
      Real.sin (t * Real.sqrt (r ^ 2 - (Real.log (1 + r)) ^ 2)) : ℝ) : ℂ) * P₁

theorem nuCritProfile_def {n : ℕ} (t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    nuCritProfile t P₁ ξ = if ‖ξ‖ = 0 then (t : ℂ) * P₁ else
      (((1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
        Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) : ℝ) : ℂ) * P₁ := by
  rfl

/-- Off-origin formula for `nuCritProfile t P₁ ξ` when `0 < ‖ξ‖`. -/
theorem nuCritProfile_eq_of_pos {n : ℕ} (t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 0 < ‖ξ‖) :
    nuCritProfile t P₁ ξ =
      (((1 + ‖ξ‖) ^ (-t) *
        (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
        Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) : ℝ) : ℂ) * P₁ := by
  rw [nuCritProfile_def]; simp [hξ.ne']

/-- Everywhere on `ℝⁿ`, `nuCritProfile t P₁ ξ = nuOscProfile 2 t P₁ ξ`. -/
theorem nuCritProfile_eq_nuOscProfile {n : ℕ} (t : ℝ) (P₁ : ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    nuCritProfile t P₁ ξ = nuOscProfile 2 t P₁ ξ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [nuCritProfile_def, nuOscProfile_def]; simp [h0.symm]
  · rw [nuCritProfile_eq_of_pos t P₁ hpos, nuOscProfile_eq_of_pos 2 t P₁ hpos]
    congr 1; congr 1
    have hpow : -(t * 2 / 2) = -t := by ring
    have hsqrt : ‖ξ‖ * Real.sqrt (4 - (2 * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) =
        2 * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := by
      have hsub : 4 - (2 * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 =
          4 * (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) / ‖ξ‖ ^ 2 := by
        field_simp; ring
      rw [hsub, Real.sqrt_div (mul_nonneg (by norm_num) (two_sub_log_sq_pos hpos).le),
        Real.sqrt_sq hpos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq zero_le_two]
      field_simp
    have hdiv : 2 / (‖ξ‖ * Real.sqrt (4 - (2 * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) =
        1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := by
      rw [hsqrt]
      have hsp := (Real.sqrt_pos.mpr (two_sub_log_sq_pos hpos)).ne'
      field_simp
    have harg : ‖ξ‖ * Real.sqrt (4 - (2 * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2 * t =
        t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := by
      rw [hsqrt]; ring
    rw [hpow, hdiv, harg]

/-! ### Measurability, Pointwise Bounds, and `L²` Membership -/

/-- Measurability of `nuOscProfile μ t P₁`. -/
theorem measurable_nuOscProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) :
    Measurable (nuOscProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hm_norm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖) :=
    continuous_norm.measurable
  have hlog : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + ‖ξ‖)) :=
    Real.measurable_log.comp (measurable_const.add hm_norm)
  have hω : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2) :=
    (hm_norm.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (((measurable_const.mul hlog).div hm_norm).pow_const 2)))).div_const 2
  have hrpow : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖) ^ (-(t * μ / 2))) :=
    (measurable_const.add hm_norm).pow_const _
  have hbranch : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (Real.sin ((‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2) * t) /
          (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) / 2)) : ℝ) : ℂ) * P₁) :=
    (Complex.continuous_ofReal.measurable.comp
      (hrpow.mul ((Real.measurable_sin.comp (hω.mul_const t)).div hω))).mul_const P₁
  refine Measurable.ite (measurableSet_eq_fun hm_norm measurable_const) measurable_const hbranch

/-- Measurability of `chiProfile μ t P₁`. -/
theorem measurable_chiProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) :
    Measurable (chiProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hm_norm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖) :=
    continuous_norm.measurable
  have hlog : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + ‖ξ‖)) :=
    Real.measurable_log.comp (measurable_const.add hm_norm)
  have hden : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) :=
    hm_norm.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (((measurable_const.mul hlog).div hm_norm).pow_const 2)))
  have hbranch : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
        Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) : ℝ) : ℂ) * P₁) :=
    (Complex.continuous_ofReal.measurable.comp
      ((((measurable_const.add hm_norm).pow_const _).mul (measurable_const.div hden)).mul
        (Real.measurable_sin.comp
          (((hm_norm.mul measurable_const).div_const 2).mul_const t)))).mul_const P₁
  refine Measurable.ite (measurableSet_eq_fun hm_norm measurable_const) measurable_const hbranch

/-- Measurability of `nuCritProfile t P₁`. -/
theorem measurable_nuCritProfile {n : ℕ} (t : ℝ) (P₁ : ℂ) :
    Measurable (nuCritProfile t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hfn : (nuCritProfile t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) = nuOscProfile 2 t P₁ :=
    funext (nuCritProfile_eq_nuOscProfile t P₁)
  rw [hfn]
  exact measurable_nuOscProfile 2 t P₁

private lemma subcritical_radicand_ge {μ r : ℝ} (hμ0 : 0 ≤ μ) (hr : 0 < r) :
    4 - μ ^ 2 ≤ 4 - (μ * Real.log (1 + r) / r) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hdiv_le : Real.log (1 + r) / r ≤ 1 := (div_le_one hr).mpr (log_one_add_le_self hr.le)
  have hmu_le : μ * Real.log (1 + r) / r ≤ μ := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hμ0 hdiv_le
  have hmu_nn : 0 ≤ μ * Real.log (1 + r) / r := div_nonneg (mul_nonneg hμ0 hlog_nn) hr.le
  have hsq : (μ * Real.log (1 + r) / r) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hmu_nn hmu_le 2
  linarith

/-- Global pointwise norm bound on `chiProfile`: for `0 ≤ μ < 2` and `0 ≤ t`,
`‖chiProfile μ t P₁ ξ‖ ≤ t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖`. -/
theorem norm_chiProfile_le {n : ℕ} {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ < 2) (ht : 0 ≤ t)
    (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖chiProfile μ t P₁ ξ‖ ≤ t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [chiProfile_def]; simp [← h0, abs_of_nonneg ht]
  · rw [chiProfile_eq_of_pos μ t P₁ hpos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : 0 < 4 - μ ^ 2 := by nlinarith
    have hrad : 4 - μ ^ 2 ≤ 4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 :=
      subcritical_radicand_ge hμ0 hpos
    have hsqrt_le : Real.sqrt (4 - μ ^ 2) ≤ Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) :=
      Real.sqrt_le_sqrt hrad
    have hsin_le : |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤
        ‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t := by
      have harg_nn : 0 ≤ ‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t := by positivity
      exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg harg_nn)
    have hden_pos : 0 < ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) :=
      mul_pos hpos (Real.sqrt_pos.mpr (lt_of_lt_of_le h4 hrad))
    have hpow_nn : 0 ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) := Real.rpow_nonneg (by positivity) _
    have hratio : 2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
        |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤ t := by
      calc
        2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
            |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤
            2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
              (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) :=
          mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ ≤ 2 / (‖ξ‖ * Real.sqrt (4 - μ ^ 2)) * (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_left zero_le_two (mul_pos hpos (Real.sqrt_pos.mpr h4))
            (mul_le_mul_of_nonneg_left hsqrt_le hpos.le)
        _ = t := by
          have hne : (Real.sqrt (4 - μ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr h4).ne'
          field_simp
    have h_abs : |(1 + ‖ξ‖) ^ (-(t * μ / 2)) *
        (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
        Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤ t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hpow_nn,
        abs_of_nonneg (div_nonneg zero_le_two hden_pos.le), mul_assoc]
      calc
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) *
            (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
              |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)|) ≤
            (1 + ‖ξ‖) ^ (-(t * μ / 2)) * t := mul_le_mul_of_nonneg_left hratio hpow_nn
        _ = t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := mul_comm _ _
    exact mul_le_mul_of_nonneg_right h_abs (norm_nonneg P₁)

/-- High-frequency pointwise bound on `chiProfile`: for `0 ≤ μ < 2` and `η ≤ ‖ξ‖` (`η > 0`),
`‖chiProfile μ t P₁ ξ‖ ≤ (2 / (η * √(4 - μ²))) * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖`. -/
theorem norm_chiProfile_highFreq_le {n : ℕ} {μ η : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ < 2) (hη : 0 < η)
    (t : ℝ) (P₁ : ℂ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : η ≤ ‖ξ‖) :
    ‖chiProfile μ t P₁ ξ‖ ≤
      (2 / (η * Real.sqrt (4 - μ ^ 2))) * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖ := by
  have hpos : 0 < ‖ξ‖ := hη.trans_le hξ
  rw [chiProfile_eq_of_pos μ t P₁ hpos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4 : 0 < 4 - μ ^ 2 := by nlinarith
  have hrad : 4 - μ ^ 2 ≤ 4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 :=
    subcritical_radicand_ge hμ0 hpos
  have hden_ge : η * Real.sqrt (4 - μ ^ 2) ≤
      ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) :=
    mul_le_mul hξ (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) hpos.le
  have hdiv_le : 2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) ≤
      2 / (η * Real.sqrt (4 - μ ^ 2)) :=
    div_le_div_of_nonneg_left zero_le_two (mul_pos hη (Real.sqrt_pos.mpr h4)) hden_ge
  have hpow_nn : 0 ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) := Real.rpow_nonneg (by positivity) _
  have h_abs : |(1 + ‖ξ‖) ^ (-(t * μ / 2)) *
      (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
      Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤
      (2 / (η * Real.sqrt (4 - μ ^ 2))) * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hpow_nn,
      abs_of_nonneg (div_nonneg zero_le_two (lt_of_lt_of_le (by positivity) hden_ge).le)]
    calc
      (1 + ‖ξ‖) ^ (-(t * μ / 2)) *
          (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
          |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| ≤
          (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (2 / (η * Real.sqrt (4 - μ ^ 2))) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hpow_nn) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by positivity)
      _ = (2 / (η * Real.sqrt (4 - μ ^ 2))) * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by ring
  exact mul_le_mul_of_nonneg_right h_abs (norm_nonneg P₁)

/-- High-frequency pointwise bound on `nuCritProfile`: for `η > 0` and `η ≤ ‖ξ‖`,
`‖nuCritProfile t P₁ ξ‖ ≤ (η * √(1 - (log(1+η)/η)²))⁻¹ * (1 + ‖ξ‖) ^ (-t) * ‖P₁‖`. -/
theorem norm_nuCritProfile_highFreq_le {n : ℕ} {η : ℝ} (hη : 0 < η) (t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : η ≤ ‖ξ‖) :
    let q := Real.log (1 + η) / η
    ‖nuCritProfile t P₁ ξ‖ ≤
      (1 / (η * Real.sqrt (1 - q ^ 2))) * (1 + ‖ξ‖) ^ (-t) * ‖P₁‖ := by
  have hpos : 0 < ‖ξ‖ := hη.trans_le hξ
  obtain ⟨h1q, hlow⟩ := one_sub_ratio_sq_mul_sq_le_two_sub_log_sq hη hξ
  set q := Real.log (1 + η) / η
  have hsqrt_le : η * Real.sqrt (1 - q ^ 2) ≤ Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := by
    have h1 : (η * Real.sqrt (1 - q ^ 2)) ^ 2 ≤ ‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2 := by
      have hsq_eta : η ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hη.le hξ 2
      have : (η * Real.sqrt (1 - q ^ 2)) ^ 2 = (1 - q ^ 2) * η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1q.le]; ring
      nlinarith
    exact (Real.le_sqrt_of_sq_le h1)
  have hden_pos : 0 < η * Real.sqrt (1 - q ^ 2) := mul_pos hη (Real.sqrt_pos.mpr h1q)
  rw [nuCritProfile_eq_of_pos t P₁ hpos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpow_nn : 0 ≤ (1 + ‖ξ‖) ^ (-t) := Real.rpow_nonneg (by positivity) _
  have hdiv_le : 1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) ≤
      1 / (η * Real.sqrt (1 - q ^ 2)) :=
    div_le_div_of_nonneg_left zero_le_one hden_pos hsqrt_le
  have h_abs : |(1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
      Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))| ≤
      (1 / (η * Real.sqrt (1 - q ^ 2))) * (1 + ‖ξ‖) ^ (-t) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hpow_nn,
      abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
    calc
      (1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
          |Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))| ≤
          (1 + ‖ξ‖) ^ (-t) * (1 / (η * Real.sqrt (1 - q ^ 2))) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hpow_nn) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by positivity)
      _ = (1 / (η * Real.sqrt (1 - q ^ 2))) * (1 + ‖ξ‖) ^ (-t) := by ring
  exact mul_le_mul_of_nonneg_right h_abs (norm_nonneg P₁)

private lemma integrableOn_rpow_norm_sq_exterior {n : ℕ} (hn : 1 ≤ n) {a δ : ℝ} (hδ : 0 < δ)
    (ha : (n : ℝ) < a) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖) ^ (-a)) {ξ | δ ≤ ‖ξ‖} := by
  rw [integrableOn_radial_exterior_iff hn (fun r ↦ (1 + r) ^ (-a)) hδ.le]
  let K := max (1 : ℝ) (δ ^ (n - 1 : ℝ))
  have hdom : IntegrableOn (fun r : ℝ ↦ K * (1 + r) ^ (-a + (n - 1 : ℝ))) (Set.Ici δ) := by
    have hlt : -a + (n - 1 : ℝ) < -1 := by linarith
    have h := (integrableOn_add_rpow_Ioi_of_lt hlt (c := δ) (m := 1) (by linarith)).const_mul K
    have hIoi : IntegrableOn (fun r : ℝ ↦ K * (1 + r) ^ (-a + (n - 1 : ℝ))) (Set.Ioi δ) :=
      IntegrableOn.congr_fun h (fun r _ ↦ by simp [add_comm]) measurableSet_Ioi
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (n - 1) * (1 + r) ^ (-a)) (Set.Ici δ) :=
    (continuousOn_id.pow _).mul
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).rpow_const fun r hr ↦ by
        dsimp; exact Or.inl (by linarith [mem_Ici.mp hr]))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r (hr : δ ≤ r)
  have h1r : 0 < 1 + r := by linarith
  have hr0 : 0 ≤ r := hδ.le.trans hr
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (Real.rpow_nonneg h1r.le _))]
  have hpow : r ^ (n - 1) ≤ (1 + r) ^ ((n : ℝ) - 1) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [← hsub, Real.rpow_natCast]
    exact pow_le_pow_left₀ hr0 (by linarith) _
  calc
    r ^ (n - 1) * (1 + r) ^ (-a) ≤ (1 + r) ^ (n - 1 : ℝ) * (1 + r) ^ (-a) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg h1r.le _)
    _ ≤ K * ((1 + r) ^ (n - 1 : ℝ) * (1 + r) ^ (-a)) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    _ = K * (1 + r) ^ (-a + (n - 1 : ℝ)) := by
      rw [← Real.rpow_add h1r, add_comm (n - 1 : ℝ) (-a)]

/-- Union integrability on `ℝⁿ` from integrability on `closedBall 0 δ` and `{ξ | δ ≤ ‖ξ‖}`. -/
theorem integrable_of_closedBall_union_exterior {n : ℕ} {δ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hball : IntegrableOn f (Metric.closedBall 0 δ))
    (hext : IntegrableOn f {ξ | δ ≤ ‖ξ‖}) :
    Integrable f volume := by
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.closedBall 0 δ ∪ {ξ | δ ≤ ‖ξ‖} := by
    ext ξ; simp only [mem_univ, mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, true_iff]
    exact le_total ‖ξ‖ δ
  rw [← integrableOn_univ, hcov]
  exact hball.union hext

/-- Splitting a global integral on `ℝⁿ` into `closedBall 0 δ` and `{ξ | δ ≤ ‖ξ‖}`. -/
theorem integral_univ_eq_closedBall_add_exterior {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume) :
    ∫ ξ, f ξ =
      (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ, f ξ) +
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ ≤ ‖ξ‖}, f ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  let B := Metric.closedBall (0 : E) δ
  let Ext := {ξ : E | δ ≤ ‖ξ‖}
  have hcov : (Set.univ : Set E) = B ∪ Ext := by
    ext ξ
    simp only [mem_univ, mem_union, B, Ext, mem_closedBall_zero_iff, mem_ofPred_eq, true_iff]
    exact le_total ‖ξ‖ δ
  have hmeas_ext : MeasurableSet Ext :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hdisj : AEDisjoint volume B Ext := by
    rw [AEDisjoint]
    have hsub : B ∩ Ext ⊆ Metric.sphere (0 : E) δ := by
      intro ξ hξ
      rw [mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq] at hξ
      exact mem_sphere_zero_iff_norm.mpr (le_antisymm hξ.1 hξ.2)
    exact measure_mono_null hsub (sphere_volume_zero hn δ)
  rw [← setIntegral_univ, hcov]
  exact setIntegral_union₀ hdisj hmeas_ext.nullMeasurableSet hf.integrableOn hf.integrableOn

private lemma memLp_of_closedBall_and_exterior_bound {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (C₁ C₂ a : ℝ) (ha : (n : ℝ) < a)
    (hball : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f ξ‖ ≤ C₁)
    (hext : ∀ ξ : EuclideanSpace ℝ (Fin n), 1 ≤ ‖ξ‖ → ‖f ξ‖ ^ 2 ≤ C₂ * (1 + ‖ξ‖) ^ (-a)) :
    MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hint_ball : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖f ξ‖ ^ 2)
      (Metric.closedBall 0 1) := by
    refine (integrableOn_const (C := (max C₁ 0) ^ 2)
      (hs := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |>.measure_lt_top.ne)).mono'
      ((hf_meas.norm.pow 2).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hball ξ hξ).trans (le_max_left _ _)) 2
  have hint_ext : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖f ξ‖ ^ 2) {ξ | 1 ≤ ‖ξ‖} := by
    refine ((integrableOn_rpow_norm_sq_exterior hn one_pos ha).const_mul C₂).mono'
      ((hf_meas.norm.pow 2).restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const continuous_norm.measurable)]
      with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hext ξ hξ
  exact (memLp_two_iff_integrable_sq_norm hf_meas).mpr
    (integrable_of_closedBall_union_exterior hint_ball hint_ext)

/-- For `1 ≤ n`, `0 < μ < 2`, and `n < μ * t`, `chiProfile μ t P₁` belongs to `L²(ℝⁿ; ℂ)`. -/
theorem memLp_chiProfile {n : ℕ} (hn : 1 ≤ n) {μ t : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (ht : (n : ℝ) < μ * t) (P₁ : ℂ) :
    MemLp (chiProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := by
  have ht0 : 0 ≤ t := by
    have : 0 < μ * t := lt_of_le_of_lt (Nat.cast_nonneg n) ht
    exact (mul_pos_iff_of_pos_left hμ0).mp this |>.le
  refine memLp_of_closedBall_and_exterior_bound hn
    (measurable_chiProfile μ t P₁).aestronglyMeasurable (t * ‖P₁‖) (t ^ 2 * ‖P₁‖ ^ 2)
    (μ * t) ht (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
  · refine (norm_chiProfile_le hμ0.le hμ2 ht0 P₁ ξ).trans ?_
    have hpow : (1 + ‖ξ‖) ^ (-(t * μ / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) (by nlinarith)
    calc
      t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖ ≤ t * 1 * ‖P₁‖ := by gcongr
      _ = t * ‖P₁‖ := by ring
  · have hpt := norm_chiProfile_le hμ0.le hμ2 ht0 P₁ ξ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have hrpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-(μ * t)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, hrpow]; ring

/-- For `1 ≤ n` and `n < 2 * t`, `nuCritProfile t P₁` belongs to `L²(ℝⁿ; ℂ)`. -/
theorem memLp_nuCritProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : (n : ℝ) < 2 * t) (P₁ : ℂ) :
    MemLp (nuCritProfile t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := by
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let q := Real.log (1 + 1) / (1 : ℝ)
  refine memLp_of_closedBall_and_exterior_bound hn
    (measurable_nuCritProfile t P₁).aestronglyMeasurable (t * ‖P₁‖)
    ((1 / (1 * Real.sqrt (1 - q ^ 2))) ^ 2 * ‖P₁‖ ^ 2) (2 * t) ht
    (fun ξ _ ↦ ?_) (fun ξ hξ ↦ ?_)
  · rw [nuCritProfile_eq_nuOscProfile, nuOscProfile_eq_odeSol1 zero_le_two le_rfl, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_odeSol1_le zero_le_two (norm_nonneg ξ) ht0)
      (norm_nonneg _)
  · have hpt := norm_nuCritProfile_highFreq_le one_pos t P₁ hξ
    dsimp only at hpt
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have hrpow : ((1 + ‖ξ‖) ^ (-t)) ^ 2 = (1 + ‖ξ‖) ^ (-(2 * t)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, hrpow]; ring

/-! ### Mean Value Remainder Bound and Subcritical Profile Error -/

/-- Explicit remainder bound between `nuOscProfile` and `chiProfile` for `0 < μ < 2` and `0 ≤ t`:
`‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ≤ (μ²/(2(4-μ²))) * t * ‖ξ‖ * (1+‖ξ‖)^{-tμ/2} * ‖P₁‖`.
-/
theorem norm_nuOscProfile_sub_chiProfile_le {n : ℕ} {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ < 2)
    (ht : 0 ≤ t) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ≤
      (μ ^ 2 / (2 * (4 - μ ^ 2))) * t * ‖ξ‖ * (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ‖P₁‖ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [nuOscProfile_def, chiProfile_def]; simp [← h0]
  · rw [nuOscProfile_eq_of_pos μ t P₁ hpos, chiProfile_eq_of_pos μ t P₁ hpos, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set r := ‖ξ‖
    set s := μ * Real.log (1 + r) / r
    set A := Real.sqrt (4 - s ^ 2)
    set B := Real.sqrt (4 - μ ^ 2)
    have h4μ : 0 < 4 - μ ^ 2 := by nlinarith
    have hrad : 4 - μ ^ 2 ≤ 4 - s ^ 2 := subcritical_radicand_ge hμ0 hpos
    have hA_ge_B : B ≤ A := Real.sqrt_le_sqrt hrad
    have hB_pos : 0 < B := Real.sqrt_pos.mpr h4μ
    have hA_pos : 0 < A := lt_of_lt_of_le hB_pos hA_ge_B
    have hA_sq : A ^ 2 = 4 - s ^ 2 := Real.sq_sqrt (h4μ.le.trans hrad)
    have hB_sq : B ^ 2 = 4 - μ ^ 2 := Real.sq_sqrt h4μ.le
    have hdiff_sin : |Real.sin (r * A / 2 * t) - Real.sin (r * B / 2 * t)| ≤
        (r * t / 2) * (A - B) := by
      have h1 := Real.abs_sin_sub_sin_le (r * A / 2 * t) (r * B / 2 * t)
      have h2 : r * A / 2 * t - r * B / 2 * t = (r * t / 2) * (A - B) := by ring
      have hr2 : |r * t / 2| = r * t / 2 := abs_of_nonneg (by positivity)
      have hAB : |A - B| = A - B := abs_of_nonneg (sub_nonneg.mpr hA_ge_B)
      rw [h2, abs_mul, hr2, hAB] at h1
      exact h1
    have hrat_AB : A - B = (μ ^ 2 * (1 - (Real.log (1 + r) / r) ^ 2)) / (A + B) := by
      rw [eq_div_iff (add_pos hA_pos hB_pos).ne']
      have hsq_diff : (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      rw [hsq_diff, hA_sq, hB_sq]
      dsimp only [s]; ring
    have hlog_bd : 1 - (Real.log (1 + r) / r) ^ 2 ≤ r := one_sub_log_one_add_div_sq_le hpos
    have hlog_nn : 0 ≤ 1 - (Real.log (1 + r) / r) ^ 2 := one_sub_log_one_add_div_sq_nonneg hpos
    have hden_ge : 2 * (4 - μ ^ 2) ≤ A * (A + B) := by
      calc
        2 * (4 - μ ^ 2) = B * (B + B) := by rw [← hB_sq]; ring
        _ ≤ A * (A + B) := mul_le_mul hA_ge_B (add_le_add hA_ge_B le_rfl) (by positivity) hA_pos.le
    have hpow_nn : 0 ≤ (1 + r) ^ (-(t * μ / 2)) := Real.rpow_nonneg (by positivity) _
    have hscalar : |(1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) * Real.sin (r * A / 2 * t) -
        (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) * Real.sin (r * B / 2 * t)| ≤
        (μ ^ 2 / (2 * (4 - μ ^ 2))) * t * r * (1 + r) ^ (-(t * μ / 2)) := by
      have hfac : (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) * Real.sin (r * A / 2 * t) -
          (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) * Real.sin (r * B / 2 * t) =
          (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) *
            (Real.sin (r * A / 2 * t) - Real.sin (r * B / 2 * t)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hpow_nn,
        abs_of_nonneg (div_nonneg zero_le_two (mul_pos hpos hA_pos).le)]
      calc
        (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) *
            |Real.sin (r * A / 2 * t) - Real.sin (r * B / 2 * t)| ≤
            (1 + r) ^ (-(t * μ / 2)) * (2 / (r * A)) * ((r * t / 2) * (A - B)) :=
          mul_le_mul_of_nonneg_left hdiff_sin (by positivity)
        _ = (μ ^ 2 * (1 - (Real.log (1 + r) / r) ^ 2)) / (A * (A + B)) *
            t * (1 + r) ^ (-(t * μ / 2)) := by
          rw [hrat_AB]; field_simp
        _ ≤ (μ ^ 2 * r) / (2 * (4 - μ ^ 2)) * t * (1 + r) ^ (-(t * μ / 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht) hpow_nn
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_bd (sq_nonneg μ))
            (by positivity) hden_ge
        _ = (μ ^ 2 / (2 * (4 - μ ^ 2))) * t * r * (1 + r) ^ (-(t * μ / 2)) := by ring
    exact mul_le_mul_of_nonneg_right hscalar (norm_nonneg P₁)

private lemma three_sq_add_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- Low- and high-frequency radial `L¹(ℝⁿ)` bounds for `(1 + ‖ξ‖)^(-μ t) * ‖ξ‖^p`
split at radius `δ > 0`. -/
theorem radial_one_add_rpow_ball_and_ext {n : ℕ} (hn : 1 ≤ n) {μ p δ : ℝ} (hμ : 0 < μ)
    (hδ : 0 < δ) (hp : -1 < p) :
    ∃ C_low > 0, ∃ C_high > 0, ∃ α > 0, ∃ t_ext > 0,
      (∀ t > 0, IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ p) (Metric.closedBall 0 δ) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
          (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ p ≤ C_low * t ^ (-(p + n))) ∧
      (∀ t ≥ t_ext, IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ p) {ξ | δ ≤ ‖ξ‖} ∧
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ ≤ ‖ξ‖},
          (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ p ≤ C_high * Real.exp (-α * t)) := by
  have hp1 : -1 < p + (n - 1 : ℕ) := by
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨C₁, hC₁, hlow⟩ := lemma1_lowFreq_integral_upper hp1 hδ hμ
  obtain ⟨C₂, hC₂, α, hα, t_ext, ht_ext, hhigh⟩ :=
    lemma2_highFreq_integral_upper (p := p + (n - 1 : ℕ)) hδ hμ
  have hS : 0 < surfaceArea n := surfaceArea_pos hn
  have hrpow_eq : ∀ t r : ℝ, 0 < r →
      r ^ (n - 1) * ((1 + r) ^ (-μ * t) * r ^ p) = (1 + r) ^ (-μ * t) * r ^ (p + (n - 1 : ℕ)) :=
    fun t r hr ↦ by rw [← Real.rpow_natCast r (n - 1), Real.rpow_add hr]; ring
  refine ⟨surfaceArea n * C₁, mul_pos hS hC₁, surfaceArea n * C₂, mul_pos hS hC₂, α, hα,
    t_ext, ht_ext, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hint1, hle1⟩ := hlow t ht
    have hint : IntegrableOn
        (fun r ↦ r ^ (n - 1) * ((1 + r) ^ (-μ * t) * r ^ p)) (Set.Ioc 0 δ) :=
      hint1.congr_fun (fun r hr ↦ (hrpow_eq t r hr.1).symm) measurableSet_Ioc
    refine ⟨(integrableOn_radial_closedBall_iff hn _ δ).mpr hint, ?_⟩
    rw [integral_radial_closedBall_eq hn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) hδ.le,
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hrpow_eq t r hr.1]
    have hpn : p + ((n - 1 : ℕ) : ℝ) + 1 = p + (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    exact (mul_le_mul_of_nonneg_left hle1 hS.le).trans_eq (by rw [hpn]; ring)
  · obtain ⟨hint2, hle2⟩ := hhigh t ht
    have hint : IntegrableOn
        (fun r ↦ r ^ (n - 1) * ((1 + r) ^ (-μ * t) * r ^ p)) (Set.Ici δ) :=
      hint2.congr_fun (fun r hr ↦ (hrpow_eq t r (hδ.trans_le (mem_Ici.mp hr))).symm)
        measurableSet_Ici
    refine ⟨(integrableOn_radial_exterior_iff hn _ hδ.le).mpr hint, ?_⟩
    rw [integral_radial_exterior_eq hn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) hδ.le,
      setIntegral_congr_fun measurableSet_Ici fun r hr ↦
        hrpow_eq t r (hδ.trans_le (mem_Ici.mp hr))]
    exact (mul_le_mul_of_nonneg_left hle2 hS.le).trans_eq (by ring)

/-- Setwise `IntegrableOn` and integral upper bound from a two-term a.e. domination on `S`. -/
theorem integrableOn_and_setIntegral_le_combo {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g f₂ f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_nn : ∀ ξ, 0 ≤ g ξ) {A B M₂ M₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpt : ∀ᵐ ξ ∂(volume.restrict S : Measure (EuclideanSpace ℝ (Fin n))),
      g ξ ≤ A * f₂ ξ + B * f₀ ξ)
    (hf₂_int : IntegrableOn f₂ S) (hf₂_le : ∫ ξ in S, f₂ ξ ≤ M₂)
    (hf₀_int : IntegrableOn f₀ S) (hf₀_le : ∫ ξ in S, f₀ ξ ≤ M₀) :
    IntegrableOn g S ∧ ∫ ξ in S, g ξ ≤ A * M₂ + B * M₀ := by
  have hdom : IntegrableOn (fun ξ ↦ A * f₂ ξ + B * f₀ ξ) S :=
    (hf₂_int.const_mul A).add (hf₀_int.const_mul B)
  have hg_int : IntegrableOn g S := by
    refine hdom.mono' hg_meas.restrict ?_
    filter_upwards [hpt] with ξ hξ
    rw [Real.norm_of_nonneg (hg_nn ξ)]
    exact hξ
  refine ⟨hg_int, ?_⟩
  have hmono : ∫ ξ in S, g ξ ≤ ∫ ξ in S, A * f₂ ξ + B * f₀ ξ := by
    simpa only [Pi.add_apply] using integral_mono_ae hg_int hdom hpt
  have hadd : ∫ ξ in S, A * f₂ ξ + B * f₀ ξ =
      A * (∫ ξ in S, f₂ ξ) + B * (∫ ξ in S, f₀ ξ) := by
    rw [integral_add (hf₂_int.const_mul A) (hf₀_int.const_mul B),
      integral_const_mul, integral_const_mul]
  rw [hadd] at hmono
  exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hf₂_le hA)
    (mul_le_mul_of_nonneg_left hf₀_le hB))

/-- Setwise `IntegrableOn` and integral upper bound from a single-term a.e. domination on `S`. -/
theorem integrableOn_and_setIntegral_le_mul {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g f : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_nn : ∀ ξ, 0 ≤ g ξ) {A M : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ᵐ ξ ∂(volume.restrict S : Measure (EuclideanSpace ℝ (Fin n))), g ξ ≤ A * f ξ)
    (hf_int : IntegrableOn f S) (hf_le : ∫ ξ in S, f ξ ≤ M) :
    IntegrableOn g S ∧ ∫ ξ in S, g ξ ≤ A * M := by
  have hdom : IntegrableOn (fun ξ ↦ A * f ξ) S := hf_int.const_mul A
  have hg_int : IntegrableOn g S := by
    refine hdom.mono' hg_meas.restrict ?_
    filter_upwards [hpt] with ξ hξ
    rw [Real.norm_of_nonneg (hg_nn ξ)]
    exact hξ
  refine ⟨hg_int, ?_⟩
  have hmono := integral_mono_ae hg_int hdom hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hf_le hA)

private lemma osc_radicand_pos {μ r : ℝ} (hμ0 : 0 ≤ μ) (hr : 0 < r)
    (hosc : μ * Real.log (1 + r) < 2 * r) :
    0 < 4 - (μ * Real.log (1 + r) / r) ^ 2 := by
  have hnn : 0 ≤ μ * Real.log (1 + r) := mul_nonneg hμ0 (Real.log_nonneg (by linarith))
  have hlt : μ * Real.log (1 + r) / r < 2 := (div_lt_iff₀ hr).mpr hosc
  have hdiv_nn : 0 ≤ μ * Real.log (1 + r) / r := div_nonneg hnn hr.le
  nlinarith

private lemma quad_coeff_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : c * a + d * c * b ≤ (1 + d) * (a + b) * c := by
  have hnn : 0 ≤ (d * a + b) * c := mul_nonneg (add_nonneg (mul_nonneg hd ha) hb) hc
  have hid : (1 + d) * (a + b) * c - (c * a + d * c * b) = (d * a + b) * c := by ring
  linarith

private lemma norm_wave_sub_nuOsc_ae_le {n : ℕ} (hn : 1 ≤ n) {μ t : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2)
    (ht : 0 ≤ t)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hu₀_int : Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hu₁_int : Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume) :
    (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
    let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
    let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
          nuOscProfile μ t P₁ ξ‖ ≤
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (t * ‖ξ‖ * D₁ + (1 + μ / 2 * t * ‖ξ‖) * D₀)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let P₁ := dataMass (u₁ : E → ℂ)
  let D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  let D₁ := weightedL1Norm (u₁ : E → ℂ)
  have hu₁_L1 : Integrable (u₁ : E → ℂ) volume :=
    integrable_of_integrable_weightedL1 (Lp.aestronglyMeasurable u₁) hu₁_int
  have hne0_ae : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    rw [ae_iff]
    have hsub : {ξ : E | ¬ ξ ≠ 0} ⊆ Metric.sphere (0 : E) 0 := by
      intro ξ hξ
      simp only [Set.mem_ofPred_eq, not_not] at hξ
      simp [hξ]
    exact measure_mono_null hsub (sphere_volume_zero hn 0)
  filter_upwards [angularFourier_h1ToLp_waveSol hμ0.le ht u₀ u₁,
    coeFn_angularFourier_of_integrable hu₀_int,
    coeFn_angularFourier_of_integrable hu₁_L1, hne0_ae] with ξ hw hw₀ hw₁ hξne
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξne
  have hosc : μ * Real.log (1 + ‖ξ‖) < 2 * ‖ξ‖ := by
    linarith [mu_log_sub_two_mul_neg_of_le_two hμ2 hξpos]
  have hlog_nn : 0 ≤ Real.log (1 + ‖ξ‖) := Real.log_nonneg (by linarith)
  have h4 : 0 < 4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 :=
    osc_radicand_pos hμ0.le hξpos hosc
  set S := ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)
  have hS_pos : 0 < S := mul_pos hξpos (Real.sqrt_pos.mpr h4)
  rw [hw, nuOscProfile_eq_odeSol1 hμ0.le hμ2, hw₁,
    angularFourierIntegral_eq_dataMass_add hu₁_L1 ξ, hw₀]
  have hsplit : (odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ +
      (odeSol1 μ ‖ξ‖ t : ℂ) * (P₁ + (cosRemainder (u₁ : E → ℂ) ξ -
        Complex.I * sinRemainder (u₁ : E → ℂ) ξ)) - (odeSol1 μ ‖ξ‖ t : ℂ) * P₁ =
      (odeSol1 μ ‖ξ‖ t : ℂ) * (cosRemainder (u₁ : E → ℂ) ξ -
        Complex.I * sinRemainder (u₁ : E → ℂ) ξ) +
      (odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ := by ring
  rw [hsplit]
  have hsol1_bd : |odeSol1 μ ‖ξ‖ t| ≤ t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by
    rw [odeSol1_eq_osc hμ0.le hξpos hosc]
    have hrew : (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (2 / S) * Real.sin (S / 2 * t) =
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) * t * (Real.sin (S / 2 * t) / (S / 2 * t)) := by
      rcases ht.eq_or_lt with rfl | _
      · simp
      · field_simp
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg ht]
    calc
      (1 + ‖ξ‖) ^ (-(t * μ / 2)) * t * |Real.sin (S / 2 * t) / (S / 2 * t)| ≤
          (1 + ‖ξ‖) ^ (-(t * μ / 2)) * t * 1 :=
        mul_le_mul_of_nonneg_left (abs_sin_div_le_one _) (by positivity)
      _ = t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by ring
  have hsol0_bd : |odeSol0 μ ‖ξ‖ t| ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (1 + μ / 2 * t * ‖ξ‖) := by
    rw [odeSol0_eq_osc hμ0.le hξpos hosc]
    have hterm : μ * Real.log (1 + ‖ξ‖) / S * Real.sin (S / 2 * t) =
        (μ / 2 * t * Real.log (1 + ‖ξ‖)) * (Real.sin (S / 2 * t) / (S / 2 * t)) := by
      rcases ht.eq_or_lt with rfl | _
      · simp
      · field_simp
    rw [hterm, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : |Real.cos (S / 2 * t) + (μ / 2 * t * Real.log (1 + ‖ξ‖)) *
        (Real.sin (S / 2 * t) / (S / 2 * t))| ≤ 1 + μ / 2 * t * ‖ξ‖ := by
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
      have hcoef_nn : 0 ≤ μ / 2 * t * Real.log (1 + ‖ξ‖) := by positivity
      rw [abs_mul, abs_of_nonneg hcoef_nn]
      calc
        μ / 2 * t * Real.log (1 + ‖ξ‖) * |Real.sin (S / 2 * t) / (S / 2 * t)| ≤
            μ / 2 * t * Real.log (1 + ‖ξ‖) * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_div_le_one _) hcoef_nn
        _ ≤ μ / 2 * t * ‖ξ‖ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (log_one_add_le_self hξpos.le) (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
  have hrem_bd := norm_cosRemainder_sub_I_mul_sinRemainder_le (Lp.aestronglyMeasurable u₁) hu₁_int ξ
  have hw0_bd := norm_angularFourierIntegral_le hu₀_int ξ
  have hnorm_sum := norm_add_le ((odeSol1 μ ‖ξ‖ t : ℂ) * (cosRemainder (u₁ : E → ℂ) ξ -
    Complex.I * sinRemainder (u₁ : E → ℂ) ξ))
    ((odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hnorm_sum
  have hp1 : |odeSol1 μ ‖ξ‖ t| *
      ‖cosRemainder (u₁ : E → ℂ) ξ - Complex.I * sinRemainder (u₁ : E → ℂ) ξ‖ ≤
      (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (t * ‖ξ‖ * D₁) :=
    (mul_le_mul hsol1_bd hrem_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hp2 : |odeSol0 μ ‖ξ‖ t| * ‖angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ‖ ≤
      (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ((1 + μ / 2 * t * ‖ξ‖) * D₀) :=
    (mul_le_mul hsol0_bd hw0_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    ‖(odeSol1 μ ‖ξ‖ t : ℂ) *
          (cosRemainder (u₁ : E → ℂ) ξ - Complex.I * sinRemainder (u₁ : E → ℂ) ξ) +
        (odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ‖ ≤
        |odeSol1 μ ‖ξ‖ t| *
            ‖cosRemainder (u₁ : E → ℂ) ξ - Complex.I * sinRemainder (u₁ : E → ℂ) ξ‖ +
          |odeSol0 μ ‖ξ‖ t| * ‖angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ‖ := hnorm_sum
    _ ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (t * ‖ξ‖ * D₁) +
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) * ((1 + μ / 2 * t * ‖ξ‖) * D₀) := add_le_add hp1 hp2
    _ = (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (t * ‖ξ‖ * D₁ + (1 + μ / 2 * t * ‖ξ‖) * D₀) := by ring

private lemma wave_sub_nuOsc_L2_split {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) :
    ∃ C_low > 0, ∃ C_high > 0, ∃ α > 0, ∃ t₀ > 0, (n : ℝ) < μ * t₀ ∧
      ∀ t ≥ t₀, ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
          (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuOscProfile μ t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuOscProfile μ t P₁ ξ‖ ^ 2 ≤ C_low * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) ∧
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖},
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuOscProfile μ t P₁ ξ‖ ^ 2 ≤
          C_high * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨CL2, hCL2, CH2, hCH2, α₂, hα₂, t₂, _, hlow2, hhigh2⟩ :=
    radial_one_add_rpow_ball_and_ext hn hμ0 one_pos (by norm_num : (-1 : ℝ) < 2)
  obtain ⟨CL0, hCL0, CH0, hCH0, α₀, hα₀, t₀_e, _, hlow0, hhigh0⟩ :=
    radial_one_add_rpow_ball_and_ext hn hμ0 one_pos (by norm_num : (-1 : ℝ) < 0)
  let α := min α₂ α₀
  have hα : 0 < α := lt_min hα₂ hα₀
  let C_low := 6 * max (CL2 * (1 + μ ^ 2 / 4)) CL0
  let C_high := 6 * max (CH2 * (1 + μ ^ 2 / 4)) CH0
  let t₀ := max (max t₂ t₀_e) (max 1 ((n + 1 : ℝ) / μ))
  have hnμt₀ : (n : ℝ) < μ * t₀ := by
    have h1 : (n + 1 : ℝ) / μ ≤ t₀ :=
      (le_max_right (1 : ℝ) ((n + 1 : ℝ) / μ)).trans (le_max_right (max t₂ t₀_e) _)
    have h2 : (n + 1 : ℝ) ≤ μ * t₀ := by rw [mul_comm]; exact (div_le_iff₀ hμ0).mp h1
    linarith
  refine ⟨C_low, by positivity, C_high, by positivity, α, hα, t₀, by positivity, hnμt₀,
    fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := ((le_max_left 1 _).trans (le_max_right _ _)).trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht₂_le : t₂ ≤ t := ((le_max_left t₂ t₀_e).trans (le_max_left _ _)).trans ht
  have ht₀_le : t₀_e ≤ t := ((le_max_right t₂ t₀_e).trans (le_max_left _ _)).trans ht
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  let A : ℝ := 3 * (t ^ 2 * D₁ ^ 2 + (μ / 2) ^ 2 * t ^ 2 * D₀ ^ 2)
  let B : ℝ := 3 * D₀ ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hpt := norm_wave_sub_nuOsc_ae_le hn hμ0 hμ2 htpos.le u₀ u₁ hu₀ hu₁
  have hsq_ae : ∀ᵐ ξ ∂(volume : Measure E),
      ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 ≤
        A * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) +
        B * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
    filter_upwards [hpt] with ξ hξ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    have hpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-μ * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h3 := three_sq_add_le (t * ‖ξ‖ * D₁) D₀ (μ / 2 * t * ‖ξ‖ * D₀)
    calc
      ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 ≤
          ((1 + ‖ξ‖) ^ (-(t * μ / 2)) * (t * ‖ξ‖ * D₁ + (1 + μ / 2 * t * ‖ξ‖) * D₀)) ^ 2 := hsq
      _ = (1 + ‖ξ‖) ^ (-μ * t) * (t * ‖ξ‖ * D₁ + D₀ + μ / 2 * t * ‖ξ‖ * D₀) ^ 2 := by
        rw [mul_pow, hpow]; ring
      _ ≤ (1 + ‖ξ‖) ^ (-μ * t) *
          (3 * ((t * ‖ξ‖ * D₁) ^ 2 + D₀ ^ 2 + (μ / 2 * t * ‖ξ‖ * D₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) _)
      _ = A * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) +
          B * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
        simp only [Real.rpow_two, Real.rpow_zero, A, B]; ring
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).sub
      (measurable_nuOscProfile μ t P₁).aestronglyMeasurable).norm.pow 2
  obtain ⟨hint_low2, hle_low2⟩ := hlow2 t htpos
  obtain ⟨hint_low0, hle_low0⟩ := hlow0 t htpos
  obtain ⟨hint_ext2, hle_ext2⟩ := hhigh2 t ht₂_le
  obtain ⟨hint_ext0, hle_ext0⟩ := hhigh0 t ht₀_le
  obtain ⟨hball_int, hball_le⟩ := integrableOn_and_setIntegral_le_combo hmeas
    (fun _ ↦ sq_nonneg _) hA_nn hB_nn (ae_restrict_of_ae hsq_ae)
    hint_low2 hle_low2 hint_low0 (by simpa only [zero_add] using hle_low0)
  obtain ⟨hext_int, hext_le⟩ := integrableOn_and_setIntegral_le_combo hmeas
    (fun _ ↦ sq_nonneg _) hA_nn hB_nn (ae_restrict_of_ae hsq_ae)
    hint_ext2 hle_ext2 hint_ext0 hle_ext0
  have hA_quad : A ≤ 3 * (1 + μ ^ 2 / 4) * (D₁ ^ 2 + D₀ ^ 2) * t ^ 2 := by
    have hq := quad_coeff_bound (sq_nonneg D₁) (sq_nonneg D₀) (sq_nonneg t)
      (by positivity : 0 ≤ μ ^ 2 / 4)
    have h1 : t ^ 2 * D₁ ^ 2 + (μ / 2) ^ 2 * t ^ 2 * D₀ ^ 2 =
        t ^ 2 * D₁ ^ 2 + μ ^ 2 / 4 * t ^ 2 * D₀ ^ 2 := by ring
    have h2 : A = 3 * (t ^ 2 * D₁ ^ 2 + μ ^ 2 / 4 * t ^ 2 * D₀ ^ 2) := by
      dsimp only [A]; ring
    rw [h2]; linarith
  have hB_le : B ≤ 3 * (D₁ ^ 2 + D₀ ^ 2) := by
    dsimp only [B]; linarith [sq_nonneg D₁]
  refine ⟨integrable_of_closedBall_union_exterior hball_int hext_int, ?_, ?_⟩
  · have ht_pow : t ^ 2 * t ^ (-(2 + (n : ℝ))) = t ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add htpos]
      congr 1; ring
    have hterm1 : A * (CL2 * t ^ (-(2 + (n : ℝ)))) ≤
        3 * (CL2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hA_quad (by positivity : 0 ≤ CL2 * t ^ (-(2 + (n : ℝ))))
      calc
        A * (CL2 * t ^ (-(2 + (n : ℝ)))) ≤
            (3 * (1 + μ ^ 2 / 4) * (D₁ ^ 2 + D₀ ^ 2) * t ^ 2) * (CL2 * t ^ (-(2 + (n : ℝ)))) := h1
        _ = 3 * (CL2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) *
            (t ^ 2 * t ^ (-(2 + (n : ℝ)))) := by ring
        _ = 3 * (CL2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by rw [ht_pow]
    have hterm2 : B * (CL0 * t ^ (-(n : ℝ))) ≤ 3 * CL0 * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
      (mul_le_mul_of_nonneg_right hB_le (by positivity)).trans_eq (by ring)
    have hadd : 3 * (CL2 * (1 + μ ^ 2 / 4)) + 3 * CL0 ≤ C_low := by
      have := le_max_left (CL2 * (1 + μ ^ 2 / 4)) CL0
      have := le_max_right (CL2 * (1 + μ ^ 2 / 4)) CL0
      dsimp only [C_low]; linarith
    have h_nn : 0 ≤ (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by positivity
    calc
      ∫ ξ in Metric.closedBall (0 : E) 1, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 ≤
          A * (CL2 * t ^ (-(2 + (n : ℝ)))) + B * (CL0 * t ^ (-(n : ℝ))) := hball_le
      _ ≤ 3 * (CL2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
          3 * CL0 * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := add_le_add hterm1 hterm2
      _ = (3 * (CL2 * (1 + μ ^ 2 / 4)) + 3 * CL0) * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) := by
        ring
      _ ≤ C_low * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_right hadd h_nn
      _ = C_low * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by ring
  · have hexp2 : Real.exp (-α₂ * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.mpr (by
        have h1 : α ≤ α₂ := min_le_left α₂ α₀
        have := mul_le_mul_of_nonneg_right h1 htpos.le
        linarith)
    have hexp0 : Real.exp (-α₀ * t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.mpr (by
        have h1 : α ≤ α₀ := min_le_right α₂ α₀
        have := mul_le_mul_of_nonneg_right h1 htpos.le
        linarith)
    have ht2_le : t ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left zero_le_one
    have h1_le : (1 : ℝ) ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
    have hA_1t : A ≤ 3 * (1 + μ ^ 2 / 4) * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) :=
      hA_quad.trans (mul_le_mul_of_nonneg_left ht2_le (by positivity))
    have hB_1t : B ≤ 3 * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) :=
      (hB_le.trans_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left h1_le (by positivity))
    have hterm1 : A * (CH2 * Real.exp (-α₂ * t)) ≤
        3 * (CH2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) := by
      have h1 := mul_le_mul hA_1t (mul_le_mul_of_nonneg_left hexp2 hCH2.le)
        (by positivity) (by positivity)
      exact h1.trans_eq (by ring)
    have hterm2 : B * (CH0 * Real.exp (-α₀ * t)) ≤
        3 * CH0 * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) := by
      have h1 := mul_le_mul hB_1t (mul_le_mul_of_nonneg_left hexp0 hCH0.le)
        (by positivity) (by positivity)
      exact h1.trans_eq (by ring)
    have hadd : 3 * (CH2 * (1 + μ ^ 2 / 4)) + 3 * CH0 ≤ C_high := by
      have := le_max_left (CH2 * (1 + μ ^ 2 / 4)) CH0
      have := le_max_right (CH2 * (1 + μ ^ 2 / 4)) CH0
      dsimp only [C_high]; linarith
    have h_nn : 0 ≤ (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) := by positivity
    calc
      ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 ≤
          A * (CH2 * Real.exp (-α₂ * t)) + B * (CH0 * Real.exp (-α₀ * t)) := hext_le
      _ ≤ 3 * (CH2 * (1 + μ ^ 2 / 4)) * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) +
          3 * CH0 * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) := add_le_add hterm1 hterm2
      _ = (3 * (CH2 * (1 + μ ^ 2 / 4)) + 3 * CH0) *
            ((D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t)) := by ring
      _ ≤ C_high * ((D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t)) :=
        mul_le_mul_of_nonneg_right hadd h_nn
      _ = C_high * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-α * t) := by ring

private lemma nuOsc_sub_chi_L2_split {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2) :
    ∃ C_low > 0, ∃ C_high > 0, ∃ α > 0, ∃ t₀ > 0,
      ∀ t ≥ t₀, ∀ P₁ : ℂ,
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤ C_low * ‖P₁‖ ^ 2 * t ^ (-(n : ℝ)) ∧
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖},
          ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
          C_high * ‖P₁‖ ^ 2 * t ^ 2 * Real.exp (-α * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨CL2, hCL2, CH2, hCH2, α, hα, t_ext, _, hlow2, hhigh2⟩ :=
    radial_one_add_rpow_ball_and_ext hn hμ0 one_pos (by norm_num : (-1 : ℝ) < 2)
  let K : ℝ := (μ ^ 2 / (2 * (4 - μ ^ 2))) ^ 2
  have h4μ : 0 < 4 - μ ^ 2 := by nlinarith
  have hK : 0 < K := by positivity
  let t₀ := max 1 t_ext
  refine ⟨K * CL2, mul_pos hK hCL2, K * CH2, mul_pos hK hCH2, α, hα, t₀, by positivity,
    fun t ht P₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 t_ext).trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_ext_le : t_ext ≤ t := (le_max_right 1 t_ext).trans ht
  obtain ⟨hint_low, hle_low⟩ := hlow2 t htpos
  obtain ⟨hint_ext, hle_ext⟩ := hhigh2 t ht_ext_le
  let A : ℝ := K * t ^ 2 * ‖P₁‖ ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hpt : ∀ ξ : E, ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
      A * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) := fun ξ ↦ by
    have h1 := norm_nuOscProfile_sub_chiProfile_le hμ0.le hμ2 htpos.le P₁ ξ
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-μ * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hpow]
    simp only [Real.rpow_two, A, K]; ring
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2) volume :=
    ((measurable_nuOscProfile μ t P₁).sub
      (measurable_chiProfile μ t P₁)).aestronglyMeasurable.norm.pow 2
  obtain ⟨hball_int, hball_le⟩ := integrableOn_and_setIntegral_le_mul hmeas (fun _ ↦ sq_nonneg _)
    hA_nn (Filter.Eventually.of_forall hpt) hint_low hle_low
  obtain ⟨hext_int, hext_le⟩ := integrableOn_and_setIntegral_le_mul hmeas (fun _ ↦ sq_nonneg _)
    hA_nn (Filter.Eventually.of_forall hpt) hint_ext hle_ext
  have ht_pow : t ^ 2 * t ^ (-(2 + (n : ℝ))) = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add htpos]
    congr 1; ring
  refine ⟨integrable_of_closedBall_union_exterior hball_int hext_int, ?_, ?_⟩
  · calc
      ∫ ξ in Metric.closedBall (0 : E) 1, ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
          A * (CL2 * t ^ (-(2 + (n : ℝ)))) := hball_le
      _ = K * CL2 * ‖P₁‖ ^ 2 * (t ^ 2 * t ^ (-(2 + (n : ℝ)))) := by dsimp only [A]; ring
      _ = K * CL2 * ‖P₁‖ ^ 2 * t ^ (-(n : ℝ)) := by rw [ht_pow]
  · exact hext_le.trans_eq (by dsimp only [A]; ring)

private lemma one_add_sq_mul_exp_neg_le_rpow (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ), (1 + t ^ 2) * Real.exp (-α * t) ≤ C * t ^ (-(n : ℝ)) := by
  obtain ⟨C₀, _, h0⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := n) hα
  obtain ⟨C₂, _, h2⟩ := rpow_mul_exp_neg_le_rpow (k := 2) (p := n) hα
  refine ⟨C₀ + C₂, by positivity, fun t ht ↦ ?_⟩
  have ht0 : Real.exp (-α * t) ≤ C₀ * t ^ (-(n : ℝ)) := by simpa using h0 t ht
  have ht2 : t ^ 2 * Real.exp (-α * t) ≤ C₂ * t ^ (-(n : ℝ)) := by simpa using h2 t ht
  calc
    (1 + t ^ 2) * Real.exp (-α * t) = Real.exp (-α * t) + t ^ 2 * Real.exp (-α * t) := by ring
    _ ≤ C₀ * t ^ (-(n : ℝ)) + C₂ * t ^ (-(n : ℝ)) := add_le_add ht0 ht2
    _ = (C₀ + C₂) * t ^ (-(n : ℝ)) := by ring

private lemma l2_profile_norm_sub_le {n : ℕ} {μ t : ℝ} (htpos : 0 < t)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {prof : EuclideanSpace ℝ (Fin n) → ℂ}
    (hprof : MemLp prof 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hsq : ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ - prof ξ‖ ^ 2 ≤
      C₂ * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) ^ 2) * t ^ (-(n : ℝ))) :
    ‖h1ToLp n (waveSol n μ u₀ u₁ t) - (angularFourier n).symm (hprof.toLp _)‖ ≤
      ((2 * π) ^ (-(n : ℝ) / 2) * Real.sqrt C₂) *
        (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) +
          ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  rw [norm_sub_angularFourier_symm_eq]
  have hcongr : ∫ ξ : E, ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ -
        (hprof.toLp prof : E → ℂ) ξ‖ ^ 2 =
      ∫ ξ : E, ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ -
        prof ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hprof.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [hcongr]
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  have hsum_sq : D₁ ^ 2 + D₀ ^ 2 ≤ (D₁ + D₀) ^ 2 := by nlinarith
  have hsqrt_t : Real.sqrt (t ^ (-(n : ℝ))) = t ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htpos.le]
    congr 1; ring
  have h1 : ∫ ξ : E, ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ -
      prof ξ‖ ^ 2 ≤ C₂ * (D₁ + D₀) ^ 2 * t ^ (-(n : ℝ)) :=
    hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq hC₂.le)
      (Real.rpow_nonneg htpos.le _))
  have hsqrt_le : Real.sqrt (∫ ξ : E,
      ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ - prof ξ‖ ^ 2) ≤
      Real.sqrt C₂ * (D₁ + D₀) * t ^ (-(n : ℝ) / 2) := by
    calc
      Real.sqrt (∫ ξ : E, ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ -
          prof ξ‖ ^ 2) ≤
          Real.sqrt (C₂ * (D₁ + D₀) ^ 2 * t ^ (-(n : ℝ))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt C₂ * Real.sqrt ((D₁ + D₀) ^ 2) * Real.sqrt (t ^ (-(n : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt C₂ * (D₁ + D₀) * t ^ (-(n : ℝ) / 2) := by
        rw [Real.sqrt_sq (add_nonneg hD₁ hD₀), hsqrt_t]
  calc
    (2 * π) ^ (-(n : ℝ) / 2) *
        Real.sqrt (∫ ξ : E, ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ) ξ -
          prof ξ‖ ^ 2) ≤
        (2 * π) ^ (-(n : ℝ) / 2) * (Real.sqrt C₂ * (D₁ + D₀) * t ^ (-(n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = ((2 * π) ^ (-(n : ℝ) / 2) * Real.sqrt C₂) * (D₁ + D₀) * t ^ (-(n : ℝ) / 2) := by ring

/-- Subcritical (`0 < μ < 2`, `n ≥ 1`) `L²` Fourier-space profile error estimate: for
`u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, `ŵ(t, ·) - χ(t, ·)` is square-integrable
and `∫ ‖ŵ(t, ξ) - χ(t, ξ)‖² dξ ≤ C (‖P₁‖² + ‖u₁‖_{1,1}² + ‖u₀‖₁²) t^{-n} + C ‖P₁‖² exp(-α t)`
for sufficiently large `t`. -/
theorem lemma23_subcritical_profile_error {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ2 : μ < 2) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            chiProfile μ t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            chiProfile μ t P₁ ξ‖ ^ 2 ≤
          C * (‖P₁‖ ^ 2 + D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
            C * ‖P₁‖ ^ 2 * Real.exp (-α * t)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨CLw, _, CHw, _, αw, hαw, tw, _, _, hw⟩ := wave_sub_nuOsc_L2_split hn hμ0 hμ2.le
  obtain ⟨CLr, _, CHr, _, αr, hαr, tr, _, hr⟩ := nuOsc_sub_chi_L2_split hn hμ0 hμ2
  let α := min αw αr / 2
  have hα : 0 < α := by positivity
  obtain ⟨Cexp_w, _, hpoly_w⟩ := one_add_sq_mul_exp_neg_le_rpow n hαw
  obtain ⟨Cexp_r, _, hexp_r⟩ := rpow_mul_exp_neg_le_rpow (k := 2) (p := 0) hα
  let t₀ := max 1 (max tw tr)
  let C_w_part := 2 * (CLw + CHw * Cexp_w)
  let C_r_poly := 2 * CLr
  let C_r_exp := 2 * CHr * Cexp_r
  let C := max (max C_w_part C_r_poly) C_r_exp
  refine ⟨C, by positivity, α, hα, t₀, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have htw_le : tw ≤ t := ((le_max_left tw tr).trans (le_max_right 1 _)).trans ht
  have htr_le : tr ≤ t := ((le_max_right tw tr).trans (le_max_right 1 _)).trans ht
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  obtain ⟨hint_w, hball_w, hext_w⟩ := hw t htw_le u₀ u₁ hu₀ hu₁
  obtain ⟨hint_r, hball_r, hext_r⟩ := hr t htr_le P₁
  have hpt : ∀ ξ : E, ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
      2 * ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 +
        2 * ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 := fun ξ ↦ by
    have htri : ‖wF ξ - chiProfile μ t P₁ ξ‖ ≤
        ‖wF ξ - nuOscProfile μ t P₁ ξ‖ + ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        norm_add_le (wF ξ - nuOscProfile μ t P₁ ξ) (nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖wF ξ - nuOscProfile μ t P₁ ξ‖ +
        ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖) ^ 2 ≤
        2 * ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 +
          2 * ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖wF ξ - nuOscProfile μ t P₁ ξ‖ -
        ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖)]
    exact hsq.trans h2
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).sub
      (measurable_chiProfile μ t P₁).aestronglyMeasurable).norm.pow 2
  have hint_all : Integrable (fun ξ : E ↦ ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2) volume :=
    ((hint_w.const_mul 2).add (hint_r.const_mul 2)).mono' hmeas
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ)
  refine ⟨hint_all, ?_⟩
  have hsplit : ∫ ξ : E, ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
      2 * ((∫ ξ in Metric.closedBall (0 : E) 1, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) +
          ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) +
        2 * ((∫ ξ in Metric.closedBall (0 : E) 1,
            ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2) +
          ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2) := by
    have hm : ∫ ξ : E, ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
        ∫ ξ : E, 2 * ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2 +
          2 * ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 := by
      simpa only [Pi.add_apply] using
        integral_mono hint_all ((hint_w.const_mul 2).add (hint_r.const_mul 2)) hpt
    rw [integral_add (hint_w.const_mul 2) (hint_r.const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_univ_eq_closedBall_add_exterior hn 1 hint_w,
      integral_univ_eq_closedBall_add_exterior hn 1 hint_r] at hm
    exact hm
  have hw_tot : 2 * ((∫ ξ in Metric.closedBall (0 : E) 1, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) +
        ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) ≤
      C_w_part * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by
    have hmul : CHw * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-αw * t) ≤
        CHw * Cexp_w * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
      (show CHw * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-αw * t) =
          CHw * (D₁ ^ 2 + D₀ ^ 2) * ((1 + t ^ 2) * Real.exp (-αw * t)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (hpoly_w t ht1) (by positivity)).trans_eq (by ring))
    have hadd := mul_le_mul_of_nonneg_left (add_le_add hball_w (hext_w.trans hmul)) zero_le_two
    exact hadd.trans_eq (by dsimp only [C_w_part]; ring)
  have hr_exp_bd : 2 * ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖},
      ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
      C_r_exp * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
    have ht_exp : t ^ 2 * Real.exp (-αr * t) ≤ Cexp_r * Real.exp (-α * t) := by
      have hsub_le : -αr * t ≤ -α * t + -α * t := by
        have h1 : α ≤ αr / 2 := div_le_div_of_nonneg_right (min_le_right αw αr) zero_le_two
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t)
        linarith
      have hprod : Real.exp (-αr * t) ≤ Real.exp (-α * t) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsub_le
      have hexpr : t ^ 2 * Real.exp (-α * t) ≤ Cexp_r := by
        simpa [Real.rpow_two, Real.rpow_zero] using hexp_r t ht1
      calc
        t ^ 2 * Real.exp (-αr * t) ≤ t ^ 2 * (Real.exp (-α * t) * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
        _ = (t ^ 2 * Real.exp (-α * t)) * Real.exp (-α * t) := by ring
        _ ≤ Cexp_r * Real.exp (-α * t) := mul_le_mul_of_nonneg_right hexpr (Real.exp_pos _).le
    calc
      2 * ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
          2 * (CHr * ‖P₁‖ ^ 2 * t ^ 2 * Real.exp (-αr * t)) :=
        mul_le_mul_of_nonneg_left hext_r zero_le_two
      _ = 2 * CHr * ‖P₁‖ ^ 2 * (t ^ 2 * Real.exp (-αr * t)) := by ring
      _ ≤ 2 * CHr * ‖P₁‖ ^ 2 * (Cexp_r * Real.exp (-α * t)) :=
        mul_le_mul_of_nonneg_left ht_exp (by positivity)
      _ = C_r_exp * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by dsimp only [C_r_exp]; ring
  have hr_poly_bd : 2 * ∫ ξ in Metric.closedBall (0 : E) 1,
      ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
      C_r_poly * ‖P₁‖ ^ 2 * t ^ (-(n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hball_r zero_le_two).trans_eq (by dsimp only [C_r_poly]; ring)
  have hCw : C_w_part ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCrp : C_r_poly ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCre : C_r_exp ≤ C := le_max_right _ _
  have hht_nn : 0 ≤ t ^ (-(n : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hsum_poly : C_w_part * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
      C_r_poly * ‖P₁‖ ^ 2 * t ^ (-(n : ℝ)) ≤
      C * (‖P₁‖ ^ 2 + D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCw (by positivity : 0 ≤ D₁ ^ 2 + D₀ ^ 2)) hht_nn
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrp (sq_nonneg ‖P₁‖)) hht_nn
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hsum_exp : C_r_exp * ‖P₁‖ ^ 2 * Real.exp (-α * t) ≤ C * ‖P₁‖ ^ 2 * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCre (sq_nonneg ‖P₁‖))
      (Real.exp_pos _).le
  calc
    ∫ ξ : E, ‖wF ξ - chiProfile μ t P₁ ξ‖ ^ 2 ≤
        2 * ((∫ ξ in Metric.closedBall (0 : E) 1, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) +
            ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖wF ξ - nuOscProfile μ t P₁ ξ‖ ^ 2) +
          (2 * (∫ ξ in Metric.closedBall (0 : E) 1,
              ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2) +
            2 * (∫ ξ in {ξ : E | 1 ≤ ‖ξ‖},
              ‖nuOscProfile μ t P₁ ξ - chiProfile μ t P₁ ξ‖ ^ 2)) := by
      linarith [hsplit]
    _ ≤ C_w_part * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
        (C_r_poly * ‖P₁‖ ^ 2 * t ^ (-(n : ℝ)) + C_r_exp * ‖P₁‖ ^ 2 * Real.exp (-α * t)) :=
      add_le_add hw_tot (add_le_add hr_poly_bd hr_exp_bd)
    _ ≤ C * (‖P₁‖ ^ 2 + D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) + C * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
      linarith [hsum_poly, hsum_exp]

/-- Combined polynomial `L²`-Fourier error bound against `chiProfile` for `0 < μ < 2` and
`n ≥ 1`, absorbing the exponentially decaying `‖P₁‖²` tail into `‖u₁‖_{1,1}² t^{-n}`. -/
theorem integral_norm_sq_sub_chiProfile_le {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ2 : μ < 2) :
    ∃ C > 0, ∃ t₀ > 0, (n : ℝ) < μ * t₀ ∧ ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            chiProfile μ t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            chiProfile μ t P₁ ξ‖ ^ 2 ≤
          C * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₀, hC₀, α, hα, t₀_lem, _, hlem⟩ := lemma23_subcritical_profile_error hn hμ0 hμ2
  obtain ⟨Cexp, _, hpoly⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := n) hα
  let t₀ := max (max t₀_lem 1) ((n + 1 : ℝ) / μ)
  have hnμt₀ : (n : ℝ) < μ * t₀ := by
    have h2 := (div_le_iff₀ hμ0).mp (le_max_right (max t₀_lem 1) ((n + 1 : ℝ) / μ))
    linarith
  let C := 2 * C₀ + C₀ * Cexp
  refine ⟨C, by positivity, t₀, by positivity, hnμt₀, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := ((le_max_right _ 1).trans (le_max_left _ _)).trans ht
  have htlem : t₀_lem ≤ t := ((le_max_left _ 1).trans (le_max_left _ _)).trans ht
  obtain ⟨hint, hbd⟩ := hlem t htlem u₀ u₁ hu₀ hu₁
  refine ⟨hint, ?_⟩
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  have hP₁_sq : ‖P₁‖ ^ 2 ≤ D₁ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_dataMass_le_weightedL1 hu₁) 2
  have hexp_t : Real.exp (-α * t) ≤ Cexp * t ^ (-(n : ℝ)) := by simpa using hpoly t ht1
  have htnn : 0 ≤ t ^ (-(n : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hsum_le : ‖P₁‖ ^ 2 + D₁ ^ 2 + D₀ ^ 2 ≤ 2 * (D₁ ^ 2 + D₀ ^ 2) := by
    linarith [sq_nonneg D₀]
  have h1 : C₀ * (‖P₁‖ ^ 2 + D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) ≤
      2 * C₀ * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hC₀.le) htnn).trans_eq
      (by ring)
  have hP₁_sum : ‖P₁‖ ^ 2 ≤ D₁ ^ 2 + D₀ ^ 2 :=
    hP₁_sq.trans (le_add_of_nonneg_right (sq_nonneg D₀))
  have h2 : C₀ * ‖P₁‖ ^ 2 * Real.exp (-α * t) ≤
      C₀ * Cexp * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hP₁_sum hC₀.le) hexp_t
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  exact hbd.trans ((add_le_add h1 h2).trans_eq (by dsimp only [C]; ring))

/-- Subcritical (`0 < μ < 2`, `n ≥ 1`) asymptotic `L²` profile theorem: with initial data
`u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution `u` satisfies
`‖u(t, ·) - ℱ⁻¹(χ(t, ·))‖_{L²} ≤ C (‖u₁‖_{1,1} + ‖u₀‖₁) t^{-n/2}` for all `t ≥ t₀`. -/
theorem theorem_1_1_subcritical_profile {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        ∃ hchi : MemLp (chiProfile μ t P₁) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          ‖h1ToLp n (waveSol n μ u₀ u₁ t) - (angularFourier n).symm (hchi.toLp _)‖ ≤
            C * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) +
              ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₂, hC₂, t₀, ht₀, hnμt₀, hbd⟩ := integral_norm_sq_sub_chiProfile_le hn hμ0 hμ2
  refine ⟨(2 * π) ^ (-(n : ℝ) / 2) * Real.sqrt C₂, by positivity, t₀, ht₀,
    fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hnt : (n : ℝ) < μ * t := lt_of_lt_of_le hnμt₀ (mul_le_mul_of_nonneg_left ht hμ0.le)
  have hchi : MemLp (chiProfile μ t (dataMass (u₁ : E → ℂ))) 2 (volume : Measure E) :=
    memLp_chiProfile hn hμ0 hμ2 hnt _
  exact ⟨hchi, l2_profile_norm_sub_le (lt_of_lt_of_le ht₀ ht) u₀ u₁ hchi hC₂
    (hbd t ht u₀ u₁ hu₀ hu₁).2⟩

/-- Critical-damping (`μ = 2`, `n ≥ 1`) `L²`-Fourier error bound against `nuCritProfile`,
bounding `∫ ‖ŵ(t, ξ) - ν_crit(t, ξ)‖² dξ ≤ C (‖u₁‖_{1,1}² + ‖u₀‖₁²) t^{-n}` for `t ≥ t₀`. -/
theorem integral_norm_sq_sub_nuCritProfile_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ t₀ > 0, (n : ℝ) < 2 * t₀ ∧ ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n 2 u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuCritProfile t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖(angularFourier n (h1ToLp n (waveSol n 2 u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuCritProfile t P₁ ξ‖ ^ 2 ≤
          C * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨CLw, _, CHw, _, αw, hαw, tw, _, hntw, hw⟩ := wave_sub_nuOsc_L2_split hn zero_lt_two le_rfl
  obtain ⟨Cexp_w, _, hpoly_w⟩ := one_add_sq_mul_exp_neg_le_rpow n hαw
  let t₀ := max tw 1
  let C := CLw + CHw * Cexp_w
  have hnt₀ : (n : ℝ) < 2 * t₀ := lt_of_lt_of_le hntw (by linarith [le_max_left tw 1])
  refine ⟨C, by positivity, t₀, by positivity, hnt₀, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right tw 1).trans ht
  have htw_le : tw ≤ t := (le_max_left tw 1).trans ht
  obtain ⟨hint_w, hball_w, hext_w⟩ := hw t htw_le u₀ u₁ hu₀ hu₁
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  let wF := (angularFourier n (h1ToLp n (waveSol n 2 u₀ u₁ t)) : E → ℂ)
  have heq : (fun ξ : E ↦ ‖wF ξ - nuCritProfile t P₁ ξ‖ ^ 2) =
      fun ξ : E ↦ ‖wF ξ - nuOscProfile 2 t P₁ ξ‖ ^ 2 := by
    ext ξ; rw [nuCritProfile_eq_nuOscProfile]
  dsimp only
  rw [heq]
  refine ⟨hint_w, ?_⟩
  rw [integral_univ_eq_closedBall_add_exterior hn 1 hint_w]
  have hmul : CHw * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-αw * t) ≤
      CHw * Cexp_w * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
    (show CHw * (D₁ ^ 2 + D₀ ^ 2) * (1 + t ^ 2) * Real.exp (-αw * t) =
        CHw * (D₁ ^ 2 + D₀ ^ 2) * ((1 + t ^ 2) * Real.exp (-αw * t)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (hpoly_w t ht1) (by positivity)).trans_eq (by ring))
  exact (add_le_add hball_w (hext_w.trans hmul)).trans_eq (by dsimp only [C]; ring)

/-- Critical-damping (`μ = 2`, `n ≥ 1`) asymptotic `L²` profile theorem: with initial data
`u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution `u` satisfies
`‖u(t, ·) - ℱ⁻¹(ν_crit(t, ·))‖_{L²} ≤ C (‖u₁‖_{1,1} + ‖u₀‖₁) t^{-n/2}` for all `t ≥ t₀`. -/
theorem theorem_1_5_critical_profile {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        ∃ hnu : MemLp (nuCritProfile t P₁) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          ‖h1ToLp n (waveSol n 2 u₀ u₁ t) - (angularFourier n).symm (hnu.toLp _)‖ ≤
            C * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) +
              ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₂, hC₂, t₀, ht₀, hnt₀, hbd⟩ := integral_norm_sq_sub_nuCritProfile_le hn
  refine ⟨(2 * π) ^ (-(n : ℝ) / 2) * Real.sqrt C₂, by positivity, t₀, ht₀,
    fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hnt : (n : ℝ) < 2 * t := lt_of_lt_of_le hnt₀ (by linarith)
  have hnu : MemLp (nuCritProfile t (dataMass (u₁ : E → ℂ))) 2 (volume : Measure E) :=
    memLp_nuCritProfile hn hnt _
  exact ⟨hnu, l2_profile_norm_sub_le (lt_of_lt_of_le ht₀ ht) u₀ u₁ hnu hC₂
    (hbd t ht u₀ u₁ hu₀ hu₁).2⟩

end Papers.arxiv_2209_10154
