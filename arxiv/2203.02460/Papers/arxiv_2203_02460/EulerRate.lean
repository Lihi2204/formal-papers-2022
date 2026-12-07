module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.EulerMoments

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Normalized Error Rate and Cross-Increment Moment Estimates

Defines the normalized Euler approximation error `\eqref{merror}` (`main.tex:123`),
$$Y^n_t = n^{\alpha + 1/2} (X^n_t - X_t),$$
establishes the uniform-in-`n` and uniform-in-`t` $L^p(P)$ bound `Lemma bound` (`\eqref{rate}`,
`main.tex:235–240`), the strong convergence rate $O(n^{-p(\alpha + 1/2)})$, and the
cross-increment estimate `\eqref{ineq7}` (`main.tex:258–260`).

## Main declarations

* `Papers.«arxiv-2203.02460».normalizedError`: the normalized error process $Y^n_t$.
* `Papers.«arxiv-2203.02460».eLpNorm_normalizedError_two_mul_le`,
  `Papers.«arxiv-2203.02460».eLpNorm_sub_volterra_two_mul_le`: uniform $L^{2k}(P)$ bounds on
  $Y^n_t$ and $X^n_t - X_t$.
* `Papers.«arxiv-2203.02460».eulerVolterraSolution_rate`: `Lemma bound` (`\eqref{rate}`).
* `Papers.«arxiv-2203.02460».eulerVolterraSolution_sub_moment_le`: $O(n^{-p(\alpha + 1/2)})$
  strong convergence rate.
* `Papers.«arxiv-2203.02460».eulerVolterraSolution_cross_increment_moment_le`: `\eqref{ineq7}`.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Section 1 `\eqref{merror}` (`L122–124`): `normalizedError`.
  - Section 3 `Lemma bound` / `\eqref{rate}` (`L235–240`): `eulerVolterraSolution_rate`.
  - Section 3 `\eqref{ineq7}` (`L258–260`): `eulerVolterraSolution_cross_increment_moment_le`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-- Normalized Euler error `\eqref{merror}` (`main.tex:123`):
$Y^n_t = n^{\alpha + 1/2} (X^n_t - X_t)$. -/
def normalizedError {Ω : Type*} (n : ℕ) (α : ℝ) (X_n X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) * (X_n t ω - X t ω)

theorem normalizedError_def {Ω : Type*} (n : ℕ) (α : ℝ) (X_n X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    normalizedError n α X_n X t ω = (n : ℝ) ^ (α + 1 / 2) * (X_n t ω - X t ω) := by rfl

@[simp]
theorem normalizedError_apply {Ω : Type*} (n : ℕ) (α : ℝ) (X_n X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    normalizedError n α X_n X t ω = (n : ℝ) ^ (α + 1 / 2) * (X_n t ω - X t ω) := by rfl

private lemma exists_two_mul_ge3 (p : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ p ≤ ((2 * k : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have h1 : p ≤ (max m 1 : ℕ) := hm.trans (by exact_mod_cast le_max_left m 1)
  have h2 : ((max m 1 : ℕ) : ℝ) ≤ ((2 * max m 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (max m 1) zero_lt_two
  exact h1.trans h2

private lemma sq_add_le_two_mul_sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma eLpNorm_lipschitz_diff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} {f g : Ω → ℝ} (hf_lp : MemLp f (2 * k : ℕ) P) (hg_lp : MemLp g (2 * k : ℕ) P)
    (hdiff_meas : AEStronglyMeasurable (fun ω ↦ σ (f ω) - σ (g ω)) P) :
    (eLpNorm (fun ω ↦ σ (f ω) - σ (g ω)) (2 * k : ℕ) P).toReal ≤
      (L : ℝ) * (eLpNorm (fun ω ↦ f ω - g ω) (2 * k : ℕ) P).toReal := by
  have he_le : ∀ ω, ‖σ (f ω) - σ (g ω)‖ ≤ (L : ℝ) * |f ω - g ω| := fun ω ↦ by
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq] using hσ.dist_le_mul (f ω) (g ω)
  have hnorm_le := eLpNorm_mono_real (p := (2 * k : ℕ)) hdiff_meas he_le
  have heq_sm : (fun ω ↦ (L : ℝ) * |f ω - g ω|) = (L : ℝ) • fun ω ↦ ‖f ω - g ω‖ := by
    ext ω; simp [smul_eq_mul, Real.norm_eq_abs]
  have hsub_lp : MemLp (fun ω ↦ f ω - g ω) (2 * k : ℕ) P := hf_lp.sub hg_lp
  rw [heq_sm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg,
    eLpNorm_norm _ hsub_lp.aestronglyMeasurable] at hnorm_le
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsub_lp.eLpNorm_ne_top) hnorm_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr

private lemma euler_rate_kernel_step_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hX_n_lp : ∀ t ≤ T, MemLp (X_n t) (2 * k : ℕ) P)
    (hX_lp : ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P)
    {M_E C_X C₁ K_euler M_σ M_ap : ℝ}
    (hC₁ : 0 < C₁) (hM_σ_nn : 0 ≤ M_σ) (hC_X_nn : 0 ≤ C_X)
    (hM_ap_nn : 0 ≤ M_ap)
    (hX_n_le : ∀ t ≤ T, (eLpNorm (X_n t) (2 * k : ℕ) P).toReal ≤ M_E)
    (hX_grid_le : ∀ s ≤ T,
      (eLpNorm (fun ω ↦ X (etaLeft n s) ω - X s ω) (2 * k : ℕ) P).toReal ≤
        C_X * (n : ℝ) ^ (-(α + 1 / 2)))
    (hσ_X_lp : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * k : ℕ) P)
    (hσ_X_le : ∀ s ≤ T, (eLpNorm (fun ω ↦ σ (X s ω)) (2 * k : ℕ) P).toReal ≤ M_σ)
    (h_ineq1 : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, psi1 n α s t ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)))
    (hK_euler_ge : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (T : ℝ) →
      (τ ^ (2 * α + 1) / (2 * α + 1) + if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * τ else 0) ≤ K_euler)
    {u env : ℝ → ℝ}
    (hu_eval : ∀ r ≤ T,
      u (r : ℝ) = (eLpNorm (normalizedError n α X_n X r) (2 * k : ℕ) P).toReal ^ 2)
    (hu_le_env : ∀ r : ℝ, 0 ≤ r → r ≤ (T : ℝ) → u r ≤ env r)
    (henv_nn : ∀ r : ℝ, 0 ≤ env r) (henv_le : ∀ r : ℝ, env r ≤ M_ap ^ 2)
    (henv_mono : Monotone env)
    {τ₀ : ℝ≥0} (hτ₀_T : τ₀ ≤ T) :
    (eLpNorm (normalizedError n α X_n X τ₀) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * (L : ℝ) *
        Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ),
          (eulerVolterraKernel n α (τ₀ : ℝ) s) ^ 2 * env s) +
      (Real.sqrt (k * (2 * k - 1)) * ((L : ℝ) * C_X) * Real.sqrt K_euler +
        Real.sqrt (k * (2 * k - 1)) * M_σ * Real.sqrt C₁) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ0 : 0 ≤ (τ₀ : ℝ) := τ₀.coe_nonneg
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  let c₀ : ℝ := Real.sqrt (k * (2 * k - 1))
  let C_2 : ℝ := c₀ * ((L : ℝ) * C_X) * Real.sqrt K_euler
  let C_3 : ℝ := c₀ * M_σ * Real.sqrt C₁
  let f_e : ℝ → ℝ := eulerVolterraKernel n α (τ₀ : ℝ)
  let f_v : ℝ → ℝ := volterraKernel α (τ₀ : ℝ)
  let f_d : ℝ → ℝ := fun s ↦ f_e s - f_v s
  let B₁ : ℝ → ℝ := fun s ↦ (L : ℝ) * ((n : ℝ) ^ (-(α + 1 / 2)) * Real.sqrt (env s))
  have hB₁_meas : Measurable B₁ :=
    measurable_const.mul (measurable_const.mul henv_mono.measurable.sqrt)
  have hB₁_le_c : ∀ s : ℝ, |B₁ s| ≤ (L : ℝ) * (n : ℝ) ^ (-(α + 1 / 2)) * M_ap := fun s ↦ by
    rw [abs_of_nonneg (by dsimp only [B₁]; positivity)]
    dsimp only [B₁]
    have hs_le := (Real.sqrt_le_sqrt (henv_le s)).trans_eq (Real.sqrt_sq hM_ap_nn)
    calc (L : ℝ) * ((n : ℝ) ^ (-(α + 1 / 2)) * Real.sqrt (env s))
        ≤ (L : ℝ) * ((n : ℝ) ^ (-(α + 1 / 2)) * M_ap) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le (by positivity)) L.coe_nonneg
      _ = (L : ℝ) * (n : ℝ) ^ (-(α + 1 / 2)) * M_ap := by ring
  have hZ_E_pred := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hZ_X_pred := isStronglyPredictable_etaLeft_comp hX.stronglyPredictable.stronglyAdapted n
  have hσ_E_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X_n (etaLeft n s) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E_pred
  have hσ_X_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X (etaLeft n s) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hZ_X_pred
  have hσ_s_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X s ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  have hG1_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ σ (X_n (etaLeft n s) ω) - σ (X (etaLeft n s) ω)) := hσ_E_pred.sub hσ_X_pred
  have hG2_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ σ (X (etaLeft n s) ω) - σ (X s ω)) := hσ_X_pred.sub hσ_s_pred
  have hG1_lp : ∀ s ∈ Ioc 0 τ₀,
      MemLp (fun ω ↦ σ (X_n (etaLeft n s) ω) - σ (X (etaLeft n s) ω)) (2 * k : ℕ) P :=
    fun s hs ↦
      (memLp_sigma_comp_and_le hσ hk hZ_E_pred
        (hX_n_lp _ ((etaLeft_le n s).trans (hs.2.trans hτ₀_T)))).1.sub
        (memLp_sigma_comp_and_le hσ hk hZ_X_pred
          (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans hτ₀_T)))).1
  have hG2_lp : ∀ s ∈ Ioc 0 τ₀,
      MemLp (fun ω ↦ σ (X (etaLeft n s) ω) - σ (X s ω)) (2 * k : ℕ) P :=
    fun s hs ↦
      (memLp_sigma_comp_and_le hσ hk hZ_X_pred
        (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans hτ₀_T)))).1.sub
        (hσ_X_lp s (hs.2.trans hτ₀_T))
  have hG1_le : ∀ s ∈ Ioc 0 τ₀,
      (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω) - σ (X (etaLeft n s) ω)) (2 * k : ℕ) P).toReal ≤
        B₁ (s : ℝ) := by
    intro s hs
    have hetaT : etaLeft n s ≤ T := (etaLeft_le n s).trans (hs.2.trans hτ₀_T)
    have htr := eLpNorm_lipschitz_diff_le hσ (hX_n_lp _ hetaT) (hX_lp _ hetaT)
      (hG1_lp s hs).aestronglyMeasurable
    have hY_eta_eq : (eLpNorm (fun ω ↦ X_n (etaLeft n s) ω - X (etaLeft n s) ω)
        (2 * k : ℕ) P).toReal =
        (n : ℝ) ^ (-(α + 1 / 2)) *
          (eLpNorm (normalizedError n α X_n X (etaLeft n s)) (2 * k : ℕ) P).toReal := by
      have hsm : normalizedError n α X_n X (etaLeft n s) =
          (n : ℝ) ^ (α + 1 / 2) • (fun ω ↦ X_n (etaLeft n s) ω - X (etaLeft n s) ω) := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        ← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hu_eta : u (etaLeft n s : ℝ) ≤ env (s : ℝ) :=
      (hu_le_env (etaLeft n s : ℝ) (etaLeft n s).coe_nonneg (by exact_mod_cast hetaT)).trans
        (henv_mono (by exact_mod_cast etaLeft_le n s))
    have hsqrt_eta :
        (eLpNorm (normalizedError n α X_n X (etaLeft n s)) (2 * k : ℕ) P).toReal ≤
          Real.sqrt (env (s : ℝ)) := by
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← hu_eval (etaLeft n s) hetaT]
      exact Real.sqrt_le_sqrt hu_eta
    rw [hY_eta_eq] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt_eta (by positivity)) L.coe_nonneg)
  have hG2_le : ∀ s ∈ Ioc 0 τ₀,
      (eLpNorm (fun ω ↦ σ (X (etaLeft n s) ω) - σ (X s ω)) (2 * k : ℕ) P).toReal ≤
        (L : ℝ) * C_X * (n : ℝ) ^ (-(α + 1 / 2)) := by
    intro s hs
    have hsT : s ≤ T := hs.2.trans hτ₀_T
    have hetaT : etaLeft n s ≤ T := (etaLeft_le n s).trans hsT
    have htr := eLpNorm_lipschitz_diff_le hσ (hX_lp _ hetaT) (hX_lp s hsT)
      (hG2_lp s hs).aestronglyMeasurable
    exact htr.trans (by
      calc (L : ℝ) * (eLpNorm (fun ω ↦ X (etaLeft n s) ω - X s ω) (2 * k : ℕ) P).toReal
          ≤ (L : ℝ) * (C_X * (n : ℝ) ^ (-(α + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (hX_grid_le s hsT) L.coe_nonneg
        _ = (L : ℝ) * C_X * (n : ℝ) ^ (-(α + 1 / 2)) := by ring)
  have hB₁_int : IntervalIntegrable (fun s ↦ (f_e s * B₁ s) ^ 2) volume 0 (τ₀ : ℝ) := by
    have hm : Measurable (fun s ↦ (f_e s * B₁ s) ^ 2) :=
      ((measurable_eulerVolterraKernel n α (τ₀ : ℝ)).mul hB₁_meas).pow_const 2
    refine ((intervalIntegrable_eulerVolterraKernel_sq hn hα_lo hτ0).const_mul
      (((L : ℝ) * (n : ℝ) ^ (-(α + 1 / 2)) * M_ap) ^ 2)).mono_fun'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
      mul_comm (((L : ℝ) * (n : ℝ) ^ (-(α + 1 / 2)) * M_ap) ^ 2) _]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _)
    exact (hB₁_le_c s).trans_eq (abs_of_nonneg (by positivity)).symm
  have hf_e_zero : ∀ s : ℝ, (τ₀ : ℝ) ≤ s → f_e s = 0 := fun s hs ↦ by
    simp [f_e, eulerVolterraKernel_def, not_lt.mpr hs]
  have hf_v_zero : ∀ s : ℝ, (τ₀ : ℝ) ≤ s → f_v s = 0 := fun s hs ↦ by
    simp [f_v, volterraKernel_def, not_lt.mpr hs]
  have hf_d_zero : ∀ s : ℝ, (τ₀ : ℝ) ≤ s → f_d s = 0 := fun s hs ↦ by
    simp [f_d, hf_e_zero s hs, hf_v_zero s hs]
  have hf_d_meas : Measurable f_d :=
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)).sub (measurable_volterraKernel α (τ₀ : ℝ))
  have hf_d_eq_psi1 : ∀ s ∈ Ioo (0 : ℝ) (τ₀ : ℝ), f_d s = psi1 n α s (τ₀ : ℝ) := fun s hs ↦ by
    dsimp only [f_d, f_e, f_v]
    rw [eulerVolterraKernel_def, volterraKernel_def, ite_eq_left hs.2, ite_eq_left hs.2, psi1_def]
  have hf_d_int : IntervalIntegrable (fun s ↦ (f_d s) ^ 2) volume 0 (τ₀ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0]
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0).mp
      (intervalIntegrable_psi1_sq hn hα_lo hτ0)
    exact hi.congr_fun (fun s hs ↦ by rw [hf_d_eq_psi1 s hs]) measurableSet_Ioo
  have hbi_E := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX_n.stronglyPredictable hk
    hX_n_lp hX_n_le hτ₀_T
  have hbi_V := brownianIntegrable_kernel_mul_const (t := τ₀)
    (measurable_volterraKernel α (τ₀ : ℝ)) hf_v_zero hσ_s_pred hk
    (fun s hs ↦ hσ_X_lp s (hs.2.trans hτ₀_T))
    (fun s hs ↦ hσ_X_le s (hs.2.trans hτ₀_T)) (intervalIntegrable_volterraKernel_sq hα_lo hτ0)
  have hbi_1 := brownianIntegrable_kernel_mul_of_le (t := τ₀)
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG1_pred hk hG1_lp hB₁_meas hG1_le
    hB₁_int
  have hbi_2 := brownianIntegrable_kernel_mul_const (t := τ₀)
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG2_pred hk hG2_lp hG2_le
    (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo hτ0)
  have hbi_3 := brownianIntegrable_kernel_mul_const (t := τ₀) hf_d_meas hf_d_zero hσ_s_pred hk
    (fun s hs ↦ hσ_X_lp s (hs.2.trans hτ₀_T))
    (fun s hs ↦ hσ_X_le s (hs.2.trans hτ₀_T)) hf_d_int
  let H_E : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_e (s : ℝ) * σ (X_n (etaLeft n s) ω)
  let H_V : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_v (s : ℝ) * σ (X s ω)
  let H_1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_e (s : ℝ) * (σ (X_n (etaLeft n s) ω) - σ (X (etaLeft n s) ω))
  let H_2 : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_e (s : ℝ) * (σ (X (etaLeft n s) ω) - σ (X s ω))
  let H_3 : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_d (s : ℝ) * σ (X s ω)
  have hH_lin : H_E - H_V = H_1 + (H_2 + H_3) := by
    ext s ω; dsimp only [Pi.sub_apply, Pi.add_apply, H_E, H_V, H_1, H_2, H_3, f_d]; ring
  have hito_sub := (hW.itoIntegral_sub_indist hc hbi_E hbi_V).ae_eq_eval τ₀
  have hito_add1 := (hW.itoIntegral_add_indist hc hbi_1 (hbi_2.add hbi_3)).ae_eq_eval τ₀
  have hito_add2 := (hW.itoIntegral_add_indist hc hbi_2 hbi_3).ae_eq_eval τ₀
  have hdiff_ae : (fun ω ↦ X_n τ₀ ω - X τ₀ ω) =ᵐ[P] fun ω ↦
      hW.itoIntegral H_1 τ₀ ω + (hW.itoIntegral H_2 τ₀ ω + hW.itoIntegral H_3 τ₀ ω) := by
    filter_upwards [hX_n.eq_ae τ₀ hτ₀_T, hX.eq_ae τ₀ hτ₀_T, hito_sub, hito_add1,
      hito_add2] with ω hE hV hs1 ha1 ha2
    have hEV : X_n τ₀ ω - X τ₀ ω = hW.itoIntegral H_E τ₀ ω - hW.itoIntegral H_V τ₀ ω := by
      linarith only [hE, hV]
    have hs1' : hW.itoIntegral (H_1 + (H_2 + H_3)) τ₀ ω =
        hW.itoIntegral H_E τ₀ ω - hW.itoIntegral H_V τ₀ ω := by
      rw [← hH_lin]; exact hs1
    have ha1' : hW.itoIntegral (H_1 + (H_2 + H_3)) τ₀ ω =
        hW.itoIntegral H_1 τ₀ ω + hW.itoIntegral (H_2 + H_3) τ₀ ω := ha1
    have ha2' : hW.itoIntegral (H_2 + H_3) τ₀ ω =
        hW.itoIntegral H_2 τ₀ ω + hW.itoIntegral H_3 τ₀ ω := ha2
    linarith only [hEV, hs1', ha1', ha2']
  have hlp_1 := memLp_kernel_itoIntegral_two_mul_of_le (t := τ₀) hW hc hk
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG1_pred hG1_lp hB₁_meas hG1_le hB₁_int
  have hlp_2 := memLp_kernel_itoIntegral_two_mul_of_le (t := τ₀) hW hc hk
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG2_pred hG2_lp measurable_const hG2_le
    (by
      simpa only [mul_pow] using
        (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo hτ0).mul_const _)
  have hlp_3 := memLp_kernel_itoIntegral_two_mul_of_le (t := τ₀) hW hc hk hf_d_meas hf_d_zero
    hσ_s_pred (fun s hs ↦ hσ_X_lp s (hs.2.trans hτ₀_T)) measurable_const
    (fun s hs ↦ hσ_X_le s (hs.2.trans hτ₀_T))
    (by simpa only [mul_pow] using hf_d_int.mul_const (M_σ ^ 2))
  have hbd_1 := eLpNorm_kernel_itoIntegral_two_mul_le_of_le (t := τ₀) hW hc hk
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG1_pred hG1_lp hB₁_meas hG1_le hB₁_int
  have hbd_2 := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := τ₀) hW hc hk
    (measurable_eulerVolterraKernel n α (τ₀ : ℝ)) hf_e_zero hG2_pred hG2_lp (by positivity) hG2_le
    (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo hτ0)
  have hbd_3 := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := τ₀) hW hc hk hf_d_meas hf_d_zero
    hσ_s_pred (fun s hs ↦ hσ_X_lp s (hs.2.trans hτ₀_T)) hM_σ_nn
    (fun s hs ↦ hσ_X_le s (hs.2.trans hτ₀_T)) hf_d_int
  have htri : (eLpNorm (normalizedError n α X_n X τ₀) (2 * k : ℕ) P).toReal ≤
      (n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_1 τ₀) (2 * k : ℕ) P).toReal +
      ((n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_2 τ₀) (2 * k : ℕ) P).toReal +
       (n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_3 τ₀) (2 * k : ℕ) P).toReal) := by
    have hY_ae : normalizedError n α X_n X τ₀ =ᵐ[P]
        (n : ℝ) ^ (α + 1 / 2) • fun ω ↦
          hW.itoIntegral H_1 τ₀ ω + (hW.itoIntegral H_2 τ₀ ω + hW.itoIntegral H_3 τ₀ ω) :=
      hdiff_ae.mono fun ω h ↦ by simp [normalizedError_apply, h]
    rw [eLpNorm_congr_ae hY_ae, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hsum_bd := (eLpNorm_add_toReal_le h1_le_2k hlp_1 (hlp_2.add hlp_3)).trans
      (add_le_add le_rfl (eLpNorm_add_toReal_le h1_le_2k hlp_2 hlp_3))
    exact (mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring)
  have hker_e_le : ∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 ≤ K_euler := by
    have hint_eq : ∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 =
        ∫ s in (0 : ℝ)..(τ₀ : ℝ), ((τ₀ : ℝ) - etaGrid n s) ^ (2 * α) := by
      rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hte : 0 ≤ (τ₀ : ℝ) - etaGrid n s :=
        sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
      dsimp only [f_e]
      rw [eulerVolterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hte,
        mul_comm α 2]
    have htail := euler_kernel_tail_sq_le hn hα_lo hα_hi le_rfl hτ0
    rw [sub_zero] at htail
    rw [hint_eq]
    exact htail.trans (hK_euler_ge (τ₀ : ℝ) hτ0 hτ₀_T)
  have hterm2_le : (n : ℝ) ^ (α + 1 / 2) *
      (eLpNorm (hW.itoIntegral H_2 τ₀) (2 * k : ℕ) P).toReal ≤ C_2 := by
    calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_2 τ₀) (2 * k : ℕ) P).toReal
        ≤ (n : ℝ) ^ (α + 1 / 2) * (c₀ * ((L : ℝ) * C_X * (n : ℝ) ^ (-(α + 1 / 2))) *
            Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd_2 (Real.rpow_nonneg hn_pos.le _)
      _ = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) *
            (c₀ * ((L : ℝ) * C_X) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2)) := by ring
      _ = c₀ * ((L : ℝ) * C_X) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2) := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ C_2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hker_e_le) (by positivity)
  have hker_d_le : ∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_d s) ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
    have hint_eq : ∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_d s) ^ 2 =
        ∫ s in (0 : ℝ)..(τ₀ : ℝ), psi1 n α s (τ₀ : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hf_d_eq_psi1 s hs]
    rw [hint_eq]
    exact h_ineq1 (τ₀ : ℝ) hτ0
  have hterm3_le : (n : ℝ) ^ (α + 1 / 2) *
      (eLpNorm (hW.itoIntegral H_3 τ₀) (2 * k : ℕ) P).toReal ≤ C_3 := by
    have hsqrt_d : Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_d s) ^ 2) ≤
        Real.sqrt C₁ * (n : ℝ) ^ (-(α + 1 / 2)) := by
      refine (Real.sqrt_le_sqrt hker_d_le).trans_eq ?_
      rw [Real.sqrt_mul hC₁.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
        ← Real.rpow_mul hn_pos.le]
      ring_nf
    calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_3 τ₀) (2 * k : ℕ) P).toReal
        ≤ (n : ℝ) ^ (α + 1 / 2) * (c₀ * M_σ * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_d s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd_3 (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (α + 1 / 2) * (c₀ * M_σ * (Real.sqrt C₁ * (n : ℝ) ^ (-(α + 1 / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_d (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) * (c₀ * M_σ * Real.sqrt C₁) := by ring
      _ = C_3 := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hterm1_le : (n : ℝ) ^ (α + 1 / 2) *
      (eLpNorm (hW.itoIntegral H_1 τ₀) (2 * k : ℕ) P).toReal ≤
      c₀ * (L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s) := by
    have hpull : (n : ℝ) ^ (α + 1 / 2) *
        Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s * B₁ s) ^ 2) =
        (L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s) := by
      have hsq_fn : (fun s ↦ (f_e s * B₁ s) ^ 2) = fun s ↦
          ((n : ℝ) ^ (-(2 * α + 1)) * (L : ℝ) ^ 2) * ((f_e s) ^ 2 * env s) := by
        ext s
        dsimp only [B₁]
        have hnp : ((n : ℝ) ^ (-(α + 1 / 2))) ^ 2 = (n : ℝ) ^ (-(2 * α + 1)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        have hsq_e : (Real.sqrt (env s)) ^ 2 = env s := Real.sq_sqrt (henv_nn s)
        calc (f_e s * ((L : ℝ) * ((n : ℝ) ^ (-(α + 1 / 2)) * Real.sqrt (env s)))) ^ 2
            = ((n : ℝ) ^ (-(α + 1 / 2))) ^ 2 * (L : ℝ) ^ 2 *
                ((f_e s) ^ 2 * (Real.sqrt (env s)) ^ 2) := by ring
          _ = ((n : ℝ) ^ (-(2 * α + 1)) * (L : ℝ) ^ 2) * ((f_e s) ^ 2 * env s) := by
              rw [hnp, hsq_e]
      rw [hsq_fn, intervalIntegral.integral_const_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _),
        Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))), ← Real.rpow_mul hn_pos.le,
        Real.sqrt_sq L.coe_nonneg, show -(2 * α + 1) * (1 / 2 : ℝ) = -(α + 1 / 2) by ring]
      calc (n : ℝ) ^ (α + 1 / 2) *
            ((n : ℝ) ^ (-(α + 1 / 2)) * (L : ℝ) *
              Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s))
          = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) *
              ((L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s)) := by ring
        _ = (L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s) := by
            rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm (hW.itoIntegral H_1 τ₀) (2 * k : ℕ) P).toReal
        ≤ (n : ℝ) ^ (α + 1 / 2) * (c₀ * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s * B₁ s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd_1 (Real.rpow_nonneg hn_pos.le _)
      _ = c₀ * ((n : ℝ) ^ (α + 1 / 2) *
            Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s * B₁ s) ^ 2)) := by ring
      _ = c₀ * (L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..(τ₀ : ℝ), (f_e s) ^ 2 * env s) := by
          rw [hpull, mul_assoc]
  exact htri.trans (add_le_add hterm1_le (add_le_add hterm2_le hterm3_le))

private lemma euler_rate_rpow_env_bound {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    {M_ap : ℝ} {env : ℝ → ℝ} (henv_nn : ∀ r : ℝ, 0 ≤ env r)
    (henv_le : ∀ r : ℝ, env r ≤ M_ap ^ 2) (henv_mono : Monotone env)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ (T : ℝ)) :
    2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s ≤
      (2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
        (if α < 0 then 1 else (T : ℝ) ^ (2 * α))) *
        ∫ s in (0 : ℝ)..τ, (τ - s) ^ ((if α < 0 then 2 * α + 1 else 1) - 1) * env s := by
  have hker_eq : ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s =
      ∫ s in (0 : ℝ)..τ, (τ - etaGrid n s) ^ (2 * α) * env s := by
    rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hte : 0 ≤ τ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
    rw [eulerVolterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hte,
      mul_comm α 2]
  have hker_int_eta : IntervalIntegrable (fun s ↦ (τ - etaGrid n s) ^ (2 * α) * env s)
      volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0]
    have hm : Measurable (fun s ↦ (τ - etaGrid n s) ^ (2 * α) * env s) :=
      ((measurable_const.sub (measurable_etaGrid n)).pow_const (2 * α)).mul henv_mono.measurable
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0).mp
      ((intervalIntegrable_euler_tail_sq hn hα_lo le_rfl hτ0).mul_const (M_ap ^ 2))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hte_nn : 0 ≤ τ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hte_nn _) (henv_nn s))]
    exact mul_le_mul_of_nonneg_left (henv_le s) (Real.rpow_nonneg hte_nn _)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) - 1) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith only [hk1]
    positivity
  rw [hker_eq]
  by_cases hα_neg : α < 0
  · have hi_dom : IntervalIntegrable (fun s ↦ (τ - s) ^ (2 * α) * env s) volume 0 τ := by
      have hm : Measurable (fun s ↦ (τ - s) ^ (2 * α) * env s) :=
        ((measurable_const.sub measurable_id).pow_const (2 * α)).mul henv_mono.measurable
      refine ((TauCeti.intervalIntegrable_sub_rpow (r := 2 * α)
        (by linarith only [hα_lo]) 0 τ).const_mul
        (M_ap ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le hτ0] at hs
      have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hts _) (henv_nn s)),
        mul_comm (M_ap ^ 2) _]
      exact mul_le_mul_of_nonneg_left (henv_le s) (Real.rpow_nonneg hts _)
    have hmono := intervalIntegral_mono_Ioo hτ0 hker_int_eta hi_dom (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < τ - s := sub_pos.mpr hs.2
      have hp := Real.rpow_le_rpow_of_nonpos hts
        (sub_le_sub_left (etaGrid_le hn hs.1.le) τ) (by linarith only [hα_neg] : 2 * α ≤ 0)
      exact mul_le_mul_of_nonneg_right hp (henv_nn s))
    rw [ite_eq_left hα_neg, mul_one, ite_eq_left hα_neg, show 2 * α + 1 - 1 = 2 * α by ring]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  · push Not at hα_neg
    have hi_dom : IntervalIntegrable (fun s ↦ (T : ℝ) ^ (2 * α) * env s) volume 0 τ :=
      (henv_mono.intervalIntegrable).const_mul _
    have hmono := intervalIntegral_mono_Ioo hτ0 hker_int_eta hi_dom (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hte_nn : 0 ≤ τ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
      have hte_le : τ - etaGrid n s ≤ (T : ℝ) := (sub_le_self τ (etaGrid_nonneg n s)).trans hτT
      have hp := Real.rpow_le_rpow hte_nn hte_le (by linarith only [hα_neg] : 0 ≤ 2 * α)
      exact mul_le_mul_of_nonneg_right hp (henv_nn s))
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [ite_eq_right hα_neg.not_gt, ite_eq_right hα_neg.not_gt, sub_self]
    have hrpow0 : (fun s ↦ (τ - s) ^ (0 : ℝ) * env s) = env := by ext s; simp
    rw [hrpow0]
    calc 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
          ∫ s in (0 : ℝ)..τ, (τ - etaGrid n s) ^ (2 * α) * env s
        ≤ 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
            ((T : ℝ) ^ (2 * α) * ∫ s in (0 : ℝ)..τ, env s) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 * (T : ℝ) ^ (2 * α)) *
            ∫ s in (0 : ℝ)..τ, env s := by ring

private lemma euler_rate_env_gronwall_step {T M_ap A β w : ℝ} (hT : 0 ≤ T) (hβ : 0 < β)
    (hw_nn : 0 ≤ w) {u env : ℝ → ℝ}
    (henv_eq : ∀ r : ℝ, env r = if r < 0 then 0 else sSup (u '' Icc 0 (min r T)))
    (henv_nonempty : ∀ r : ℝ, 0 ≤ r → (u '' Icc 0 (min r T)).Nonempty)
    (henv_nn : ∀ r : ℝ, 0 ≤ env r) (henv_le : ∀ r : ℝ, env r ≤ M_ap ^ 2)
    (henv_mono : Monotone env)
    (hu_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T →
      u τ ≤ A + w * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s) :
    ∀ r ∈ Ioc 0 T,
      env r ≤ A * r ^ ((1 : ℝ) - 1) + w * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s := by
  intro r hr
  rw [sub_self, Real.rpow_zero, mul_one, henv_eq r, ite_eq_right hr.1.le.not_gt]
  refine csSup_le (henv_nonempty r hr.1.le) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hτr : τ ≤ r := hτ.2.trans (min_le_left _ _)
  have hτT : τ ≤ T := hτ.2.trans (min_le_right _ _)
  have hint_sub : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1) * env (c - v)) volume 0 c := fun c hc0 ↦ by
    have hm : Measurable (fun v : ℝ ↦ v ^ (β - 1) * env (c - v)) :=
      (measurable_id.pow_const _).mul
        (henv_mono.measurable.comp (measurable_const.sub measurable_id))
    have hsing : IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1)) volume 0 c :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith only [hβ])
    refine (hsing.const_mul (M_ap ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le hc0] at hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (henv_nn _)),
      mul_comm (M_ap ^ 2) _]
    exact mul_le_mul_of_nonneg_left (henv_le _) (Real.rpow_nonneg hv.1.le _)
  have hch1 : ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s =
      ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (τ - v) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun v ↦ v ^ (β - 1) * env (τ - v)) τ (a := (0 : ℝ)) (b := τ)
  have hch2 : ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s =
      ∫ v in (0 : ℝ)..r, v ^ (β - 1) * env (r - v) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun v ↦ v ^ (β - 1) * env (r - v)) r (a := (0 : ℝ)) (b := r)
  have hint_mono : ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s ≤
      ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s := by
    rw [hch1, hch2]
    have hi_τr : ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (τ - v) ≤
        ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (r - v) := by
      refine intervalIntegral_mono_Ioo hτ.1 (hint_sub τ hτ.1)
        ((hint_sub r hr.1.le).mono_set
          (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hτ.1, hτr⟩)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact mul_le_mul_of_nonneg_left (henv_mono (sub_le_sub_right hτr v))
        (Real.rpow_nonneg hv.1.le _)
    have hi_tail : ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (r - v) ≤
        ∫ v in (0 : ℝ)..r, v ^ (β - 1) * env (r - v) := by
      refine intervalIntegral.integral_mono_interval le_rfl hτ.1 hτr ?_ (hint_sub r hr.1.le)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (henv_nn _)
    exact hi_τr.trans hi_tail
  have _ := hT
  exact (hu_step τ hτ.1 hτT).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_mono hw_nn))

/-- Uniform-in-`n` and uniform-in-`t` `L^{2k}(P)` bound for the normalized Euler error
`normalizedError n α X_n X t` (`k ≥ 1`). -/
theorem eLpNorm_normalizedError_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ t ≤ T, (eLpNorm (normalizedError n α X_n X t) (2 * k : ℕ) P).toReal ≤ C := by
  obtain ⟨M_E, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨X_ref, hX_ref, _⟩ := exists_isVolterraSolution hW hc hα_lo hα_hi T X₀ hσ
  obtain ⟨hX_ref_lp, M_X, _, hM_X⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX_ref k
  obtain ⟨C_X, hC_X_nn, hinc_X⟩ :=
    eLpNorm_sub_two_mul_le_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX_ref hk
  obtain ⟨C₁, hC₁, h_ineq1⟩ := alpha1_ineq1 hα_lo hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith only [hα_lo]
  let K_euler : ℝ := (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) + if 0 ≤ α then (T : ℝ) else 0
  have hK_euler_nn : 0 ≤ K_euler := by dsimp only [K_euler]; split_ifs <;> positivity
  let M_σ : ℝ := |σ 0| + (L : ℝ) * M_X
  have hM_σ_nn : 0 ≤ M_σ := by positivity
  let c₀ : ℝ := Real.sqrt (k * (2 * k - 1))
  let C_2 : ℝ := c₀ * ((L : ℝ) * C_X) * Real.sqrt K_euler
  let C_3 : ℝ := c₀ * M_σ * Real.sqrt C₁
  let A : ℝ := 2 * (C_2 + C_3) ^ 2
  have hA_nn : 0 ≤ A := by positivity
  let β : ℝ := if α < 0 then 2 * α + 1 else 1
  have hβ_pos : 0 < β := by dsimp only [β]; split_ifs <;> linarith only [hα_lo]
  let w : ℝ := 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
    (if α < 0 then 1 else (T : ℝ) ^ (2 * α))
  have hw_nn : 0 ≤ w := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith only [hk1]
    dsimp only [w]; split_ifs <;> positivity
  let M_sq : ℝ := A * Real.mittagLeffler β 1 (w * Real.Gamma β * (T : ℝ) ^ β)
  let C : ℝ := Real.sqrt M_sq + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n} hn {X_n X} hX_n hX t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn hX_n
  have hae_ref : ∀ s ≤ T, X s =ᵐ[P] X_ref s :=
    isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_ref
  have hX_lp : ∀ s ≤ T, MemLp (X s) (2 * k : ℕ) P :=
    fun s hs ↦ (hX_ref_lp s hs).ae_eq (hae_ref s hs).symm
  have hX_le : ∀ s ≤ T, (eLpNorm (X s) (2 * k : ℕ) P).toReal ≤ M_X := fun s hs ↦ by
    rw [eLpNorm_congr_ae (hae_ref s hs)]; exact hM_X s hs
  have hX_grid_le : ∀ s ≤ T,
      (eLpNorm (fun ω ↦ X (etaLeft n s) ω - X s ω) (2 * k : ℕ) P).toReal ≤
        C_X * (n : ℝ) ^ (-(α + 1 / 2)) := by
    intro s hs
    have hae_sub : (fun ω ↦ X (etaLeft n s) ω - X s ω) =ᵐ[P]
        fun ω ↦ X_ref (etaLeft n s) ω - X_ref s ω := by
      filter_upwards [hae_ref (etaLeft n s) ((etaLeft_le n s).trans hs), hae_ref s hs] with ω h1 h2
      rw [h1, h2]
    rw [eLpNorm_congr_ae hae_sub]
    have h1 := hinc_X s hs (etaLeft n s) ((etaLeft_le n s).trans hs)
    rw [abs_sub_comm] at h1
    have hdt : |(s : ℝ) - (etaLeft n s : ℝ)| ≤ (n : ℝ)⁻¹ := self_sub_etaLeft_le_inv hn s
    have hpow : |(s : ℝ) - (etaLeft n s : ℝ)| ^ (α + 1 / 2) ≤ (n : ℝ) ^ (-(α + 1 / 2)) := by
      have hp := Real.rpow_le_rpow (abs_nonneg _) hdt (by linarith only [hα_lo] : 0 ≤ α + 1 / 2)
      rwa [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul] at hp
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hC_X_nn)
  have hσ_X_lp : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * k : ℕ) P := fun s hs ↦
    (memLp_sigma_comp_and_le hσ hk hX.stronglyPredictable (hX_lp s hs)).1
  have hσ_X_le : ∀ s ≤ T, (eLpNorm (fun ω ↦ σ (X s ω)) (2 * k : ℕ) P).toReal ≤ M_σ :=
    fun s hs ↦ (memLp_sigma_comp_and_le hσ hk hX.stronglyPredictable (hX_lp s hs)).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_le s hs) L.coe_nonneg))
  have hY0_ae : normalizedError n α X_n X 0 =ᵐ[P] 0 := by
    have hbi_E0 := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX_n.stronglyPredictable hk
      hX_n_lp hX_n_le (zero_le : (0 : ℝ≥0) ≤ T)
    have hG_V0 : IsStronglyPredictable ℱ (fun s ω ↦ σ (X s ω)) :=
      isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
    have hf0_zero : ∀ s : ℝ, ((0 : ℝ≥0) : ℝ) ≤ s → volterraKernel α (0 : ℝ) s = 0 := fun s hs ↦ by
      simp [volterraKernel_def, not_lt.mpr (by simpa using hs)]
    have hbi_V0 := brownianIntegrable_kernel_mul_const (t := (0 : ℝ≥0))
      (measurable_volterraKernel α (0 : ℝ)) hf0_zero hG_V0 hk
      (fun s hs ↦ hσ_X_lp s (hs.2.trans (zero_le : (0 : ℝ≥0) ≤ T)))
      (fun s hs ↦ hσ_X_le s (hs.2.trans (zero_le : (0 : ℝ≥0) ≤ T)))
      (intervalIntegrable_volterraKernel_sq hα_lo le_rfl)
    filter_upwards [hX_n.eq_ae 0 (zero_le : (0 : ℝ≥0) ≤ T),
      hX.eq_ae 0 (zero_le : (0 : ℝ≥0) ≤ T),
      hW.itoIntegral_zero_ae_eq hc hbi_E0,
      hW.itoIntegral_zero_ae_eq hc hbi_V0] with ω hE0 hV0 hiE0 hiV0
    simp only [NNReal.coe_zero, Pi.zero_apply] at hE0 hV0 hiE0 hiV0
    simp [normalizedError_apply, hE0, hV0, hiE0, hiV0]
  rcases eq_or_lt_of_le (t.coe_nonneg : (0 : ℝ) ≤ (t : ℝ)) with ht0_r | ht_pos
  · have ht0 : t = 0 := NNReal.eq ht0_r.symm
    subst ht0
    rw [eLpNorm_congr_ae hY0_ae]
    simp [hC_pos.le]
  · let M_ap : ℝ := (n : ℝ) ^ (α + 1 / 2) * (M_E + M_X)
    have hM_ap_nn : 0 ≤ M_ap := by positivity
    have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    have hY_ap : ∀ s ≤ T,
        (eLpNorm (normalizedError n α X_n X s) (2 * k : ℕ) P).toReal ≤ M_ap := by
      intro s hs
      have hsm : normalizedError n α X_n X s =
          (n : ℝ) ^ (α + 1 / 2) • (fun ω ↦ X_n s ω - X s ω) := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      have hsub_le : (eLpNorm (fun ω ↦ X_n s ω - X s ω) (2 * k : ℕ) P).toReal ≤ M_E + M_X :=
        (eLpNorm_sub_toReal_le h1_le_2k (hX_n_lp s hs) (hX_lp s hs)).trans
          (add_le_add (hX_n_le s hs) (hX_le s hs))
      exact mul_le_mul_of_nonneg_left hsub_le (Real.rpow_nonneg hn_pos.le _)
    let u : ℝ → ℝ := fun r ↦
      if hr : 0 ≤ r ∧ r ≤ (T : ℝ) then
        (eLpNorm (normalizedError n α X_n X ⟨r, hr.1⟩) (2 * k : ℕ) P).toReal ^ 2
      else 0
    have hu_nn : ∀ r : ℝ, 0 ≤ u r := fun r ↦ by
      dsimp only [u]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hu_le : ∀ r : ℝ, u r ≤ M_ap ^ 2 := fun r ↦ by
      dsimp only [u]
      split_ifs with hr
      · exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hY_ap ⟨r, hr.1⟩ hr.2) 2
      · exact sq_nonneg M_ap
    have hu_eval : ∀ r : ℝ≥0, r ≤ T →
        u (r : ℝ) = (eLpNorm (normalizedError n α X_n X r) (2 * k : ℕ) P).toReal ^ 2 := by
      intro r hr
      dsimp only [u]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨r.coe_nonneg, hr⟩
    let env : ℝ → ℝ := fun r ↦ if r < 0 then 0 else sSup (u '' Icc 0 (min r (T : ℝ)))
    have henv_nonempty : ∀ r : ℝ, 0 ≤ r → (u '' Icc 0 (min r (T : ℝ))).Nonempty := fun r hr ↦
      ⟨u 0, 0, ⟨le_rfl, le_min hr T.coe_nonneg⟩, rfl⟩
    have henv_bdd : ∀ r : ℝ, BddAbove (u '' Icc 0 (min r (T : ℝ))) := fun r ↦
      ⟨M_ap ^ 2, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hu_le s⟩
    have hu_le_env : ∀ r : ℝ, 0 ≤ r → r ≤ (T : ℝ) → u r ≤ env r := fun r hr hrT ↦ by
      rw [show env r = sSup (u '' Icc 0 (min r (T : ℝ))) from ite_eq_right hr.not_gt]
      exact le_csSup (henv_bdd r) ⟨r, ⟨hr, le_min le_rfl hrT⟩, rfl⟩
    have henv_nn : ∀ r : ℝ, 0 ≤ env r := fun r ↦ by
      dsimp only [env]
      split_ifs with hr
      · exact le_rfl
      · exact le_csSup_of_le (henv_bdd r) ⟨0, ⟨le_rfl, le_min (not_lt.mp hr) T.coe_nonneg⟩, rfl⟩
          (hu_nn 0)
    have henv_le : ∀ r : ℝ, env r ≤ M_ap ^ 2 := fun r ↦ by
      dsimp only [env]
      split_ifs with hr
      · exact sq_nonneg M_ap
      · exact csSup_le (henv_nonempty r (not_lt.mp hr)) fun _ ⟨s, _, hs⟩ ↦ hs ▸ hu_le s
    have henv_mono : Monotone env := by
      intro a b hab
      by_cases ha : a < 0
      · rw [show env a = 0 from ite_eq_left ha]; exact henv_nn b
      · have hb : ¬ b < 0 := ((not_lt.mp ha).trans hab).not_gt
        rw [show env a = sSup (u '' Icc 0 (min a (T : ℝ))) from ite_eq_right ha,
          show env b = sSup (u '' Icc 0 (min b (T : ℝ))) from ite_eq_right hb]
        refine csSup_le_csSup (henv_bdd b) (henv_nonempty a (not_lt.mp ha)) ?_
        exact Set.image_mono (Set.Icc_subset_Icc_right (min_le_min_right (T : ℝ) hab))
    have hK_euler_ge : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (T : ℝ) →
        (τ ^ (2 * α + 1) / (2 * α + 1) + if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * τ else 0) ≤
          K_euler := by
      intro τ hτ0 hτT
      have h1 : τ ^ (2 * α + 1) / (2 * α + 1) ≤ (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hτ0 hτT h2α1.le) h2α1.le
      have h2 : (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * τ else 0) ≤
          (if 0 ≤ α then (T : ℝ) else 0) := by
        split_ifs with hα0
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hnp : (n : ℝ) ^ (-(2 * α)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [hα0])
          calc (n : ℝ) ^ (-(2 * α)) * τ
              ≤ 1 * τ := mul_le_mul_of_nonneg_right hnp hτ0
            _ = τ := one_mul _
            _ ≤ (T : ℝ) := hτT
        · exact le_rfl
      exact add_le_add h1 h2
    have hu_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (T : ℝ) →
        u τ ≤ A + w * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s := by
      intro τ hτ0 hτT
      let τ₀ : ℝ≥0 := ⟨τ, hτ0⟩
      have hstep := euler_rate_kernel_step_bound hW hc hn hα_lo hα_hi hσ hk hX_n hX
        hX_n_lp hX_lp hC₁ hM_σ_nn hC_X_nn hM_ap_nn hX_n_le hX_grid_le hσ_X_lp
        hσ_X_le (fun t ht ↦ h_ineq1 n hn t ht) hK_euler_ge hu_eval hu_le_env henv_nn henv_le
        henv_mono (by exact_mod_cast hτT : τ₀ ≤ T)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) - 1) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h2k1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith only [hk1]
        positivity
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s :=
        intervalIntegral.integral_nonneg hτ0 fun s _ ↦ mul_nonneg (sq_nonneg _) (henv_nn s)
      have hsq1 : u τ ≤ 2 * (c₀ * (L : ℝ) *
          Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s)) ^ 2 + A := by
        rw [show u τ = (eLpNorm (normalizedError n α X_n X τ₀) (2 * k : ℕ) P).toReal ^ 2 from
          hu_eval τ₀ hτT]
        have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hstep 2
        have h2 := sq_add_le_two_mul_sq_add
          (c₀ * (L : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s))
          (C_2 + C_3)
        exact h1.trans h2
      have h3 : 2 * (c₀ * (L : ℝ) *
          Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s)) ^ 2 =
          2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
            ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s := by
        dsimp only [c₀]
        rw [mul_pow, mul_pow, Real.sq_sqrt hk_nn, Real.sq_sqrt hint_nn]
        ring
      have hrpow := euler_rate_rpow_env_bound (L := L) hn hα_lo hk henv_nn henv_le henv_mono
        hτ0 hτT
      calc u τ ≤ 2 * (c₀ * (L : ℝ) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s)) ^ 2 + A :=
          hsq1
        _ = A + 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (L : ℝ) ^ 2 *
            ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s) ^ 2 * env s := by rw [h3, add_comm]
        _ ≤ A + w * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s :=
          add_le_add le_rfl hrpow
    have henv_step := euler_rate_env_gronwall_step T.coe_nonneg hβ_pos hw_nn
      (fun _ ↦ rfl) henv_nonempty henv_nn henv_le henv_mono hu_step
    have hgron := fractional_gronwall_rpow_mittagLeffler (γ := 1) hβ_pos zero_lt_one hA_nn
      (fun s _ ↦ henv_nn s) (henv_mono.intervalIntegrable)
      (fun _ _ ↦ hw_nn) (fun _ _ _ _ _ ↦ le_rfl) henv_step (t := (t : ℝ)) ⟨ht_pos, ht⟩ le_rfl
    have ht0_r : ((t : ℝ)) ^ ((1 : ℝ) - 1) = 1 := by simp
    have hml_mono : Real.mittagLeffler β 1 (w * Real.Gamma β * (t : ℝ) ^ β) ≤
        Real.mittagLeffler β 1 (w * Real.Gamma β * (T : ℝ) ^ β) := by
      have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
      refine mittagLeffler_mono_of_nonneg hβ_pos zero_lt_one (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.coe_nonneg ht hβ_pos.le)
        (mul_nonneg hw_nn hGβ.le)
    have hsq_le_M : (eLpNorm (normalizedError n α X_n X t) (2 * k : ℕ) P).toReal ^ 2 ≤ M_sq := by
      rw [← hu_eval t ht]
      refine (hu_le_env (t : ℝ) t.coe_nonneg (by exact_mod_cast ht)).trans (hgron.trans ?_)
      rw [Real.Gamma_one, mul_one, ht0_r, mul_one]
      exact mul_le_mul_of_nonneg_left hml_mono hA_nn
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
    exact (Real.sqrt_le_sqrt hsq_le_M).trans (le_add_of_nonneg_right zero_le_one)

/-- Uniform `L^{2k}(P)` bound for `X^n_t - X_t` at rate $n^{-(\alpha + 1/2)}$. -/
theorem eLpNorm_sub_volterra_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ t ≤ T, (eLpNorm (fun ω ↦ X_n t ω - X t ω) (2 * k : ℕ) P).toReal ≤
        C * (n : ℝ) ^ (-(α + 1 / 2)) := by
  obtain ⟨C, hC_pos, hbd⟩ :=
    eLpNorm_normalizedError_two_mul_le hW hc hα_lo hα_hi X₀ hσ hk
  refine ⟨C, hC_pos, fun {n} hn {X_n X} hX_n hX t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsm : normalizedError n α X_n X t =
      (n : ℝ) ^ (α + 1 / 2) • (fun ω ↦ X_n t ω - X t ω) := rfl
  have h1 := hbd hn hX_n hX t ht
  rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h1
  calc (eLpNorm (fun ω ↦ X_n t ω - X t ω) (2 * k : ℕ) P).toReal
      = (n : ℝ) ^ (-(α + 1 / 2)) * ((n : ℝ) ^ (α + 1 / 2) *
          (eLpNorm (fun ω ↦ X_n t ω - X t ω) (2 * k : ℕ) P).toReal) := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (n : ℝ) ^ (-(α + 1 / 2)) * C :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le _)
    _ = C * (n : ℝ) ^ (-(α + 1 / 2)) := by ring

/-- `Lemma bound` / `\eqref{rate}` (`main.tex:235–240`): for any $p \ge 2$, there exists
$C_p > 0$ independent of $n \ge 1$ and $t \in [0, T]$ such that
$\mathbb{E}[|Y^n_t|^p] \le C_p$. -/
theorem eulerVolterraSolution_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ t ≤ T, ∫ ω, |normalizedError n α X_n X t ω| ^ p ∂P ≤ C_p := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge3 p
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨X_ref, hX_ref, _⟩ := exists_isVolterraSolution hW hc hα_lo hα_hi T X₀ hσ
  obtain ⟨hX_ref_lp, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX_ref k
  obtain ⟨C, hC_pos, hbd⟩ :=
    eLpNorm_normalizedError_two_mul_le hW hc hα_lo hα_hi X₀ hσ hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨C ^ p + 1, by positivity, fun {n} hn {X_n X} hX_n hX t ht ↦ ?_⟩
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  have hae := isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_ref t ht
  have hX_lp : MemLp (X t) (2 * k : ℕ) P := (hX_ref_lp t ht).ae_eq hae.symm
  have hY_lp : MemLp (normalizedError n α X_n X t) (2 * k : ℕ) P :=
    ((hX_n_lp t ht).sub hX_lp).const_mul ((n : ℝ) ^ (α + 1 / 2))
  exact (integral_rpow_abs_le_of_eLpNorm_le hY_lp hp_pos hpk hC_pos.le (hbd hn hX_n hX t ht)).trans
    (le_of_lt (lt_add_one _))

/-- Strong $L^p(P)$ error rate $\mathbb{E}[|X^n_t - X_t|^p] \le C_p n^{-p(\alpha + 1/2)}$ for
every $p \ge 2$ uniformly over $n \ge 1$ and $t \in [0, T]$. -/
theorem eulerVolterraSolution_sub_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ t ≤ T, ∫ ω, |X_n t ω - X t ω| ^ p ∂P ≤ C_p * (n : ℝ) ^ (-(p * (α + 1 / 2))) := by
  obtain ⟨C_p, hC_p, hrate⟩ := eulerVolterraSolution_rate hW hc hα_lo hα_hi X₀ hσ hp
  refine ⟨C_p, hC_p, fun {n} hn {X_n X} hX_n hX t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfn : (fun ω ↦ |normalizedError n α X_n X t ω| ^ p) =
      fun ω ↦ (n : ℝ) ^ (p * (α + 1 / 2)) * |X_n t ω - X t ω| ^ p := by
    ext ω
    rw [normalizedError_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (abs_nonneg _), ← Real.rpow_mul hn_pos.le,
      mul_comm (α + 1 / 2) p]
  have hr := hrate hn hX_n hX t ht
  rw [hfn, integral_const_mul] at hr
  calc ∫ ω, |X_n t ω - X t ω| ^ p ∂P
      = (n : ℝ) ^ (-(p * (α + 1 / 2))) *
          ((n : ℝ) ^ (p * (α + 1 / 2)) * ∫ ω, |X_n t ω - X t ω| ^ p ∂P) := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (n : ℝ) ^ (-(p * (α + 1 / 2))) * C_p :=
        mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hn_pos.le _)
    _ = C_p * (n : ℝ) ^ (-(p * (α + 1 / 2))) := by ring

/-- Cross-increment estimate `\eqref{ineq7}` (`main.tex:258–260`): for every $p \ge 2$ there
exists $C_p > 0$ such that for all $n \ge 1$ and $s, t \in [0, T]$,
$\mathbb{E}[|X^n_t - X_s|^p] \le C_p (|t - s|^{p(\alpha + 1/2)} + n^{-p(\alpha + 1/2)})$. -/
theorem eulerVolterraSolution_cross_increment_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ s ≤ T, ∀ t ≤ T,
        ∫ ω, |X_n t ω - X s ω| ^ p ∂P ≤
          C_p * (|(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) +
            (n : ℝ) ^ (-(p * (α + 1 / 2)))) := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge3 p
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨X_ref, hX_ref, _⟩ := exists_isVolterraSolution hW hc hα_lo hα_hi T X₀ hσ
  obtain ⟨hX_ref_lp, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX_ref k
  obtain ⟨C_inc, hC_inc_nn, hinc_X⟩ :=
    eLpNorm_sub_two_mul_le_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX_ref hk
  obtain ⟨C_sub, hC_sub_pos, hsub_E⟩ :=
    eLpNorm_sub_volterra_two_mul_le hW hc hα_lo hα_hi X₀ hσ hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  let C_norm : ℝ := max C_inc C_sub
  have hC_norm_pos : 0 < C_norm := lt_of_lt_of_le hC_sub_pos (le_max_right _ _)
  refine ⟨C_norm ^ p * (2 : ℝ) ^ p + 1, by positivity,
    fun {n} hn {X_n X} hX_n hX s hs t ht ↦ ?_⟩
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  have hae_t := isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_ref t ht
  have hae_s := isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_ref s hs
  have hX_t_lp : MemLp (X t) (2 * k : ℕ) P := (hX_ref_lp t ht).ae_eq hae_t.symm
  have hX_s_lp : MemLp (X s) (2 * k : ℕ) P := (hX_ref_lp s hs).ae_eq hae_s.symm
  have hdiff_lp : MemLp (fun ω ↦ X_n t ω - X s ω) (2 * k : ℕ) P :=
    (hX_n_lp t ht).sub hX_s_lp
  have hsplit_eq : (fun ω ↦ X_n t ω - X s ω) =
      (fun ω ↦ X_n t ω - X t ω) + (fun ω ↦ X t ω - X s ω) := by
    ext ω; dsimp only [Pi.add_apply]; ring
  have htri : (eLpNorm (fun ω ↦ X_n t ω - X s ω) (2 * k : ℕ) P).toReal ≤
      (eLpNorm (fun ω ↦ X_n t ω - X t ω) (2 * k : ℕ) P).toReal +
        (eLpNorm (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P).toReal := by
    rw [hsplit_eq]
    exact eLpNorm_add_toReal_le h1_le_2k ((hX_n_lp t ht).sub hX_t_lp) (hX_t_lp.sub hX_s_lp)
  have hinc_bd : (eLpNorm (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P).toReal ≤
      C_norm * |(t : ℝ) - (s : ℝ)| ^ (α + 1 / 2) := by
    have hae_ts : (fun ω ↦ X t ω - X s ω) =ᵐ[P] fun ω ↦ X_ref t ω - X_ref s ω := by
      filter_upwards [hae_t, hae_s] with ω h1 h2; rw [h1, h2]
    rw [eLpNorm_congr_ae hae_ts]
    exact (hinc_X s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hsub_bd : (eLpNorm (fun ω ↦ X_n t ω - X t ω) (2 * k : ℕ) P).toReal ≤
      C_norm * (n : ℝ) ^ (-(α + 1 / 2)) :=
    (hsub_E hn hX_n hX t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let A : ℝ := |(t : ℝ) - (s : ℝ)| ^ (α + 1 / 2)
  let B : ℝ := (n : ℝ) ^ (-(α + 1 / 2))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR_le : (eLpNorm (fun ω ↦ X_n t ω - X s ω) (2 * k : ℕ) P).toReal ≤ C_norm * (A + B) :=
    htri.trans ((add_le_add hsub_bd hinc_bd).trans_eq (by ring))
  have hint := integral_rpow_abs_le_of_eLpNorm_le hdiff_lp hp_pos hpk
    (mul_nonneg hC_norm_pos.le (add_nonneg hA_nn hB_nn)) hR_le
  have hsum_pow : (A + B) ^ p ≤ (2 : ℝ) ^ p * (A ^ p + B ^ p) := by
    have hAB_le : A + B ≤ 2 * max A B := by linarith only [le_max_left A B, le_max_right A B]
    have hm_nn : 0 ≤ max A B := le_trans hA_nn (le_max_left _ _)
    calc (A + B) ^ p
        ≤ (2 * max A B) ^ p := Real.rpow_le_rpow (add_nonneg hA_nn hB_nn) hAB_le hp_pos.le
      _ = (2 : ℝ) ^ p * (max A B) ^ p := Real.mul_rpow (by norm_num) hm_nn
      _ = (2 : ℝ) ^ p * max (A ^ p) (B ^ p) := by
          rcases le_total A B with hAB | hBA
          · rw [max_eq_right hAB, max_eq_right (Real.rpow_le_rpow hA_nn hAB hp_pos.le)]
          · rw [max_eq_left hBA, max_eq_left (Real.rpow_le_rpow hB_nn hBA hp_pos.le)]
      _ ≤ (2 : ℝ) ^ p * (A ^ p + B ^ p) :=
          mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hB_nn _))
            (le_add_of_nonneg_left (Real.rpow_nonneg hA_nn _))) (by positivity)
  have hAp : A ^ p = |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
    dsimp only [A]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm (α + 1 / 2) p]
  have hBp : B ^ p = (n : ℝ) ^ (-(p * (α + 1 / 2))) := by
    dsimp only [B]; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  rw [Real.mul_rpow hC_norm_pos.le (add_nonneg hA_nn hB_nn)] at hint
  rw [hAp, hBp] at hsum_pow
  refine hint.trans ((mul_le_mul_of_nonneg_left hsum_pow (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end

end

end Papers.arxiv_2203_02460
