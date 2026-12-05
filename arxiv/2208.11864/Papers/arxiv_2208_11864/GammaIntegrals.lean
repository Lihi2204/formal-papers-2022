/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Section 2 Technical Lemmas: Tail Comparison and Logarithmic Gamma Integrals

Formalizes the technical integral and decay lemmas in Section 2 of Navas, Pineda, and Urbina
(`arXiv:2208.11864`):

- **Lemma 2.1** (`\label{lema3.26CU}`, Cruz-Uribe & Fiorenza 2013, Lemma 3.26):
  `lemma_cruzUribe_fiorenza_3_26_first` and `lemma_cruzUribe_fiorenza_3_26_second`.
- **Lemma 2.2** (`\label{lemgamma}`, `\label{desigualdadgamma}`):
  `lemma_gamma_log_sqrt_integrable` and `lemma_gamma_log_sqrt_integral`, evaluating
  $\int_0^1 (-\log\sqrt{1 - u})^{\alpha - 1}\,du = 2^{1 - \alpha}\Gamma(\alpha) < \infty$
  for $\alpha > 0$.
- **Lemma 2.3** (`\label{leminteg}`, `\label{gammaint}`):
  `lemma_log_sqrt_integral_half_one` and `lemma_log_sqrt_integral_zero_half`, establishing
  finiteness of $\int_{1/2}^1 (-\log\sqrt{1 - u})^{\beta/2} (1 - u)^{-1/2}\,du$ and
  $\int_0^{1/2} (-\log\sqrt{1 - u})^{\beta/2} u^{-1}\,du$ for $\beta > 0$.
- **Exponential-polynomial decay bound** (`\label{expineq}`):
  `exp_rpow_mul_exp_neg_sq_le`, showing $\sup_{r \ge 0} r^\alpha e^{-c r^2} < \infty$ for
  $\alpha \ge 0$ and $c > 0$.

## Main declarations

- `Papers.«arxiv-2208.11864».lemma_cruzUribe_fiorenza_3_26_first`,
  `Papers.«arxiv-2208.11864».lemma_cruzUribe_fiorenza_3_26_second`.
- `Papers.«arxiv-2208.11864».lemma_gamma_log_sqrt_integrable`,
  `Papers.«arxiv-2208.11864».lemma_gamma_log_sqrt_integral`.
- `Papers.«arxiv-2208.11864».lemma_log_sqrt_integral_half_one`,
  `Papers.«arxiv-2208.11864».lemma_log_sqrt_integral_zero_half`.
- `Papers.«arxiv-2208.11864».exp_rpow_mul_exp_neg_sq_le`.

## Source correspondence

- `main.tex`:
  - `\label{lema3.26CU}`, `\label{3.26.1}`, `\label{3.26.2}`:
    `lemma_cruzUribe_fiorenza_3_26_first`, `lemma_cruzUribe_fiorenza_3_26_second`.
  - `\label{lemgamma}`, `\label{desigualdadgamma}`:
    `lemma_gamma_log_sqrt_integrable`, `lemma_gamma_log_sqrt_integral`.
  - `\label{leminteg}`, `\label{gammaint}`:
    `lemma_log_sqrt_integral_half_one`, `lemma_log_sqrt_integral_zero_half`.
  - `\label{expineq}`: `exp_rpow_mul_exp_neg_sq_le`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory MeasureTheory.VariableLebesgue Set

/-! ### Lemma 2.1 (Cruz-Uribe & Fiorenza 2013, Lemma 3.26) -/

section Lemma21

variable {d : ℕ}

/-- **Lemma 2.1 (first inequality)** (`\label{lema3.26CU}`, `\label{3.26.1}`):
for $\rho \in LH_\infty(\mathbb{R}^d)$ with $\rho_- > 0$, $N > 0$, $R(y) = (e + \|y\|)^{-N}$,
and $0 \le F(y) \le 1$ on $E$,
$\int_E F(y)^{\rho(y)}\,dy \le C \int_E F(y)^{\rho_\infty}\,dy + \int_E R(y)^{\rho_-}\,dy$. -/
theorem lemma_cruzUribe_fiorenza_3_26_first {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N) (hρMin : 0 < ρMin)
    (hdecay : ∀ y, |ρ y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    (hρ_lo : ∀ y, ρMin ≤ ρ y) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : AEStronglyMeasurable (fun y ↦ F y ^ ρ y) (volume.restrict E))
    (hF_bounds : ∀ y ∈ E, 0 ≤ F y ∧ F y ≤ 1)
    (hint_inf : Integrable (fun y ↦ F y ^ ρInf) (volume.restrict E))
    (hint_tail : Integrable (fun y ↦ ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin) (volume.restrict E)) :
    ∫ y in E, F y ^ ρ y ≤
      (Real.exp (C₂ * N) * ∫ y in E, F y ^ ρInf) +
        ∫ y in E, ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin :=
  integral_rpow_le_rpow_expInf_add_tail hC₂ hN hρMin hdecay hρ_lo hE hF_meas hF_bounds
    hint_inf hint_tail

/-- **Lemma 2.1 (second inequality)** (`\label{lema3.26CU}`, `\label{3.26.2}`):
under the hypotheses of Lemma 2.1,
$\int_E F(y)^{\rho_\infty}\,dy \le C \int_E F(y)^{\rho(y)}\,dy + \int_E R(y)^{\rho_-}\,dy$. -/
theorem lemma_cruzUribe_fiorenza_3_26_second {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N) (hρMin : 0 < ρMin)
    (hρInf_lo : ρMin ≤ ρInf) (hdecay : ∀ y, |ρ y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : AEStronglyMeasurable (fun y ↦ F y ^ ρInf) (volume.restrict E))
    (hF_bounds : ∀ y ∈ E, 0 ≤ F y ∧ F y ≤ 1)
    (hint_var : Integrable (fun y ↦ F y ^ ρ y) (volume.restrict E))
    (hint_tail : Integrable (fun y ↦ ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin) (volume.restrict E)) :
    ∫ y in E, F y ^ ρInf ≤
      (Real.exp (C₂ * N) * ∫ y in E, F y ^ ρ y) +
        ∫ y in E, ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin :=
  integral_rpow_expInf_le_rpow_add_tail hC₂ hN hρMin hρInf_lo hdecay hE hF_meas hF_bounds
    hint_var hint_tail

end Lemma21

/-! ### Lemmas 2.2 and 2.3: Logarithmic Gamma integrals -/

section GammaLogIntegrals

private noncomputable def expChangeVar (t : ℝ) : ℝ := 1 - Real.exp (-2 * t)

private lemma hasDerivWithinAt_expChangeVar (t : ℝ) :
    HasDerivWithinAt expChangeVar (2 * Real.exp (-2 * t)) (Set.Ioi 0) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
    (Real.hasDerivAt_exp _).comp t h1
  have h3 : HasDerivAt expChangeVar (0 - Real.exp (-2 * t) * (-2)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h2
  convert h3.hasDerivWithinAt using 1
  ring

private lemma injOn_expChangeVar : Set.InjOn expChangeVar (Set.Ioi 0) := by
  intro t₁ _ t₂ _ h
  dsimp [expChangeVar] at h
  have heq : Real.exp (-2 * t₁) = Real.exp (-2 * t₂) := by linarith
  have hmul : -2 * t₁ = -2 * t₂ := Real.exp_injective heq
  linarith

private lemma image_expChangeVar_Ioi : expChangeVar '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, expChangeVar]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · linarith [Real.exp_pos (-2 * t)]
  · rintro ⟨hu0, hu1⟩
    refine ⟨-Real.log (1 - u) / 2, ?_, ?_⟩
    · have hlog : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    · have harg : -2 * (-Real.log (1 - u) / 2) = Real.log (1 - u) := by ring
      rw [harg, Real.exp_log (by linarith)]
      ring

private lemma neg_log_sqrt_expChangeVar {t : ℝ} :
    -Real.log (Real.sqrt (1 - expChangeVar t)) = t := by
  have hsub : 1 - expChangeVar t = Real.exp (-2 * t) := by dsimp [expChangeVar]; ring
  rw [hsub, Real.sqrt_eq_rpow]
  have hsqrt : Real.exp (-2 * t) ^ ((1 : ℝ) / 2) = Real.exp (-t) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hsqrt, Real.log_exp]
  ring

private lemma image_two_mul_Ioi : (fun t : ℝ ↦ 2 * t) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩; linarith
  · intro hs; exact ⟨s / 2, by linarith, by ring⟩

private lemma gamma_scaled_integrable_and_eq {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ (2 * Real.exp (-2 * t)) * t ^ (α - 1)) (volume.restrict (Set.Ioi 0)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (2 * Real.exp (-2 * t)) * t ^ (α - 1) =
        (2 : ℝ) ^ (1 - α) * Real.Gamma α := by
  have hconv : Integrable (fun s : ℝ ↦ Real.exp (-s) * s ^ (α - 1))
      (volume.restrict (Set.Ioi 0)) := Real.GammaIntegral_convergent hα
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ 2 * x) 2 (Set.Ioi 0) t :=
    fun t _ ↦ ((hasDerivAt_id t).const_mul 2 |>.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ 2 * x) (Set.Ioi 0) := fun _ _ _ _ h ↦ by linarith
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun s : ℝ ↦ Real.exp (-s) * s ^ (α - 1))
  rw [image_two_mul_Ioi] at himg
  have hint_scaled : Integrable (fun t : ℝ ↦ |(2 : ℝ)| • (Real.exp (-(2 * t)) * (2 * t) ^ (α - 1)))
      (volume.restrict (Set.Ioi 0)) := himg.mp hconv
  have hfactor : ∀ t ∈ Set.Ioi (0 : ℝ),
      (2 * Real.exp (-2 * t)) * t ^ (α - 1) =
        (2 : ℝ) ^ (1 - α) * (|(2 : ℝ)| • (Real.exp (-(2 * t)) * (2 * t) ^ (α - 1))) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    have hpow : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_sub_cancel', sub_self,
        Real.rpow_zero]
    calc (2 * Real.exp (-2 * t)) * t ^ (α - 1)
        = ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1)) * (2 * Real.exp (-2 * t) * t ^ (α - 1)) := by
            rw [hpow, one_mul]
      _ = (2 : ℝ) ^ (1 - α) * (2 * (Real.exp (-(2 * t)) * ((2 : ℝ) ^ (α - 1) * t ^ (α - 1)))) := by
            ring_nf
  have hint_main : Integrable (fun t : ℝ ↦ (2 * Real.exp (-2 * t)) * t ^ (α - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (hint_scaled.const_mul ((2 : ℝ) ^ (1 - α))).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hfactor t ht).symm)
  refine ⟨hint_main, ?_⟩
  have heq_int := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun s : ℝ ↦ Real.exp (-s) * s ^ (α - 1))
  rw [image_two_mul_Ioi] at heq_int
  calc ∫ t in Set.Ioi (0 : ℝ), (2 * Real.exp (-2 * t)) * t ^ (α - 1)
      = ∫ t in Set.Ioi (0 : ℝ),
          (2 : ℝ) ^ (1 - α) * (|(2 : ℝ)| • (Real.exp (-(2 * t)) * (2 * t) ^ (α - 1))) :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hfactor)
    _ = (2 : ℝ) ^ (1 - α) *
          ∫ t in Set.Ioi (0 : ℝ), |(2 : ℝ)| • (Real.exp (-(2 * t)) * (2 * t) ^ (α - 1)) :=
        integral_const_mul _ _
    _ = (2 : ℝ) ^ (1 - α) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ (α - 1) := by
        rw [← heq_int]
    _ = (2 : ℝ) ^ (1 - α) * Real.Gamma α := by
        rw [Real.Gamma_eq_integral hα]

/-- **Lemma 2.2 (integrability)** (`\label{lemgamma}`): for every $\alpha > 0$,
$u \mapsto (-\log\sqrt{1 - u})^{\alpha - 1}$ is Lebesgue integrable on $(0, 1)$. -/
theorem lemma_gamma_log_sqrt_integrable {α : ℝ} (hα : 0 < α) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (α - 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_expChangeVar t) injOn_expChangeVar
    (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (α - 1))
  rw [image_expChangeVar_Ioi] at himg
  refine himg.mpr ?_
  have hint := (gamma_scaled_integrable_and_eq hα).1
  refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _)), smul_eq_mul, neg_log_sqrt_expChangeVar]

/-- **Lemma 2.2 (exact evaluation)** (`\label{lemgamma}`, `\label{desigualdadgamma}`):
for every $\alpha > 0$,
$\int_0^1 (-\log\sqrt{1 - u})^{\alpha - 1}\,du = 2^{1 - \alpha}\Gamma(\alpha)$. -/
theorem lemma_gamma_log_sqrt_integral {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - u))) ^ (α - 1) =
      (2 : ℝ) ^ (1 - α) * Real.Gamma α := by
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_expChangeVar t) injOn_expChangeVar
    (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (α - 1))
  rw [image_expChangeVar_Ioi] at heq
  rw [heq, ← (gamma_scaled_integrable_and_eq hα).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _)), smul_eq_mul, neg_log_sqrt_expChangeVar]

/-- **Lemma 2.3 (i)** (`\label{leminteg}`): for every $\beta > 0$,
$u \mapsto (-\log\sqrt{1 - u})^{\beta/2} / \sqrt{1 - u}$ is integrable on $(1/2, 1)$. -/
theorem lemma_log_sqrt_integral_half_one {β : ℝ} (hβ : 0 < β) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u))
      (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)) := by
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_expChangeVar t) injOn_expChangeVar
    (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u))
  rw [image_expChangeVar_Ioi] at himg
  have hconv : Integrable (fun t : ℝ ↦ Real.exp (-t) * t ^ ((β / 2 + 1) - 1))
      (volume.restrict (Set.Ioi 0)) :=
    Real.GammaIntegral_convergent (by positivity)
  have hint_ioo : Integrable
      (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine himg.mpr ((hconv.const_mul 2).congr (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    have hsub : 1 - expChangeVar t = Real.exp (-2 * t) := by dsimp [expChangeVar]; ring
    have hsqrt : Real.sqrt (1 - expChangeVar t) = Real.exp (-t) := by
      rw [hsub, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _)), smul_eq_mul,
      neg_log_sqrt_expChangeVar, hsqrt]
    have hexp_eq : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_sub_cancel_right, hexp_eq]
    field_simp [(Real.exp_pos (-t)).ne']
  exact hint_ioo.mono_measure
    (Measure.restrict_mono (Set.Ioo_subset_Ioo (by norm_num) le_rfl) le_rfl)

private lemma neg_log_sqrt_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (Real.sqrt (1 - u)) ≤ u := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hexp_le : Real.exp (-2 * u) ≤ 1 - u := by
    have hbound : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 * u by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero] at hconv
    have hlin : (1 - 2 * u) * 1 + 2 * u * Real.exp (-1) ≤ 1 - u := by nlinarith
    have hneg : -(2 * u) = -2 * u := by ring
    rw [hneg] at hconv
    linarith
  have hlog_le : Real.log (Real.sqrt (1 - u)) ≥ -u := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow h1u_pos]
    have hlog1u : -2 * u ≤ Real.log (1 - u) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h1
    linarith
  linarith

/-- **Lemma 2.3 (ii)** (`\label{leminteg}`, `\label{gammaint}`): for every $\beta > 0$,
$u \mapsto (-\log\sqrt{1 - u})^{\beta/2} / u$ is integrable on $(0, 1/2)$. -/
theorem lemma_log_sqrt_integral_zero_half {β : ℝ} (hβ : 0 < β) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u)
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) := by
  have hdom : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1))
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
    (lemma_gamma_log_sqrt_integrable (half_pos hβ)).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl (by norm_num)) le_rfl)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u)
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u)
        (Set.Ioo (0 : ℝ) (1 / 2)) := by
      refine ContinuousOn.div ?_ continuous_id.continuousOn (fun u hu ↦ hu.1.ne')
      refine ContinuousOn.rpow_const ?_ (fun u hu ↦ Or.inl ?_)
      · refine ContinuousOn.neg (ContinuousOn.log ?_ (fun u hu ↦ ?_))
        · exact ((continuous_const.sub continuous_id).sqrt).continuousOn
        · exact (Real.sqrt_pos.mpr (by linarith [hu.2])).ne'
      · have hlt : Real.sqrt (1 - u) < 1 := by
          rw [Real.sqrt_lt' zero_lt_one]
          linarith [hu.1]
        have hpos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith [hu.2])
        linarith [Real.log_neg hpos hlt]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1u_pos : 0 < 1 - u := by linarith [hu.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u_pos
  have hsqrt_lt1 : Real.sqrt (1 - u) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith [hu.1]
  have hL_pos : 0 < -Real.log (Real.sqrt (1 - u)) := by
    linarith [Real.log_neg hsqrt_pos hsqrt_lt1]
  have hratio : -Real.log (Real.sqrt (1 - u)) / u ≤ 1 :=
    (div_le_one hu.1).mpr (neg_log_sqrt_one_sub_le hu.1.le hu.2.le)
  have hnonneg : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u :=
    div_nonneg (Real.rpow_nonneg hL_pos.le _) hu.1.le
  rw [Real.norm_of_nonneg hnonneg]
  calc (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u
      = (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
          (-Real.log (Real.sqrt (1 - u)) / u) := by
        rw [Real.rpow_sub hL_pos, Real.rpow_one]
        field_simp [hL_pos.ne', hu.1.ne']
        exact (div_self (neg_ne_zero.mp hL_pos.ne')).symm
    _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) * 1 :=
        mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hL_pos.le _)
    _ = (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) := mul_one _

end GammaLogIntegrals

/-! ### Exponential-polynomial decay bound (`\label{expineq}`) -/

section ExpDecay

/-- **Exponential-polynomial decay bound** (`\label{expineq}`, line 379):
for every $\alpha \ge 0$ and $c > 0$, there exists $C > 0$ such that
$r^\alpha e^{-c r^2} \le C$ for all $r \ge 0$. -/
theorem exp_rpow_mul_exp_neg_sq_le {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ^ α * Real.exp (-c * r ^ 2) ≤ C := by
  let k : ℕ := Nat.ceil (α / 2) + 1
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hα_le : α ≤ 2 * (k : ℝ) := by
    have hceil : α / 2 ≤ (Nat.ceil (α / 2) : ℝ) := Nat.le_ceil _
    have hpush : ((Nat.ceil (α / 2) + 1 : ℕ) : ℝ) = (Nat.ceil (α / 2) : ℝ) + 1 := by
      push_cast; ring
    dsimp [k]
    linarith
  let C : ℝ := max 1 (((k : ℝ) / c) ^ k)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have hrpow : r ^ α ≤ 1 := Real.rpow_le_one hr hr1 hα
    have hexp : Real.exp (-c * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc r ^ α * Real.exp (-c * r ^ 2) ≤ 1 * 1 :=
          mul_le_mul hrpow hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
      _ ≤ C := le_max_left _ _
  · push Not at hr1
    have hrpow_le : r ^ α ≤ r ^ (2 * k) := by
      calc r ^ α ≤ r ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr1.le hα_le
        _ = r ^ (2 * k) := by norm_cast
    have hexp_ge : (c * r ^ 2 / (k : ℝ)) ^ k ≤ Real.exp (c * r ^ 2) := by
      have h1 : c * r ^ 2 / (k : ℝ) ≤ Real.exp (c * r ^ 2 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (c * r ^ 2 / (k : ℝ))]
      calc (c * r ^ 2 / (k : ℝ)) ^ k
          ≤ (Real.exp (c * r ^ 2 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (c * r ^ 2 / (k : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (c * r ^ 2) := by
            congr 1; field_simp [hk_pos.ne']
    have hprod_le : (c / (k : ℝ)) ^ k * r ^ (2 * k) ≤ Real.exp (c * r ^ 2) := by
      calc (c / (k : ℝ)) ^ k * r ^ (2 * k)
          = (c / (k : ℝ)) ^ k * (r ^ 2) ^ k := by rw [pow_mul']; ring
        _ = (c * r ^ 2 / (k : ℝ)) ^ k := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ Real.exp (c * r ^ 2) := hexp_ge
    calc r ^ α * Real.exp (-c * r ^ 2)
        ≤ r ^ (2 * k) * Real.exp (-c * r ^ 2) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
      _ ≤ (((k : ℝ) / c) ^ k * Real.exp (c * r ^ 2)) * Real.exp (-c * r ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hinv : ((k : ℝ) / c) ^ k * ((c / (k : ℝ)) ^ k * r ^ (2 * k)) = r ^ (2 * k) := by
            rw [← mul_assoc, ← mul_pow]
            have hbase : ((k : ℝ) / c) * (c / (k : ℝ)) = 1 := by
              field_simp [hc.ne', hk_pos.ne']
            rw [hbase, one_pow, one_mul]
          calc r ^ (2 * k) = ((k : ℝ) / c) ^ k * ((c / (k : ℝ)) ^ k * r ^ (2 * k)) := hinv.symm
            _ ≤ ((k : ℝ) / c) ^ k * Real.exp (c * r ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((k : ℝ) / c) ^ k * Real.exp (c * r ^ 2 + -c * r ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = ((k : ℝ) / c) ^ k := by
          have hzero : c * r ^ 2 + -c * r ^ 2 = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
      _ ≤ C := le_max_right _ _

end ExpDecay

end Papers.arxiv_2208_11864
