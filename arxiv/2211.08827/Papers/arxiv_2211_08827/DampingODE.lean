module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kozachek, Alexey Bobtsov, and
   Nikolay Nikolaev, "Adaptive observer for a nonlinear system with partially unknown state
   matrix and delayed measurements", arXiv:2211.08827, https://arxiv.org/abs/2211.08827.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtremumDemodulation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Damped Linear ODEs, Low-Pass Filters, Persistent Excitation, and 3-Stage Filter Decay

Analytic ODE and persistent-excitation foundations supporting the adaptive observer design in
Kozachek–Bobtsov–Nikolaev (`arXiv:2211.08827`):

1. **Damped inhomogeneous linear ODEs on `Ici t₀` in any real normed space `E`**:
   explicit variation-of-constants solution `Papers.arxiv_2211_08827.dampedLinearSol`,
   differentiation `Papers.arxiv_2211_08827.hasDerivWithinAt_dampedLinearSol`, uniqueness
   `Papers.arxiv_2211_08827.eq_dampedLinearSol_of_hasDerivWithinAt`, homogeneous specialization
   `Papers.arxiv_2211_08827.eq_exp_neg_integral_smul_of_damped_hom`, integral norm bound
   `Papers.arxiv_2211_08827.norm_le_exp_neg_integral_add_integral`, and divergence criterion
   `Papers.arxiv_2211_08827.tendsto_zero_of_damped_hom_of_tendsto_integral`.
2. **First-order scalar and vector low-pass filter solutions on `Ici t₀`**:
   `Papers.arxiv_2211_08827.lowPassFilterCurve`,
   `Papers.arxiv_2211_08827.hasDerivWithinAt_lowPassFilterCurve`,
   `Papers.arxiv_2211_08827.isLowPassFilterSolOn_lowPassFilterCurve`, and uniqueness
   `Papers.arxiv_2211_08827.eq_lowPassFilterCurve_of_isLowPassFilterSolOn` bridged to
   `ODE.IsLowPassFilterSolOn`.
3. **Persistent excitation and exponential decay**:
   `Papers.arxiv_2211_08827.IsPersistentlyExcitingOn`, integral and exponential damping bounds
   (`Papers.arxiv_2211_08827.integral_ge_of_isPersistentlyExcitingOn`,
   `Papers.arxiv_2211_08827.exp_neg_integral_le_of_isPersistentlyExcitingOn`), elementary
   `u * exp (-ρ * u)` absorption `Papers.arxiv_2211_08827.mul_exp_neg_le_exp_neg_half`, and
   exponential decay / convergence for homogeneous and exponentially perturbed damped linear ODEs
   (`Papers.arxiv_2211_08827.norm_damped_hom_exp_decay_of_pe`,
   `Papers.arxiv_2211_08827.tendsto_zero_of_damped_hom_of_pe`,
   `Papers.arxiv_2211_08827.norm_damped_exp_perturbed_decay_of_pe`,
   `Papers.arxiv_2211_08827.tendsto_zero_of_damped_exp_perturbed_of_pe`).
4. **3-stage homogeneous filter decay**:
   closed-form third-stage solution `Papers.arxiv_2211_08827.threeStageHomSol`, uniqueness
   `Papers.arxiv_2211_08827.eq_threeStageHomSol_of_hasDerivWithinAt`, and half-rate exponential
   envelope `Papers.arxiv_2211_08827.abs_threeStageHomSol_le_exp`.
5. **Pure sinusoid persistent excitation**:
   `Papers.arxiv_2211_08827.isPersistentlyExcitingOn_sq_sin_cos` and stability under
   exponentially decaying perturbations
   `Papers.arxiv_2211_08827.eventually_isPersistentlyExcitingOn_of_tendsto_harmonic`.

## Main declarations

- `Papers.arxiv_2211_08827.dampedLinearSol`, `Papers.arxiv_2211_08827.dampedLinearSol_def`,
  `Papers.arxiv_2211_08827.dampedLinearSol_apply`,
  `Papers.arxiv_2211_08827.dampedLinearSol_self`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_dampedLinearSol`,
  `Papers.arxiv_2211_08827.eq_dampedLinearSol_of_hasDerivWithinAt`,
  `Papers.arxiv_2211_08827.eq_exp_neg_integral_smul_of_damped_hom`,
  `Papers.arxiv_2211_08827.norm_le_exp_neg_integral_add_integral`,
  `Papers.arxiv_2211_08827.tendsto_zero_of_damped_hom_of_tendsto_integral`.
- `Papers.arxiv_2211_08827.lowPassFilterCurve`,
  `Papers.arxiv_2211_08827.lowPassFilterCurve_def`,
  `Papers.arxiv_2211_08827.lowPassFilterCurve_apply`,
  `Papers.arxiv_2211_08827.lowPassFilterCurve_self`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_lowPassFilterCurve`,
  `Papers.arxiv_2211_08827.isLowPassFilterSolOn_lowPassFilterCurve`,
  `Papers.arxiv_2211_08827.eq_lowPassFilterCurve_of_isLowPassFilterSolOn`.
- `Papers.arxiv_2211_08827.IsPersistentlyExcitingOn`,
  `Papers.arxiv_2211_08827.isPersistentlyExcitingOn_def`,
  `Papers.arxiv_2211_08827.isPersistentlyExcitingOn_iff`,
  `Papers.arxiv_2211_08827.integral_ge_of_isPersistentlyExcitingOn`,
  `Papers.arxiv_2211_08827.exp_neg_integral_le_of_isPersistentlyExcitingOn`,
  `Papers.arxiv_2211_08827.mul_exp_neg_le_exp_neg_half`,
  `Papers.arxiv_2211_08827.norm_damped_hom_exp_decay_of_pe`,
  `Papers.arxiv_2211_08827.tendsto_zero_of_damped_hom_of_pe`,
  `Papers.arxiv_2211_08827.norm_damped_exp_perturbed_decay_of_pe`,
  `Papers.arxiv_2211_08827.tendsto_zero_of_damped_exp_perturbed_of_pe`.
- `Papers.arxiv_2211_08827.threeStageHomSol`, `Papers.arxiv_2211_08827.threeStageHomSol_def`,
  `Papers.arxiv_2211_08827.threeStageHomSol_apply`,
  `Papers.arxiv_2211_08827.threeStageHomSol_self`,
  `Papers.arxiv_2211_08827.eq_threeStageHomSol_of_hasDerivWithinAt`,
  `Papers.arxiv_2211_08827.abs_threeStageHomSol_le_exp`.
- `Papers.arxiv_2211_08827.isPersistentlyExcitingOn_sq_sin_cos`,
  `Papers.arxiv_2211_08827.eventually_isPersistentlyExcitingOn_of_tendsto_harmonic`.

## Source correspondence

`ifacconf.tex`:
- Section 3.2: 3-stage LTI filter decay and
  scalar gradient estimator error convergence under squared-regressor persistent excitation.
- Section 3.3 (first-order filter and DREM estimator): low-pass filter ODE representation and
  exponential decay of parameter estimation errors.
- Section 3.4: scalar homogeneous damped ODE.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08827

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### 1. Damped Inhomogeneous Linear ODEs on `Ici t₀` -/

section DampedLinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit variation-of-constants curve on `ℝ` for the damped inhomogeneous linear ODE
`z'(t) = -c(t) • z(t) + g(t)` with initial value `z₀` at time `t₀`. -/
@[expose] def dampedLinearSol (c : ℝ → ℝ) (g : ℝ → E) (t₀ : ℝ) (z₀ : E) (t : ℝ) : E :=
  Real.exp (-∫ τ in t₀..t, c τ) • z₀ + ∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) • g s

theorem dampedLinearSol_def (c : ℝ → ℝ) (g : ℝ → E) (t₀ : ℝ) (z₀ : E) :
    dampedLinearSol c g t₀ z₀ =
      fun t ↦ Real.exp (-∫ τ in t₀..t, c τ) • z₀ +
        ∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) • g s := rfl

@[simp, grind =]
theorem dampedLinearSol_apply (c : ℝ → ℝ) (g : ℝ → E) (t₀ : ℝ) (z₀ : E) (t : ℝ) :
    dampedLinearSol c g t₀ z₀ t =
      Real.exp (-∫ τ in t₀..t, c τ) • z₀ + ∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) • g s :=
  rfl

theorem dampedLinearSol_self (c : ℝ → ℝ) (g : ℝ → E) (t₀ : ℝ) (z₀ : E) :
    dampedLinearSol c g t₀ z₀ t₀ = z₀ := by
  simp [dampedLinearSol_apply]

private lemma dampedLinearSol_congr_ext {c : ℝ → ℝ} {g : ℝ → E} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) (hg : ContinuousOn g (Ici t₀)) (z₀ : E) :
    let c' : ℝ → ℝ := fun τ ↦ c (max t₀ τ)
    let g' : ℝ → E := fun τ ↦ g (max t₀ τ)
    Continuous c' ∧ Continuous g' ∧
      ∀ u ∈ Ici t₀, dampedLinearSol c g t₀ z₀ u = dampedLinearSol c' g' t₀ z₀ u := by
  refine ⟨hc.comp_continuous (continuous_const.max continuous_id) fun τ ↦ le_max_left t₀ τ,
    hg.comp_continuous (continuous_const.max continuous_id) fun τ ↦ le_max_left t₀ τ, ?_⟩
  intro u hu
  have hcext : ∀ τ ∈ uIcc t₀ u, c τ = c (max t₀ τ) := fun τ hτ ↦ by
    rw [uIcc_of_le hu] at hτ
    rw [max_eq_right hτ.1]
  have hint_c : ∫ τ in t₀..u, c τ = ∫ τ in t₀..u, c (max t₀ τ) :=
    intervalIntegral.integral_congr hcext
  have hint_g : (∫ s in t₀..u, Real.exp (-∫ τ in s..u, c τ) • g s) =
      ∫ s in t₀..u, Real.exp (-∫ τ in s..u, c (max t₀ τ)) • g (max t₀ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu] at hs
    have hsu : ∫ τ in s..u, c τ = ∫ τ in s..u, c (max t₀ τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.2] at hτ
      rw [max_eq_right (hs.1.trans hτ.1)]
    rw [hsu, max_eq_right hs.1]
  simp only [dampedLinearSol_apply, hint_c, hint_g]

private lemma hasDerivAt_dampedLinearSol_continuous [CompleteSpace E] {c : ℝ → ℝ} {g : ℝ → E}
    (hc : Continuous c) (hg : Continuous g) (t₀ : ℝ) (z₀ : E) (t : ℝ) :
    HasDerivAt (dampedLinearSol c g t₀ z₀) (-c t • dampedLinearSol c g t₀ z₀ t + g t) t := by
  let C : ℝ → ℝ := fun u ↦ ∫ τ in t₀..u, c τ
  let H : ℝ → E := fun u ↦ ∫ s in t₀..u, Real.exp (C s) • g s
  have hC : ∀ u, HasDerivAt C (c u) u := fun u ↦ (hc.integral_hasStrictDerivAt t₀ u).hasDerivAt
  have hC_cont : Continuous C := continuous_iff_continuousAt.mpr fun u ↦ (hC u).continuousAt
  have hfg_cont : Continuous (fun s ↦ Real.exp (C s) • g s) :=
    (Real.continuous_exp.comp hC_cont).smul hg
  have hH : HasDerivAt H (Real.exp (C t) • g t) t :=
    (hfg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hsol_eq : ∀ u, dampedLinearSol c g t₀ z₀ u = Real.exp (-C u) • (z₀ + H u) := fun u ↦ by
    have hsub : ∀ s, Real.exp (-∫ τ in s..u, c τ) • g s =
        Real.exp (-C u) • (Real.exp (C s) • g s) := fun s ↦ by
      have hadj : C s + ∫ τ in s..u, c τ = C u :=
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable t₀ s)
          (hc.intervalIntegrable s u)
      have hexp : -∫ τ in s..u, c τ = -C u + C s := by linarith
      rw [hexp, Real.exp_add, mul_smul]
    simp only [dampedLinearSol_apply, C, H, hsub, intervalIntegral.integral_smul, smul_add]
  have hderiv := ((hC t).neg.exp).smul ((hasDerivAt_const t z₀).add hH)
  refine (hderiv.congr_of_eventuallyEq (Eventually.of_forall hsol_eq)).congr_deriv ?_
  rw [hsol_eq t]
  dsimp only [Pi.add_apply, Pi.neg_apply]
  rw [zero_add, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    smul_smul, add_comm, mul_comm (Real.exp (-C t)), neg_mul]

/-- If `c : ℝ → ℝ` and `g : ℝ → E` are continuous on `Ici t₀` and `E` is a real Banach space,
then `dampedLinearSol c g t₀ z₀` solves `z'(t) = -c(t) • z(t) + g(t)` within `Ici t₀` for every
`t ∈ Ici t₀`. -/
theorem hasDerivWithinAt_dampedLinearSol [CompleteSpace E] {c : ℝ → ℝ} {g : ℝ → E} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) (hg : ContinuousOn g (Ici t₀)) (z₀ : E)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (dampedLinearSol c g t₀ z₀)
      (-c t • dampedLinearSol c g t₀ z₀ t + g t) (Ici t₀) t := by
  obtain ⟨hc', hg', heq⟩ := dampedLinearSol_congr_ext hc hg z₀
  have hd := (hasDerivAt_dampedLinearSol_continuous hc' hg' t₀ z₀ t).hasDerivWithinAt (s := Ici t₀)
  have hmax : max t₀ t = t := max_eq_right ht
  rw [hmax, ← heq t ht] at hd
  exact hd.congr heq (heq t ht)

/-- Uniqueness on `Ici t₀` for damped inhomogeneous linear ODEs: if `c` and `g` are continuous on
`Ici t₀`, `E` is a real Banach space, and `z'(t) = -c(t) • z(t) + g(t)` within `Ici t₀`, then
`z t = dampedLinearSol c g t₀ (z t₀) t` for every `t ∈ Ici t₀`. -/
theorem eq_dampedLinearSol_of_hasDerivWithinAt [CompleteSpace E] {c : ℝ → ℝ} {g : ℝ → E} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) (hg : ContinuousOn g (Ici t₀)) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t + g t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    z t = dampedLinearSol c g t₀ (z t₀) t := by
  let w : ℝ → E := fun u ↦ z u - dampedLinearSol c g t₀ (z t₀) u
  have hw : ∀ u ∈ Ici t₀, HasDerivWithinAt w (-c u • w u) (Ici t₀) u := fun u hu ↦ by
    have hd := (hz u hu).sub (hasDerivWithinAt_dampedLinearSol hc hg (z t₀) hu)
    refine hd.congr_deriv ?_
    dsimp only [w]
    module
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hc.neg hw
    self_mem_Ici ht
  have hw0 : w t₀ = 0 := by simp [w]
  rw [hw0, smul_zero] at hsol
  exact sub_eq_zero.mp hsol

/-- Closed-form exponential solution for homogeneous damped linear ODEs on `Ici t₀`: if `c` is
continuous on `Ici t₀` and `z'(t) = -c(t) • z(t)` within `Ici t₀`, then
`z t = Real.exp (-∫ τ in t₀..t, c τ) • z t₀` for every `t ∈ Ici t₀`. -/
theorem eq_exp_neg_integral_smul_of_damped_hom {c : ℝ → ℝ} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    z t = Real.exp (-∫ τ in t₀..t, c τ) • z t₀ := by
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hc.neg hz
    self_mem_Ici ht
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using hsol

/-- Integral norm bound for damped inhomogeneous linear ODEs on `Ici t₀`: if `c` and `g` are
continuous on `Ici t₀`, `E` is a real Banach space, and `z'(t) = -c(t) • z(t) + g(t)` within
`Ici t₀`, then for every `t ≥ t₀`,
`‖z t‖ ≤ Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖ +`
`∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖`. -/
theorem norm_le_exp_neg_integral_add_integral [CompleteSpace E] {c : ℝ → ℝ} {g : ℝ → E} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) (hg : ContinuousOn g (Ici t₀)) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t + g t) (Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖z t‖ ≤ Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖ +
      ∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖ := by
  rw [eq_dampedLinearSol_of_hasDerivWithinAt hc hg hz ht, dampedLinearSol_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · refine (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq ?_
    congr 1
    funext s
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Asymptotic convergence to zero for homogeneous damped linear ODEs with divergent damping
integral: if `c` is continuous on `Ici t₀`, `z'(t) = -c(t) • z(t)` within `Ici t₀`, and
`∫ τ in t₀..t, c τ → +∞` as `t → +∞`, then `z t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_damped_hom_of_tendsto_integral {c : ℝ → ℝ} {t₀ : ℝ}
    (hc : ContinuousOn c (Ici t₀)) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t) (Ici t₀) t)
    (hint : Tendsto (fun t ↦ ∫ τ in t₀..t, c τ) atTop atTop) :
    Tendsto z atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-∫ τ in t₀..t, c τ) • z t₀) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t ↦ -∫ τ in t₀..t, c τ) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hint
    simpa only [Function.comp_def, zero_smul] using
      (Real.tendsto_exp_atBot.comp hneg).smul_const (z t₀)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (eq_exp_neg_integral_smul_of_damped_hom hc hz ht).symm

end DampedLinearODE

/-! ### 2. First-Order Scalar and Vector Low-Pass Filter Solutions on `Ici t₀` -/

section LowPassFilter

/-- Explicit solution curve on `ℝ` for the first-order low-pass filter ODE
`z'(t) = -lam • z(t) + lam • u(t)` starting at `z₀` at time `t₀`. -/
@[expose] def lowPassFilterCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (u : ℝ → E) (t₀ : ℝ) (z₀ : E) : ℝ → E :=
  dampedLinearSol (fun _ ↦ lam) (fun s ↦ lam • u s) t₀ z₀

theorem lowPassFilterCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (u : ℝ → E) (t₀ : ℝ) (z₀ : E) :
    lowPassFilterCurve lam u t₀ z₀ =
      dampedLinearSol (fun _ ↦ lam) (fun s ↦ lam • u s) t₀ z₀ := rfl

@[simp, grind =]
theorem lowPassFilterCurve_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (u : ℝ → E) (t₀ : ℝ) (z₀ : E) (t : ℝ) :
    lowPassFilterCurve lam u t₀ z₀ t =
      Real.exp (-(lam * (t - t₀))) • z₀ +
        ∫ s in t₀..t, Real.exp (-(lam * (t - s))) • lam • u s := by
  simp only [lowPassFilterCurve_def, dampedLinearSol_apply, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

theorem lowPassFilterCurve_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (u : ℝ → E) (t₀ : ℝ) (z₀ : E) :
    lowPassFilterCurve lam u t₀ z₀ t₀ = z₀ := by
  simp

/-- If `u : ℝ → E` is continuous on `Ici t₀` and `E` is a real Banach space, then
`lowPassFilterCurve lam u t₀ z₀` solves `z'(t) = -lam • z(t) + lam • u(t)` within `Ici t₀` for
every `t ∈ Ici t₀`. -/
theorem hasDerivWithinAt_lowPassFilterCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (lam : ℝ) {u : ℝ → E} {t₀ : ℝ} (hu : ContinuousOn u (Ici t₀)) (z₀ : E)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (lowPassFilterCurve lam u t₀ z₀)
      (-lam • lowPassFilterCurve lam u t₀ z₀ t + lam • u t) (Ici t₀) t := by
  rw [lowPassFilterCurve_def]
  exact hasDerivWithinAt_dampedLinearSol continuousOn_const (continuousOn_const.smul hu) z₀ ht

/-- For scalar inputs `u : ℝ → ℝ` continuous on `Ici t₀`, `lowPassFilterCurve lam u t₀ z₀`
satisfies `ODE.IsLowPassFilterSolOn lam u (lowPassFilterCurve lam u t₀ z₀) (Ici t₀)`. -/
theorem isLowPassFilterSolOn_lowPassFilterCurve (lam : ℝ) {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContinuousOn u (Ici t₀)) (z₀ : ℝ) :
    ODE.IsLowPassFilterSolOn lam u (lowPassFilterCurve lam u t₀ z₀) (Ici t₀) := by
  rw [ODE.isLowPassFilterSolOn_iff]
  intro t ht
  simpa only [smul_eq_mul] using hasDerivWithinAt_lowPassFilterCurve lam hu z₀ ht

/-- Uniqueness for scalar low-pass filter solutions on `Ici t₀`: any solution `U` of
`ODE.IsLowPassFilterSolOn lam u U (Ici t₀)` with `u` continuous on `Ici t₀` equals
`lowPassFilterCurve lam u t₀ (U t₀)` on `Ici t₀`. -/
theorem eq_lowPassFilterCurve_of_isLowPassFilterSolOn {lam : ℝ} {u U : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContinuousOn u (Ici t₀)) (hU : ODE.IsLowPassFilterSolOn lam u U (Ici t₀))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    U t = lowPassFilterCurve lam u t₀ (U t₀) t := by
  rw [lowPassFilterCurve_def]
  rw [ODE.isLowPassFilterSolOn_iff] at hU
  exact eq_dampedLinearSol_of_hasDerivWithinAt continuousOn_const (continuousOn_const.mul hu)
    (fun s hs ↦ by convert hU s hs using 1) ht

end LowPassFilter

/-! ### 3. Persistent Excitation and Exponential Decay -/

section PersistentExcitation

/-- Persistent excitation on `[t₀, ∞)` with window `T > 0` and excitation level `α > 0`:
`c` is continuous and nonnegative on `Ici t₀` and satisfies `α ≤ ∫ τ in t..(t + T), c τ` for every
`t ∈ Ici t₀`. -/
@[expose] def IsPersistentlyExcitingOn (c : ℝ → ℝ) (t₀ T α : ℝ) : Prop :=
  0 < T ∧ 0 < α ∧ ContinuousOn c (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 ≤ c t) ∧
    ∀ t ∈ Ici t₀, α ≤ ∫ τ in t..(t + T), c τ

theorem isPersistentlyExcitingOn_def (c : ℝ → ℝ) (t₀ T α : ℝ) :
    IsPersistentlyExcitingOn c t₀ T α =
      (0 < T ∧ 0 < α ∧ ContinuousOn c (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 ≤ c t) ∧
        ∀ t ∈ Ici t₀, α ≤ ∫ τ in t..(t + T), c τ) := rfl

@[simp, grind =]
theorem isPersistentlyExcitingOn_iff (c : ℝ → ℝ) (t₀ T α : ℝ) :
    IsPersistentlyExcitingOn c t₀ T α ↔
      0 < T ∧ 0 < α ∧ ContinuousOn c (Ici t₀) ∧ (∀ t, t₀ ≤ t → 0 ≤ c t) ∧
        ∀ t, t₀ ≤ t → α ≤ ∫ τ in t..(t + T), c τ := Iff.rfl

private lemma intervalIntegrable_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ a b : ℝ} (hf : ContinuousOn f (Ici t₀)) (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab

private lemma tendsto_exp_neg_mul_sub_atTop {r : ℝ} (hr : 0 < r) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ ↦ -r * (t - t₀)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hr)
  simpa only [Function.comp_def, sub_eq_add_neg] using Real.tendsto_exp_atBot.comp hshift

/-- Linear lower bound on the integral of a persistently exciting signal: if
`IsPersistentlyExcitingOn c t₀ T α` and `t₀ ≤ s ≤ t`, then
`(α / T) * (t - s) - α ≤ ∫ τ in s..t, c τ`. -/
theorem integral_ge_of_isPersistentlyExcitingOn {c : ℝ → ℝ} {t₀ T α : ℝ}
    (hpe : IsPersistentlyExcitingOn c t₀ T α) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    (α / T) * (t - s) - α ≤ ∫ τ in s..t, c τ := by
  obtain ⟨hT, hα, hc, hc_nn, hwin⟩ := hpe
  set n : ℕ := Nat.floor ((t - s) / T)
  have hnonneg : 0 ≤ (t - s) / T := div_nonneg (sub_nonneg.mpr hst) hT.le
  have hn_le : (n : ℝ) ≤ (t - s) / T := Nat.floor_le hnonneg
  have hlt_n : (t - s) / T < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsn_le_t : s + (n : ℝ) * T ≤ t := by
    have hmul := (le_div_iff₀ hT).mp hn_le
    linarith
  have hstep : ∀ k : ℕ, (k : ℝ) * α ≤ ∫ τ in s..(s + (k : ℝ) * T), c τ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_nn : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
      have hsk_mem : s + (k : ℝ) * T ∈ Ici t₀ := by
        change t₀ ≤ s + (k : ℝ) * T
        linarith
      have h1 : IntervalIntegrable c volume s (s + (k : ℝ) * T) :=
        intervalIntegrable_of_continuousOn_Ici hc hs (by linarith)
      have h2 : IntervalIntegrable c volume (s + (k : ℝ) * T) (s + (k : ℝ) * T + T) :=
        intervalIntegrable_of_continuousOn_Ici hc hsk_mem (by linarith)
      have heq : s + ((k + 1 : ℕ) : ℝ) * T = (s + (k : ℝ) * T) + T := by
        push_cast
        ring
      rw [heq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hwin_k := hwin (s + (k : ℝ) * T) hsk_mem
      have hcast : ((k + 1 : ℕ) : ℝ) * α = (k : ℝ) * α + α := by
        push_cast
        ring
      linarith
  have hsn_ge_s : s ≤ s + (n : ℝ) * T := by
    linarith [mul_nonneg (Nat.cast_nonneg n) hT.le]
  have hint1 : IntervalIntegrable c volume s (s + (n : ℝ) * T) :=
    intervalIntegrable_of_continuousOn_Ici hc hs hsn_ge_s
  have hint2 : IntervalIntegrable c volume (s + (n : ℝ) * T) t :=
    intervalIntegrable_of_continuousOn_Ici hc (hs.trans hsn_ge_s) hsn_le_t
  have hrem_nn : 0 ≤ ∫ τ in (s + (n : ℝ) * T)..t, c τ := by
    refine intervalIntegral.integral_nonneg hsn_le_t fun τ hτ ↦ hc_nn τ ?_
    exact hs.trans (hsn_ge_s.trans hτ.1)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hlin : (α / T) * (t - s) - α ≤ (n : ℝ) * α := by
    have h1 : (t - s) / T - 1 < (n : ℝ) := by linarith
    have h2 : α * ((t - s) / T - 1) ≤ α * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h1.le hα.le
    calc
      (α / T) * (t - s) - α = α * ((t - s) / T - 1) := by ring
      _ ≤ α * (n : ℝ) := h2
      _ = (n : ℝ) * α := mul_comm _ _
  linarith [hstep n]

/-- Exponential upper bound on the integrating factor of a persistently exciting damping rate:
if `IsPersistentlyExcitingOn c t₀ T α` and `t₀ ≤ s ≤ t`, then
`Real.exp (-∫ τ in s..t, c τ) ≤ Real.exp α * Real.exp (-(α / T) * (t - s))`. -/
theorem exp_neg_integral_le_of_isPersistentlyExcitingOn {c : ℝ → ℝ} {t₀ T α : ℝ}
    (hpe : IsPersistentlyExcitingOn c t₀ T α) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    Real.exp (-∫ τ in s..t, c τ) ≤ Real.exp α * Real.exp (-(α / T) * (t - s)) := by
  have hge := integral_ge_of_isPersistentlyExcitingOn hpe hs hst
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- Elementary polynomial-exponential absorption bound: for `ρ > 0` and `u ≥ 0`,
`u * Real.exp (-ρ * u) ≤ (2 / (Real.exp 1 * ρ)) * Real.exp (-(ρ / 2) * u)`. -/
theorem mul_exp_neg_le_exp_neg_half {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 ≤ u) :
    u * Real.exp (-ρ * u) ≤ (2 / (Real.exp 1 * ρ)) * Real.exp (-(ρ / 2) * u) := by
  rcases hu.eq_or_lt with rfl | _hu_pos
  · simp only [mul_zero, Real.exp_zero, mul_one]
    positivity
  set y : ℝ := (ρ / 2) * u
  have hlin : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have hexp1 : y * Real.exp (-y) ≤ (Real.exp 1)⁻¹ := by
    calc
      y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hhalf : u * Real.exp (-y) ≤ 2 / (Real.exp 1 * ρ) := by
    have h2 : u = (2 / ρ) * y := by
      dsimp [y]
      field_simp [hρ.ne']
    rw [h2, mul_assoc]
    calc
      (2 / ρ) * (y * Real.exp (-y)) ≤ (2 / ρ) * (Real.exp 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = 2 / (Real.exp 1 * ρ) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  calc
    u * Real.exp (-ρ * u) = (u * Real.exp (-y)) * Real.exp (-y) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [y]
      ring
    _ ≤ (2 / (Real.exp 1 * ρ)) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
    _ = (2 / (Real.exp 1 * ρ)) * Real.exp (-(ρ / 2) * u) := by
      dsimp [y]
      ring_nf

/-- Exponential norm decay for homogeneous damped linear ODEs under persistent excitation: if
`IsPersistentlyExcitingOn c t₀ T α` and `z'(t) = -c(t) • z(t)` within `Ici t₀`, then for all
`t ≥ t₀`, `‖z t‖ ≤ Real.exp α * ‖z t₀‖ * Real.exp (-(α / T) * (t - t₀))`. -/
theorem norm_damped_hom_exp_decay_of_pe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {t₀ T α : ℝ} (hpe : IsPersistentlyExcitingOn c t₀ T α) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t) (Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖z t‖ ≤ Real.exp α * ‖z t₀‖ * Real.exp (-(α / T) * (t - t₀)) := by
  rw [eq_exp_neg_integral_smul_of_damped_hom hpe.2.2.1 hz ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle := exp_neg_integral_le_of_isPersistentlyExcitingOn hpe le_rfl ht
  calc
    Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖
        ≤ (Real.exp α * Real.exp (-(α / T) * (t - t₀))) * ‖z t₀‖ :=
      mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = Real.exp α * ‖z t₀‖ * Real.exp (-(α / T) * (t - t₀)) := by ring

/-- Asymptotic convergence to zero for homogeneous damped linear ODEs under persistent
excitation. -/
theorem tendsto_zero_of_damped_hom_of_pe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {t₀ T α : ℝ} (hpe : IsPersistentlyExcitingOn c t₀ T α) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t) (Ici t₀) t) :
    Tendsto z atTop (𝓝 0) := by
  have hrate : 0 < α / T := div_pos hpe.2.1 hpe.1
  have hlim : Tendsto (fun t ↦ Real.exp α * ‖z t₀‖ * Real.exp (-(α / T) * (t - t₀)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_mul_sub_atTop hrate t₀).const_mul (Real.exp α * ‖z t₀‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact norm_damped_hom_exp_decay_of_pe hpe hz ht

/-- Exponential norm decay for exponentially perturbed damped linear ODEs under persistent
excitation: if `IsPersistentlyExcitingOn c t₀ T α`, `g` is continuous on `Ici t₀` with
`‖g s‖ ≤ M * Real.exp (-μ * (s - t₀))` (`0 ≤ M`, `0 < μ`) on `Ici t₀`, and
`z'(t) = -c(t) • z(t) + g(t)` within `Ici t₀`, then there exist `C ≥ 0` and `ρ > 0` such that
`‖z t‖ ≤ C * Real.exp (-ρ * (t - t₀))` for all `t ≥ t₀`. -/
theorem norm_damped_exp_perturbed_decay_of_pe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c : ℝ → ℝ} {t₀ T α : ℝ} (hpe : IsPersistentlyExcitingOn c t₀ T α)
    {g : ℝ → E} (hg : ContinuousOn g (Ici t₀)) {z : ℝ → E}
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t + g t) (Ici t₀) t)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hg_bound : ∀ s ∈ Ici t₀, ‖g s‖ ≤ M * Real.exp (-μ * (s - t₀))) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ t ≥ t₀, ‖z t‖ ≤ C * Real.exp (-ρ * (t - t₀)) := by
  set κ : ℝ := min (α / T) μ
  have hκ : 0 < κ := lt_min (div_pos hpe.2.1 hpe.1) hμ
  have hκ_pe : κ ≤ α / T := min_le_left _ _
  have hκ_μ : κ ≤ μ := min_le_right _ _
  set C₀ : ℝ := Real.exp α * ‖z t₀‖
  set C₁ : ℝ := Real.exp α * M * (2 / (Real.exp 1 * κ))
  refine ⟨C₀ + C₁, by positivity, κ / 2, half_pos hκ, fun t ht ↦ ?_⟩
  have hnorm := norm_le_exp_neg_integral_add_integral hpe.2.2.1 hg hz ht
  have hhom : Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖ ≤ C₀ * Real.exp (-(κ / 2) * (t - t₀)) := by
    have hexp1 := exp_neg_integral_le_of_isPersistentlyExcitingOn hpe le_rfl ht
    have hexp2 : Real.exp (-(α / T) * (t - t₀)) ≤ Real.exp (-(κ / 2) * (t - t₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : κ / 2 ≤ α / T := (half_le_self hκ.le).trans hκ_pe
      nlinarith [sub_nonneg.mpr ht]
    calc
      Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖
          ≤ (Real.exp α * Real.exp (-(α / T) * (t - t₀))) * ‖z t₀‖ :=
        mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ ≤ (Real.exp α * Real.exp (-(κ / 2) * (t - t₀))) * ‖z t₀‖ := by
        gcongr
      _ = C₀ * Real.exp (-(κ / 2) * (t - t₀)) := by dsimp [C₀]; ring
  have hcont_c' : Continuous (fun τ ↦ c (max t₀ τ)) :=
    hpe.2.2.1.comp_continuous (continuous_const.max continuous_id) fun τ ↦ le_max_left t₀ τ
  have hint_lhs :
      IntervalIntegrable (fun s ↦ Real.exp (-∫ τ in s..t, c τ) * ‖g s‖) volume t₀ t := by
    let C : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, c (max t₀ τ)
    have hC_cont : Continuous C := continuous_iff_continuousAt.mpr fun s ↦
      (hcont_c'.integral_hasStrictDerivAt t₀ s).hasDerivAt.continuousAt
    have hcont_exp : ContinuousOn (fun s ↦ Real.exp (-∫ τ in s..t, c τ)) (Icc t₀ t) := by
      refine (Real.continuous_exp.comp
        ((continuous_const (y := C t)).sub hC_cont).neg).continuousOn.congr ?_
      intro s hs
      have hsu : ∫ τ in s..t, c τ = ∫ τ in s..t, c (max t₀ τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs.2] at hτ
        rw [max_eq_right (hs.1.trans hτ.1)]
      have hadj : C s + ∫ τ in s..t, c (max t₀ τ) = C t :=
        intervalIntegral.integral_add_adjacent_intervals (hcont_c'.intervalIntegrable t₀ s)
          (hcont_c'.intervalIntegrable s t)
      have hneg : -∫ τ in s..t, c τ = -(C t - C s) := by linarith
      dsimp only [Function.comp_def, Pi.neg_apply, Pi.sub_apply]
      rw [hneg]
    exact (hcont_exp.mul (hg.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc ht
  have hint_mono :
      (∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖) ≤
        ∫ _ in t₀..t, Real.exp α * M * Real.exp (-κ * (t - t₀)) := by
    refine intervalIntegral.integral_mono_on ht hint_lhs intervalIntegrable_const fun s hs ↦ ?_
    have hexp_pe := exp_neg_integral_le_of_isPersistentlyExcitingOn hpe hs.1 hs.2
    have hgs := hg_bound s hs.1
    have hexp_k1 : Real.exp (-(α / T) * (t - s)) ≤ Real.exp (-κ * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hs.2])
    have hexp_k2 : Real.exp (-μ * (s - t₀)) ≤ Real.exp (-κ * (s - t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hs.1])
    calc
      Real.exp (-∫ τ in s..t, c τ) * ‖g s‖
          ≤ (Real.exp α * Real.exp (-(α / T) * (t - s))) * (M * Real.exp (-μ * (s - t₀))) :=
        mul_le_mul hexp_pe hgs (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp α * Real.exp (-κ * (t - s))) * (M * Real.exp (-κ * (s - t₀))) := by
        gcongr
      _ = Real.exp α * M * (Real.exp (-κ * (t - s)) * Real.exp (-κ * (s - t₀))) := by ring
      _ = Real.exp α * M * Real.exp (-κ * (t - t₀)) := by
        rw [← Real.exp_add]; congr 2; ring
  have hpert : (∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖) ≤
      C₁ * Real.exp (-(κ / 2) * (t - t₀)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
    have habsorb := mul_exp_neg_le_exp_neg_half hκ (sub_nonneg.mpr ht)
    calc
      (∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖)
          ≤ (t - t₀) * (Real.exp α * M * Real.exp (-κ * (t - t₀))) := hint_mono
      _ = (Real.exp α * M) * ((t - t₀) * Real.exp (-κ * (t - t₀))) := by ring
      _ ≤ (Real.exp α * M) * ((2 / (Real.exp 1 * κ)) * Real.exp (-(κ / 2) * (t - t₀))) :=
        mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = C₁ * Real.exp (-(κ / 2) * (t - t₀)) := by dsimp [C₁]; ring
  calc
    ‖z t‖ ≤ Real.exp (-∫ τ in t₀..t, c τ) * ‖z t₀‖ +
        ∫ s in t₀..t, Real.exp (-∫ τ in s..t, c τ) * ‖g s‖ := hnorm
    _ ≤ C₀ * Real.exp (-(κ / 2) * (t - t₀)) + C₁ * Real.exp (-(κ / 2) * (t - t₀)) :=
      add_le_add hhom hpert
    _ = (C₀ + C₁) * Real.exp (-(κ / 2) * (t - t₀)) := by ring

/-- Asymptotic convergence to zero for exponentially perturbed damped linear ODEs under
persistent excitation. -/
theorem tendsto_zero_of_damped_exp_perturbed_of_pe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ → ℝ} {t₀ T α : ℝ}
    (hpe : IsPersistentlyExcitingOn c t₀ T α) {g : ℝ → E} (hg : ContinuousOn g (Ici t₀))
    {z : ℝ → E} (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-c t • z t + g t) (Ici t₀) t)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hg_bound : ∀ s ∈ Ici t₀, ‖g s‖ ≤ M * Real.exp (-μ * (s - t₀))) :
    Tendsto z atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, hρ, hdecay⟩ :=
    norm_damped_exp_perturbed_decay_of_pe hpe hg hz hM hμ hg_bound
  have hlim : Tendsto (fun t ↦ C * Real.exp (-ρ * (t - t₀))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_mul_sub_atTop hρ t₀).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact hdecay t ht

end PersistentExcitation

/-! ### 4. 3-Stage Homogeneous Filter Decay -/

section ThreeStageFilter

/-- Closed-form solution for the third stage of a homogeneous 3-stage cascade of first-order
low-pass filters with rate `lam` and initial values `(c₁, c₂, c₃)` at time `t₀`. -/
@[expose] def threeStageHomSol (lam c₁ c₂ c₃ t₀ t : ℝ) : ℝ :=
  Real.exp (-lam * (t - t₀)) * (c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁)

theorem threeStageHomSol_def (lam c₁ c₂ c₃ t₀ : ℝ) :
    threeStageHomSol lam c₁ c₂ c₃ t₀ = fun t ↦
      Real.exp (-lam * (t - t₀)) *
        (c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁) := rfl

@[simp, grind =]
theorem threeStageHomSol_apply (lam c₁ c₂ c₃ t₀ t : ℝ) :
    threeStageHomSol lam c₁ c₂ c₃ t₀ t =
      Real.exp (-(lam * (t - t₀))) *
        (c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁) := by
  simp only [threeStageHomSol_def, neg_mul]

theorem threeStageHomSol_self (lam c₁ c₂ c₃ t₀ : ℝ) :
    threeStageHomSol lam c₁ c₂ c₃ t₀ t₀ = c₃ := by
  simp

private lemma hasDerivAt_exp_neg_mul_sub (lam t₀ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * (u - t₀)))
      (-lam * Real.exp (-lam * (t - t₀))) t := by
  simpa [mul_comm] using
    (((hasDerivAt_id t).sub_const t₀).const_mul (-lam)).exp

/-- Exact closed-form formula for the third stage of a homogeneous 3-stage filter cascade on
`Ici t₀`: if `e₁' = -lam * e₁`, `e₂' = -lam * e₂ + lam * e₁`, and `e₃' = -lam * e₃ + lam * e₂`
within `Ici t₀`, then `e₃ t = threeStageHomSol lam (e₁ t₀) (e₂ t₀) (e₃ t₀) t₀ t` for every
`t ∈ Ici t₀`. -/
theorem eq_threeStageHomSol_of_hasDerivWithinAt {lam t₀ : ℝ} {e₁ e₂ e₃ : ℝ → ℝ}
    (he₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₁ (-lam * e₁ t) (Ici t₀) t)
    (he₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₂ (-lam * e₂ t + lam * e₁ t) (Ici t₀) t)
    (he₃ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₃ (-lam * e₃ t + lam * e₂ t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    e₃ t = threeStageHomSol lam (e₁ t₀) (e₂ t₀) (e₃ t₀) t₀ t := by
  let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-lam * (u - t₀)) * e₁ t₀
  let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-lam * (u - t₀)) * (e₂ t₀ + lam * (u - t₀) * e₁ t₀)
  let f₃ : ℝ → ℝ := threeStageHomSol lam (e₁ t₀) (e₂ t₀) (e₃ t₀) t₀
  have hf₁_eq : ∀ u ∈ Ici t₀, e₁ u = f₁ u := fun u hu ↦ by
    have hsol := eq_exp_neg_integral_smul_of_damped_hom (c := fun _ ↦ lam) continuousOn_const
      (fun s hs ↦ by convert he₁ s hs using 1) hu
    simpa [f₁, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hsol
  have hf₂_deriv : ∀ u, HasDerivAt f₂ (-lam * f₂ u + lam * f₁ u) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ e₂ t₀ + lam * (s - t₀) * e₁ t₀) (lam * e₁ t₀) u := by
      have h1 := (((hasDerivAt_id u).sub_const t₀).const_mul lam).mul_const (e₁ t₀)
      simpa using (hasDerivAt_const u (e₂ t₀)).fun_add h1
    refine ((hasDerivAt_exp_neg_mul_sub lam t₀ u).mul hlin).congr_deriv ?_
    dsimp [f₁, f₂]
    ring
  have hf₂_eq : ∀ u ∈ Ici t₀, e₂ u = f₂ u := fun u hu ↦ by
    let w₂ : ℝ → ℝ := fun s ↦ e₂ s - f₂ s
    have hw₂ : ∀ s ∈ Ici t₀, HasDerivWithinAt w₂ ((-lam) • w₂ s) (Ici t₀) s := fun s hs ↦ by
      have hsub := (he₂ s hs).sub (hf₂_deriv s).hasDerivWithinAt
      refine hsub.congr_deriv ?_
      dsimp [w₂]
      rw [hf₁_eq s hs]
      change -lam * e₂ s + lam * f₁ s - (-lam * f₂ s + lam * f₁ s) = (-lam) • (e₂ s - f₂ s)
      rw [smul_eq_mul]
      ring
    have hsol := eq_exp_neg_integral_smul_of_damped_hom (c := fun _ ↦ lam) continuousOn_const hw₂ hu
    have hw₂0 : w₂ t₀ = 0 := by simp [w₂, f₂]
    rw [hw₂0, smul_zero] at hsol
    exact sub_eq_zero.mp hsol
  have hf₃_deriv : ∀ u, HasDerivAt f₃ (-lam * f₃ u + lam * f₂ u) u := fun u ↦ by
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ e₃ t₀ + lam * (s - t₀) * e₂ t₀ + (lam ^ 2 * (s - t₀) ^ 2 / 2) * e₁ t₀)
        (lam * e₂ t₀ + lam ^ 2 * (u - t₀) * e₁ t₀) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ lam * (s - t₀) * e₂ t₀) (lam * e₂ t₀) u := by
        simpa using (((hasDerivAt_id u).sub_const t₀).const_mul lam).mul_const (e₂ t₀)
      have h2 : HasDerivAt (fun s : ℝ ↦ (lam ^ 2 * (s - t₀) ^ 2 / 2) * e₁ t₀)
          (lam ^ 2 * (u - t₀) * e₁ t₀) u := by
        have hp := ((((hasDerivAt_id u).sub_const t₀).pow 2).const_mul (lam ^ 2 / 2)).mul_const
          (e₁ t₀)
        refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.pow_apply, id_eq]; ring)).congr_deriv ?_
        dsimp only [id_eq]
        ring
      simpa only [zero_add] using ((hasDerivAt_const u (e₃ t₀)).fun_add h1).fun_add h2
    refine ((hasDerivAt_exp_neg_mul_sub lam t₀ u).mul hpoly).congr_deriv ?_
    dsimp [f₂, f₃, threeStageHomSol]
    ring
  let w₃ : ℝ → ℝ := fun s ↦ e₃ s - f₃ s
  have hw₃ : ∀ s ∈ Ici t₀, HasDerivWithinAt w₃ ((-lam) • w₃ s) (Ici t₀) s := fun s hs ↦ by
    have hsub := (he₃ s hs).sub (hf₃_deriv s).hasDerivWithinAt
    refine hsub.congr_deriv ?_
    dsimp [w₃]
    rw [hf₂_eq s hs]
    change -lam * e₃ s + lam * f₂ s - (-lam * f₃ s + lam * f₂ s) = (-lam) • (e₃ s - f₃ s)
    rw [smul_eq_mul]
    ring
  have hsol := eq_exp_neg_integral_smul_of_damped_hom (c := fun _ ↦ lam) continuousOn_const hw₃ ht
  have hw₃0 : w₃ t₀ = 0 := by simp [w₃, f₃]
  rw [hw₃0, smul_zero] at hsol
  exact sub_eq_zero.mp hsol

/-- Half-rate exponential envelope for `threeStageHomSol`: for `lam > 0`, there exists `C ≥ 0`
such that `|threeStageHomSol lam c₁ c₂ c₃ t₀ t| ≤ C * Real.exp (-(lam / 2) * (t - t₀))` for all
`t ≥ t₀`. -/
theorem abs_threeStageHomSol_le_exp {lam : ℝ} (hlam : 0 < lam) (c₁ c₂ c₃ t₀ : ℝ) :
    ∃ C ≥ 0, ∀ t ≥ t₀,
      |threeStageHomSol lam c₁ c₂ c₃ t₀ t| ≤ C * Real.exp (-(lam / 2) * (t - t₀)) := by
  refine ⟨|c₃| + 2 * |c₂| + 4 * |c₁|, by positivity, fun t ht ↦ ?_⟩
  set x : ℝ := lam * (t - t₀) / 2
  have hx : 0 ≤ x := by positivity
  have hexp_half : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h1 : x * Real.exp (-x) ≤ 1 := by
    have hpow := Real.pow_div_factorial_le_exp x hx 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hpow
    calc
      x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : x ^ 2 / 2 * Real.exp (-x) ≤ 1 := by
    have hpow := Real.pow_div_factorial_le_exp x hx 2
    norm_num at hpow
    calc
      x ^ 2 / 2 * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsplit : Real.exp (-(lam * (t - t₀))) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [x]
    ring
  have hpoly : |c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁| ≤
      |c₃| + (2 * x) * |c₂| + (4 * (x ^ 2 / 2)) * |c₁| := by
    have hlam_eq : lam * (t - t₀) = 2 * x := by dsimp [x]; ring
    have hlam_sq : lam ^ 2 * (t - t₀) ^ 2 / 2 = 4 * (x ^ 2 / 2) := by dsimp [x]; ring
    rw [hlam_eq, hlam_sq]
    calc
      |c₃ + 2 * x * c₂ + 4 * (x ^ 2 / 2) * c₁|
          ≤ |c₃ + 2 * x * c₂| + |4 * (x ^ 2 / 2) * c₁| := abs_add_le _ _
      _ ≤ (|c₃| + |2 * x * c₂|) + |4 * (x ^ 2 / 2) * c₁| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = |c₃| + (2 * x) * |c₂| + (4 * (x ^ 2 / 2)) * |c₁| := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)), abs_of_nonneg hx,
          abs_of_nonneg (by positivity : 0 ≤ 4 * (x ^ 2 / 2))]
  rw [threeStageHomSol_apply, abs_mul, abs_of_pos (Real.exp_pos _), hsplit]
  have hmul : Real.exp (-x) * |c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁| ≤
      |c₃| + 2 * |c₂| + 4 * |c₁| := by
    calc
      Real.exp (-x) * |c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁|
          ≤ Real.exp (-x) * (|c₃| + (2 * x) * |c₂| + (4 * (x ^ 2 / 2)) * |c₁|) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = |c₃| * Real.exp (-x) + 2 * |c₂| * (x * Real.exp (-x)) +
          4 * |c₁| * (x ^ 2 / 2 * Real.exp (-x)) := by ring
      _ ≤ |c₃| * 1 + 2 * |c₂| * 1 + 4 * |c₁| * 1 := by gcongr
      _ = |c₃| + 2 * |c₂| + 4 * |c₁| := by ring
  calc
    Real.exp (-x) * Real.exp (-x) *
        |c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁|
        = (Real.exp (-x) * |c₃ + lam * (t - t₀) * c₂ + (lam ^ 2 * (t - t₀) ^ 2 / 2) * c₁|) *
            Real.exp (-x) := by ring
    _ ≤ (|c₃| + 2 * |c₂| + 4 * |c₁|) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (|c₃| + 2 * |c₂| + 4 * |c₁|) * Real.exp (-(lam / 2) * (t - t₀)) := by
      congr 2
      dsimp [x]
      ring

end ThreeStageFilter

/-! ### 5. Pure Sinusoid Persistent Excitation -/

section SinusoidPE

private lemma intervalIntegral_sq_sin_cos {a₁ a₂ ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ∫ τ in t..(t + 2 * Real.pi / ω), (a₁ * Real.sin (ω * τ) + a₂ * Real.cos (ω * τ)) ^ 2 =
      Real.pi * (a₁ ^ 2 + a₂ ^ 2) / ω := by
  let f : ℝ → ℝ := fun τ ↦ (a₁ * Real.sin (ω * τ) + a₂ * Real.cos (ω * τ)) ^ 2
  let g : ℝ → ℝ := fun θ ↦ (a₁ * Real.sin θ + a₂ * Real.cos θ) ^ 2
  have hper : Function.Periodic f (ODE.ditherPeriod ω) := fun τ ↦ by
    simp only [f, ODE.ditherPeriod_def, mul_add, mul_div_cancel₀ _ hω.ne',
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hshift := hper.shiftedPeriodAverage_eq_periodAverage t
  have hcomp : f = fun τ ↦ g (ω * τ) := rfl
  have hpa_g : Dynamics.phaseAverage g = (a₁ ^ 2 + a₂ ^ 2) / 2 := by
    have hsplit : g = fun θ ↦ (a₁ ^ 2 * Real.sin θ ^ 2 + a₂ ^ 2 * Real.cos θ ^ 2) +
        (a₁ * a₂) * Real.sin ((2 : ℤ) * θ) := by
      funext θ
      have h2 := Real.sin_two_mul θ
      dsimp [g]
      simp only [Int.cast_ofNat]
      rw [h2]
      ring
    have hc1 : Continuous (fun θ ↦ a₁ ^ 2 * Real.sin θ ^ 2 + a₂ ^ 2 * Real.cos θ ^ 2) := by
      fun_prop
    have hc2 : Continuous (fun θ ↦ (a₁ * a₂) * Real.sin ((2 : ℤ) * θ)) := by fun_prop
    have hc3 : Continuous (fun θ ↦ a₁ ^ 2 * Real.sin θ ^ 2) := by fun_prop
    have hc4 : Continuous (fun θ ↦ a₂ ^ 2 * Real.cos θ ^ 2) := by fun_prop
    rw [hsplit,
      Dynamics.phaseAverage_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      Dynamics.phaseAverage_add (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
      Dynamics.phaseAverage_smul, Dynamics.phaseAverage_smul, Dynamics.phaseAverage_smul,
      Dynamics.phaseAverage_sq_sin, Dynamics.phaseAverage_sq_cos,
      ODE.phaseAverage_sin_int_mul (k := 2) (by decide)]
    ring
  rw [hcomp, ODE.periodAverage_comp_mul_ditherPeriod hω.ne' g, hpa_g,
    ODE.shiftedPeriodAverage_def, ODE.ditherPeriod_def] at hshift
  have hT_ne : (2 * Real.pi / ω) ≠ 0 := (div_pos Real.two_pi_pos hω).ne'
  calc
    ∫ τ in t..(t + 2 * Real.pi / ω), (a₁ * Real.sin (ω * τ) + a₂ * Real.cos (ω * τ)) ^ 2
        = (2 * Real.pi / ω) * ((2 * Real.pi / ω)⁻¹ *
            ∫ τ in t..(t + 2 * Real.pi / ω), f τ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
    _ = (2 * Real.pi / ω) * ((a₁ ^ 2 + a₂ ^ 2) / 2) := by rw [hshift]
    _ = Real.pi * (a₁ ^ 2 + a₂ ^ 2) / ω := by ring

/-- Persistent excitation of a squared nonvanishing single-frequency harmonic signal
`t ↦ (a₁ * Real.sin (ω * t) + a₂ * Real.cos (ω * t)) ^ 2` for `ω > 0` and
`a₁ ^ 2 + a₂ ^ 2 > 0`, with window `2 * π / ω` and excitation level
`π * (a₁ ^ 2 + a₂ ^ 2) / ω`. -/
theorem isPersistentlyExcitingOn_sq_sin_cos {a₁ a₂ ω : ℝ} (hω : 0 < ω)
    (ha : 0 < a₁ ^ 2 + a₂ ^ 2) (t₀ : ℝ) :
    IsPersistentlyExcitingOn (fun t ↦ (a₁ * Real.sin (ω * t) + a₂ * Real.cos (ω * t)) ^ 2)
      t₀ (2 * Real.pi / ω) (Real.pi * (a₁ ^ 2 + a₂ ^ 2) / ω) := by
  refine ⟨div_pos Real.two_pi_pos hω, div_pos (mul_pos Real.pi_pos ha) hω, ?_, ?_, ?_⟩
  · fun_prop
  · intro t _
    exact sq_nonneg _
  · intro t _
    exact (intervalIntegral_sq_sin_cos hω t).ge

/-- Stability of persistent excitation under exponentially decaying perturbations: if `f` is
continuous on `Ici t₀` and converges exponentially (`|f t - h(t)| ≤ M * exp (-μ * (t - t₀))`,
`μ > 0`) to a nonvanishing harmonic `h(t) = a₁ * sin (ω * t) + a₂ * cos (ω * t)` (`ω > 0`,
`a₁ ^ 2 + a₂ ^ 2 > 0`), then `t ↦ (f t) ^ 2` is persistently exciting on `Ici t₁` for some
`t₁ ≥ t₀` with period `2 * π / ω` and some level `α > 0`. -/
theorem eventually_isPersistentlyExcitingOn_of_tendsto_harmonic {f : ℝ → ℝ}
    {t₀ a₁ a₂ ω M μ : ℝ} (hf : ContinuousOn f (Ici t₀)) (hω : 0 < ω)
    (ha : 0 < a₁ ^ 2 + a₂ ^ 2) (hμ : 0 < μ)
    (hbound : ∀ t ≥ t₀,
      |f t - (a₁ * Real.sin (ω * t) + a₂ * Real.cos (ω * t))| ≤
        M * Real.exp (-μ * (t - t₀))) :
    ∃ t₁ ≥ t₀, ∃ α > 0,
      IsPersistentlyExcitingOn (fun t ↦ (f t) ^ 2) t₁ (2 * Real.pi / ω) α := by
  set T : ℝ := 2 * Real.pi / ω
  set α₀ : ℝ := Real.pi * (a₁ ^ 2 + a₂ ^ 2) / ω
  have hT : 0 < T := div_pos Real.two_pi_pos hω
  have hα₀ : 0 < α₀ := div_pos (mul_pos Real.pi_pos ha) hω
  have hlim : Tendsto (fun t : ℝ ↦ T * M ^ 2 * Real.exp (-2 * μ * (t - t₀))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using
      (tendsto_exp_neg_mul_sub_atTop (by linarith : 0 < 2 * μ) t₀).const_mul (T * M ^ 2)
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).2 (α₀ / 4) (by positivity)).exists_forall_of_atTop
  set t₁ : ℝ := max t₀ N
  have ht₀₁ : t₀ ≤ t₁ := le_max_left t₀ N
  have hN₁ : N ≤ t₁ := le_max_right t₀ N
  have herr_t₁ : T * M ^ 2 * Real.exp (-2 * μ * (t₁ - t₀)) ≤ α₀ / 4 := (hN t₁ hN₁).le
  refine ⟨t₁, ht₀₁, α₀ / 4, by positivity, hT, by positivity, ?_, fun _ _ ↦ sq_nonneg _, ?_⟩
  · exact (hf.mono (Ici_subset_Ici.mpr ht₀₁)).pow 2
  · intro t ht
    have ht₀ : t₀ ≤ t := ht₀₁.trans ht
    let h : ℝ → ℝ := fun τ ↦ a₁ * Real.sin (ω * τ) + a₂ * Real.cos (ω * τ)
    let L : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (h τ) ^ 2 - M ^ 2 * Real.exp (-2 * μ * (t₁ - t₀))
    have hL_cont : Continuous L := by
      dsimp [L, h]
      fun_prop
    have hf2_int : IntervalIntegrable (fun τ ↦ (f τ) ^ 2) volume t (t + T) :=
      intervalIntegrable_of_continuousOn_Ici (hf.pow 2) ht₀ (by linarith)
    have hpt : ∀ τ ∈ Icc t (t + T), L τ ≤ (f τ) ^ 2 := fun τ hτ ↦ by
      have hτ₁ : t₁ ≤ τ := ht.trans hτ.1
      have hτ₀ : t₀ ≤ τ := ht₀₁.trans hτ₁
      have hdiff_le : (f τ - h τ) ^ 2 ≤ (M * Real.exp (-μ * (τ - t₀))) ^ 2 := by
        rw [← sq_abs (f τ - h τ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound τ hτ₀) 2
      have hexp_le : Real.exp (-2 * μ * (τ - t₀)) ≤ Real.exp (-2 * μ * (t₁ - t₀)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      have herr_le : (f τ - h τ) ^ 2 ≤ M ^ 2 * Real.exp (-2 * μ * (t₁ - t₀)) := by
        calc
          (f τ - h τ) ^ 2 ≤ M ^ 2 * Real.exp (-2 * μ * (τ - t₀)) := by
            refine hdiff_le.trans_eq ?_
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            ring
          _ ≤ M ^ 2 * Real.exp (-2 * μ * (t₁ - t₀)) :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg M)
      have halg : (1 / 2 : ℝ) * (h τ) ^ 2 - (f τ - h τ) ^ 2 ≤ (f τ) ^ 2 := by
        linarith [sq_nonneg (2 * f τ - h τ)]
      dsimp [L]
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + T)
      (hL_cont.intervalIntegrable _ _) hf2_int hpt
    have hL_int : ∫ τ in t..(t + T), L τ =
        (1 / 2 : ℝ) * (∫ τ in t..(t + T), (h τ) ^ 2) -
          T * (M ^ 2 * Real.exp (-2 * μ * (t₁ - t₀))) := by
      have hc1 : Continuous (fun τ ↦ (1 / 2 : ℝ) * (h τ) ^ 2) := by dsimp [h]; fun_prop
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul]
    have hint_h : ∫ τ in t..(t + T), (h τ) ^ 2 = α₀ := by
      dsimp only [T, h, α₀]
      exact intervalIntegral_sq_sin_cos hω t
    rw [hL_int, hint_h] at hmono
    linarith

end SinusoidPE

end
end Papers.arxiv_2211_08827
