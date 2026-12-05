module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10318.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Constant-Damping Harmonic Oscillator: Action Spectrum, Kinetic Foci, and Regimes

Formalization of the constant-damping harmonic oscillator (`g(t) = -a`, `U = (1/2) m ω₀² x²`)
from Joseph Ryan, *"When action is not least for systems with action-dependent Lagrangians"*
(`arXiv:2205.10318`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_10318.dampedSHOHerglotzAction`,
  `Papers.arxiv_2205_10318.dampedSHO_firstVar_eq_zero_iff_eom`,
  `Papers.arxiv_2205_10318.isPaperHerglotzAction_dampedSHOHerglotzAction`,
  `Papers.arxiv_2205_10318.paperReducedSecondVar_dampedSHO_eq_sturmQuadForm`,
  `Papers.arxiv_2205_10318.herglotzJacobiOp_dampedSHO_dirichletSineMode`,
  `Papers.arxiv_2205_10318.dampedSHOEigenvalue_div_mass_eq`,
  `Papers.arxiv_2205_10318.paperReducedSecondVar_dampedSHO_sum_dirichletSineMode`.
* `Papers.arxiv_2205_10318.dampedSHOFirstKineticFocus_eq_forms`,
  `Papers.arxiv_2205_10318.isFirstKineticFocus1D_underdampedSHO`,
  `Papers.arxiv_2205_10318.paperSecondVar_underdampedSHO_pos_of_lt`,
  `Papers.arxiv_2205_10318.paperSecondVar_underdampedSHO_at_focus`,
  `Papers.arxiv_2205_10318.paperSecondVar_underdampedSHO_saddle_of_gt`,
  `Papers.arxiv_2205_10318.tendsto_dampedSHOFirstKineticFocus_atTop`,
  `Papers.arxiv_2205_10318.not_isKineticFocus1D_criticallyDampedSHO`,
  `Papers.arxiv_2205_10318.not_isKineticFocus1D_overdampedSHO`,
  `Papers.arxiv_2205_10318.paperSecondVar_dampedSHO_pos_of_strong_damping`,
  `Papers.arxiv_2205_10318.dampedSHO_joint_nonvacuity_witness`.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`):
Subsection IV.A (`\label{subsec:SHO_a}`, lines 559–597), footnote 4 (line 237), and Fig. 4.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Damped Harmonic Oscillator EOM & Explicit Herglotz Action Solutions -/

private abbrev shoPotential (m ω₀ : ℝ) : ℝ → ℝ → ℝ := fun _ q ↦ (1 / 2 : ℝ) * m * ω₀ ^ 2 * q ^ 2
private lemma contDiff_shoPotential (m ω₀ : ℝ) (k : ℕ∞) :
    ContDiff ℝ k (shoPotential m ω₀).uncurry := by
  change ContDiff ℝ k (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * m * ω₀ ^ 2 * p.2 ^ 2); fun_prop
private lemma deriv_shoPotential (m ω₀ t q : ℝ) : deriv (shoPotential m ω₀ t) q = m * ω₀ ^ 2 * q :=
  (((hasDerivAt_pow 2 q).const_mul ((1 / 2 : ℝ) * m * ω₀ ^ 2)).congr_deriv
    (by push_cast; ring)).deriv
private lemma deriv_deriv_shoPotential (m ω₀ t q : ℝ) :
    deriv (deriv (shoPotential m ω₀ t)) q = m * ω₀ ^ 2 := by
  rw [funext (deriv_shoPotential m ω₀ t)]
  exact (((hasDerivAt_id' q).const_mul (m * ω₀ ^ 2)).congr_deriv (mul_one _)).deriv
private lemma contDiff_dampedSHOLagrangian (m ω₀ a : ℝ) (k : ℕ∞) :
    ContDiff ℝ k (dampedSHOLagrangian m ω₀ a) := by
  rw [funext (dampedSHOLagrangian_apply m ω₀ a)]; fun_prop
private lemma herglotzDerivS_dampedSHO (m ω₀ a : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzDerivS (dampedSHOLagrangian m ω₀ a) z = -a := by
  rw [herglotzDerivS_def]; refine HasDerivAt.deriv ?_; simp only [dampedSHOLagrangian_apply]
  exact ((hasDerivAt_const z.2.2.2 _).fun_add
    (((hasDerivAt_id' z.2.2.2).const_mul (-a)).congr_deriv (mul_one _))).congr_deriv (zero_add _)
private lemma herglotzGradV_dampedSHO (m ω₀ a : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradV (dampedSHOLagrangian m ω₀ a) z = m * z.2.2.1 := by
  rw [herglotzGradV_def, gradient_eq_deriv']; refine HasDerivAt.deriv ?_
  simp only [dampedSHOLagrangian_apply]
  exact ((((hasDerivAt_pow 2 z.2.2.1).const_mul ((1 / 2 : ℝ) * m)).fun_sub
    (hasDerivAt_const _ _)).fun_add (hasDerivAt_const _ _)).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)
private lemma hasDerivAt_sin_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).sin).congr_deriv (by ring)
private lemma hasDerivAt_cos_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-(c * Real.sin (c * t))) t :=
  (((hasDerivAt_id' t).const_mul c).cos).congr_deriv (by ring)
private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t :=
  (((hasDerivAt_id' t).const_mul c).fun_neg.exp).congr_deriv (by ring)
private lemma hasDerivAt_exp_neg_mul_div_two (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s / 2))) (-(a / 2) * Real.exp (-(a * t / 2))) t :=
  ((((hasDerivAt_id' t).const_mul a).div_const 2).fun_neg.exp).congr_deriv (by ring)

/-- Explicit evaluation `paperGaugeEta ... y t = exp(a t / 2) * y t` for `dampedSHOLagrangian`. -/
theorem paperGaugeEta_dampedSHO_apply (m ω₀ a : ℝ) (x S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y t = Real.exp (a * t / 2) * y t := by
  rw [paperGaugeEta_apply]
  have hint : (∫ s in (0 : ℝ)..t,
      herglotzDerivS (dampedSHOLagrangian m ω₀ a) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
      -(a * t) := by simp [herglotzDerivS_dampedSHO, mul_comm]
  rw [hint, smul_eq_mul]; congr 2; ring

private lemma paperGaugeEta_dampedSHO_dirichlet {m ω₀ a tf : ℝ} {y : ℝ → ℝ} (x S₀ : ℝ → ℝ)
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0) :
    let η := paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y
    ContDiffOn ℝ 1 η (Icc 0 tf) ∧ η 0 = 0 ∧ η tf = 0 := by
  refine ⟨?_, by simp [hy0], by simp [hytf]⟩
  rw [funext (paperGaugeEta_dampedSHO_apply m ω₀ a x S₀ tf y)]
  exact (((contDiffOn_const.mul contDiffOn_id).div_const 2).exp).mul hy
private lemma paperGaugeEta_dampedSHO_exists_ne_zero {m ω₀ a tf : ℝ} {y : ℝ → ℝ} (x S₀ : ℝ → ℝ)
    (hy_ne : ∃ t ∈ Icc 0 tf, y t ≠ 0) :
    ∃ t ∈ Icc 0 tf, paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y t ≠ 0 := by
  obtain ⟨t, ht, hyt⟩ := hy_ne
  exact ⟨t, ht, by rw [paperGaugeEta_dampedSHO_apply]; exact mul_ne_zero (Real.exp_pos _).ne' hyt⟩

/-- Stationarity of `paperFirstVar` of `dampedSHOLagrangian m ω₀ a` on `[0, tf]` (`0 < tf`,
`m ≠ 0`) is equivalent to `dampedSHOEoM ω₀ a x tf t = 0` for all `t ∈ [0, tf]`. -/
theorem dampedSHO_firstVar_eq_zero_iff_eom {m ω₀ a tf : ℝ} {x S₀ : ℝ → ℝ} (htf : 0 < tf)
    (hm : m ≠ 0) (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hS₀ : ContinuousOn S₀ (Icc 0 tf)) :
    (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      paperFirstVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf = 0) ↔
      ∀ t ∈ Icc 0 tf, dampedSHOEoM ω₀ a x tf t = 0 := by
  simp only [paperFirstVar_apply]
  rw [herglotz_firstVariation_eq_zero_iff_eulerLagrange
    (contDiff_dampedSHOLagrangian m ω₀ a 1) htf (hx.of_le one_le_two) hS₀]
  have hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV (dampedSHOLagrangian m ω₀ a)
      (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) (Icc 0 tf) := by
    rw [show (fun t ↦ herglotzGradV (dampedSHOLagrangian m ω₀ a)
        (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) = fun t ↦ m * derivWithin x (Icc 0 tf) t from
      funext fun _ ↦ herglotzGradV_dampedSHO m ω₀ a _]
    exact contDiffOn_const.mul (hx.derivWithin (uniqueDiffOn_Icc htf) le_rfl)
  have hel := herglotz_eulerLagrange_1D_iff (m := m) (g := fun _ ↦ -a)
    (contDiff_shoPotential m ω₀ 1) (S₀ := S₀) htf hx
  dsimp only at hel; rw [and_iff_right hgv, dampedSHOLagrangian_def, hel]
  refine forall₂_congr fun t _ ↦ ?_
  rw [deriv_shoPotential, dampedSHOEoM_apply, show
    m * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t -
      m * -a * derivWithin x (Icc 0 tf) t + m * ω₀ ^ 2 * x t =
    m * (derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t +
      a * derivWithin x (Icc 0 tf) t + ω₀ ^ 2 * x t) by ring]; simp [hm]

/-- Closed-form Herglotz action solution on `[0, tf]` for `dampedSHOLagrangian m ω₀ a`. -/
def dampedSHOHerglotzAction (m ω₀ a : ℝ) (x : ℝ → ℝ) (tf s₀ t : ℝ) : ℝ :=
  s₀ * Real.exp (-(a * t)) + Real.exp (-(a * t)) * ∫ τ in (0 : ℝ)..t,
    Real.exp (a * τ) * ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) τ ^ 2 -
      (1 / 2 : ℝ) * m * ω₀ ^ 2 * x τ ^ 2)

/-- Definitional unfolding of `dampedSHOHerglotzAction`. -/
theorem dampedSHOHerglotzAction_def (m ω₀ a : ℝ) (x : ℝ → ℝ) (tf s₀ : ℝ) :
    dampedSHOHerglotzAction m ω₀ a x tf s₀ = fun t ↦ s₀ * Real.exp (-(a * t)) +
      Real.exp (-(a * t)) * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ) *
        ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) τ ^ 2 -
          (1 / 2 : ℝ) * m * ω₀ ^ 2 * x τ ^ 2) := by rfl

@[simp, grind =] theorem dampedSHOHerglotzAction_apply (m ω₀ a : ℝ) (x : ℝ → ℝ) (tf s₀ t : ℝ) :
    dampedSHOHerglotzAction m ω₀ a x tf s₀ t = s₀ * Real.exp (-(a * t)) +
      Real.exp (-(a * t)) * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ) *
        ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) τ ^ 2 -
          (1 / 2 : ℝ) * m * ω₀ ^ 2 * x τ ^ 2) := by rfl
/-- Initial-time value `S(0) = s₀` of `dampedSHOHerglotzAction`. -/
theorem dampedSHOHerglotzAction_zero_time (m ω₀ a : ℝ) (x : ℝ → ℝ) (tf s₀ : ℝ) :
    dampedSHOHerglotzAction m ω₀ a x tf s₀ 0 = s₀ := by simp

/-- Leitmann (1963) integrating-factor form (`Footnote 5`, line 596): when `a = 2 * c` and
`s₀ = 0`, `dampedSHOHerglotzAction` equals `exp(-2 c t)` times the exponential-weighted
action integral `∫_0^t exp(2 c τ) ((1/2) m x'(τ)² - (1/2) m ω₀² x(τ)²) dτ`. -/
theorem dampedSHOHerglotzAction_eq_leitmann_integral (m ω₀ c : ℝ) (x : ℝ → ℝ) (tf t : ℝ) :
    dampedSHOHerglotzAction m ω₀ (2 * c) x tf 0 t =
      Real.exp (-(2 * c * t)) * ∫ τ in (0 : ℝ)..t,
        Real.exp (2 * c * τ) * ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) τ ^ 2 -
          (1 / 2 : ℝ) * m * ω₀ ^ 2 * x τ ^ 2) := by
  simp [dampedSHOHerglotzAction_apply]

/-- For every `C¹` path `x` on `[0, tf]` (`0 < tf`), `dampedSHOHerglotzAction m ω₀ a x tf s₀`
solves `IsPaperHerglotzAction` and belongs to `C¹([0, tf])`. -/
theorem isPaperHerglotzAction_dampedSHOHerglotzAction {m ω₀ a tf s₀ : ℝ} {x : ℝ → ℝ}
    (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) :
    IsPaperHerglotzAction (dampedSHOLagrangian m ω₀ a) x tf s₀
      (dampedSHOHerglotzAction m ω₀ a x tf s₀) ∧
      ContDiffOn ℝ 1 (dampedSHOHerglotzAction m ω₀ a x tf s₀) (Icc 0 tf) := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp (a * τ) *
    ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) τ ^ 2 - (1 / 2 : ℝ) * m * ω₀ ^ 2 * x τ ^ 2)
  have hx' := hx.continuousOn_derivWithin (uniqueDiffOn_Icc htf) le_rfl
  have hf : ContinuousOn f (Icc 0 tf) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuousOn_const.mul (hx'.pow 2)).sub (continuousOn_const.mul (hx.continuousOn.pow 2)))
  have hderiv : ∀ t ∈ Icc 0 tf, HasDerivWithinAt (dampedSHOHerglotzAction m ω₀ a x tf s₀)
      (dampedSHOLagrangian m ω₀ a
        (t, x t, derivWithin x (Icc 0 tf) t, dampedSHOHerglotzAction m ω₀ a x tf s₀ t))
      (Icc 0 tf) t := fun t ht ↦ by
    have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
    have hprim : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, f τ) (f t) (Icc 0 tf) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)
    have hexp := (hasDerivAt_exp_neg_mul a t).hasDerivWithinAt (s := Icc 0 tf)
    refine (((hexp.const_mul s₀).fun_add (hexp.fun_mul hprim)).congr (fun _ _ ↦ rfl)
      rfl).congr_deriv ?_; simp only [dampedSHOLagrangian_apply, dampedSHOHerglotzAction_apply, f]
    have hcancel : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination ((1 / 2 : ℝ) * m * derivWithin x (Icc 0 tf) t ^ 2 -
      (1 / 2 : ℝ) * m * ω₀ ^ 2 * x t ^ 2) * hcancel
  have hsol := isHerglotzActionSolOn_iff.2 ⟨dampedSHOHerglotzAction_zero_time m ω₀ a x tf s₀,
    DifferentiableOn.continuousOn (fun t ht ↦ (hderiv t ht).differentiableWithinAt), hderiv⟩
  exact ⟨isPaperHerglotzAction_iff.2 hsol,
    hsol.contDiffOn (contDiff_dampedSHOLagrangian m ω₀ a 1).continuous htf hx⟩

/-! ### 2. Action Eigenvalue Spectrum & Sine-Mode Diagonalization -/

private lemma herglotzR0_dampedSHO (m ω₀ a : ℝ) (z : ℝ × ℝ × ℝ × ℝ) (u₁ u₂ : ℝ) :
    herglotzR0 (dampedSHOLagrangian m ω₀ a) z u₁ u₂ = -(m * ω₀ ^ 2) * u₁ * u₂ := by
  have hB_q : (fun q' ↦ herglotzDerivS (dampedSHOLagrangian m ω₀ a) (z.1, q', z.2.2.1, z.2.2.2)) =
      Function.const ℝ (-a) := funext fun _ ↦ herglotzDerivS_dampedSHO m ω₀ a _
  have hB_s : (fun s' ↦ herglotzDerivS (dampedSHOLagrangian m ω₀ a) (z.1, z.2.1, z.2.2.1, s')) =
      fun _ ↦ -a := funext fun _ ↦ herglotzDerivS_dampedSHO m ω₀ a _
  have hR0 : herglotzR0 (dampedSHOLagrangian m ω₀ a) z = fderiv ℝ (fderiv ℝ
      (fun q' ↦ dampedSHOLagrangian m ω₀ a (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      rw [herglotzR0_def]; dsimp only; rw [hB_q, hB_s, fderiv_const, deriv_const]; simp
  have hd1 : deriv (fun q' : ℝ ↦ dampedSHOLagrangian m ω₀ a (z.1, q', z.2.2.1, z.2.2.2)) =
      fun q' ↦ -(m * ω₀ ^ 2) * q' := funext fun q' ↦ by
    simp only [dampedSHOLagrangian_apply]; exact ((((hasDerivAt_const q' _).fun_sub
      ((hasDerivAt_pow 2 q').const_mul ((1 / 2 : ℝ) * m * ω₀ ^ 2))).fun_add
      (hasDerivAt_const q' _)).congr_deriv (by push_cast; ring)).deriv
  rw [hR0, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
    iteratedDeriv_one, hd1, (((hasDerivAt_id' z.2.1).const_mul (-(m * ω₀ ^ 2))).congr_deriv
      (mul_one _)).deriv, smul_eq_mul]; ring
private lemma herglotzSecondaryLagrangian_dampedSHO (m ω₀ a : ℝ) (z : ℝ × ℝ × ℝ × ℝ) (u w : ℝ) :
    herglotzSecondaryLagrangian (dampedSHOLagrangian m ω₀ a) z u w =
      m * w ^ 2 - m * ω₀ ^ 2 * u ^ 2 := by
  rw [herglotzSecondaryLagrangian_def, dampedSHOLagrangian_def, herglotzP_potentialDamping_1D,
    herglotzQ_potentialDamping_1D (contDiff_shoPotential m ω₀ 2), zero_apply, zero_apply,
    mul_zero, add_zero, ← dampedSHOLagrangian_def, herglotzR0_dampedSHO]; ring

/-- Trajectory and action independence of `paperSecondVar` for `dampedSHOLagrangian m ω₀ a`. -/
theorem paperSecondVar_dampedSHO_indep_trajectory (m ω₀ a : ℝ) (x₁ x₂ S₁ S₂ y : ℝ → ℝ) (tf : ℝ) :
    paperSecondVar (dampedSHOLagrangian m ω₀ a) x₁ S₁ y tf =
      paperSecondVar (dampedSHOLagrangian m ω₀ a) x₂ S₂ y tf := by
  simp only [paperSecondVar_apply, herglotzSecondVar_def, herglotzDerivS_dampedSHO,
    herglotzSecondaryLagrangian_dampedSHO]

/-- Trajectory and action independence of `paperReducedSecondVar` for `dampedSHOLagrangian`. -/
theorem paperReducedSecondVar_dampedSHO_indep_trajectory (m ω₀ a : ℝ) (x₁ x₂ S₁ S₂ y : ℝ → ℝ)
    (tf : ℝ) :
    paperReducedSecondVar (dampedSHOLagrangian m ω₀ a) x₁ S₁ y tf =
      paperReducedSecondVar (dampedSHOLagrangian m ω₀ a) x₂ S₂ y tf := by
  simp only [paperReducedSecondVar_apply, herglotzReducedSecondVar_def, herglotzDerivS_dampedSHO,
    ← paperSecondVar_apply, paperSecondVar_dampedSHO_indep_trajectory m ω₀ a x₁ x₂ S₁ S₂]

/-- Positive exponential scaling between `paperSecondVar` and `paperReducedSecondVar`. -/
theorem paperSecondVar_dampedSHO_eq_exp_mul_reduced (m ω₀ a : ℝ) (x S₀ y : ℝ → ℝ) (tf : ℝ) :
    paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf =
      Real.exp (-(a * tf)) * paperReducedSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf := by
  rw [paperSecondVar_apply, paperReducedSecondVar_apply, herglotzReducedSecondVar_def]
  have hint : (∫ s in (0 : ℝ)..tf,
      herglotzDerivS (dampedSHOLagrangian m ω₀ a) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
      -(a * tf) := by simp [herglotzDerivS_dampedSHO, mul_comm]
  rw [hint, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Reduction of `paperReducedSecondVar` of `dampedSHOLagrangian m ω₀ a` on `[0, tf]` (`0 < tf`)
to the constant-coefficient `sturmQuadForm` evaluated on `paperGaugeEta`. -/
theorem paperReducedSecondVar_dampedSHO_eq_sturmQuadForm {m ω₀ a tf : ℝ} {y : ℝ → ℝ}
    (x S₀ : ℝ → ℝ) (htf : 0 < tf) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hytf : y tf = 0) :
    paperReducedSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf =
      sturmQuadForm (fun _ ↦ m) (fun _ ↦ m * dampedFreqSq ω₀ a)
        (paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y) 0 tf := by
  rw [paperReducedSecondVar_dampedSHO_indep_trajectory m ω₀ a x 0 S₀ 0 y tf,
    paperReducedSecondVar_apply, dampedSHOLagrangian_def]
  have hred : herglotzReducedSecondVar
      (herglotzPotentialDampingLagrangian m (shoPotential m ω₀) (fun _ ↦ -a)) 0 0 y 0 tf = _ :=
    herglotzReducedSecondVar_1D (contDiff_shoPotential m ω₀ 2) contDiff_const htf
      (contDiffOn_const (c := (0 : ℝ))) hy hy0 hytf (continuousOn_const (c := (0 : ℝ)))
  rw [hred, ← dampedSHOLagrangian_def, show (fun t ↦
      Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, -a) * y t) =
      paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y from funext fun t ↦ by
        rw [paperGaugeEta_dampedSHO_apply]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 2; ring,
    sturmQuadForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_deriv_shoPotential, deriv_const, dampedFreqSq_def]; ring

/-- Eigenmode ODE for `Variational.dirichletSineMode 0 tf n` under `-d²/dt² - ω_d²`
(`0 < tf`). -/
theorem dirichletSineMode_dampedSHO_ode (ω₀ a : ℝ) {tf : ℝ} (htf : 0 < tf) (n : ℕ) (t : ℝ) :
    -(deriv (deriv (dirichletSineMode 0 tf n)) t) -
        dampedFreqSq ω₀ a * dirichletSineMode 0 tf n t =
      ((n * Real.pi / tf) ^ 2 - ω₀ ^ 2 + a ^ 2 / 4) * dirichletSineMode 0 tf n t := by
  rw [neg_deriv_deriv_dirichletSineMode htf, sub_zero, dampedFreqSq_def]; ring

private lemma clmOfBilin_real_apply (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u : ℝ) :
    continuousLinearMapOfBilin B u = B u 1 := by
  simpa using (continuousLinearMapOfBilin_apply (E := ℝ) B u 1)

/-- Action eigenvalue equation for `herglotzJacobiOp` of `dampedSHOLagrangian m ω₀ a` on
`Variational.dirichletSineMode 0 tf n` over `[0, tf]`. -/
theorem herglotzJacobiOp_dampedSHO_dirichletSineMode {m ω₀ a tf : ℝ} (x S₀ : ℝ → ℝ)
    (htf : 0 < tf) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    herglotzJacobiOp (dampedSHOLagrangian m ω₀ a) x S₀ 0 tf (dirichletSineMode 0 tf n) t =
      dampedSHOEigenvalue m ω₀ a tf n * dirichletSineMode 0 tf n t := by
  let L := dampedSHOLagrangian m ω₀ a; let b_n := dirichletSineMode 0 tf n
  have hu := uniqueDiffOn_Icc htf
  have hP_term : derivWithin (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin b_n (Icc 0 tf) τ)) (Icc 0 tf) t = m * deriv (deriv b_n) t := by
    have hcongr : EqOn (fun τ ↦ continuousLinearMapOfBilin
        (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (derivWithin b_n (Icc 0 tf) τ)) (fun τ ↦ m * deriv b_n τ) (Icc 0 tf) := fun τ hτ ↦ by
      dsimp only; rw [clmOfBilin_real_apply, show L = _ from dampedSHOLagrangian_def m ω₀ a,
        herglotzP_potentialDamping_1D,
        (hasDerivAt_dirichletSineMode htf n τ).hasDerivWithinAt.derivWithin (hu τ hτ),
        deriv_dirichletSineMode htf]; ring
    exact ((((hasDerivAt_deriv_dirichletSineMode htf n t).congr_deriv
      (hasDerivAt_deriv_dirichletSineMode htf n t).deriv.symm).const_mul m).hasDerivWithinAt.congr
      hcongr (hcongr ht)).derivWithin (hu t ht)
  have hQ : ∀ z, herglotzQ L z = 0 := fun z ↦ by
    rw [show L = _ from dampedSHOLagrangian_def m ω₀ a]
    exact herglotzQ_potentialDamping_1D (contDiff_shoPotential m ω₀ 2) z
  have hQ_term : derivWithin (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (b_n τ)) (Icc 0 tf) t = 0 := by
    rw [show (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L
      (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (b_n τ)) = 0 from funext fun _ ↦ by simp [hQ],
      derivWithin_zero]; rfl
  have hR_term : continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (b_n t) =
      (-m * ω₀ ^ 2 + m * a ^ 2 / 4) * b_n t := by
    rw [clmOfBilin_real_apply, show L = _ from dampedSHOLagrangian_def m ω₀ a,
      herglotzR_potentialDamping_1D (contDiff_shoPotential m ω₀ 2) contDiff_const htf ht,
      deriv_deriv_shoPotential, deriv_const]; ring
  rw [herglotzJacobiOp_def]; dsimp only
  rw [hP_term, hQ_term, hQ, ContinuousLinearMap.flip_zero, clmOfBilin_real_apply, zero_apply,
    zero_apply, hR_term]
  have hode := neg_deriv_deriv_dirichletSineMode htf n t; rw [sub_zero] at hode
  rw [sub_zero, add_zero, show -(m * deriv (deriv b_n) t) = m * (-(deriv (deriv b_n) t)) by ring,
    hode, dampedSHOEigenvalue_def]; ring

/-- Normalized action eigenvalue spectrum `λ_n / m` in terms of `ω = 2π / tf` (`m ≠ 0`,
`tf ≠ 0`). -/
theorem dampedSHOEigenvalue_div_mass_eq {m : ℝ} (hm : m ≠ 0) (ω₀ a : ℝ) {tf : ℝ}
    (htf : tf ≠ 0) (n : ℕ) :
    dampedSHOEigenvalue m ω₀ a tf n / m =
      (n * (2 * Real.pi / tf) / 2) ^ 2 - ω₀ ^ 2 + a ^ 2 / 4 := by
  rw [dampedSHOEigenvalue_def]; field_simp [hm, htf]

/-- At `a = 0`, `dampedSHOEigenvalue` recovers the conservative spectrum `(n ω / 2)² - ω₀²`
(`m ≠ 0`, `tf ≠ 0`). -/
theorem dampedSHOEigenvalue_zero_damping_div_mass {m : ℝ} (hm : m ≠ 0) (ω₀ : ℝ) {tf : ℝ}
    (htf : tf ≠ 0) (n : ℕ) :
    dampedSHOEigenvalue m ω₀ 0 tf n / m = (n * (2 * Real.pi / tf) / 2) ^ 2 - ω₀ ^ 2 := by
  rw [dampedSHOEigenvalue_div_mass_eq hm ω₀ 0 htf]; ring

/-- Spectral diagonalization of `paperReducedSecondVar` on finite Dirichlet sine sums. -/
theorem paperReducedSecondVar_dampedSHO_sum_dirichletSineMode {m ω₀ a tf : ℝ} {y : ℝ → ℝ}
    (x S₀ : ℝ → ℝ) (htf : 0 < tf) (N : ℕ) (β : ℕ → ℝ)
    (hη : paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y =
      ∑ n ∈ Finset.Icc 1 N, β n • dirichletSineMode 0 tf n) :
    paperReducedSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf =
      ∑ n ∈ Finset.Icc 1 N, dampedSHOEigenvalue m ω₀ a tf n * β n ^ 2 := by
  let u : ℝ → ℝ := ∑ n ∈ Finset.Icc 1 N, β n • dirichletSineMode 0 tf n
  have hy_eq : y = fun t ↦ Real.exp (-(a * t / 2)) * u t := funext fun t ↦ by
    have ht := congrFun hη t; rw [paperGaugeEta_dampedSHO_apply] at ht; dsimp only [u]
    rw [← ht, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hu_cd : ContDiff ℝ 1 u := by
    rw [show u = fun t ↦ ∑ n ∈ Finset.Icc 1 N, β n * dirichletSineMode 0 tf n t by
      ext t; simp [u, Finset.sum_apply, smul_eq_mul] ]
    exact ContDiff.sum fun n _ ↦
      contDiff_const.mul ((contDiff_dirichletSineMode 0 tf n).of_le le_top)
  have hy_cd : ContDiffOn ℝ 1 y (Icc 0 tf) := by
    rw [hy_eq]
    exact ((((contDiff_const.mul contDiff_id).div_const 2).neg.exp).mul hu_cd).contDiffOn
  rw [paperReducedSecondVar_dampedSHO_eq_sturmQuadForm x S₀ htf hy_cd
      (by simp [hy_eq, u, Finset.sum_apply])
      (by simp [hy_eq, u, Finset.sum_apply, dirichletSineMode_right htf]), hη,
    sturmQuadForm_sum_dirichletSineMode htf N β]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sub_zero, dampedSHOEigenvalue_def, dampedFreqSq_def]; ring

private lemma paperSecondVar_dampedSHO_single_mode {m ω₀ a tf : ℝ} (x S₀ : ℝ → ℝ)
    (htf : 0 < tf) {n : ℕ} (hn : 1 ≤ n) :
    let y : ℝ → ℝ := fun t ↦ Real.exp (-(a * t / 2)) * dirichletSineMode 0 tf n t
    ContDiff ℝ ⊤ y ∧ y 0 = 0 ∧ y tf = 0 ∧
      paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf =
        Real.exp (-(a * tf)) * dampedSHOEigenvalue m ω₀ a tf n := by
  intro y; have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
  have hη : paperGaugeEta (dampedSHOLagrangian m ω₀ a) x S₀ tf y =
      ∑ k ∈ Finset.Icc 1 n, (if k = n then (1 : ℝ) else 0) • dirichletSineMode 0 tf k := by
    ext t; rw [paperGaugeEta_dampedSHO_apply]
    simp only [y, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn]) (fun h ↦ (h hmem).elim)]; simp
  have hred := paperReducedSecondVar_dampedSHO_sum_dirichletSineMode x S₀ htf n
    (fun k ↦ if k = n then 1 else 0) hη
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn]) (fun h ↦ (h hmem).elim)] at hred
  simp only [↓reduceIte, one_pow, mul_one] at hred
  exact ⟨(((contDiff_const.mul contDiff_id).div_const 2).neg.exp).mul
      (contDiff_dirichletSineMode 0 tf n),
    by simp [y], by simp [y, dirichletSineMode_right htf],
    by rw [paperSecondVar_dampedSHO_eq_exp_mul_reduced, hred]⟩

/-! ### 3. Underdamped Regime (`|a| < 2 ω₀`): Kinetic Focus, Trichotomy, and Critical Divergence -/

/-- Strict positivity of `dampedFreqSq ω₀ a = ω₀² - a² / 4` when `|a| < 2 ω₀`. -/
theorem dampedFreqSq_pos {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) : 0 < dampedFreqSq ω₀ a := by
  have hsq : a ^ 2 < (2 * ω₀) ^ 2 := sq_abs a ▸ pow_lt_pow_left₀ ha (abs_nonneg a) two_ne_zero
  rw [dampedFreqSq_def]; linarith

/-- Strict positivity of `dampedFreq ω₀ a` when `|a| < 2 ω₀`. -/
theorem dampedFreq_pos {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) : 0 < dampedFreq ω₀ a := by
  rw [dampedFreq_def]; exact Real.sqrt_pos.2 (dampedFreqSq_pos ha)

/-- Square of `dampedFreq ω₀ a` when `|a| < 2 ω₀`. -/
theorem dampedFreq_sq {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) : dampedFreq ω₀ a ^ 2 = dampedFreqSq ω₀ a := by
  rw [dampedFreq_def]; exact Real.sq_sqrt (dampedFreqSq_pos ha).le

/-- Factored form `ω_d = ω₀ √(1 - (a / (2 ω₀))²)` of `dampedFreq` (`0 < ω₀`). -/
theorem dampedFreq_eq_mul_sqrt {ω₀ : ℝ} (hω₀ : 0 < ω₀) (a : ℝ) :
    dampedFreq ω₀ a = ω₀ * Real.sqrt (1 - (a / (2 * ω₀)) ^ 2) := by
  rw [dampedFreq_def, dampedFreqSq_def,
    show ω₀ ^ 2 - a ^ 2 / 4 = ω₀ ^ 2 * (1 - (a / (2 * ω₀)) ^ 2) by field_simp [hω₀.ne']; ring,
    Real.sqrt_mul (sq_nonneg ω₀), Real.sqrt_sq hω₀.le]

/-- Smoothness (`C^∞`) of `underdampedSHOTrajectory ω₀ a v₀`. -/
theorem contDiff_underdampedSHOTrajectory (ω₀ a v₀ : ℝ) :
    ContDiff ℝ ⊤ (underdampedSHOTrajectory ω₀ a v₀) := by
  rw [funext (underdampedSHOTrajectory_def ω₀ a v₀)]; fun_prop

private lemma hasDerivAt_underdampedSHOTrajectory (ω₀ a v₀ t : ℝ) :
    HasDerivAt (underdampedSHOTrajectory ω₀ a v₀) ((v₀ / dampedFreq ω₀ a) *
      Real.exp (-(a * t / 2)) * (-(a / 2) * Real.sin (dampedFreq ω₀ a * t) +
        dampedFreq ω₀ a * Real.cos (dampedFreq ω₀ a * t))) t :=
  ((((hasDerivAt_exp_neg_mul_div_two a t).fun_mul
    (hasDerivAt_sin_const_mul (dampedFreq ω₀ a) t)).const_mul (v₀ / dampedFreq ω₀ a)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      rw [underdampedSHOTrajectory_def]; ring)).congr_deriv (by ring)

/-- Initial velocity `x'(0) = v₀` of `underdampedSHOTrajectory ω₀ a v₀` (`|a| < 2 ω₀`). -/
theorem deriv_underdampedSHOTrajectory_zero {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) (v₀ : ℝ) :
    deriv (underdampedSHOTrajectory ω₀ a v₀) 0 = v₀ := by
  rw [(hasDerivAt_underdampedSHOTrajectory ω₀ a v₀ 0).deriv]
  simp [div_mul_cancel₀ v₀ (dampedFreq_pos ha).ne']

private lemma eom_of_hasDerivAt_twice {f f' f'' : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t) (a ω₀ : ℝ)
    (heom : ∀ t, f'' t + a * f' t + ω₀ ^ 2 * f t = 0) :
    ∀ t ∈ Icc 0 tf, dampedSHOEoM ω₀ a f tf t = 0 := fun t ht ↦ by
  have hu := uniqueDiffOn_Icc htf
  have hd1 : EqOn (derivWithin f (Icc 0 tf)) f' (Icc 0 tf) := fun s hs ↦
    (hf s).hasDerivWithinAt.derivWithin (hu s hs)
  rw [dampedSHOEoM_apply, ((hf' t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin (hu t ht),
    hd1 ht, heom t]

/-- `underdampedSHOTrajectory ω₀ a v₀` satisfies `dampedSHOEoM` on `[0, tf]` (`0 < tf`). -/
theorem underdampedSHOTrajectory_eom {ω₀ a tf : ℝ} (ha : |a| < 2 * ω₀) (htf : 0 < tf) (v₀ : ℝ) :
    ∀ t ∈ Icc 0 tf, dampedSHOEoM ω₀ a (underdampedSHOTrajectory ω₀ a v₀) tf t = 0 := by
  let ωd := dampedFreq ω₀ a
  let f' : ℝ → ℝ := fun t ↦ (v₀ / ωd) * Real.exp (-(a * t / 2)) *
    (-(a / 2) * Real.sin (ωd * t) + ωd * Real.cos (ωd * t))
  let f'' : ℝ → ℝ := fun t ↦ (v₀ / ωd) * Real.exp (-(a * t / 2)) *
    ((a ^ 2 / 4 - ωd ^ 2) * Real.sin (ωd * t) - a * ωd * Real.cos (ωd * t))
  have hf' : ∀ t, HasDerivAt f' (f'' t) t := fun t ↦
    ((((hasDerivAt_exp_neg_mul_div_two a t).fun_mul
      (((hasDerivAt_sin_const_mul ωd t).const_mul (-(a / 2))).fun_add
        ((hasDerivAt_cos_const_mul ωd t).const_mul ωd))).const_mul (v₀ / ωd)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by dsimp [f']; ring)
      ).congr_deriv (by dsimp [f'']; ring)
  have hωdsq : ωd ^ 2 = ω₀ ^ 2 - a ^ 2 / 4 := by dsimp [ωd]; rw [dampedFreq_sq ha, dampedFreqSq_def]
  refine eom_of_hasDerivAt_twice htf (hasDerivAt_underdampedSHOTrajectory ω₀ a v₀) hf' a ω₀
    fun t ↦ ?_
  dsimp [f'', f', ωd]; rw [underdampedSHOTrajectory_def]
  linear_combination (v₀ / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) *
    (-Real.sin (dampedFreq ω₀ a * t)) * hωdsq

/-- Strict positivity of `dampedSHOFirstKineticFocus ω₀ a` when `|a| < 2 ω₀`. -/
theorem dampedSHOFirstKineticFocus_pos {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) :
    0 < dampedSHOFirstKineticFocus ω₀ a := by
  rw [dampedSHOFirstKineticFocus_def]; exact div_pos Real.pi_pos (dampedFreq_pos ha)

/-- All four equivalent expressions for `dampedSHOFirstKineticFocus ω₀ a` (`|a| < 2 ω₀`). -/
theorem dampedSHOFirstKineticFocus_eq_forms {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) :
    dampedSHOFirstKineticFocus ω₀ a = (2 * Real.pi) / (2 * dampedFreq ω₀ a) ∧
      dampedSHOFirstKineticFocus ω₀ a = Real.pi / dampedFreq ω₀ a ∧
      dampedSHOFirstKineticFocus ω₀ a = (Real.pi / ω₀) / Real.sqrt (1 - (a / (2 * ω₀)) ^ 2) ∧
      dampedSHOFirstKineticFocus ω₀ a =
        (undampedPeriod ω₀ / 2) / Real.sqrt (1 - (a / (2 * ω₀)) ^ 2) := by
  have hω₀ : 0 < ω₀ := by linarith [abs_nonneg a]
  have h3 : dampedSHOFirstKineticFocus ω₀ a =
      (Real.pi / ω₀) / Real.sqrt (1 - (a / (2 * ω₀)) ^ 2) := by
    rw [dampedSHOFirstKineticFocus_def, dampedFreq_eq_mul_sqrt hω₀ a, div_div]
  refine ⟨by rw [dampedSHOFirstKineticFocus_def, mul_div_mul_left _ _ two_ne_zero],
    dampedSHOFirstKineticFocus_def ω₀ a, h3, ?_⟩
  rw [h3, undampedPeriod_def]; congr 1; ring

/-- In the underdamped regime (`m ≠ 0`, `|a| < 2 ω₀`, `0 < tf`), `dampedSHOEigenvalue m ω₀ a tf 1`
vanishes if and only if `tf = dampedSHOFirstKineticFocus ω₀ a`. -/
theorem dampedSHOEigenvalue_one_eq_zero_iff {m ω₀ a tf : ℝ} (hm : m ≠ 0) (ha : |a| < 2 * ω₀)
    (htf : 0 < tf) :
    dampedSHOEigenvalue m ω₀ a tf 1 = 0 ↔ tf = dampedSHOFirstKineticFocus ω₀ a := by
  have hωd := dampedFreq_pos ha; have hq := div_pos Real.pi_pos htf
  rw [show dampedSHOEigenvalue m ω₀ a tf 1 = m * ((Real.pi / tf) ^ 2 - dampedFreq ω₀ a ^ 2) by
    rw [dampedSHOEigenvalue_def, dampedFreq_sq ha, dampedFreqSq_def]
    simp only [Nat.cast_one, one_mul]; ring, mul_eq_zero]
  simp only [hm, false_or]
  rw [sub_eq_zero, sq_eq_sq₀ hq.le hωd.le, dampedSHOFirstKineticFocus_def, div_eq_iff htf.ne',
    eq_div_iff hωd.ne']
  constructor <;> intro h <;> linarith

private lemma sin_dampedFreq_pos_of_lt {ω₀ a t : ℝ} (ha : |a| < 2 * ω₀) (ht0 : 0 < t)
    (ht : t < dampedSHOFirstKineticFocus ω₀ a) : 0 < Real.sin (dampedFreq ω₀ a * t) := by
  have hωd := dampedFreq_pos ha
  rw [dampedSHOFirstKineticFocus_def, lt_div_iff₀ hωd, mul_comm] at ht
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hωd ht0) ht
private lemma hasDerivAt_vel_underdampedSHO (ω₀ a v₀ t : ℝ) :
    HasDerivAt (fun v ↦ underdampedSHOTrajectory ω₀ a v t)
      ((1 / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) * Real.sin (dampedFreq ω₀ a * t)) v₀ := by
  let c := (1 / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) * Real.sin (dampedFreq ω₀ a * t)
  rw [show (fun v ↦ underdampedSHOTrajectory ω₀ a v t) = fun v ↦ v * c from
    funext fun v ↦ by rw [underdampedSHOTrajectory_def]; dsimp [c]; ring]
  exact ((hasDerivAt_id' v₀).mul_const c).congr_deriv (one_mul c)

/-- Exact first kinetic focus theorem for `underdampedSHOTrajectory ω₀ a` (`|a| < 2 ω₀`). -/
theorem isFirstKineticFocus1D_underdampedSHO {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) (v₀ : ℝ) :
    IsFirstKineticFocus1D (underdampedSHOTrajectory ω₀ a) v₀
      (dampedSHOFirstKineticFocus ω₀ a) := by
  have hωd := dampedFreq_pos ha; rw [isFirstKineticFocus1D_iff, isKineticFocus1D_iff]
  refine ⟨⟨dampedSHOFirstKineticFocus_pos ha,
    (hasDerivAt_vel_underdampedSHO ω₀ a v₀ _).differentiableAt, ?_⟩, fun t ht ↦ ?_⟩
  · rw [(hasDerivAt_vel_underdampedSHO ω₀ a v₀ _).deriv, dampedSHOFirstKineticFocus_def,
      mul_div_cancel₀ _ hωd.ne', Real.sin_pi, mul_zero]
  · rw [(hasDerivAt_vel_underdampedSHO ω₀ a v₀ t).deriv]
    exact (mul_pos (mul_pos (div_pos one_pos hωd) (Real.exp_pos _))
      (sin_dampedFreq_pos_of_lt ha ht.1 ht.2)).ne'

/-- Every trajectory `underdampedSHOTrajectory ω₀ a v₀` returns to `0` at `t_{KF,1}`. -/
theorem underdampedSHOTrajectory_eq_zero_at_focus {ω₀ a : ℝ} (ha : |a| < 2 * ω₀) (v₀ : ℝ) :
    underdampedSHOTrajectory ω₀ a v₀ (dampedSHOFirstKineticFocus ω₀ a) = 0 := by
  rw [underdampedSHOTrajectory_def, dampedSHOFirstKineticFocus_def,
    mul_div_cancel₀ _ (dampedFreq_pos ha).ne', Real.sin_pi, mul_zero]

/-- Distinct-velocity underdamped trajectories coalesce at `t_{KF,1}` and stay distinct before. -/
theorem underdampedSHOTrajectory_ne_before_focus {ω₀ a v₁ v₂ : ℝ} (ha : |a| < 2 * ω₀)
    (hv : v₁ ≠ v₂) :
    underdampedSHOTrajectory ω₀ a v₁ (dampedSHOFirstKineticFocus ω₀ a) =
        underdampedSHOTrajectory ω₀ a v₂ (dampedSHOFirstKineticFocus ω₀ a) ∧
      ∀ t ∈ Ioo 0 (dampedSHOFirstKineticFocus ω₀ a),
        underdampedSHOTrajectory ω₀ a v₁ t ≠ underdampedSHOTrajectory ω₀ a v₂ t := by
  refine ⟨by rw [underdampedSHOTrajectory_eq_zero_at_focus ha,
    underdampedSHOTrajectory_eq_zero_at_focus ha], fun t ht heq ↦ hv ?_⟩
  have hfac := (mul_pos (mul_pos (div_pos one_pos (dampedFreq_pos ha))
    (Real.exp_pos (-(a * t / 2)))) (sin_dampedFreq_pos_of_lt ha ht.1 ht.2)).ne'
  have hlin : (v₁ - v₂) * ((1 / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) *
      Real.sin (dampedFreq ω₀ a * t)) = 0 := by
    rw [show (v₁ - v₂) * ((1 / dampedFreq ω₀ a) * Real.exp (-(a * t / 2)) *
      Real.sin (dampedFreq ω₀ a * t)) = underdampedSHOTrajectory ω₀ a v₁ t -
        underdampedSHOTrajectory ω₀ a v₂ t by
      rw [underdampedSHOTrajectory_def, underdampedSHOTrajectory_def]; ring, sub_eq_zero.2 heq]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_right hfac)

private lemma isSturmLiouvilleSolOn_underdamped_sin {m ω₀ a : ℝ} (hm : 0 < m)
    (ha : |a| < 2 * ω₀) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ m) (fun _ ↦ m * dampedFreqSq ω₀ a)
      (fun t ↦ Real.sin (dampedFreq ω₀ a * t))
      (fun t ↦ m * dampedFreq ω₀ a * Real.cos (dampedFreq ω₀ a * t)) S := by
  let ωd := dampedFreq ω₀ a; have hωdsq : ωd ^ 2 = dampedFreqSq ω₀ a := dampedFreq_sq ha
  exact ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦ ⟨hm,
    ((hasDerivAt_sin_const_mul ωd t).congr_deriv
      (by dsimp [ωd]; rw [mul_assoc, mul_div_cancel_left₀ _ hm.ne'])).hasDerivWithinAt,
    (((hasDerivAt_cos_const_mul ωd t).const_mul (m * ωd)).congr_deriv
      (by rw [← hωdsq]; ring)).hasDerivWithinAt⟩

/-- **Second-variation trichotomy (1/3: before `t_{KF,1}`)**. For `0 < tf < t_{KF,1}`, every
nontrivial `C¹` Dirichlet variation `y` on `[0, tf]` has `0 < paperSecondVar`. -/
theorem paperSecondVar_underdampedSHO_pos_of_lt {m ω₀ a tf : ℝ} {y : ℝ → ℝ} (x S₀ : ℝ → ℝ)
    (hm : 0 < m) (ha : |a| < 2 * ω₀) (htf : 0 < tf) (hlt : tf < dampedSHOFirstKineticFocus ω₀ a)
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hy_ne : ∃ t ∈ Icc 0 tf, y t ≠ 0) :
    0 < paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf := by
  obtain ⟨hη_cd, hη0, hηtf⟩ :=
    paperGaugeEta_dampedSHO_dirichlet (m := m) (ω₀ := ω₀) (a := a) x S₀ hy hy0 hytf
  rw [paperSecondVar_dampedSHO_eq_exp_mul_reduced,
    paperReducedSecondVar_dampedSHO_eq_sturmQuadForm x S₀ htf hy hy0 hytf]
  exact mul_pos (Real.exp_pos _) (sturmQuadForm_pos_of_ne_zero_Ioc htf continuousOn_const
    continuousOn_const (isSturmLiouvilleSolOn_underdamped_sin hm ha (Icc 0 tf))
    (fun t ht ↦ (sin_dampedFreq_pos_of_lt ha ht.1 (ht.2.trans_lt hlt)).ne') hη_cd hη0 hηtf
    (paperGaugeEta_dampedSHO_exists_ne_zero x S₀ hy_ne))

/-- **Second-variation trichotomy (2/3: at `t_{KF,1}`)**. At `tf = t_{KF,1}`, `paperSecondVar ≥ 0`
and vanishes iff `y(t) = c * (exp(-a t / 2) * sin(ω_d t))` on `[0, tf]`. -/
theorem paperSecondVar_underdampedSHO_at_focus {m ω₀ a tf : ℝ} {y : ℝ → ℝ} (x S₀ : ℝ → ℝ)
    (hm : 0 < m) (ha : |a| < 2 * ω₀) (htf_eq : tf = dampedSHOFirstKineticFocus ω₀ a)
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0) :
    0 ≤ paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf ∧
      (paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf = 0 ↔
        ∃ c : ℝ, ∀ t ∈ Icc 0 tf,
          y t = c * (Real.exp (-(a * t / 2)) * Real.sin (dampedFreq ω₀ a * t))) := by
  have htf : 0 < tf := htf_eq ▸ dampedSHOFirstKineticFocus_pos ha
  obtain ⟨hη_cd, hη0, hηtf⟩ :=
    paperGaugeEta_dampedSHO_dirichlet (m := m) (ω₀ := ω₀) (a := a) x S₀ hy hy0 hytf
  have hw_ioo : ∀ t ∈ Ioo 0 tf, Real.sin (dampedFreq ω₀ a * t) ≠ 0 := fun t ht ↦
    (sin_dampedFreq_pos_of_lt ha ht.1 (htf_eq ▸ ht.2)).ne'
  have hwtf : Real.sin (dampedFreq ω₀ a * tf) = 0 := by
    rw [htf_eq, dampedSHOFirstKineticFocus_def,
      mul_div_cancel₀ _ (dampedFreq_pos ha).ne', Real.sin_pi]
  have hsol := isSturmLiouvilleSolOn_underdamped_sin hm ha (Icc 0 tf)
  rw [paperSecondVar_dampedSHO_eq_exp_mul_reduced,
    paperReducedSecondVar_dampedSHO_eq_sturmQuadForm x S₀ htf hy hy0 hytf]
  refine ⟨mul_nonneg (Real.exp_pos _).le (sturmQuadForm_nonneg_of_ne_zero_Ioo htf
    continuousOn_const continuousOn_const hsol hw_ioo hη_cd hη0 hηtf), ?_⟩
  rw [mul_eq_zero]; simp only [Real.exp_ne_zero, false_or]
  rw [sturmQuadForm_eq_zero_iff_of_first_conjugate htf continuousOn_const continuousOn_const hsol
    (by simp) hwtf hw_ioo hη_cd hη0 hηtf]
  refine exists_congr fun c ↦ forall₂_congr fun t _ ↦ ?_; rw [paperGaugeEta_dampedSHO_apply]
  have hexp : Real.exp (a * t / 2) * Real.exp (-(a * t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨fun h ↦ by linear_combination Real.exp (-(a * t / 2)) * h - y t * hexp,
    fun h ↦ by linear_combination Real.exp (a * t / 2) * h +
      c * Real.sin (dampedFreq ω₀ a * t) * hexp⟩

/-- **Second-variation trichotomy (3/3: past `t_{KF,1}`)**. For `t_{KF,1} < tf`, `λ₁ < 0` and
smooth Dirichlet variations realize both negative and positive values of `paperSecondVar`. -/
theorem paperSecondVar_underdampedSHO_saddle_of_gt {m ω₀ a tf : ℝ} (x S₀ : ℝ → ℝ)
    (hm : 0 < m) (ha : |a| < 2 * ω₀) (hgt : dampedSHOFirstKineticFocus ω₀ a < tf) :
    dampedSHOEigenvalue m ω₀ a tf 1 < 0 ∧
      (∃ y_neg : ℝ → ℝ, ContDiff ℝ ⊤ y_neg ∧ y_neg 0 = 0 ∧ y_neg tf = 0 ∧
        paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y_neg tf < 0) ∧
      (∃ y_pos : ℝ → ℝ, ContDiff ℝ ⊤ y_pos ∧ y_pos 0 = 0 ∧ y_pos tf = 0 ∧
        0 < paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y_pos tf) := by
  have hω₀ : 0 < ω₀ := by linarith [abs_nonneg a]
  have htf : 0 < tf := (dampedSHOFirstKineticFocus_pos ha).trans hgt
  have hlam1 : dampedSHOEigenvalue m ω₀ a tf 1 < 0 := by
    have h1 := hgt; rw [dampedSHOFirstKineticFocus_def, div_lt_iff₀ (dampedFreq_pos ha)] at h1
    have hlt_freq : Real.pi / tf < dampedFreq ω₀ a := by rw [div_lt_iff₀ htf]; linarith
    have hsq : (Real.pi / tf) ^ 2 < dampedFreqSq ω₀ a :=
      dampedFreq_sq ha ▸ pow_lt_pow_left₀ hlt_freq (div_pos Real.pi_pos htf).le two_ne_zero
    rw [show dampedSHOEigenvalue m ω₀ a tf 1 = m * ((Real.pi / tf) ^ 2 - dampedFreqSq ω₀ a) by
      rw [dampedSHOEigenvalue_def, dampedFreqSq_def]; simp only [Nat.cast_one, one_mul]; ring]
    exact mul_neg_of_pos_of_neg hm (sub_neg.2 hsq)
  obtain ⟨hy1_cd, hy1_0, hy1_tf, hy1_ev⟩ :=
    paperSecondVar_dampedSHO_single_mode (m := m) (ω₀ := ω₀) (a := a) x S₀ htf le_rfl
  let n : ℕ := Nat.floor (tf * ω₀) + 1
  obtain ⟨hyn_cd, hyn_0, hyn_tf, hyn_ev⟩ := paperSecondVar_dampedSHO_single_mode
    (m := m) (ω₀ := ω₀) (a := a) (n := n) x S₀ htf (Nat.succ_le_succ (Nat.zero_le _))
  have hlam_n : 0 < dampedSHOEigenvalue m ω₀ a tf n := by
    have hn_gt : tf * ω₀ < (n : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (tf * ω₀)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hquot : ω₀ < n * Real.pi / tf := by rw [lt_div_iff₀ htf]; nlinarith [Real.pi_gt_three]
    have hsq := pow_lt_pow_left₀ hquot hω₀.le two_ne_zero
    rw [dampedSHOEigenvalue_def]; exact mul_pos hm (by nlinarith [sq_nonneg a])
  exact ⟨hlam1,
    ⟨_, hy1_cd, hy1_0, hy1_tf, hy1_ev.symm ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) hlam1⟩,
    ⟨_, hyn_cd, hyn_0, hyn_tf, hyn_ev.symm ▸ mul_pos (Real.exp_pos _) hlam_n⟩⟩

/-- Divergence of `dampedSHOFirstKineticFocus ω₀ a → +∞` as `a → (2 ω₀)⁻` (`0 < ω₀`). -/
theorem tendsto_dampedSHOFirstKineticFocus_atTop {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (fun a ↦ dampedSHOFirstKineticFocus ω₀ a) (𝓝[<] (2 * ω₀)) atTop := by
  have hcont : Continuous (fun a : ℝ ↦ Real.sqrt (ω₀ ^ 2 - a ^ 2 / 4)) := by fun_prop
  have hlim0 : Tendsto (fun a ↦ dampedFreq ω₀ a) (𝓝[<] (2 * ω₀)) (𝓝 0) := by
    rw [show (fun a : ℝ ↦ dampedFreq ω₀ a) = fun a ↦ Real.sqrt (ω₀ ^ 2 - a ^ 2 / 4) by
        ext a; rw [dampedFreq_def, dampedFreqSq_def],
      ← show Real.sqrt (ω₀ ^ 2 - (2 * ω₀) ^ 2 / 4) = 0 by
        rw [show ω₀ ^ 2 - (2 * ω₀) ^ 2 / 4 = 0 by ring, Real.sqrt_zero] ]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt
  have hev_pos : ∀ᶠ a in 𝓝[<] (2 * ω₀), dampedFreq ω₀ a ∈ Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (mul_pos two_pos hω₀)] with a ha
    exact dampedFreq_pos (by rw [abs_of_pos ha.1]; exact ha.2)
  exact (Filter.Tendsto.const_mul_atTop Real.pi_pos
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlim0, hev_pos⟩))).congr fun a ↦ by
    dsimp only [Function.comp_apply]; rw [dampedSHOFirstKineticFocus_def, div_eq_mul_inv]

/-! ### 4. Critically Damped (`a = 2 ω₀`) & Overdamped (`a > 2 ω₀`) Regimes -/

/-- Smoothness (`C^∞`) of `criticallyDampedSHOTrajectory ω₀ v₀`. -/
theorem contDiff_criticallyDampedSHOTrajectory (ω₀ v₀ : ℝ) :
    ContDiff ℝ ⊤ (criticallyDampedSHOTrajectory ω₀ v₀) := by
  rw [funext (criticallyDampedSHOTrajectory_def ω₀ v₀)]; fun_prop
private lemma hasDerivAt_criticallyDampedSHOTrajectory (ω₀ v₀ t : ℝ) :
    HasDerivAt (criticallyDampedSHOTrajectory ω₀ v₀)
      (v₀ * (1 - ω₀ * t) * Real.exp (-(ω₀ * t))) t :=
  ((((hasDerivAt_id' t).const_mul v₀).fun_mul (hasDerivAt_exp_neg_mul ω₀ t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ criticallyDampedSHOTrajectory_def ω₀ v₀ s)
    ).congr_deriv (by ring)

/-- Initial velocity `x'(0) = v₀` of `criticallyDampedSHOTrajectory ω₀ v₀`. -/
theorem deriv_criticallyDampedSHOTrajectory_zero (ω₀ v₀ : ℝ) :
    deriv (criticallyDampedSHOTrajectory ω₀ v₀) 0 = v₀ := by
  rw [(hasDerivAt_criticallyDampedSHOTrajectory ω₀ v₀ 0).deriv]; simp

/-- `criticallyDampedSHOTrajectory ω₀ v₀` solves `dampedSHOEoM ω₀ (2 * ω₀)` on `[0, tf]`. -/
theorem criticallyDampedSHOTrajectory_eom (ω₀ v₀ : ℝ) {tf : ℝ} (htf : 0 < tf) :
    ∀ t ∈ Icc 0 tf, dampedSHOEoM ω₀ (2 * ω₀) (criticallyDampedSHOTrajectory ω₀ v₀) tf t = 0 := by
  let f' : ℝ → ℝ := fun t ↦ v₀ * (1 - ω₀ * t) * Real.exp (-(ω₀ * t))
  let f'' : ℝ → ℝ := fun t ↦ v₀ * (ω₀ ^ 2 * t - 2 * ω₀) * Real.exp (-(ω₀ * t))
  have hf' : ∀ t, HasDerivAt f' (f'' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ v₀ * (1 - ω₀ * s)) (-v₀ * ω₀) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul ω₀)).const_mul v₀
        ).congr_deriv (by ring)
    exact (hlin.fun_mul (hasDerivAt_exp_neg_mul ω₀ t)).congr_deriv (by dsimp [f'']; ring)
  refine eom_of_hasDerivAt_twice htf (hasDerivAt_criticallyDampedSHOTrajectory ω₀ v₀) hf'
    (2 * ω₀) ω₀ fun t ↦ ?_; dsimp [f'', f']; rw [criticallyDampedSHOTrajectory_def]; ring

/-- Velocity sensitivity `(∂x/∂v₀)(t) = t exp(-ω₀ t)` of `criticallyDampedSHOTrajectory ω₀`. -/
theorem deriv_vel_criticallyDampedSHO (ω₀ v₀ t : ℝ) :
    deriv (fun v ↦ criticallyDampedSHOTrajectory ω₀ v t) v₀ = t * Real.exp (-(ω₀ * t)) := by
  refine HasDerivAt.deriv ?_; rw [show (fun v ↦ criticallyDampedSHOTrajectory ω₀ v t) =
    fun v ↦ v * (t * Real.exp (-(ω₀ * t))) from funext fun v ↦ by
      rw [criticallyDampedSHOTrajectory_def]; ring]
  exact ((hasDerivAt_id' v₀).mul_const (t * Real.exp (-(ω₀ * t)))).congr_deriv (one_mul _)

/-- Positivity `(∂x/∂v₀)(t) > 0` for `t > 0` and absence of kinetic foci at critical damping. -/
theorem not_isKineticFocus1D_criticallyDampedSHO (ω₀ v₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < deriv (fun v ↦ criticallyDampedSHOTrajectory ω₀ v t) v₀ ∧
      ¬ IsKineticFocus1D (criticallyDampedSHOTrajectory ω₀) v₀ t := by
  have hpos : 0 < deriv (fun v ↦ criticallyDampedSHOTrajectory ω₀ v t) v₀ :=
    deriv_vel_criticallyDampedSHO ω₀ v₀ t ▸ mul_pos ht (Real.exp_pos _)
  exact ⟨hpos, fun hkf ↦ hpos.ne' (isKineticFocus1D_iff.1 hkf).2.2⟩

/-- Strict velocity monotonicity in the critically damped regime for `t > 0`. -/
theorem criticallyDampedSHOTrajectory_strictMono_vel (ω₀ : ℝ) {v₁ v₂ t : ℝ} (hv : v₁ < v₂)
    (ht : 0 < t) :
    criticallyDampedSHOTrajectory ω₀ v₁ t < criticallyDampedSHOTrajectory ω₀ v₂ t := by
  rw [criticallyDampedSHOTrajectory_def, criticallyDampedSHOTrajectory_def, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_right hv (mul_pos ht (Real.exp_pos _))

/-- Smoothness (`C^∞`) of `overdampedSHOTrajectory ω₀ a v₀`. -/
theorem contDiff_overdampedSHOTrajectory (ω₀ a v₀ : ℝ) :
    ContDiff ℝ ⊤ (overdampedSHOTrajectory ω₀ a v₀) := by
  rw [funext (overdampedSHOTrajectory_def ω₀ a v₀)]; dsimp only; fun_prop
private lemma overdamped_kappa_pos_and_sq {ω₀ a : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a) :
    0 < Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2) ∧
      Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2) ^ 2 = a ^ 2 / 4 - ω₀ ^ 2 := by
  have hsq : (2 * ω₀) ^ 2 < a ^ 2 := pow_lt_pow_left₀ ha (by positivity) two_ne_zero
  have hsub : 0 < a ^ 2 / 4 - ω₀ ^ 2 := by linarith
  exact ⟨Real.sqrt_pos.2 hsub, Real.sq_sqrt hsub.le⟩
private lemma overdampedSHOTrajectory_eq_exp_sub (ω₀ a v₀ t : ℝ) :
    overdampedSHOTrajectory ω₀ a v₀ t = (v₀ / (2 * Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2))) *
      (Real.exp ((-a / 2 + Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)) * t) -
        Real.exp ((-a / 2 - Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)) * t)) := by
  rw [overdampedSHOTrajectory_def]; dsimp only
  rw [mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> [congr 1; congr 1] <;> ring
private lemma hasDerivAt_overdampedSHOTrajectory (ω₀ a v₀ t : ℝ) :
    let κ := Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)
    HasDerivAt (overdampedSHOTrajectory ω₀ a v₀) ((v₀ / (2 * κ)) *
      ((-a / 2 + κ) * Real.exp ((-a / 2 + κ) * t) - (-a / 2 - κ) * Real.exp ((-a / 2 - κ) * t)))
      t := by
  intro κ; have htot := ((hasDerivAt_exp_const_mul (-a / 2 + κ) t).fun_sub
    (hasDerivAt_exp_const_mul (-a / 2 - κ) t)).const_mul (v₀ / (2 * κ))
  rwa [show (fun s ↦ (v₀ / (2 * κ)) *
    (Real.exp ((-a / 2 + κ) * s) - Real.exp ((-a / 2 - κ) * s))) = overdampedSHOTrajectory ω₀ a v₀
    from funext fun s ↦ (overdampedSHOTrajectory_eq_exp_sub ω₀ a v₀ s).symm] at htot

/-- Initial velocity `x'(0) = v₀` of `overdampedSHOTrajectory ω₀ a v₀` (`0 < ω₀`, `2 * ω₀ < a`). -/
theorem deriv_overdampedSHOTrajectory_zero {ω₀ a : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a) (v₀ : ℝ) :
    deriv (overdampedSHOTrajectory ω₀ a v₀) 0 = v₀ := by
  obtain ⟨hκ, _⟩ := overdamped_kappa_pos_and_sq hω₀ ha
  rw [(hasDerivAt_overdampedSHOTrajectory ω₀ a v₀ 0).deriv]; simp only [mul_zero, Real.exp_zero,
    mul_one, show -a / 2 + Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2) -
      (-a / 2 - Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)) = 2 * Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2) by ring,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hκ.ne')]

/-- `overdampedSHOTrajectory ω₀ a v₀` solves `dampedSHOEoM ω₀ a` on `[0, tf]` (`0 < tf`). -/
theorem overdampedSHOTrajectory_eom {ω₀ a tf : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a) (htf : 0 < tf)
    (v₀ : ℝ) :
    ∀ t ∈ Icc 0 tf, dampedSHOEoM ω₀ a (overdampedSHOTrajectory ω₀ a v₀) tf t = 0 := by
  obtain ⟨_, hκsq⟩ := overdamped_kappa_pos_and_sq hω₀ ha
  let κ := Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2); let r₁ := -a / 2 + κ; let r₂ := -a / 2 - κ
  let f' : ℝ → ℝ := fun t ↦ (v₀ / (2 * κ)) * (r₁ * Real.exp (r₁ * t) - r₂ * Real.exp (r₂ * t))
  let f'' : ℝ → ℝ := fun t ↦ (v₀ / (2 * κ)) *
    (r₁ ^ 2 * Real.exp (r₁ * t) - r₂ ^ 2 * Real.exp (r₂ * t))
  have hf' : ∀ t, HasDerivAt f' (f'' t) t := fun t ↦
    ((((hasDerivAt_exp_const_mul r₁ t).const_mul r₁).congr_deriv (by ring)).fun_sub
      (((hasDerivAt_exp_const_mul r₂ t).const_mul r₂).congr_deriv (by ring))).const_mul
      (v₀ / (2 * κ))
  refine eom_of_hasDerivAt_twice htf (hasDerivAt_overdampedSHOTrajectory ω₀ a v₀) hf' a ω₀
    fun t ↦ ?_; dsimp [f'', f', r₁, r₂, κ]; rw [overdampedSHOTrajectory_eq_exp_sub ω₀ a v₀ t]
  linear_combination (v₀ / (2 * Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2))) *
    (Real.exp ((-a / 2 + Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)) * t) -
      Real.exp ((-a / 2 - Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)) * t)) * hκsq

private abbrev overdampedVelFactor (ω₀ a t : ℝ) : ℝ :=
  let κ := Real.sqrt (a ^ 2 / 4 - ω₀ ^ 2)
  (1 / (2 * κ)) * Real.exp (-(a * t / 2)) * (Real.exp (κ * t) - Real.exp (-(κ * t)))
private lemma overdampedSHOTrajectory_eq_mul_vel (ω₀ a v t : ℝ) :
    overdampedSHOTrajectory ω₀ a v t = v * overdampedVelFactor ω₀ a t := by
  rw [overdampedSHOTrajectory_def]; dsimp [overdampedVelFactor]; ring
private lemma overdampedVelFactor_pos {ω₀ a t : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a) (ht : 0 < t) :
    0 < overdampedVelFactor ω₀ a t := by
  obtain ⟨hκ, _⟩ := overdamped_kappa_pos_and_sq hω₀ ha
  exact mul_pos (mul_pos (div_pos one_pos (mul_pos two_pos hκ)) (Real.exp_pos _))
    (sub_pos.2 (Real.exp_lt_exp.2 (by linarith [mul_pos hκ ht])))

/-- Positivity `(∂x/∂v₀)(t) > 0` for `t > 0` and absence of kinetic foci in overdamping. -/
theorem not_isKineticFocus1D_overdampedSHO {ω₀ a : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a)
    (v₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < deriv (fun v ↦ overdampedSHOTrajectory ω₀ a v t) v₀ ∧
      ¬ IsKineticFocus1D (overdampedSHOTrajectory ω₀ a) v₀ t := by
  have hd : HasDerivAt (fun v ↦ overdampedSHOTrajectory ω₀ a v t)
      (overdampedVelFactor ω₀ a t) v₀ := by
    rw [funext fun v ↦ overdampedSHOTrajectory_eq_mul_vel ω₀ a v t]
    exact ((hasDerivAt_id' v₀).mul_const _).congr_deriv (one_mul _)
  have hpos := hd.deriv.symm ▸ overdampedVelFactor_pos hω₀ ha ht
  exact ⟨hpos, fun hkf ↦ hpos.ne' (isKineticFocus1D_iff.1 hkf).2.2⟩

/-- Strict velocity monotonicity in the overdamped regime (`0 < ω₀`, `2 * ω₀ < a`, `t > 0`). -/
theorem overdampedSHOTrajectory_strictMono_vel {ω₀ a : ℝ} (hω₀ : 0 < ω₀) (ha : 2 * ω₀ < a)
    {v₁ v₂ t : ℝ} (hv : v₁ < v₂) (ht : 0 < t) :
    overdampedSHOTrajectory ω₀ a v₁ t < overdampedSHOTrajectory ω₀ a v₂ t := by
  rw [overdampedSHOTrajectory_eq_mul_vel, overdampedSHOTrajectory_eq_mul_vel]
  exact mul_lt_mul_of_pos_right hv (overdampedVelFactor_pos hω₀ ha ht)
private lemma dampedFreqSq_nonpos_of_strong_damping {ω₀ a : ℝ} (hω₀ : 0 ≤ ω₀)
    (ha : 2 * ω₀ ≤ |a|) : dampedFreqSq ω₀ a ≤ 0 := by
  have hsq : (2 * ω₀) ^ 2 ≤ a ^ 2 := sq_abs a ▸ pow_le_pow_left₀ (by positivity) ha 2
  rw [dampedFreqSq_def]; linarith

/-- Every eigenvalue `dampedSHOEigenvalue m ω₀ a tf n` (`n ≥ 1`) is positive when `2 * ω₀ ≤ |a|`. -/
theorem dampedSHOEigenvalue_pos_of_strong_damping {m ω₀ a tf : ℝ} (hm : 0 < m) (hω₀ : 0 ≤ ω₀)
    (ha : 2 * ω₀ ≤ |a|) (htf : 0 < tf) {n : ℕ} (hn : 1 ≤ n) :
    0 < dampedSHOEigenvalue m ω₀ a tf n := by
  have hfreq := dampedFreqSq_nonpos_of_strong_damping hω₀ ha; rw [dampedFreqSq_def] at hfreq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmode := sq_pos_of_pos (div_pos (mul_pos hn_pos Real.pi_pos) htf)
  rw [dampedSHOEigenvalue_def]; exact mul_pos hm (by linarith)

/-- Unconditional action minimization across all `tf > 0` when `2 * ω₀ ≤ |a|` (`0 < m`). -/
theorem paperSecondVar_dampedSHO_pos_of_strong_damping {m ω₀ a tf : ℝ} {y : ℝ → ℝ}
    (x S₀ : ℝ → ℝ) (hm : 0 < m) (hω₀ : 0 ≤ ω₀) (ha : 2 * ω₀ ≤ |a|) (htf : 0 < tf)
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hy_ne : ∃ t ∈ Icc 0 tf, y t ≠ 0) :
    0 < paperSecondVar (dampedSHOLagrangian m ω₀ a) x S₀ y tf := by
  obtain ⟨hη_cd, hη0, hηtf⟩ :=
    paperGaugeEta_dampedSHO_dirichlet (m := m) (ω₀ := ω₀) (a := a) x S₀ hy hy0 hytf
  have hMq : (0 : ℝ) < m * (Real.pi / (tf - 0)) ^ 2 := by
    rw [sub_zero]; exact mul_pos hm (sq_pos_of_pos (div_pos Real.pi_pos htf))
  rw [paperSecondVar_dampedSHO_eq_exp_mul_reduced,
    paperReducedSecondVar_dampedSHO_eq_sturmQuadForm x S₀ htf hy hy0 hytf]
  exact mul_pos (Real.exp_pos _) (sturmQuadForm_pos_of_bound htf continuousOn_const
    continuousOn_const hm (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ mul_nonpos_of_nonneg_of_nonpos hm.le (dampedFreqSq_nonpos_of_strong_damping hω₀ ha))
    hMq hη_cd hη0 hηtf (paperGaugeEta_dampedSHO_exists_ne_zero x S₀ hy_ne))

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness (`m = 1`, `ω₀ = 1`, `v₀ = 1`, `s₀ = 0`) across
underdamped (`a = 1`, `tf = 1` and `tf = 5`) and critically damped (`a = 2`) trajectories. -/
theorem dampedSHO_joint_nonvacuity_witness :
    let x_u := underdampedSHOTrajectory 1 1 1; let x_c := criticallyDampedSHOTrajectory 1 1
    let S_u1 := dampedSHOHerglotzAction 1 1 1 x_u 1 0
    let S_u5 := dampedSHOHerglotzAction 1 1 1 x_u 5 0
    let S_c5 := dampedSHOHerglotzAction 1 1 2 x_c 5 0
    ContDiff ℝ ⊤ x_u ∧ x_u 0 = 0 ∧ deriv x_u 0 = 1 ∧
      IsPaperHerglotzAction (dampedSHOLagrangian 1 1 1) x_u 1 0 S_u1 ∧
      IsPaperHerglotzAction (dampedSHOLagrangian 1 1 1) x_u 5 0 S_u5 ∧
      (∀ t ∈ Icc (0 : ℝ) 5, dampedSHOEoM 1 1 x_u 5 t = 0) ∧
      IsFirstKineticFocus1D (underdampedSHOTrajectory 1 1) 1 (dampedSHOFirstKineticFocus 1 1) ∧
      (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 1) → y 0 = 0 → y 1 = 0 →
        (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) →
        0 < paperSecondVar (dampedSHOLagrangian 1 1 1) x_u S_u1 y 1) ∧
      (∃ y_neg : ℝ → ℝ, ContDiff ℝ ⊤ y_neg ∧ y_neg 0 = 0 ∧ y_neg 5 = 0 ∧
        paperSecondVar (dampedSHOLagrangian 1 1 1) x_u S_u5 y_neg 5 < 0) ∧
      ContDiff ℝ ⊤ x_c ∧ x_c 0 = 0 ∧ deriv x_c 0 = 1 ∧
      IsPaperHerglotzAction (dampedSHOLagrangian 1 1 2) x_c 5 0 S_c5 ∧
      (∀ t ∈ Icc (0 : ℝ) 5, dampedSHOEoM 1 2 x_c 5 t = 0) ∧
      (∀ t > 0, ¬ IsKineticFocus1D (criticallyDampedSHOTrajectory 1) 1 t) ∧
      (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 5) → y 0 = 0 → y 5 = 0 →
        (∃ t ∈ Icc (0 : ℝ) 5, y t ≠ 0) →
        0 < paperSecondVar (dampedSHOLagrangian 1 1 2) x_c S_c5 y 5) := by
  intro x_u x_c S_u1 S_u5 S_c5; have ha_u : |(1 : ℝ)| < 2 * 1 := by norm_num
  have hxu := contDiff_underdampedSHOTrajectory 1 1 1
  have hxc := contDiff_criticallyDampedSHOTrajectory 1 1
  have h1_lt : (1 : ℝ) < dampedSHOFirstKineticFocus 1 1 := by
    rw [dampedSHOFirstKineticFocus_def, dampedFreq_def, dampedFreqSq_def]
    have hlt : Real.sqrt (1 ^ 2 - 1 ^ 2 / 4) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith [Real.pi_gt_three]
  have hlt_5 : dampedSHOFirstKineticFocus 1 1 < 5 := by
    rw [dampedSHOFirstKineticFocus_def, dampedFreq_def, dampedFreqSq_def]
    have hgt : (4 / 5 : ℝ) < Real.sqrt (1 ^ 2 - 1 ^ 2 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith [Real.pi_lt_four]
  obtain ⟨_, ⟨y_neg, hy_cd, hy_0, hy_5, hy_lt⟩, _⟩ :=
    paperSecondVar_underdampedSHO_saddle_of_gt x_u S_u5 zero_lt_one ha_u hlt_5
  have hc_eom : ∀ t ∈ Icc (0 : ℝ) 5, dampedSHOEoM 1 2 x_c 5 t = 0 := by
    rw [show (2 : ℝ) = 2 * 1 by norm_num]; exact criticallyDampedSHOTrajectory_eom 1 1 (by norm_num)
  exact ⟨hxu, underdampedSHOTrajectory_zero_time 1 1 1, deriv_underdampedSHOTrajectory_zero ha_u 1,
    (isPaperHerglotzAction_dampedSHOHerglotzAction zero_lt_one (hxu.of_le le_top).contDiffOn).1,
    (isPaperHerglotzAction_dampedSHOHerglotzAction (by norm_num) (hxu.of_le le_top).contDiffOn).1,
    underdampedSHOTrajectory_eom ha_u (by norm_num) 1, isFirstKineticFocus1D_underdampedSHO ha_u 1,
    fun y hy hy0 hy1 hne ↦ paperSecondVar_underdampedSHO_pos_of_lt x_u S_u1 zero_lt_one ha_u
      zero_lt_one h1_lt hy hy0 hy1 hne, ⟨y_neg, hy_cd, hy_0, hy_5, hy_lt⟩,
    hxc, criticallyDampedSHOTrajectory_zero_time 1 1, deriv_criticallyDampedSHOTrajectory_zero 1 1,
    (isPaperHerglotzAction_dampedSHOHerglotzAction (by norm_num) (hxc.of_le le_top).contDiffOn).1,
    hc_eom, fun t ht ↦ (not_isKineticFocus1D_criticallyDampedSHO 1 1 ht).2,
    fun y hy hy0 hy5 hne ↦ paperSecondVar_dampedSHO_pos_of_strong_damping x_c S_c5 zero_lt_one
      zero_le_one (by norm_num) (by norm_num) hy hy0 hy5 hne⟩

end Papers.arxiv_2205_10318
end
