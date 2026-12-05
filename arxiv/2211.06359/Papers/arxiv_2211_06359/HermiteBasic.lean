module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Basic Hermite Heat Kernel, Optimal Weight, and Ground State

This file defines the basic objects for the Hermite-type operators `L = -Δ + ‖x‖² + m`
(`m ≥ -d`) on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`):

* the optimal integrability weight `hermiteWeight` (`Φ_σ`),
* the Mehler heat kernel `hermiteHeatKernel` (`h_t(x, y)`), its hyperbolic-tangent form,
  positivity, symmetry, measurability, uniform short- and long-time bounds, and domination
  against `hermiteWeight`,
* the time cutoff `hermiteCutoffA` (`A = (1 / 2) log 3`, `tanh A = 1 / 2`) and truncated kernel
  `hermiteTruncKernel` (`K(x, y) = ∫_0^A h_t(x, y) t^{-(1 + σ)} dt`),
* the ground-state eigenfunction `hermiteGroundState` (`ψ(x) = exp(-‖x‖² / 2)`), proving both
  the pointwise PDE `(-Δ + ‖x‖² + m) ψ = (m + d) ψ` and the semigroup eigenfunction identity
  `∫ h_t(x, y) ψ(y) dy = exp(-t (m + d)) ψ(x)`,
* elementary hyperbolic-tangent and logarithmic helpers shared by the kernel estimate modules.

## Main declarations

* `Papers.«arxiv-2211.06359».hermiteWeight`, `Papers.«arxiv-2211.06359».hermiteWeight_def`,
  `Papers.«arxiv-2211.06359».hermiteWeight_pos`, `Papers.«arxiv-2211.06359».hermiteWeight_nonneg`,
  `Papers.«arxiv-2211.06359».measurable_hermiteWeight`: optimal weight `Φ_σ`.
* `Papers.«arxiv-2211.06359».hermiteHeatKernel`, `Papers.«arxiv-2211.06359».hermiteHeatKernel_def`,
  `Papers.«arxiv-2211.06359».hermiteHeatKernel_pos`,
  `Papers.«arxiv-2211.06359».hermiteHeatKernel_nonneg`,
  `Papers.«arxiv-2211.06359».hermiteHeatKernel_symm`,
  `Papers.«arxiv-2211.06359».hermiteHeatKernel_zero_neg`,
  `Papers.«arxiv-2211.06359».measurable_hermiteHeatKernel_uncurry`,
  `Papers.«arxiv-2211.06359».hermiteHeatKernel_eq_tanh_form`,
  `Papers.«arxiv-2211.06359».exists_hermiteHeatKernel_le`,
  `Papers.«arxiv-2211.06359».exists_hermiteHeatKernel_le_hermiteWeight`: Mehler heat kernel and
  bounds.
* `Papers.«arxiv-2211.06359».hermiteCutoffA`, `Papers.«arxiv-2211.06359».hermiteCutoffA_def`,
  `Papers.«arxiv-2211.06359».hermiteCutoffA_pos`, `Papers.«arxiv-2211.06359».tanh_hermiteCutoffA`,
  `Papers.«arxiv-2211.06359».hermiteTruncKernel`,
  `Papers.«arxiv-2211.06359».hermiteTruncKernel_def`:
  cutoff `A` and truncated kernel `K`.
* `Papers.«arxiv-2211.06359».hermiteGroundState`,
  `Papers.«arxiv-2211.06359».hermiteGroundState_def`,
  `Papers.«arxiv-2211.06359».contDiff_hermiteGroundState`,
  `Papers.«arxiv-2211.06359».hermiteGroundState_pos`,
  `Papers.«arxiv-2211.06359».hermiteOp_hermiteGroundState`,
  `Papers.«arxiv-2211.06359».integral_hermiteHeatKernel_mul_hermiteGroundState`,
  `Papers.«arxiv-2211.06359».exists_exp_neg_le_hermiteWeight`,
  `Papers.«arxiv-2211.06359».integrable_hermiteGroundState_mul_hermiteWeight`: ground-state
  properties
  and Gaussian comparison with `hermiteWeight`.
* `Papers.«arxiv-2211.06359».hermiteSinh_pos`, `Papers.«arxiv-2211.06359».hermiteTanh_pos`,
  `Papers.«arxiv-2211.06359».hermiteTanh_lt_one`, `Papers.«arxiv-2211.06359».hermiteTanh_lt_self`,
  `Papers.«arxiv-2211.06359».hermiteTanh_strictMono`,
  `Papers.«arxiv-2211.06359».one_sub_tanh_div_one_add_tanh`,
  `Papers.«arxiv-2211.06359».one_le_log_exp_add_norm`,
  `Papers.«arxiv-2211.06359».log_exp_add_le_one_add`,
  `Papers.«arxiv-2211.06359».hermitePrefactor_le`,
  `Papers.«arxiv-2211.06359».integrableOn_Ioi_exp_neg_div_mul_rpow`,
  `Papers.«arxiv-2211.06359».setIntegral_Ioo_exp_neg_div_mul_rpow_le`,
  `Papers.«arxiv-2211.06359».integrableOn_rpow_Ioo_of_neg_one_lt`: shared hyperbolic, logarithmic,
  and
  Gamma-integral helper lemmas.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * `\eqref{phi}` — `Papers.«arxiv-2211.06359».hermiteWeight`.
  * `\eqref{mehler2}` — `Papers.«arxiv-2211.06359».hermiteHeatKernel_eq_tanh_form`.
  * `\eqref{cK}` — `Papers.«arxiv-2211.06359».hermiteTruncKernel`,
    `Papers.«arxiv-2211.06359».hermiteCutoffA`.
  * Section `\ref{S_4.2}` (`\psi(x) = e^{-|x|^2/2}`) —
    `Papers.«arxiv-2211.06359».hermiteGroundState`,
    `Papers.«arxiv-2211.06359».contDiff_hermiteGroundState`,
    `Papers.«arxiv-2211.06359».hermiteGroundState_pos`,
    `Papers.«arxiv-2211.06359».hermiteOp_hermiteGroundState`,
    `Papers.«arxiv-2211.06359».integral_hermiteHeatKernel_mul_hermiteGroundState`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-! ### Part 1: Elementary hyperbolic and logarithmic helpers -/

section Helpers

/-- Lower bound `1 ≤ log (e + ‖y‖)` for every `y ∈ ℝ^d`. -/
theorem one_le_log_exp_add_norm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    1 ≤ Real.log (Real.exp 1 + ‖y‖) := by
  have he : Real.exp 1 ≤ Real.exp 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he

/-- Upper bound `log (e + r) ≤ 1 + r` for every `r ≥ 0`. -/
theorem log_exp_add_le_one_add {r : ℝ} (hr : 0 ≤ r) :
    Real.log (Real.exp 1 + r) ≤ 1 + r := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  calc Real.exp 1 + r ≤ Real.exp 1 * (1 + r) := by nlinarith
    _ ≤ Real.exp 1 * Real.exp r := by gcongr
    _ = Real.exp (1 + r) := (Real.exp_add 1 r).symm

/-- Strict positivity of `Real.sinh` on `(0, ∞)`. -/
theorem hermiteSinh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Strict positivity of `Real.tanh` on `(0, ∞)`. -/
theorem hermiteTanh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (hermiteSinh_pos ht) (Real.cosh_pos t)

/-- Uniform bound `Real.tanh t < 1` for all `t ∈ ℝ`. -/
theorem hermiteTanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
  have : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

/-- Strict inequality `Real.tanh t < t` for all `t > 0`. -/
theorem hermiteTanh_lt_self {t : ℝ} (ht : 0 < t) : Real.tanh t < t := by
  have h1 : Real.sinh t < t * Real.cosh t := by
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (x * Real.sinh x) x := by
      intro x
      have hd1 := (hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)
      have hd2 := hd1.fun_sub (Real.hasDerivAt_sinh x)
      have heq : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
      simpa only [id_eq, heq] using hd2
    have hm : StrictMonoOn (fun s ↦ s * Real.cosh s - Real.sinh s) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        exact mul_pos hx (hermiteSinh_pos hx)
    have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 < t * Real.cosh t - Real.sinh t :=
      hm (Set.mem_Ici.mpr le_rfl) (le_of_lt ht) ht
    simp at h0
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos t)]
  exact h1

/-- Strict monotonicity of `Real.tanh` on `ℝ`. -/
theorem hermiteTanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have hsub : Real.sinh b * Real.cosh a - Real.sinh a * Real.cosh b = Real.sinh (b - a) := by
    rw [Real.sinh_sub]; ring
  linarith [hermiteSinh_pos (sub_pos.mpr hab)]

/-- Exponential ratio identity `(1 - tanh t) / (1 + tanh t) = exp (-2 t)`. -/
theorem one_sub_tanh_div_one_add_tanh (t : ℝ) :
    (1 - Real.tanh t) / (1 + Real.tanh t) = Real.exp (-2 * t) := by
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  have hs : Real.tanh t = Real.sinh t / Real.cosh t := Real.tanh_eq_sinh_div_cosh t
  have h1 : 1 - Real.tanh t = Real.exp (-t) / Real.cosh t := by
    rw [hs, Real.sinh_eq, Real.cosh_eq]
    have : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp; ring
  have h2 : 1 + Real.tanh t = Real.exp t / Real.cosh t := by
    rw [hs, Real.sinh_eq, Real.cosh_eq]
    have : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ hcosh.ne', ← Real.exp_sub]; congr 1; ring

private lemma inv_div_change_of_var_integrand {a p : ℝ} (ha : 0 < a) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      |-a / t ^ 2| • (a ^ (-p) * (Real.exp (-(a / t)) * (a / t) ^ (p - 1))) =
        Real.exp (-(a / t)) * t ^ (-p - 1) := by
  intro t ht
  have ht0 : 0 < t := ht
  rw [smul_eq_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)),
    neg_div, neg_neg, Real.div_rpow ha.le ht0.le]
  have h1 : a / t ^ 2 * (a ^ (-p) * (Real.exp (-(a / t)) * (a ^ (p - 1) / t ^ (p - 1)))) =
      Real.exp (-(a / t)) * (a * a ^ (-p) * a ^ (p - 1)) * (t ^ 2 * t ^ (p - 1))⁻¹ := by ring
  have ha1 : a * a ^ (-p) * a ^ (p - 1) = 1 := by
    calc a * a ^ (-p) * a ^ (p - 1) = a ^ (1 : ℝ) * a ^ (-p) * a ^ (p - 1) := by simp
      _ = a ^ (1 + -p + (p - 1)) := by rw [← Real.rpow_add ha, ← Real.rpow_add ha]
      _ = 1 := by simp [show (1 : ℝ) + -p + (p - 1) = 0 by ring]
  have ht1 : (t ^ 2 * t ^ (p - 1))⁻¹ = t ^ (-p - 1) := by
    have hsq : t ^ 2 = t ^ (2 : ℝ) := by norm_cast
    rw [hsq, ← Real.rpow_add ht0, ← Real.rpow_neg ht0.le]; congr 1; ring
  rw [h1, ha1, ht1, mul_one]

private lemma hasDerivWithinAt_div_Ioi (a : ℝ) :
    ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ a / s) (-a / t ^ 2) (Set.Ioi 0) t := by
  intro t ht
  have h := (hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').const_mul a
  have hfun : (fun x : ℝ ↦ a * x⁻¹) = (fun s : ℝ ↦ a / s) :=
    funext fun s ↦ (div_eq_mul_inv a s).symm
  have hval : a * (-((t ^ 2)⁻¹)) = -a / t ^ 2 := by ring
  rw [hfun, hval] at h
  exact h.hasDerivWithinAt

private lemma injOn_div_Ioi {a : ℝ} (ha : 0 < a) :
    Set.InjOn (fun t : ℝ ↦ a / t) (Set.Ioi 0) :=
  fun s₁ hs₁ s₂ hs₂ h ↦ by
    have h1 : (0 : ℝ) < s₁ := hs₁; have h2 : (0 : ℝ) < s₂ := hs₂; have heq : a / s₁ = a / s₂ := h
    have : a * s₂ = a * s₁ := by
      calc a * s₂ = (a / s₁) * s₁ * s₂ := by field_simp
        _ = (a / s₂) * s₁ * s₂ := by rw [heq]
        _ = a * s₁ := by field_simp
    nlinarith

private lemma image_div_Ioi {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a / t) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by positivity, fun hu ↦ ⟨a / u, by positivity, by field_simp⟩⟩

/-- Integrability of `t ↦ exp(-(a / t)) * t ^ (-p - 1)` on `(0, ∞)` for `a > 0` and `p > 0`. -/
theorem integrableOn_Ioi_exp_neg_div_mul_rpow {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(a / t)) * t ^ (-p - 1)) (Set.Ioi 0) volume := by
  have hgamma : IntegrableOn (fun u : ℝ ↦ a ^ (-p) * (Real.exp (-u) * u ^ (p - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent hp).const_mul (a ^ (-p))
  rw [← image_div_Ioi ha] at hgamma
  have hiff := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (hasDerivWithinAt_div_Ioi a) (injOn_div_Ioi ha)
    (fun u : ℝ ↦ a ^ (-p) * (Real.exp (-u) * u ^ (p - 1)))).mp hgamma
  exact hiff.congr_fun (fun t ht ↦ inv_div_change_of_var_integrand (p := p) ha t ht)
    measurableSet_Ioi

/-- Gamma upper bound for `∫_0^A exp(-(a / t)) * t ^ (-p - 1) dt` when `a > 0` and `p > 0`. -/
theorem setIntegral_Ioo_exp_neg_div_mul_rpow_le {a p A : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∫ t in Set.Ioo 0 A, Real.exp (-(a / t)) * t ^ (-p - 1) ≤ a ^ (-p) * Real.Gamma p := by
  by_cases hA : 0 < A
  · have hint_Ioi := integrableOn_Ioi_exp_neg_div_mul_rpow ha hp
    have hle_Ioi : ∫ t in Set.Ioo 0 A, Real.exp (-(a / t)) * t ^ (-p - 1) ≤
        ∫ t in Set.Ioi 0, Real.exp (-(a / t)) * t ^ (-p - 1) := by
      refine setIntegral_mono_set hint_Ioi ?_ Set.Ioo_subset_Ioi_self.eventuallySubset
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
    have himg_eq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (hasDerivWithinAt_div_Ioi a) (injOn_div_Ioi ha)
      (fun u : ℝ ↦ a ^ (-p) * (Real.exp (-u) * u ^ (p - 1)))
    rw [image_div_Ioi ha, integral_const_mul, ← Real.Gamma_eq_integral hp] at himg_eq
    have heq_Ioi : ∫ t in Set.Ioi 0, Real.exp (-(a / t)) * t ^ (-p - 1) =
        a ^ (-p) * Real.Gamma p := by
      rw [himg_eq]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (inv_div_change_of_var_integrand (p := p) ha t ht).symm
    exact hle_Ioi.trans_eq heq_Ioi
  · rw [Set.Ioo_eq_empty (by linarith), setIntegral_empty]
    have : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp; positivity

/-- Integrability of `t ↦ t ^ r` on `(0, A)` whenever `-1 < r`. -/
theorem integrableOn_rpow_Ioo_of_neg_one_lt {r A : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ioo 0 A) volume := by
  by_cases hA : 0 < A
  · exact (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := A) hr).1.mono_set
      Set.Ioo_subset_Ioc_self
  · rw [Set.Ioo_eq_empty (by linarith)]; exact integrableOn_empty

end Helpers

/-! ### Part 2: Definitions and basic properties -/

section Definitions

/-- The optimal integrability weight associated with the Hermite-type operator
`L = -Δ + ‖x‖² + m` on `ℝ^d`. -/
def hermiteWeight (d : ℕ) (m σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if m = -(d : ℝ) then
    Real.exp (-(‖y‖ ^ 2 / 2)) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
  else
    Real.exp (-(‖y‖ ^ 2 / 2)) /
      ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))

/-- Defining formula for `hermiteWeight`. -/
theorem hermiteWeight_def (d : ℕ) (m σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    hermiteWeight d m σ y =
      if m = -(d : ℝ) then
        Real.exp (-(‖y‖ ^ 2 / 2)) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
      else
        Real.exp (-(‖y‖ ^ 2 / 2)) /
          ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)) := by
  rfl

/-- The Mehler heat kernel associated with `e^{-t L}` for `L = -Δ + ‖x‖² + m`. -/
def hermiteHeatKernel (d : ℕ) (m t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(t * m)) *
    Real.exp (-(‖x - y‖ ^ 2 / (2 * Real.tanh (2 * t))) - Real.tanh t * inner ℝ x y) /
    (2 * Real.pi * Real.sinh (2 * t)) ^ ((d : ℝ) / 2)

/-- Defining formula for `hermiteHeatKernel`. -/
theorem hermiteHeatKernel_def (d : ℕ) (m t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hermiteHeatKernel d m t x y =
      Real.exp (-(t * m)) *
        Real.exp (-(‖x - y‖ ^ 2 / (2 * Real.tanh (2 * t))) - Real.tanh t * inner ℝ x y) /
        (2 * Real.pi * Real.sinh (2 * t)) ^ ((d : ℝ) / 2) := by
  rfl

/-- The time cutoff `A = (1 / 2) * log 3` chosen so that `tanh A = 1 / 2`. -/
def hermiteCutoffA : ℝ := (1 / 2 : ℝ) * Real.log 3

/-- Defining formula for `hermiteCutoffA`. -/
theorem hermiteCutoffA_def : hermiteCutoffA = (1 / 2 : ℝ) * Real.log 3 := by
  rfl

/-- The truncated singular kernel `∫_{0}^{A} h_t(x, y) t^{-(1 + σ)} dt`. -/
def hermiteTruncKernel (d : ℕ) (m σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) hermiteCutoffA, hermiteHeatKernel d m t x y / t ^ (1 + σ)

/-- Defining formula for `hermiteTruncKernel`. -/
theorem hermiteTruncKernel_def (d : ℕ) (m σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hermiteTruncKernel d m σ x y =
      ∫ t in Set.Ioo (0 : ℝ) hermiteCutoffA, hermiteHeatKernel d m t x y / t ^ (1 + σ) := by
  rfl

/-- The Hermite ground-state eigenfunction `ψ(x) = exp(-‖x‖² / 2)`. -/
def hermiteGroundState (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(‖x‖ ^ 2 / 2))

/-- Defining formula for `hermiteGroundState`. -/
theorem hermiteGroundState_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hermiteGroundState d x = Real.exp (-(‖x‖ ^ 2 / 2)) := by
  rfl

/-- The cutoff `hermiteCutoffA` is strictly positive. -/
theorem hermiteCutoffA_pos : 0 < hermiteCutoffA := by
  rw [hermiteCutoffA_def]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

/-- The hyperbolic tangent of `hermiteCutoffA` equals `1 / 2`. -/
@[simp]
theorem tanh_hermiteCutoffA : Real.tanh hermiteCutoffA = 1 / 2 := by
  rw [hermiteCutoffA_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp ((1 / 2 : ℝ) * Real.log 3) = Real.sqrt 3 := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.sqrt_eq_rpow]
  have h2 : Real.exp (-((1 / 2 : ℝ) * Real.log 3)) = (Real.sqrt 3)⁻¹ := by
    rw [Real.exp_neg, h1]
  rw [h1, h2]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

/-- The optimal weight `hermiteWeight` is strictly positive everywhere. -/
theorem hermiteWeight_pos (d : ℕ) (m σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < hermiteWeight d m σ y := by
  rw [hermiteWeight_def]
  have hlog : 0 < Real.log (Real.exp 1 + ‖y‖) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm y)
  have hnorm : 0 < 1 + ‖y‖ := by positivity
  split_ifs <;> positivity

/-- The optimal weight `hermiteWeight` is nonnegative everywhere. -/
theorem hermiteWeight_nonneg (d : ℕ) (m σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hermiteWeight d m σ y :=
  (hermiteWeight_pos d m σ y).le

/-- The optimal weight `hermiteWeight` is continuous, hence measurable. -/
theorem measurable_hermiteWeight (d : ℕ) (m σ : ℝ) :
    Measurable (hermiteWeight d m σ) := by
  have hcont : Continuous (hermiteWeight d m σ) := by
    rw [show hermiteWeight d m σ = fun y ↦
        if m = -(d : ℝ) then
          Real.exp (-(‖y‖ ^ 2 / 2)) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
        else
          Real.exp (-(‖y‖ ^ 2 / 2)) /
            ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)) from
      funext (hermiteWeight_def d m σ)]
    have hlog_pos : ∀ y : EuclideanSpace ℝ (Fin d), Real.log (Real.exp 1 + ‖y‖) ≠ 0 :=
      fun y ↦ (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm y)).ne'
    have hbase_pos : ∀ y : EuclideanSpace ℝ (Fin d), Real.exp 1 + ‖y‖ ≠ 0 :=
      fun y ↦ (by positivity : (0 : ℝ) < Real.exp 1 + ‖y‖).ne'
    have h1_pos : ∀ y : EuclideanSpace ℝ (Fin d), 1 + ‖y‖ ≠ 0 :=
      fun y ↦ (by positivity : (0 : ℝ) < 1 + ‖y‖).ne'
    have hnum : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖y‖ ^ 2 / 2))) :=
      Real.continuous_exp.comp (((continuous_norm.pow 2).div_const 2).neg)
    have hlogc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (Real.exp 1 + ‖y‖)) :=
      Continuous.log (continuous_const.add continuous_norm) hbase_pos
    split_ifs
    · refine hnum.div (hlogc.rpow_const fun y ↦ Or.inl (hlog_pos y)) fun y ↦ ?_
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm y)) _).ne'
    · refine hnum.div
        (((continuous_const.add continuous_norm).rpow_const fun y ↦ Or.inl (h1_pos y)).mul
          (hlogc.rpow_const fun y ↦ Or.inl (hlog_pos y))) ?_
      intro y
      have h1 : 0 < 1 + ‖y‖ := by positivity
      have h2 : 0 < Real.log (Real.exp 1 + ‖y‖) :=
        lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm y)
      positivity
  exact hcont.measurable

/-- The Mehler heat kernel `hermiteHeatKernel` is strictly positive for `t > 0`. -/
theorem hermiteHeatKernel_pos {d : ℕ} {m t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < hermiteHeatKernel d m t x y := by
  rw [hermiteHeatKernel_def]
  have hsh : 0 < Real.sinh (2 * t) := hermiteSinh_pos (by linarith)
  positivity

/-- The Mehler heat kernel `hermiteHeatKernel` is nonnegative for `t > 0`. -/
theorem hermiteHeatKernel_nonneg {d : ℕ} {m t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ hermiteHeatKernel d m t x y :=
  (hermiteHeatKernel_pos ht x y).le

/-- The Mehler heat kernel is symmetric in `(x, y)`. -/
theorem hermiteHeatKernel_symm (d : ℕ) (m t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hermiteHeatKernel d m t x y = hermiteHeatKernel d m t y x := by
  rw [hermiteHeatKernel_def, hermiteHeatKernel_def, norm_sub_rev, real_inner_comm]

/-- At `x = 0`, the Mehler heat kernel is even in `y`. -/
theorem hermiteHeatKernel_zero_neg (d : ℕ) (m t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    hermiteHeatKernel d m t 0 (-y) = hermiteHeatKernel d m t 0 y := by
  simp [hermiteHeatKernel_def]

/-- For fixed `x`, `(t, y) ↦ hermiteHeatKernel d m t x y` is jointly measurable. -/
theorem measurable_hermiteHeatKernel_uncurry (d : ℕ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry fun t y ↦ hermiteHeatKernel d m t x y) := by
  have hfun : (Function.uncurry fun t y ↦ hermiteHeatKernel d m t x y) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(p.1 * m)) *
          Real.exp (-(‖x - p.2‖ ^ 2 / (2 * Real.tanh (2 * p.1))) -
            Real.tanh p.1 * inner ℝ x p.2) /
          (2 * Real.pi * Real.sinh (2 * p.1)) ^ ((d : ℝ) / 2) := by
    funext p
    rfl
  rw [hfun]
  have hm_tanh : Measurable (fun t : ℝ ↦ Real.tanh t) := by
    have : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [this]
    exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(p.1 * m))) :=
    (Real.continuous_exp.comp ((continuous_fst.mul continuous_const).neg)).measurable
  have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(‖x - p.2‖ ^ 2 / (2 * Real.tanh (2 * p.1))) -
        Real.tanh p.1 * inner ℝ x p.2)) := by
    refine Real.continuous_exp.measurable.comp (Measurable.sub ?_ ?_)
    · refine Measurable.neg (Measurable.div ?_ ?_)
      · exact ((continuous_const.sub continuous_snd).norm.pow 2).measurable
      · exact measurable_const.mul (hm_tanh.comp (measurable_const.mul measurable_fst))
    · exact (hm_tanh.comp measurable_fst).mul
        ((continuous_const.inner continuous_snd).measurable)
  have hm3 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * Real.sinh (2 * p.1)) ^ ((d : ℝ) / 2)) :=
    ((continuous_const.mul
      (Real.continuous_sinh.comp (continuous_const.mul continuous_fst))).measurable).pow_const _
  exact (hm1.mul hm2).div hm3

/-- Hyperbolic-tangent form of the Mehler heat kernel with parameter `s = tanh t`. -/
theorem hermiteHeatKernel_eq_tanh_form {d : ℕ} {m t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    hermiteHeatKernel d m t x y =
      (1 - Real.tanh t) ^ ((m + (d : ℝ)) / 2) / (1 + Real.tanh t) ^ ((m - (d : ℝ)) / 2) *
        Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / Real.tanh t + Real.tanh t * ‖x + y‖ ^ 2)) /
        (4 * Real.pi * Real.tanh t) ^ ((d : ℝ) / 2) := by
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have hs1 : s < 1 := hermiteTanh_lt_one t
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have h1ps : 0 < 1 + s := by linarith
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  have hsinh : 0 < Real.sinh t := hermiteSinh_pos ht
  have hs_def : s = Real.sinh t / Real.cosh t := Real.tanh_eq_sinh_div_cosh t
  have h1ms_eq : 1 - s = Real.exp (-t) / Real.cosh t := by
    rw [hs_def, Real.sinh_eq, Real.cosh_eq]
    have hch : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp
    ring
  have h1ps_eq : 1 + s = Real.exp t / Real.cosh t := by
    rw [hs_def, Real.sinh_eq, Real.cosh_eq]
    have hch : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp
    ring
  have hexp_ratio : (1 - s) / (1 + s) = Real.exp (-2 * t) := by
    rw [h1ms_eq, h1ps_eq, div_div_div_cancel_right₀ hcosh.ne', ← Real.exp_sub]
    congr 1; ring
  have hprod : (1 - s) * (1 + s) = 1 / Real.cosh t ^ 2 := by
    rw [h1ms_eq, h1ps_eq]
    have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp
    rw [hexp1]
  have hsinh2 : Real.sinh (2 * t) = 2 * s / ((1 - s) * (1 + s)) := by
    rw [hprod, Real.sinh_two_mul, hs_def]
    field_simp
  have hcosh2 : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
    rw [Real.cosh_two_mul]
  have htanh2 : Real.tanh (2 * t) = 2 * s / (1 + s ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, hcosh2, hs_def]
    have hc2 : Real.cosh t ^ 2 + Real.sinh t ^ 2 > 0 := by positivity
    field_simp
  have hexp_quad : -(‖x - y‖ ^ 2 / (2 * Real.tanh (2 * t))) - s * inner ℝ x y =
      -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) := by
    rw [htanh2, norm_sub_sq_real, norm_add_sq_real]
    have h1s2 : 0 < 1 + s ^ 2 := by positivity
    field_simp
    ring
  have hexp_tm : Real.exp (-(t * m)) = ((1 - s) / (1 + s)) ^ (m / 2) := by
    rw [hexp_ratio, ← Real.exp_mul]
    congr 1; ring
  have hden : (2 * Real.pi * Real.sinh (2 * t)) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * s) ^ ((d : ℝ) / 2) /
        ((1 - s) ^ ((d : ℝ) / 2) * (1 + s) ^ ((d : ℝ) / 2)) := by
    rw [hsinh2]
    have h1 : 2 * Real.pi * (2 * s / ((1 - s) * (1 + s))) =
        (4 * Real.pi * s) / ((1 - s) * (1 + s)) := by
      ring
    rw [h1, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow h1ms.le h1ps.le]
  rw [hermiteHeatKernel_def, hexp_quad, hexp_tm, hden, Real.div_rpow h1ms.le h1ps.le]
  have hm_add : (1 - s) ^ (m / 2) * (1 - s) ^ ((d : ℝ) / 2) = (1 - s) ^ ((m + (d : ℝ)) / 2) := by
    rw [← Real.rpow_add h1ms]; congr 1; ring
  have hm_sub : (1 + s) ^ (m / 2) / (1 + s) ^ ((d : ℝ) / 2) = (1 + s) ^ ((m - (d : ℝ)) / 2) := by
    rw [← Real.rpow_sub h1ps]; congr 1; ring
  have h4πs : (4 * Real.pi * s) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have h1p_ne : (1 + s) ^ (m / 2) ≠ 0 := by positivity
  have h1pd_ne : (1 + s) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have h1md_ne : (1 - s) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  rw [← hm_add, ← hm_sub]
  field_simp

/-- Upper bound for the prefactor in the hyperbolic-tangent form of the Mehler kernel
when `m ≥ -d` and `t > 0`. -/
theorem hermitePrefactor_le {d : ℕ} {m t : ℝ} (hm : -(d : ℝ) ≤ m) (ht : 0 < t) :
    (1 - Real.tanh t) ^ ((m + (d : ℝ)) / 2) / (1 + Real.tanh t) ^ ((m - (d : ℝ)) / 2) /
        (4 * Real.pi * Real.tanh t) ^ ((d : ℝ) / 2) ≤
      max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.tanh t) ^ (-(d : ℝ) / 2) := by
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have hs1 : s < 1 := hermiteTanh_lt_one t
  set B : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2))
  have h1ms_le : (1 - s) ^ ((m + (d : ℝ)) / 2) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have h1ps_le : ((1 + s) ^ ((m - (d : ℝ)) / 2))⁻¹ ≤ B := by
    rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + s)]
    by_cases hmd : 0 ≤ -(m - (d : ℝ)) / 2
    · rw [show -((m - (d : ℝ)) / 2) = -(m - (d : ℝ)) / 2 by ring]
      exact (Real.rpow_le_rpow (by linarith) (by linarith) hmd).trans (le_max_right _ _)
    · push Not at hmd
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
        (le_max_left _ _)
  have h4π_eq : ((4 * Real.pi * s) ^ ((d : ℝ) / 2))⁻¹ =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hs0.le, mul_inv, neg_div, Real.rpow_neg (by positivity),
      Real.rpow_neg hs0.le]
  calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)
      = (1 - s) ^ ((m + (d : ℝ)) / 2) * ((1 + s) ^ ((m - (d : ℝ)) / 2))⁻¹ *
          ((4 * Real.pi * s) ^ ((d : ℝ) / 2))⁻¹ := by ring
    _ ≤ 1 * B * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) := by rw [h4π_eq]; gcongr
    _ = B * (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by ring

/-- Uniform short- and long-time upper bound for the Mehler heat kernel when `m ≥ -d`. -/
theorem exists_hermiteHeatKernel_le {d : ℕ} {m : ℝ} (hm : -(d : ℝ) ≤ m) :
    ∃ C > 0, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      hermiteHeatKernel d m t x y ≤ C * (1 + t ^ (-(d : ℝ) / 2)) := by
  have htanh_inv : ∀ t > 0, (Real.tanh t)⁻¹ ≤ t⁻¹ + 1 := by
    intro t ht
    have hexp : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp (2 * t)
    have htanh_eq : Real.tanh t = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp t := Real.exp_pos t
      have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
      rw [h2, Real.exp_neg t]; field_simp
    have hge : t / (1 + t) ≤ Real.tanh t := by
      rw [htanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hinv := inv_anti₀ (by positivity : 0 < t / (1 + t)) hge
    rwa [inv_div, add_div, div_self ht.ne', one_div] at hinv
  set B : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2))
  set C : ℝ := B * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)
  refine ⟨C, by positivity, fun t ht x y ↦ ?_⟩
  rw [hermiteHeatKernel_eq_tanh_form ht x y]
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have hpref := hermitePrefactor_le (d := d) hm ht
  have hexp_le : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ ‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2 := by positivity
    linarith
  have hs_pow : s ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + t ^ (-(d : ℝ) / 2)) := by
    have hinv_le : s⁻¹ ≤ 1 + t⁻¹ := by linarith [htanh_inv t ht]
    have hpow1 : (s⁻¹) ^ ((d : ℝ) / 2) ≤ (1 + t⁻¹) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
    have hpow2 : (1 + t⁻¹) ^ ((d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + (t⁻¹) ^ ((d : ℝ) / 2)) := by
      have hmax : 1 + t⁻¹ ≤ 2 * max 1 t⁻¹ := by
        linarith [le_max_left (1 : ℝ) t⁻¹, le_max_right (1 : ℝ) t⁻¹]
      calc (1 + t⁻¹) ^ ((d : ℝ) / 2)
          ≤ (2 * max 1 t⁻¹) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hmax (by positivity)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (max 1 t⁻¹) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + (t⁻¹) ^ ((d : ℝ) / 2)) := by
            gcongr
            rcases le_total (1 : ℝ) t⁻¹ with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, Real.one_rpow]
              have hnn : 0 ≤ (t⁻¹) ^ ((d : ℝ) / 2) := by positivity
              linarith
    rw [neg_div, Real.rpow_neg hs0.le, Real.rpow_neg ht.le, ← Real.inv_rpow hs0.le,
      ← Real.inv_rpow ht.le]
    exact hpow1.trans hpow2
  calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)
      = ((1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) := by ring
    _ ≤ (B * (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) * 1 := by gcongr
    _ ≤ B * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * (1 + t ^ (-(d : ℝ) / 2))) := by rw [mul_one]; gcongr
    _ = C * (1 + t ^ (-(d : ℝ) / 2)) := by simp only [C]; ring

end Definitions

/-! ### Part 3: Hermite ground-state eigenfunction and Gaussian weight comparisons -/

section GroundState

/-- The Hermite ground-state eigenfunction `ψ(x) = exp(-‖x‖² / 2)` is smooth. -/
theorem contDiff_hermiteGroundState (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (hermiteGroundState d) := by
  have hfun : hermiteGroundState d =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖x‖ ^ 2 / 2)) :=
    funext (hermiteGroundState_def d)
  rw [hfun]
  exact Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).div_const 2).neg)

/-- The Hermite ground-state eigenfunction is strictly positive everywhere. -/
theorem hermiteGroundState_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < hermiteGroundState d x := by
  rw [hermiteGroundState_def]
  exact Real.exp_pos _

/-- Pointwise PDE for the Hermite ground state:
`(-Δ + ‖x‖² + m) ψ = (m + d) ψ`. -/
theorem hermiteOp_hermiteGroundState (d : ℕ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -(Laplacian.laplacian (hermiteGroundState d) x) +
        (‖x‖ ^ 2 + m) * hermiteGroundState d x =
      (m + (d : ℝ)) * hermiteGroundState d x := by
  set ρ : ℝ → ℝ := fun r ↦ Real.exp (-(r / 2))
  have hρ : ContDiff ℝ 2 ρ := Real.contDiff_exp.comp ((contDiff_id.div_const 2).neg)
  have hfun : hermiteGroundState d = fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2) :=
    funext (hermiteGroundState_def d)
  have hd1 : ∀ r : ℝ, HasDerivAt ρ (-(1 / 2) * Real.exp (-(r / 2))) r := by
    intro r
    have h0 : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2)) r :=
      ((hasDerivAt_id r).div_const 2).neg
    have h := (Real.hasDerivAt_exp (-(r / 2))).comp r h0
    have heq : Real.exp (-(r / 2)) * -(1 / 2) = -(1 / 2) * Real.exp (-(r / 2)) := by ring
    simpa only [Function.comp_def, heq] using h
  have hderiv1 : deriv ρ = fun r ↦ -(1 / 2) * Real.exp (-(r / 2)) :=
    funext fun r ↦ (hd1 r).deriv
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv ρ) ((1 / 4) * Real.exp (-(r / 2))) r := by
    intro r
    rw [hderiv1]
    have h := (hd1 r).const_mul (-(1 / 2))
    have heq : -(1 / 2) * (-(1 / 2) * Real.exp (-(r / 2))) = (1 / 4) * Real.exp (-(r / 2)) := by
      ring
    simpa only [ρ, heq] using h
  rw [hfun, hρ.laplacian_comp_norm_sq x, (hd1 _).deriv, (hd2 _).deriv, finrank_euclideanSpace_fin]
  simp only [ρ]; ring

/-- Semigroup eigenfunction identity for the Hermite ground state:
`∫ h_t(x, y) ψ(y) dy = exp(-t (m + d)) ψ(x)`. -/
theorem integral_hermiteHeatKernel_mul_hermiteGroundState {d : ℕ} {m t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), hermiteHeatKernel d m t x y * hermiteGroundState d y =
      Real.exp (-t * (m + (d : ℝ))) * hermiteGroundState d x := by
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have hs1 : s < 1 := hermiteTanh_lt_one t
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have h1ps : 0 < 1 + s := by linarith
  set a : ℝ := (1 + s) ^ 2 / (4 * s)
  have ha : 0 < a := by positivity
  set ω : ℝ := (1 - s) / (1 + s)
  have hsq : ∀ y : EuclideanSpace ℝ (Fin d),
      -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) - ‖y‖ ^ 2 / 2 =
        -(‖x‖ ^ 2 / 2) - a * ‖y - ω • x‖ ^ 2 := by
    intro y
    have h3 : ‖y - ω • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ω * ⟪x, y⟫ + ω ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y x, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    rw [norm_sub_sq_real, norm_add_sq_real, h3]; simp only [a, ω]; field_simp; ring
  set C0 : ℝ := (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
      (4 * Real.pi * s) ^ ((d : ℝ) / 2)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
      hermiteHeatKernel d m t x y * hermiteGroundState d y) =
      fun y ↦ (C0 * hermiteGroundState d x) * Real.exp (-a * ‖y - ω • x‖ ^ 2) := by
    funext y
    rw [hermiteHeatKernel_eq_tanh_form ht x y, hermiteGroundState_def, hermiteGroundState_def]
    have hexp : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) *
        Real.exp (-(‖y‖ ^ 2 / 2)) =
        Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (-a * ‖y - ω • x‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hsq y]
    calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) /
            (4 * Real.pi * s) ^ ((d : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 / 2))
        = C0 * (Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) *
            Real.exp (-(‖y‖ ^ 2 / 2))) := by simp only [C0]; ring
      _ = (C0 * Real.exp (-(‖x‖ ^ 2 / 2))) * Real.exp (-a * ‖y - ω • x‖ ^ 2) := by
          rw [hexp]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖y‖ ^ 2)),
    TauCeti.PDE.integral_exp_neg_mul_norm_sq ha]
  have hπa : Real.pi / a = (4 * Real.pi * s) / (1 + s) ^ 2 := by simp only [a]; field_simp
  have hpow_sq : ((1 + s) ^ 2) ^ ((d : ℝ) / 2) = (1 + s) ^ (d : ℝ) := by
    rw [← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul h1ps.le]; congr 1; push_cast; ring
  have hconst : C0 * (Real.pi / a) ^ ((d : ℝ) / 2) = Real.exp (-t * (m + (d : ℝ))) := by
    rw [hπa, Real.div_rpow (by positivity) (by positivity), hpow_sq]; simp only [C0]
    have h4πs : (4 * Real.pi * s) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    have h1p_add : (1 + s) ^ ((m - (d : ℝ)) / 2) * (1 + s) ^ (d : ℝ) =
        (1 + s) ^ ((m + (d : ℝ)) / 2) := by rw [← Real.rpow_add h1ps]; congr 1; ring
    have hexp_eq : ((1 - s) / (1 + s)) ^ ((m + (d : ℝ)) / 2) = Real.exp (-t * (m + (d : ℝ))) := by
      rw [one_sub_tanh_div_one_add_tanh t, ← Real.exp_mul]; congr 1; ring
    rw [← hexp_eq, Real.div_rpow h1ms.le h1ps.le, ← h1p_add]; field_simp
  calc C0 * hermiteGroundState d x * (Real.pi / a) ^ ((d : ℝ) / 2)
      = (C0 * (Real.pi / a) ^ ((d : ℝ) / 2)) * hermiteGroundState d x := by ring
    _ = Real.exp (-t * (m + (d : ℝ))) * hermiteGroundState d x := by rw [hconst]

private lemma rpow_mul_exp_neg_sq_le {P γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ P * Real.exp (-(γ * r ^ 2)) ≤ C := by
  set N : ℕ := Nat.ceil (max 0 P / 2)
  have h2N : max 0 P ≤ (2 * N : ℝ) := by linarith [Nat.le_ceil (max 0 P / 2)]
  set C : ℝ := (2 : ℝ) ^ (2 * N) * (1 + (N.factorial : ℝ) / γ ^ N)
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have h1r : 1 ≤ 1 + r := by linarith
  have h1 : (1 + r) ^ P ≤ (1 + r) ^ (2 * N) := by
    calc (1 + r) ^ P ≤ (1 + r) ^ (max 0 P) :=
          Real.rpow_le_rpow_of_exponent_le h1r (le_max_right _ _)
      _ ≤ (1 + r) ^ (2 * N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1r h2N
      _ = (1 + r) ^ (2 * N) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have h2 : (1 + r) ^ (2 * N) ≤ (2 : ℝ) ^ (2 * N) * (1 + r ^ (2 * N)) := by
    have hm : 1 + r ≤ 2 * max 1 r := by linarith [le_max_left (1 : ℝ) r, le_max_right (1 : ℝ) r]
    calc (1 + r) ^ (2 * N) ≤ (2 * max 1 r) ^ (2 * N) := pow_le_pow_left₀ (by linarith) hm _
      _ = (2 : ℝ) ^ (2 * N) * (max 1 r) ^ (2 * N) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * N) * (1 + r ^ (2 * N)) := by
          gcongr
          rcases le_total (1 : ℝ) r with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle, one_pow]
            have hnn : 0 ≤ r ^ (2 * N) := by positivity
            linarith
  have h3 : r ^ (2 * N) * Real.exp (-(γ * r ^ 2)) ≤ (N.factorial : ℝ) / γ ^ N := by
    have hsum := Real.pow_div_factorial_le_exp (γ * r ^ 2) (by positivity) N
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N)), mul_pow] at hsum
    have hr2N : r ^ (2 * N) = (r ^ 2) ^ N := by rw [← pow_mul]
    rw [hr2N, Real.exp_neg]
    have hγN : 0 < γ ^ N := by positivity
    have hexp_pos : 0 < Real.exp (γ * r ^ 2) := Real.exp_pos _
    calc (r ^ 2) ^ N * (Real.exp (γ * r ^ 2))⁻¹
        = (γ ^ N * (r ^ 2) ^ N) / (γ ^ N * Real.exp (γ * r ^ 2)) := by field_simp
      _ ≤ (Real.exp (γ * r ^ 2) * (N.factorial : ℝ)) / (γ ^ N * Real.exp (γ * r ^ 2)) := by gcongr
      _ = (N.factorial : ℝ) / γ ^ N := by field_simp
  have h4 : Real.exp (-(γ * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  calc (1 + r) ^ P * Real.exp (-(γ * r ^ 2))
      ≤ (2 : ℝ) ^ (2 * N) * (1 + r ^ (2 * N)) * Real.exp (-(γ * r ^ 2)) := by
        gcongr; exact h1.trans h2
    _ = (2 : ℝ) ^ (2 * N) *
          (Real.exp (-(γ * r ^ 2)) + r ^ (2 * N) * Real.exp (-(γ * r ^ 2))) := by ring
    _ ≤ C := by simp only [C]; gcongr

/-- Comparison of a super-Gaussian `exp(-(1/2 + γ) ‖y‖²)` with `hermiteWeight`:
for every `γ > 0`, `m`, and `σ`, there is `C > 0` such that
`exp(-(1/2 + γ) ‖y‖²) ≤ C * hermiteWeight d m σ y`. -/
theorem exists_exp_neg_le_hermiteWeight {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (m σ : ℝ) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) ≤ C * hermiteWeight d m σ y := by
  set P : ℝ := max 0 (((d : ℝ) + m) / 2) + max 0 (1 + σ) + max 0 σ
  obtain ⟨C, hC, hpow_exp⟩ := rpow_mul_exp_neg_sq_le (P := P) hγ
  refine ⟨C, hC, fun y ↦ ?_⟩
  rw [hermiteWeight_def]
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) := one_le_log_exp_add_norm y
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖y‖) := lt_of_lt_of_le zero_lt_one hlog1
  have hlog_ub : Real.log (Real.exp 1 + ‖y‖) ≤ 1 + ‖y‖ := log_exp_add_le_one_add (norm_nonneg y)
  have h1y : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h1y_pos : 0 < 1 + ‖y‖ := by linarith
  have hexp_split : Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) =
      Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(γ * ‖y‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  split_ifs
  · have hden : (Real.log (Real.exp 1 + ‖y‖)) ^ σ ≤ (1 + ‖y‖) ^ P :=
      (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)).trans
        ((Real.rpow_le_rpow hlog_pos.le hlog_ub (le_max_left _ _)).trans
          (Real.rpow_le_rpow_of_exponent_le h1y (by
            dsimp [P]
            linarith [le_max_left (0 : ℝ) (((d : ℝ) + m) / 2), le_max_left (0 : ℝ) (1 + σ)])))
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos σ)]
    calc Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(γ * ‖y‖ ^ 2)) * (Real.log (Real.exp 1 + ‖y‖)) ^ σ
        = Real.exp (-(‖y‖ ^ 2 / 2)) *
            ((Real.log (Real.exp 1 + ‖y‖)) ^ σ * Real.exp (-(γ * ‖y‖ ^ 2))) := by ring
      _ ≤ Real.exp (-(‖y‖ ^ 2 / 2)) * ((1 + ‖y‖) ^ P * Real.exp (-(γ * ‖y‖ ^ 2))) := by gcongr
      _ ≤ Real.exp (-(‖y‖ ^ 2 / 2)) * C := by gcongr; exact hpow_exp ‖y‖ (norm_nonneg y)
      _ = C * Real.exp (-(‖y‖ ^ 2 / 2)) := by ring
  · have hden : (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) ≤
        (1 + ‖y‖) ^ P := by
      have ha : (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) ≤ (1 + ‖y‖) ^ (max 0 (((d : ℝ) + m) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le h1y (le_max_right _ _)
      have hb : (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) ≤ (1 + ‖y‖) ^ (max 0 (1 + σ)) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)).trans
          (Real.rpow_le_rpow hlog_pos.le hlog_ub (le_max_left _ _))
      calc (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)
          ≤ (1 + ‖y‖) ^ (max 0 (((d : ℝ) + m) / 2)) * (1 + ‖y‖) ^ (max 0 (1 + σ)) := by gcongr
        _ = (1 + ‖y‖) ^ (max 0 (((d : ℝ) + m) / 2) + max 0 (1 + σ)) := by rw [Real.rpow_add h1y_pos]
        _ ≤ (1 + ‖y‖) ^ P :=
            Real.rpow_le_rpow_of_exponent_le h1y (by dsimp [P]; linarith [le_max_left (0 : ℝ) σ])
    have hden_pos : 0 < (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
        (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    calc Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(γ * ‖y‖ ^ 2)) *
            ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))
        = Real.exp (-(‖y‖ ^ 2 / 2)) * (((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
            (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)) * Real.exp (-(γ * ‖y‖ ^ 2))) := by ring
      _ ≤ Real.exp (-(‖y‖ ^ 2 / 2)) * ((1 + ‖y‖) ^ P * Real.exp (-(γ * ‖y‖ ^ 2))) := by gcongr
      _ ≤ Real.exp (-(‖y‖ ^ 2 / 2)) * C := by gcongr; exact hpow_exp ‖y‖ (norm_nonneg y)
      _ = C * Real.exp (-(‖y‖ ^ 2 / 2)) := by ring

/-- For fixed `t > 0` and `x ∈ ℝ^d`, the Mehler heat kernel `y ↦ h_t(x, y)` is bounded by
a positive constant multiple of `hermiteWeight d m σ y`. -/
theorem exists_hermiteHeatKernel_le_hermiteWeight {d : ℕ} {m t : ℝ} (hm : -(d : ℝ) ≤ m)
    (σ : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      hermiteHeatKernel d m t x y ≤ C * hermiteWeight d m σ y := by
  set s := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have hs1 : s < 1 := hermiteTanh_lt_one t
  set γ : ℝ := (1 - s) ^ 2 / (8 * s)
  have hγ : 0 < γ := by positivity
  obtain ⟨C_w, hC_w, hExp_w⟩ := exists_exp_neg_le_hermiteWeight (d := d) hγ m σ
  set P : ℝ := max 1 ((2 : ℝ) ^ (-(m - (d : ℝ)) / 2)) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      s ^ (-(d : ℝ) / 2)
  set C : ℝ := P * Real.exp ((1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2) * C_w
  refine ⟨C, by positivity, fun y ↦ ?_⟩
  rw [hermiteHeatKernel_eq_tanh_form ht x y]
  have hpref := hermitePrefactor_le (d := d) hm ht
  have hquad : -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) ≤
      (1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2 + -(1 / 2 + γ) * ‖y‖ ^ 2 := by
    have h_id : (1 / 4 : ℝ) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) =
        (1 + s ^ 2) / (4 * s) * ‖x‖ ^ 2 - (1 - s ^ 2) / (2 * s) * ⟪x, y⟫ +
        (1 + s ^ 2) / (4 * s) * ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]; field_simp; ring
    have h_ip : (1 - s ^ 2) / (2 * s) * ⟪x, y⟫ ≤
        (1 - s) ^ 2 / (8 * s) * ‖y‖ ^ 2 + (1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2 := by
      have h1 : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have h2 : 0 ≤ (1 - s ^ 2) / (2 * s) := div_nonneg (by nlinarith) (by positivity)
      have h3 : (1 - s ^ 2) / (2 * s) * ⟪x, y⟫ ≤ (1 - s ^ 2) / (2 * s) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left h1 h2
      have hsq : 0 ≤ ((1 - s) * ‖y‖ - 2 * (1 + s) * ‖x‖) ^ 2 / (8 * s) := by positivity
      have hexp : ((1 - s) * ‖y‖ - 2 * (1 + s) * ‖x‖) ^ 2 / (8 * s) =
          (1 - s) ^ 2 / (8 * s) * ‖y‖ ^ 2 - (1 - s ^ 2) / (2 * s) * (‖x‖ * ‖y‖) +
          (1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2 := by field_simp; ring
      linarith
    have h_y : (1 + s ^ 2) / (4 * s) - (1 - s) ^ 2 / (8 * s) = 1 / 2 + γ := by
      simp only [γ]; field_simp; ring
    have h_x_nn : 0 ≤ (1 + s ^ 2) / (4 * s) * ‖x‖ ^ 2 := by positivity
    linarith [show (1 + s ^ 2) / (4 * s) * ‖y‖ ^ 2 - (1 - s) ^ 2 / (8 * s) * ‖y‖ ^ 2 =
        (1 / 2 + γ) * ‖y‖ ^ 2 by rw [← sub_mul, h_y]]
  have hexp : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) ≤
      Real.exp ((1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2) * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hquad
  calc (1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)
      = ((1 - s) ^ ((m + (d : ℝ)) / 2) / (1 + s) ^ ((m - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) := by ring
    _ ≤ P * (Real.exp ((1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2) *
          Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2)) := by gcongr
    _ ≤ P * (Real.exp ((1 + s) ^ 2 / (2 * s) * ‖x‖ ^ 2) *
          (C_w * hermiteWeight d m σ y)) := by gcongr; exact hExp_w y
    _ = C * hermiteWeight d m σ y := by simp only [C]; ring

/-- The Hermite ground state belongs to `L¹(Φ_σ)` for all `m` and `σ`. -/
theorem integrable_hermiteGroundState_mul_hermiteWeight (d : ℕ) (m σ : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      hermiteGroundState d y * hermiteWeight d m σ y) := by
  set P : ℝ := max 0 (-(((d : ℝ) + m) / 2)) + max 0 (-(1 + σ)) + max 0 (-σ)
  obtain ⟨C, _, hpow_le⟩ := rpow_mul_exp_neg_sq_le (P := P) (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖hermiteGroundState d y * hermiteWeight d m σ y‖ ≤ C * Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by
    intro y
    rw [Real.norm_of_nonneg (mul_nonneg (hermiteGroundState_pos d y).le
      (hermiteWeight_nonneg d m σ y)), hermiteGroundState_def, hermiteWeight_def]
    have hlog1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) := one_le_log_exp_add_norm y
    have hlog_pos : 0 < Real.log (Real.exp 1 + ‖y‖) := lt_of_lt_of_le zero_lt_one hlog1
    have hlog_ub : Real.log (Real.exp 1 + ‖y‖) ≤ 1 + ‖y‖ := log_exp_add_le_one_add (norm_nonneg y)
    have h1y : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have h1y_pos : 0 < 1 + ‖y‖ := by linarith
    have hexp_eq : Real.exp (-(‖y‖ ^ 2 / 2)) = Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by congr 1; ring
    have hpow_y : (1 + ‖y‖) ^ P * Real.exp (-(1 / 2) * ‖y‖ ^ 2) ≤ C := by
      simpa [neg_mul] using hpow_le ‖y‖ (norm_nonneg y)
    rw [hexp_eq]
    split_ifs
    · have hinv : ((Real.log (Real.exp 1 + ‖y‖)) ^ σ)⁻¹ ≤ (1 + ‖y‖) ^ P := by
        rw [← Real.rpow_neg hlog_pos.le]
        exact (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)).trans
          ((Real.rpow_le_rpow hlog_pos.le hlog_ub (le_max_left _ _)).trans
            (Real.rpow_le_rpow_of_exponent_le h1y (by
              dsimp [P]; linarith [le_max_left (0 : ℝ) (-(((d : ℝ) + m) / 2)),
                le_max_left (0 : ℝ) (-(1 + σ))])))
      calc Real.exp (-(1 / 2) * ‖y‖ ^ 2) *
              (Real.exp (-(1 / 2) * ‖y‖ ^ 2) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ)
          = (((Real.log (Real.exp 1 + ‖y‖)) ^ σ)⁻¹ * Real.exp (-(1 / 2) * ‖y‖ ^ 2)) *
              Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by ring
        _ ≤ ((1 + ‖y‖) ^ P * Real.exp (-(1 / 2) * ‖y‖ ^ 2)) *
              Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by gcongr
        _ ≤ C * Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by gcongr
    · have hinv : ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
          (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))⁻¹ ≤ (1 + ‖y‖) ^ P := by
        rw [mul_inv, ← Real.rpow_neg h1y_pos.le, ← Real.rpow_neg hlog_pos.le]
        have ha : (1 + ‖y‖) ^ (-(((d : ℝ) + m) / 2)) ≤
            (1 + ‖y‖) ^ (max 0 (-(((d : ℝ) + m) / 2))) :=
          Real.rpow_le_rpow_of_exponent_le h1y (le_max_right _ _)
        have hb : (Real.log (Real.exp 1 + ‖y‖)) ^ (-(1 + σ)) ≤
            (1 + ‖y‖) ^ (max 0 (-(1 + σ))) :=
          (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)).trans
            (Real.rpow_le_rpow hlog_pos.le hlog_ub (le_max_left _ _))
        calc (1 + ‖y‖) ^ (-(((d : ℝ) + m) / 2)) * (Real.log (Real.exp 1 + ‖y‖)) ^ (-(1 + σ))
            ≤ (1 + ‖y‖) ^ (max 0 (-(((d : ℝ) + m) / 2))) *
                (1 + ‖y‖) ^ (max 0 (-(1 + σ))) := by gcongr
          _ = (1 + ‖y‖) ^ (max 0 (-(((d : ℝ) + m) / 2)) + max 0 (-(1 + σ))) := by
              rw [Real.rpow_add h1y_pos]
          _ ≤ (1 + ‖y‖) ^ P :=
              Real.rpow_le_rpow_of_exponent_le h1y
                (by dsimp [P]; linarith [le_max_left (0 : ℝ) (-σ)])
      calc Real.exp (-(1 / 2) * ‖y‖ ^ 2) *
              (Real.exp (-(1 / 2) * ‖y‖ ^ 2) / ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
                (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)))
          = (((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))⁻¹ *
              Real.exp (-(1 / 2) * ‖y‖ ^ 2)) * Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by ring
        _ ≤ ((1 + ‖y‖) ^ P * Real.exp (-(1 / 2) * ‖y‖ ^ 2)) *
              Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by gcongr
        _ ≤ C * Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by gcongr
  refine ((TauCeti.PDE.integrable_exp_neg_mul_norm_sq (N := d)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono' ?_ ?_
  · exact ((contDiff_hermiteGroundState d).continuous.measurable.mul
      (measurable_hermiteWeight d m σ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall hbound

end GroundState

end Papers.arxiv_2211_06359

end
