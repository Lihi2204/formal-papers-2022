module

/- Source paper attribution (adapted work):
   Adapted from: Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis,
   "On a Boundary Updating Method for the Scalar Stefan Problem", arXiv:2202.06418,
   https://arxiv.org/abs/2202.06418. Copyright (c) 2022 Evangelos F. Magirou, Paraskevas
   Vassalos, and Nikolaos Barakitis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_06418.IterativeAlgorithm

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Variational Boundary-Improvement Methods (`arXiv:2202.06418v1`, Section 5)

Quadratic Stefan discrepancy functionals $D_1(s)$ and $D_2(s)$, global optimality by inspection of
the first-order Stefan-condition ODE, integration-by-parts first-variation Euler–Lagrange
identities, the linearized boundary-improvement functional and ODE, quadratic Taylor remainder
bounds, and strict multiplicative discrepancy reduction under small boundary perturbations for
Magirou, Vassalos, and Barakitis (`arXiv:2202.06418v1`, Section 5).

## Main declarations

* **Quadratic Stefan discrepancy functionals**:
  `Papers.arxiv_2202_06418.stefanResidualOn`,
  `Papers.arxiv_2202_06418.stefanResidualOn_def`,
  `Papers.arxiv_2202_06418.stefanResidualOn_apply`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_def`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_apply`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2_def`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2_apply`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_nonneg`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2_nonneg`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_le_stefanDiscrepancy2`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_eq_zero_iff`.
* **Global optimality by inspection and Euler–Lagrange equations**:
  `Papers.arxiv_2202_06418.stefanDiscrepancy1_eq_zero_of_ode`,
  `Papers.arxiv_2202_06418.isMinOn_stefanDiscrepancy1_of_ode`,
  `Papers.arxiv_2202_06418.eulerLagrange1_of_firstOrderOde`,
  `Papers.arxiv_2202_06418.eulerLagrange1_ibp_identity`,
  `Papers.arxiv_2202_06418.eulerLagrange1_firstVariation_residual`,
  `Papers.arxiv_2202_06418.eulerLagrange2_ibp_identity`,
  `Papers.arxiv_2202_06418.eulerLagrange2_firstVariation_residual`.
* **Linearized boundary improvement and strict discrepancy reduction**:
  `Papers.arxiv_2202_06418.linearizedDiscrepancy`,
  `Papers.arxiv_2202_06418.linearizedDiscrepancy_def`,
  `Papers.arxiv_2202_06418.linearizedDiscrepancy_apply`,
  `Papers.arxiv_2202_06418.linearizedDiscrepancy_nonneg`,
  `Papers.arxiv_2202_06418.linearizedDiscrepancy_eq_zero_of_ode`,
  `Papers.arxiv_2202_06418.isMinOn_linearizedDiscrepancy_of_ode`,
  `Papers.arxiv_2202_06418.stefanDiscrepancy2_perturbation_quad_bound`,
  `Papers.arxiv_2202_06418.exists_mul_decrease_stefanDiscrepancy2`,
  `Papers.arxiv_2202_06418.exists_strict_decrease_stefanDiscrepancy2`.
* **Intended-domain analytical witness**:
  `Papers.arxiv_2202_06418.variational_improvement_witness`.

## Source correspondence

Corresponds to Section 5 (, lines 476–524) of
`StefanVer3a.tex` (`arXiv:2202.06418v1`):

* Equations `\eqref{DiscrMeas1}`–`\eqref{eq:calcvar2}` (lines 477–494):
  `stefanResidualOn`, `stefanDiscrepancy1`, `stefanDiscrepancy2`,
  `stefanDiscrepancy1_nonneg`, `stefanDiscrepancy2_nonneg`,
  `stefanDiscrepancy1_le_stefanDiscrepancy2`, `stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish`,
  `stefanDiscrepancy1_eq_zero_iff`, `stefanDiscrepancy1_eq_zero_of_ode`,
  `isMinOn_stefanDiscrepancy1_of_ode`.
* Equations `\eqref{eq:EulerLagr1}`, `\eqref{eq:EulerLagr2}`, and `\eqref{eq:EulerLagr1a}`
  (lines 495–507): `eulerLagrange1_of_firstOrderOde`, `eulerLagrange1_ibp_identity`,
  `eulerLagrange1_firstVariation_residual`, `eulerLagrange2_ibp_identity`,
  `eulerLagrange2_firstVariation_residual`.
* Equations `\eqref{eq:calcvarappr1}`, `\eqref{eq:EulerLagrAppr1}`, and the perturbation expansion
  (lines 511–524): `linearizedDiscrepancy`, `linearizedDiscrepancy_eq_zero_of_ode`,
  `isMinOn_linearizedDiscrepancy_of_ode`, `stefanDiscrepancy2_perturbation_quad_bound`,
  `exists_mul_decrease_stefanDiscrepancy2`, `exists_strict_decrease_stefanDiscrepancy2`.

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2202.06418v1` Section 5:

1. **Sign of the natural right-endpoint condition ( and
   , lines 497 and 501)**:
   Equations `\eqref{eq:EulerLagr1}` and `\eqref{eq:EulerLagr2}` state $y'(T) = U^s_x(y(T), T)$ at
   the free endpoint $t = T$. In the first variation of $\int_0^T [(U^s_x(y, t) + y'(t))^2 +
   \dots]\, dt$, the boundary term is $(U^s_x(y(T), T) + y'(T))\eta(T)$, so vanishing for free
   variations $\eta(T)$ yields $y'(T) = -U^s_x(y(T), T)$, matching `\eqref{eq:EulerLagr1a}`
   ($dy/dt = -U^s_x(y, t)$).
2. **Order of the linearized Euler–Lagrange ODE and squared factor in eq. (522)
   (, lines 517 and 522)**:
   Equation `\eqref{eq:EulerLagrAppr1}` writes $\xi'' + \beta(t)\xi + \alpha(t) = 0$, whereas the
   first-order optimality condition for `\eqref{eq:calcvarappr1}` is the first-order linear ODE
   $\dot{\xi} + \beta(t)\xi + \alpha(t) = 0$ (as used directly in line 521). Furthermore, in
   eq. (522), the boundary-temperature term $U^s(s + \epsilon\xi, t)^2$ contributes
   $\epsilon^2 \xi(t)^2 U^s_x(s(t), t)^2$ (with $U^s_x$ squared rather than linear) outside the
   $(1 - \epsilon)^2$ factor; the resulting expansion $D_2(s + \epsilon\xi) = (1 - \epsilon)^2
   D_1(s) + O(\epsilon^2) = (1 - 2\varepsilon) D_1(s) + O(\epsilon^2)$ still gives strict
   multiplicative reduction of $D_2$ for small $\epsilon > 0$ whenever $D_1(s) > 0$.
-/

public section

namespace Papers.arxiv_2202_06418

open scoped Topology
open MeasureTheory

/-! ### 1. Quadratic Stefan discrepancy functionals -/

section DiscrepancyFunctionals

/-- Pointwise Stefan-condition residual `U_x(s(t), t) + s'(t)` along an interface `s` for a
temperature field `U` with unit latent heat. -/
@[expose] noncomputable def stefanResidualOn (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y ↦ U y t) (s t) + deriv s t

theorem stefanResidualOn_def (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanResidualOn s U t = deriv (fun y ↦ U y t) (s t) + deriv s t := rfl

@[simp, grind =]
theorem stefanResidualOn_apply (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanResidualOn s U t = deriv (fun y ↦ U y t) (s t) + deriv s t := rfl

/-- First quadratic Stefan discrepancy functional
`D₁(s) = ∫_{0}^{T} (U_x(s(t), t) + s'(t))² dt` (`\eqref{DiscrMeas1}`). -/
@[expose] noncomputable def stefanDiscrepancy1 (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (stefanResidualOn s U t) ^ 2

theorem stefanDiscrepancy1_def (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    stefanDiscrepancy1 T s U = ∫ t in (0 : ℝ)..T, (stefanResidualOn s U t) ^ 2 := rfl

@[simp, grind =]
theorem stefanDiscrepancy1_apply (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    stefanDiscrepancy1 T s U = ∫ t in (0 : ℝ)..T, (stefanResidualOn s U t) ^ 2 := rfl

/-- Second quadratic Stefan discrepancy functional
`D₂(s) = ∫_{0}^{T} [(U_x(s(t), t) + s'(t))² + U(s(t), t)²] dt` (`\eqref{DiscrMeas2}`). -/
@[expose] noncomputable def stefanDiscrepancy2 (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((stefanResidualOn s U t) ^ 2 + (U (s t) t) ^ 2)

theorem stefanDiscrepancy2_def (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    stefanDiscrepancy2 T s U =
      ∫ t in (0 : ℝ)..T, ((stefanResidualOn s U t) ^ 2 + (U (s t) t) ^ 2) := rfl

@[simp, grind =]
theorem stefanDiscrepancy2_apply (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    stefanDiscrepancy2 T s U =
      ∫ t in (0 : ℝ)..T, ((stefanResidualOn s U t) ^ 2 + (U (s t) t) ^ 2) := rfl

/-- The first discrepancy functional `stefanDiscrepancy1` is nonnegative for `0 ≤ T`. -/
theorem stefanDiscrepancy1_nonneg {T : ℝ} (hT : 0 ≤ T) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    0 ≤ stefanDiscrepancy1 T s U := by
  rw [stefanDiscrepancy1_apply]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- The second discrepancy functional `stefanDiscrepancy2` is nonnegative for `0 ≤ T`. -/
theorem stefanDiscrepancy2_nonneg {T : ℝ} (hT : 0 ≤ T) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    0 ≤ stefanDiscrepancy2 T s U := by
  rw [stefanDiscrepancy2_apply]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For `0 ≤ T` and interval-integrable terms,
`stefanDiscrepancy1 T s U ≤ stefanDiscrepancy2 T s U`. -/
theorem stefanDiscrepancy1_le_stefanDiscrepancy2 {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hint₁ : IntervalIntegrable (fun t ↦ (stefanResidualOn s U t) ^ 2) volume 0 T)
    (hint₂ : IntervalIntegrable (fun t ↦ (U (s t) t) ^ 2) volume 0 T) :
    stefanDiscrepancy1 T s U ≤ stefanDiscrepancy2 T s U := by
  rw [stefanDiscrepancy1_apply, stefanDiscrepancy2_apply]
  exact intervalIntegral.integral_mono_on hT hint₁ (hint₁.add hint₂) fun _ _ ↦
    le_add_of_nonneg_right (sq_nonneg _)

/-- Whenever `U(s(t), t) = 0` on `[0, T]` (line 493), the two discrepancy functionals coincide:
`stefanDiscrepancy2 T s U = stefanDiscrepancy1 T s U`. -/
theorem stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hvanish : ∀ t ∈ Set.Icc 0 T, U (s t) t = 0) :
    stefanDiscrepancy2 T s U = stefanDiscrepancy1 T s U := by
  rw [stefanDiscrepancy2_apply, stefanDiscrepancy1_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  simp [hvanish t ht]

/-- On an interval `[0, T]` with `0 < T` where `stefanResidualOn s U` is continuous,
`stefanDiscrepancy1 T s U = 0` holds if and only if the Stefan residual vanishes identically on
`[0, T]`. -/
theorem stefanDiscrepancy1_eq_zero_iff {T : ℝ} (hT : 0 < T)
    {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (stefanResidualOn s U) (Set.Icc 0 T)) :
    stefanDiscrepancy1 T s U = 0 ↔ ∀ t ∈ Set.Icc 0 T, stefanResidualOn s U t = 0 := by
  constructor
  · intro hzero
    have hcont_sq : ContinuousOn (fun t ↦ (stefanResidualOn s U t) ^ 2) (Set.Icc 0 T) :=
      hcont.pow 2
    have hint : IntervalIntegrable (fun t ↦ (stefanResidualOn s U t) ^ 2) volume 0 T :=
      hcont_sq.intervalIntegrable_of_Icc hT.le
    rw [stefanDiscrepancy1_apply,
      intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint] at hzero
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), (stefanResidualOn s U t) ^ 2 = 0 := by
      have hsub : Set.Ioo 0 T ⊆ Set.Ioc 0 T ∪ Set.Ioc T 0 :=
        fun _ ht ↦ Or.inl ⟨ht.1, ht.2.le⟩
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hzero
    have heq_Ioo : Set.EqOn (fun t ↦ (stefanResidualOn s U t) ^ 2) 0 (Set.Ioo 0 T) :=
      Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo (hcont_sq.mono Set.Ioo_subset_Icc_self)
        continuousOn_const
    have heq_Icc : Set.EqOn (fun t ↦ (stefanResidualOn s U t) ^ 2) 0 (Set.Icc 0 T) := by
      have hcl : Set.Icc 0 T ⊆ closure (Set.Ioo 0 T) := by
        rw [closure_Ioo hT.ne]
      exact heq_Ioo.of_subset_closure hcont_sq continuousOn_const Set.Ioo_subset_Icc_self hcl
    intro t ht
    exact sq_eq_zero_iff.mp (heq_Icc ht)
  · intro hres
    rw [stefanDiscrepancy1_apply]
    calc
      ∫ t in (0 : ℝ)..T, (stefanResidualOn s U t) ^ 2
        = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le hT.le] at ht
            rw [hres t ht]
            simp
      _ = 0 := intervalIntegral.integral_zero

end DiscrepancyFunctionals

/-! ### 2. Global optimality by inspection and Euler–Lagrange equations -/

section EulerLagrange

/-- Any path `y` solving the first-order Stefan-condition ODE `y'(t) = -U_x(y(t), t)` on `[0, T]`
(`\eqref{eq:EulerLagr1a}`) achieves `stefanDiscrepancy1 T y U = 0`. -/
theorem stefanDiscrepancy1_eq_zero_of_ode {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T, deriv y t = -deriv (fun x ↦ U x t) (y t)) :
    stefanDiscrepancy1 T y U = 0 := by
  rw [stefanDiscrepancy1_apply]
  calc
    ∫ t in (0 : ℝ)..T, (stefanResidualOn y U t) ^ 2
      = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT] at ht
          simp [stefanResidualOn_apply, hode t ht]
    _ = 0 := intervalIntegral.integral_zero

/-- Global optimality by inspection for `\eqref{eq:calcvar1}` (lines 480–483): any solution `y` of
`y'(t) = -U_x(y(t), t)` on `[0, T]` minimizes `stefanDiscrepancy1 T · U` globally over all
competitor paths `yTil : ℝ → ℝ`. -/
theorem isMinOn_stefanDiscrepancy1_of_ode {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T, deriv y t = -deriv (fun x ↦ U x t) (y t))
    (yTil : ℝ → ℝ) :
    stefanDiscrepancy1 T y U ≤ stefanDiscrepancy1 T yTil U := by
  rw [stefanDiscrepancy1_eq_zero_of_ode hT hode]
  exact stefanDiscrepancy1_nonneg hT yTil U

/-- Differentiating the first-order ODE `y'(t) = -U_x(y(t), t)` (`\eqref{eq:EulerLagr1a}`) on
`[0, T]` recovers the second-order Euler–Lagrange equation
`y''(t) = U_{xx}(y(t), t) U_x(y(t), t) - U_{xt}(y(t), t)` on `(0, T)` together with the natural
free-endpoint condition `y'(T) = -U_x(y(T), T)` (`\eqref{eq:EulerLagr1}`, line 497). -/
theorem eulerLagrange1_of_firstOrderOde {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T, deriv y t = -deriv (fun x ↦ U x t) (y t))
    {Uxx Uxt : ℝ → ℝ}
    (hUx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun τ ↦ deriv (fun x ↦ U x τ) (y τ)) (Uxx t * deriv y t + Uxt t) t) :
    (∀ t ∈ Set.Ioo 0 T, deriv (deriv y) t = Uxx t * deriv (fun x ↦ U x t) (y t) - Uxt t) ∧
      deriv y T = -deriv (fun x ↦ U x T) (y T) := by
  refine ⟨fun t ht ↦ ?_, hode T ⟨hT, le_rfl⟩⟩
  have hev : deriv y =ᶠ[𝓝 t] fun τ ↦ -deriv (fun x ↦ U x τ) (y τ) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun τ hτ ↦ hode τ hτ
  rw [hev.deriv_eq, (hUx_deriv t ht).fun_neg.deriv, hode t ⟨ht.1.le, ht.2.le⟩]
  ring

/-- Integration-by-parts identity for the first variation of `\eqref{eq:calcvar1}` along a
perturbation `η` fixed at `η(0) = 0` and free at `t = T`:
`∫_{0}^{T} r(t) (Uxx(t) η(t) + η'(t)) dt = r(T) η(T) + ∫_{0}^{T} (Uxx(t) r(t) - r'(t)) η(t) dt`. -/
theorem eulerLagrange1_ibp_identity {T : ℝ} (hT : 0 ≤ T)
    {r η Uxx : ℝ → ℝ} (hη₀ : η 0 = 0)
    (hr : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (deriv r t) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (deriv η t) t)
    (hr' : ContinuousOn (deriv r) (Set.Icc 0 T))
    (hη' : ContinuousOn (deriv η) (Set.Icc 0 T))
    (hUxx : ContinuousOn Uxx (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, r t * (Uxx t * η t + deriv η t) =
      r T * η T + ∫ t in (0 : ℝ)..T, (Uxx t * r t - deriv r t) * η t := by
  have hr_cont : ContinuousOn r (Set.Icc 0 T) :=
    fun t ht ↦ (hr t ht).continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (Set.Icc 0 T) :=
    fun t ht ↦ (hη t ht).continuousAt.continuousWithinAt
  have hr_uIcc : ∀ t ∈ Set.uIcc 0 T, HasDerivAt r (deriv r t) t := by
    rwa [Set.uIcc_of_le hT]
  have hη_uIcc : ∀ t ∈ Set.uIcc 0 T, HasDerivAt η (deriv η t) t := by
    rwa [Set.uIcc_of_le hT]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hr_uIcc hη_uIcc
    (hr'.intervalIntegrable_of_Icc hT) (hη'.intervalIntegrable_of_Icc hT)
  rw [hη₀, mul_zero, sub_zero] at hibp
  have hint1 : IntervalIntegrable (fun t ↦ r t * (Uxx t * η t)) volume 0 T :=
    (hr_cont.mul (hUxx.mul hη_cont)).intervalIntegrable_of_Icc hT
  have hint2 : IntervalIntegrable (fun t ↦ r t * deriv η t) volume 0 T :=
    (hr_cont.mul hη').intervalIntegrable_of_Icc hT
  have hint3 : IntervalIntegrable (fun t ↦ deriv r t * η t) volume 0 T :=
    (hr'.mul hη_cont).intervalIntegrable_of_Icc hT
  have hsplit :
      ∫ t in (0 : ℝ)..T, r t * (Uxx t * η t + deriv η t) =
        (∫ t in (0 : ℝ)..T, r t * (Uxx t * η t)) + ∫ t in (0 : ℝ)..T, r t * deriv η t := by
    simpa [mul_add] using intervalIntegral.integral_add hint1 hint2
  rw [hsplit, hibp, ← add_sub_assoc, add_comm (∫ t in (0 : ℝ)..T, r t * (Uxx t * η t)) (r T * η T),
    add_sub_assoc, ← intervalIntegral.integral_sub hint1 hint3]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Specializing `eulerLagrange1_ibp_identity` to `r(t) = U_x(y(t), t) + y'(t)` with
`r'(t) = U_{xx}(y(t), t) y'(t) + U_{xt}(y(t), t) + y''(t)` yields the interior Euler–Lagrange
residual `(U_{xx} U_x - U_{xt} - y'') η` (`\eqref{eq:EulerLagr1}`, line 497). -/
theorem eulerLagrange1_firstVariation_residual {T : ℝ} (hT : 0 ≤ T)
    {y η Uxx Uxt : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hη₀ : η 0 = 0)
    (hUx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ deriv (fun x ↦ U x τ) (y τ)) (Uxx t * deriv y t + Uxt t) t)
    (hy_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (deriv η t) t)
    (hUxx : ContinuousOn Uxx (Set.Icc 0 T))
    (hUxt : ContinuousOn Uxt (Set.Icc 0 T))
    (hy' : ContinuousOn (deriv y) (Set.Icc 0 T))
    (hy'' : ContinuousOn (deriv (deriv y)) (Set.Icc 0 T))
    (hη' : ContinuousOn (deriv η) (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        (deriv (fun x ↦ U x t) (y t) + deriv y t) * (Uxx t * η t + deriv η t) =
      (deriv (fun x ↦ U x T) (y T) + deriv y T) * η T +
        ∫ t in (0 : ℝ)..T,
          (Uxx t * deriv (fun x ↦ U x t) (y t) - Uxt t - deriv (deriv y) t) * η t := by
  let r : ℝ → ℝ := fun t ↦ deriv (fun x ↦ U x t) (y t) + deriv y t
  have hr_hasDeriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt r (Uxx t * deriv y t + Uxt t + deriv (deriv y) t) t :=
    fun t ht ↦ (hUx_deriv t ht).add (hy_deriv2 t ht)
  have hr_eq : ∀ t ∈ Set.Icc 0 T, deriv r t = Uxx t * deriv y t + Uxt t + deriv (deriv y) t :=
    fun t ht ↦ (hr_hasDeriv t ht).deriv
  have hr : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (deriv r t) t := by
    intro t ht
    rw [hr_eq t ht]
    exact hr_hasDeriv t ht
  have hr' : ContinuousOn (deriv r) (Set.Icc 0 T) := by
    have hcont : ContinuousOn (fun t ↦ Uxx t * deriv y t + Uxt t + deriv (deriv y) t)
        (Set.Icc 0 T) := ((hUxx.mul hy').add hUxt).add hy''
    exact hcont.congr fun t ht ↦ hr_eq t ht
  rw [eulerLagrange1_ibp_identity hT hη₀ hr hη hr' hη' hUxx]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  dsimp only [r]
  rw [hr_eq t ht]
  ring

/-- Integration-by-parts identity for the first variation of the augmented functional
`\eqref{eq:calcvar2}` (`D₂`) along a perturbation `η` fixed at `η(0) = 0` and free at `t = T`. -/
theorem eulerLagrange2_ibp_identity {T : ℝ} (hT : 0 ≤ T)
    {r η Uxx uVal uX : ℝ → ℝ} (hη₀ : η 0 = 0)
    (hr : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (deriv r t) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (deriv η t) t)
    (hr' : ContinuousOn (deriv r) (Set.Icc 0 T))
    (hη' : ContinuousOn (deriv η) (Set.Icc 0 T))
    (hUxx : ContinuousOn Uxx (Set.Icc 0 T))
    (huVal : ContinuousOn uVal (Set.Icc 0 T))
    (huX : ContinuousOn uX (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (r t * (Uxx t * η t + deriv η t) + uVal t * uX t * η t) =
      r T * η T + ∫ t in (0 : ℝ)..T, (Uxx t * r t - deriv r t + uX t * uVal t) * η t := by
  have hr_cont : ContinuousOn r (Set.Icc 0 T) :=
    fun t ht ↦ (hr t ht).continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (Set.Icc 0 T) :=
    fun t ht ↦ (hη t ht).continuousAt.continuousWithinAt
  have hint_a : IntervalIntegrable (fun t ↦ r t * (Uxx t * η t + deriv η t)) volume 0 T :=
    (hr_cont.mul ((hUxx.mul hη_cont).add hη')).intervalIntegrable_of_Icc hT
  have hint_b : IntervalIntegrable (fun t ↦ uVal t * uX t * η t) volume 0 T :=
    ((huVal.mul huX).mul hη_cont).intervalIntegrable_of_Icc hT
  have hint_c : IntervalIntegrable (fun t ↦ (Uxx t * r t - deriv r t) * η t) volume 0 T :=
    (((hUxx.mul hr_cont).sub hr').mul hη_cont).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_add hint_a hint_b,
    eulerLagrange1_ibp_identity hT hη₀ hr hη hr' hη' hUxx, add_assoc,
    ← intervalIntegral.integral_add hint_c hint_b]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Specializing `eulerLagrange2_ibp_identity` to `r(t) = U_x(y(t), t) + y'(t)` recovers the
interior Euler–Lagrange residual
`(U_{xx} U_x - U_{xt} + U_x U - y'') η` (`\eqref{eq:EulerLagr2}`, line 501). -/
theorem eulerLagrange2_firstVariation_residual {T : ℝ} (hT : 0 ≤ T)
    {y η Uxx Uxt : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hη₀ : η 0 = 0)
    (hUx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ deriv (fun x ↦ U x τ) (y τ)) (Uxx t * deriv y t + Uxt t) t)
    (hy_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (deriv η t) t)
    (hUxx : ContinuousOn Uxx (Set.Icc 0 T))
    (hUxt : ContinuousOn Uxt (Set.Icc 0 T))
    (hy' : ContinuousOn (deriv y) (Set.Icc 0 T))
    (hy'' : ContinuousOn (deriv (deriv y)) (Set.Icc 0 T))
    (hη' : ContinuousOn (deriv η) (Set.Icc 0 T))
    (huVal : ContinuousOn (fun t ↦ U (y t) t) (Set.Icc 0 T))
    (huX : ContinuousOn (fun t ↦ deriv (fun x ↦ U x t) (y t)) (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        ((deriv (fun x ↦ U x t) (y t) + deriv y t) * (Uxx t * η t + deriv η t) +
          U (y t) t * deriv (fun x ↦ U x t) (y t) * η t) =
      (deriv (fun x ↦ U x T) (y T) + deriv y T) * η T +
        ∫ t in (0 : ℝ)..T,
          (Uxx t * deriv (fun x ↦ U x t) (y t) - Uxt t +
            deriv (fun x ↦ U x t) (y t) * U (y t) t - deriv (deriv y) t) * η t := by
  let r : ℝ → ℝ := fun t ↦ deriv (fun x ↦ U x t) (y t) + deriv y t
  have hr_hasDeriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt r (Uxx t * deriv y t + Uxt t + deriv (deriv y) t) t :=
    fun t ht ↦ (hUx_deriv t ht).add (hy_deriv2 t ht)
  have hr_eq : ∀ t ∈ Set.Icc 0 T, deriv r t = Uxx t * deriv y t + Uxt t + deriv (deriv y) t :=
    fun t ht ↦ (hr_hasDeriv t ht).deriv
  have hr : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (deriv r t) t := by
    intro t ht
    rw [hr_eq t ht]
    exact hr_hasDeriv t ht
  have hr' : ContinuousOn (deriv r) (Set.Icc 0 T) := by
    have hcont : ContinuousOn (fun t ↦ Uxx t * deriv y t + Uxt t + deriv (deriv y) t)
        (Set.Icc 0 T) := ((hUxx.mul hy').add hUxt).add hy''
    exact hcont.congr fun t ht ↦ hr_eq t ht
  rw [eulerLagrange2_ibp_identity hT hη₀ hr hη hr' hη' hUxx huVal huX]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  dsimp only [r]
  rw [hr_eq t ht]
  ring

end EulerLagrange

/-! ### 3. Linearized boundary improvement and strict discrepancy reduction -/

section LinearizedImprovement

/-- First-order linearized Stefan discrepancy functional `\eqref{eq:calcvarappr1}` (line 513):
`∫_{0}^{T} (s'(t) + U_x(s(t), t) + U_{xx}(s(t), t) ξ(t) + ξ'(t))² dt`. -/
@[expose] noncomputable def linearizedDiscrepancy (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((deriv s t + deriv (fun x ↦ U x t) (s t)) +
      deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t + deriv ξ t) ^ 2

theorem linearizedDiscrepancy_def (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) :
    linearizedDiscrepancy T s U ξ =
      ∫ t in (0 : ℝ)..T,
        ((deriv s t + deriv (fun x ↦ U x t) (s t)) +
          deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t + deriv ξ t) ^ 2 := rfl

@[simp, grind =]
theorem linearizedDiscrepancy_apply (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) :
    linearizedDiscrepancy T s U ξ =
      ∫ t in (0 : ℝ)..T,
        ((deriv s t + deriv (fun x ↦ U x t) (s t)) +
          deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t + deriv ξ t) ^ 2 := rfl

/-- The linearized discrepancy functional `linearizedDiscrepancy` is nonnegative for `0 ≤ T`. -/
theorem linearizedDiscrepancy_nonneg {T : ℝ} (hT : 0 ≤ T) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ) : 0 ≤ linearizedDiscrepancy T s U ξ := by
  rw [linearizedDiscrepancy_apply]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Any variation `ξ` solving the first-order linearized residual ODE
`ξ'(t) + U_{xx}(s(t), t) ξ(t) + (s'(t) + U_x(s(t), t)) = 0` on `[0, T]` achieves
`linearizedDiscrepancy T s U ξ = 0` (global minimizer of `\eqref{eq:calcvarappr1}`). -/
theorem linearizedDiscrepancy_eq_zero_of_ode {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T,
      deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
        (deriv s t + deriv (fun x ↦ U x t) (s t)) = 0) :
    linearizedDiscrepancy T s U ξ = 0 := by
  rw [linearizedDiscrepancy_apply]
  calc
    ∫ t in (0 : ℝ)..T,
        ((deriv s t + deriv (fun x ↦ U x t) (s t)) +
          deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t + deriv ξ t) ^ 2
      = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT] at ht
          have hlin : (deriv s t + deriv (fun x ↦ U x t) (s t)) +
              deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t + deriv ξ t = 0 := by
            linarith [hode t ht]
          simp [hlin]
    _ = 0 := intervalIntegral.integral_zero

/-- Global optimality of a solution `ξ` of the linearized residual ODE for
`linearizedDiscrepancy` (`\eqref{eq:calcvarappr1}`). -/
theorem isMinOn_linearizedDiscrepancy_of_ode {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T,
      deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
        (deriv s t + deriv (fun x ↦ U x t) (s t)) = 0)
    (ξTil : ℝ → ℝ) :
    linearizedDiscrepancy T s U ξ ≤ linearizedDiscrepancy T s U ξTil := by
  rw [linearizedDiscrepancy_eq_zero_of_ode hT hode]
  exact linearizedDiscrepancy_nonneg hT s U ξTil

private lemma pointwise_perturbation_quad_bound {R₀ A E₁ E₂ B M₁ M₂ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hM₂0 : 0 ≤ M₂)
    (hB : |A| ≤ B) (hE₁ : |E₁| ≤ M₁ * ε ^ 2) (hE₂ : |E₂| ≤ M₂ * ε ^ 2) :
    ((1 - ε) * R₀ + E₁) ^ 2 + (ε * A + E₂) ^ 2 ≤
      (1 - ε) ^ 2 * R₀ ^ 2 + (M₁ * R₀ ^ 2 + (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)) * ε ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg A).trans hB
  have hcross1 : 2 * (1 - ε) * R₀ * E₁ ≤ (1 + R₀ ^ 2) * (M₁ * ε ^ 2) := by
    have h1 : 2 * (1 - ε) * R₀ * E₁ ≤ 2 * |R₀| * |E₁| := by
      have habs : (1 - ε) * R₀ * E₁ ≤ |1 - ε| * |R₀| * |E₁| := by
        rw [← abs_mul, ← abs_mul]
        exact le_abs_self _
      have h1ε : |1 - ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnonneg : 0 ≤ |R₀| * |E₁| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right h1ε hnonneg]
    have h2 : 2 * |R₀| ≤ 1 + R₀ ^ 2 := by
      have hsq : 0 ≤ (|R₀| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs R₀]
    have hmul_ab : 2 * |R₀| * |E₁| ≤ (1 + R₀ ^ 2) * (M₁ * ε ^ 2) :=
      mul_le_mul h2 hE₁ (abs_nonneg E₁) (by positivity)
    linarith
  have hE₁_sq : E₁ ^ 2 ≤ M₁ ^ 2 * ε ^ 2 := by
    have h1 : E₁ ^ 2 ≤ (M₁ * ε ^ 2) ^ 2 := by
      have habs_sq : |E₁| ^ 2 ≤ (M₁ * ε ^ 2) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (abs_nonneg E₁) hE₁
      rwa [sq_abs] at habs_sq
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc
        ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg ε)
        _ = ε ^ 2 := one_mul _
    calc
      E₁ ^ 2 ≤ M₁ ^ 2 * ε ^ 4 := by linarith [show (M₁ * ε ^ 2) ^ 2 = M₁ ^ 2 * ε ^ 4 by ring]
      _ ≤ M₁ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hε4 (sq_nonneg M₁)
  have hterm2 : (ε * A + E₂) ^ 2 ≤ (B + M₂) ^ 2 * ε ^ 2 := by
    have habs : |ε * A + E₂| ≤ (B + M₂) * ε := by
      have hM₂ε : M₂ * ε ≤ M₂ := by nlinarith
      have hBM : (B + M₂ * ε) * ε ≤ (B + M₂) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε0
      calc
        |ε * A + E₂| ≤ |ε * A| + |E₂| := abs_add_le _ _
        _ = ε * |A| + |E₂| := by rw [abs_mul, abs_of_nonneg hε0]
        _ ≤ ε * B + M₂ * ε ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hB hε0) hE₂
        _ = (B + M₂ * ε) * ε := by ring
        _ ≤ (B + M₂) * ε := hBM
    have hsq : |ε * A + E₂| ^ 2 ≤ ((B + M₂) * ε) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) habs
    rw [sq_abs] at hsq
    linarith [show ((B + M₂) * ε) ^ 2 = (B + M₂) ^ 2 * ε ^ 2 by ring]
  calc
    ((1 - ε) * R₀ + E₁) ^ 2 + (ε * A + E₂) ^ 2
      = (1 - ε) ^ 2 * R₀ ^ 2 + 2 * (1 - ε) * R₀ * E₁ + E₁ ^ 2 + (ε * A + E₂) ^ 2 := by ring
    _ ≤ (1 - ε) ^ 2 * R₀ ^ 2 + (1 + R₀ ^ 2) * (M₁ * ε ^ 2) + M₁ ^ 2 * ε ^ 2 +
          (B + M₂) ^ 2 * ε ^ 2 := by linarith
    _ = (1 - ε) ^ 2 * R₀ ^ 2 + (M₁ * R₀ ^ 2 + (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)) * ε ^ 2 := by ring

/-- Quadratic Taylor remainder bound for `D₂(s + ε ξ)` along a solution `ξ` of the linearized
residual ODE `\eqref{eq:EulerLagrAppr1}` (lines 520–523): for every `ε ∈ [0, 1]`,
`stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U ≤`
`(1 - ε) ^ 2 * stefanDiscrepancy1 T s U + C * ε ^ 2` with explicit nonnegative constant
`C = M₁ * stefanDiscrepancy1 T s U + T * (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)`. -/
theorem stefanDiscrepancy2_perturbation_quad_bound {T : ℝ} (hT : 0 ≤ T)
    {s ξ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {B M₁ M₂ : ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T,
      deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
        (deriv s t + deriv (fun x ↦ U x t) (s t)) = 0)
    (hderiv_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ s τ + ε * ξ τ) t = deriv s t + ε * deriv ξ t)
    (hB : ∀ t ∈ Set.Icc 0 T, |deriv (fun x ↦ U x t) (s t) * ξ t| ≤ B)
    (hM₁ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
        ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t| ≤ M₁ * ε ^ 2)
    (hM₂ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |U (s t + ε * ξ t) t - ε * deriv (fun x ↦ U x t) (s t) * ξ t| ≤ M₂ * ε ^ 2)
    (hint_base : IntervalIntegrable (fun t ↦ (stefanResidualOn s U t) ^ 2) volume 0 T)
    (hint_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ (stefanResidualOn (fun τ ↦ s τ + ε * ξ τ) U t) ^ 2 +
          (U (s t + ε * ξ t) t) ^ 2) volume 0 T) :
    let C := M₁ * stefanDiscrepancy1 T s U + T * (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)
    0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U ≤
        (1 - ε) ^ 2 * stefanDiscrepancy1 T s U + C * ε ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hM₁0 : 0 ≤ M₁ := by
    have h1 := hM₁ 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, hT⟩
    simp only [one_pow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hM₂0 : 0 ≤ M₂ := by
    have h2 := hM₂ 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, hT⟩
    simp only [one_pow, mul_one] at h2
    exact (abs_nonneg _).trans h2
  have hD₁0 : 0 ≤ stefanDiscrepancy1 T s U := stefanDiscrepancy1_nonneg hT s U
  have hC0 : 0 ≤ M₁ * stefanDiscrepancy1 T s U + T * (M₁ + M₁ ^ 2 + (B + M₂) ^ 2) := by
    positivity
  refine ⟨hC0, fun ε hε ↦ ?_⟩
  let k := (1 - ε) ^ 2 + M₁ * ε ^ 2
  let c := (M₁ + M₁ ^ 2 + (B + M₂) ^ 2) * ε ^ 2
  have hint_rhs :
      IntervalIntegrable (fun t ↦ k * (stefanResidualOn s U t) ^ 2 + c) volume 0 T :=
    (hint_base.const_mul k).add intervalIntegrable_const
  have hmono :
      stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U ≤
        ∫ t in (0 : ℝ)..T, (k * (stefanResidualOn s U t) ^ 2 + c) := by
    rw [stefanDiscrepancy2_apply]
    refine intervalIntegral.integral_mono_on hT (hint_pert ε hε) hint_rhs fun t ht ↦ ?_
    let R₀ := stefanResidualOn s U t
    let A := deriv (fun x ↦ U x t) (s t) * ξ t
    let E₁ := deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
      ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t
    let E₂ := U (s t + ε * ξ t) t - ε * deriv (fun x ↦ U x t) (s t) * ξ t
    have hres_eq : stefanResidualOn (fun τ ↦ s τ + ε * ξ τ) U t = (1 - ε) * R₀ + E₁ := by
      dsimp only [R₀, E₁]
      rw [stefanResidualOn_apply, stefanResidualOn_apply, hderiv_pert ε hε t ht]
      have hode_t := hode t ht
      calc
        deriv (fun x ↦ U x t) (s t + ε * ξ t) + (deriv s t + ε * deriv ξ t)
          = (1 - ε) * (deriv (fun x ↦ U x t) (s t) + deriv s t) +
              (deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
                ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t) +
              ε * (deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
                (deriv s t + deriv (fun x ↦ U x t) (s t))) := by ring
        _ = (1 - ε) * (deriv (fun x ↦ U x t) (s t) + deriv s t) +
              (deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
                ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t) := by
              rw [hode_t, mul_zero, add_zero]
    have hU_eq : U (s t + ε * ξ t) t = ε * A + E₂ := by
      dsimp only [A, E₂]
      ring
    rw [hres_eq, hU_eq]
    have hpt := pointwise_perturbation_quad_bound (R₀ := R₀) hε.1 hε.2 hM₂0 (hB t ht)
      (hM₁ ε hε t ht) (hM₂ ε hε t ht)
    dsimp only [k, c, R₀]
    linarith
  have heval :
      ∫ t in (0 : ℝ)..T, (k * (stefanResidualOn s U t) ^ 2 + c) =
        (1 - ε) ^ 2 * stefanDiscrepancy1 T s U +
          (M₁ * stefanDiscrepancy1 T s U + T * (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)) * ε ^ 2 := by
    rw [intervalIntegral.integral_add (hint_base.const_mul k) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, ← stefanDiscrepancy1_apply]
    dsimp only [k, c]
    ring
  linarith

/-- Multiplicative discrepancy reduction (eq. 522–524): under the hypotheses of
`stefanDiscrepancy2_perturbation_quad_bound`, if `U(s(t), t) = 0` on `[0, T]` and
`0 < stefanDiscrepancy1 T s U`, then for every contraction rate `γ < 2` there exists
`ε₀ > 0` such that `D₂(s + ε ξ) ≤ (1 - γ * ε) * D₂(s)` for all `ε ∈ (0, ε₀)`. -/
theorem exists_mul_decrease_stefanDiscrepancy2 {T : ℝ} (hT : 0 ≤ T)
    {s ξ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {B M₁ M₂ γ : ℝ}
    (hvanish : ∀ t ∈ Set.Icc 0 T, U (s t) t = 0)
    (hpos : 0 < stefanDiscrepancy1 T s U)
    (hγ2 : γ < 2)
    (hode : ∀ t ∈ Set.Icc 0 T,
      deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
        (deriv s t + deriv (fun x ↦ U x t) (s t)) = 0)
    (hderiv_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ s τ + ε * ξ τ) t = deriv s t + ε * deriv ξ t)
    (hB : ∀ t ∈ Set.Icc 0 T, |deriv (fun x ↦ U x t) (s t) * ξ t| ≤ B)
    (hM₁ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
        ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t| ≤ M₁ * ε ^ 2)
    (hM₂ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |U (s t + ε * ξ t) t - ε * deriv (fun x ↦ U x t) (s t) * ξ t| ≤ M₂ * ε ^ 2)
    (hint_base : IntervalIntegrable (fun t ↦ (stefanResidualOn s U t) ^ 2) volume 0 T)
    (hint_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ (stefanResidualOn (fun τ ↦ s τ + ε * ξ τ) U t) ^ 2 +
          (U (s t + ε * ξ t) t) ^ 2) volume 0 T) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U ≤
        (1 - γ * ε) * stefanDiscrepancy2 T s U := by
  obtain ⟨hC0, hquad⟩ := stefanDiscrepancy2_perturbation_quad_bound hT hode hderiv_pert hB hM₁ hM₂
    hint_base hint_pert
  set D₁ := stefanDiscrepancy1 T s U
  set C := M₁ * D₁ + T * (M₁ + M₁ ^ 2 + (B + M₂) ^ 2)
  have hden_pos : 0 < D₁ + C := by linarith
  have hnum_pos : 0 < (2 - γ) * D₁ := mul_pos (sub_pos.mpr hγ2) hpos
  refine ⟨min 1 ((2 - γ) * D₁ / (D₁ + C)), lt_min zero_lt_one (div_pos hnum_pos hden_pos), ?_⟩
  intro ε hε
  have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_left _ _)).le
  have hε_lt_quot : ε < (2 - γ) * D₁ / (D₁ + C) := hε.2.trans_le (min_le_right _ _)
  have hmul : ε * (D₁ + C) < (2 - γ) * D₁ := (lt_div_iff₀ hden_pos).mp hε_lt_quot
  rw [stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish hT hvanish]
  have hb := hquad ε ⟨hε.1.le, hε_le1⟩
  have hstep : (1 - ε) ^ 2 * D₁ + C * ε ^ 2 ≤ (1 - γ * ε) * D₁ := by
    have hdiff : (1 - γ * ε) * D₁ - ((1 - ε) ^ 2 * D₁ + C * ε ^ 2) =
        ε * ((2 - γ) * D₁ - ε * (D₁ + C)) := by ring
    nlinarith [hε.1]
  exact hb.trans hstep

/-- Strict discrepancy reduction (lines 521–524): under the hypotheses of
`stefanDiscrepancy2_perturbation_quad_bound`, if `U(s(t), t) = 0` on `[0, T]` and
`0 < stefanDiscrepancy1 T s U`, then there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`,
`stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U < stefanDiscrepancy2 T s U`. -/
theorem exists_strict_decrease_stefanDiscrepancy2 {T : ℝ} (hT : 0 ≤ T)
    {s ξ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {B M₁ M₂ : ℝ}
    (hvanish : ∀ t ∈ Set.Icc 0 T, U (s t) t = 0)
    (hpos : 0 < stefanDiscrepancy1 T s U)
    (hode : ∀ t ∈ Set.Icc 0 T,
      deriv ξ t + deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t +
        (deriv s t + deriv (fun x ↦ U x t) (s t)) = 0)
    (hderiv_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ s τ + ε * ξ τ) t = deriv s t + ε * deriv ξ t)
    (hB : ∀ t ∈ Set.Icc 0 T, |deriv (fun x ↦ U x t) (s t) * ξ t| ≤ B)
    (hM₁ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |deriv (fun x ↦ U x t) (s t + ε * ξ t) - deriv (fun x ↦ U x t) (s t) -
        ε * deriv (fun x ↦ deriv (fun z ↦ U z t) x) (s t) * ξ t| ≤ M₁ * ε ^ 2)
    (hM₂ : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      |U (s t + ε * ξ t) t - ε * deriv (fun x ↦ U x t) (s t) * ξ t| ≤ M₂ * ε ^ 2)
    (hint_base : IntervalIntegrable (fun t ↦ (stefanResidualOn s U t) ^ 2) volume 0 T)
    (hint_pert : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ (stefanResidualOn (fun τ ↦ s τ + ε * ξ τ) U t) ^ 2 +
          (U (s t + ε * ξ t) t) ^ 2) volume 0 T) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U < stefanDiscrepancy2 T s U := by
  obtain ⟨ε₀, hε₀, hmul⟩ := exists_mul_decrease_stefanDiscrepancy2 hT hvanish hpos
    one_lt_two hode hderiv_pert hB hM₁ hM₂ hint_base hint_pert
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hD₂_pos : 0 < stefanDiscrepancy2 T s U := by
    rwa [stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish hT hvanish]
  calc
    stefanDiscrepancy2 T (fun t ↦ s t + ε * ξ t) U
      ≤ (1 - 1 * ε) * stefanDiscrepancy2 T s U := hmul ε hε
    _ < 1 * stefanDiscrepancy2 T s U :=
      mul_lt_mul_of_pos_right (by linarith [hε.1]) hD₂_pos
    _ = stefanDiscrepancy2 T s U := one_mul _

end LinearizedImprovement

/-! ### 4. Intended-domain analytical witness -/

section Witness

private lemma hasDerivAt_exactStefanU_space_var (x t : ℝ) :
    HasDerivAt (fun y ↦ exactStefanU y t) (-Real.exp (t - x)) x := by
  have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
    simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
  simpa [exactStefanU_def] using hsub.exp.sub_const (1 : ℝ)

private lemma hasDerivAt_neumannPerturbedU₁_space_var (x t : ℝ) :
    HasDerivAt (fun y ↦ neumannPerturbedU₁ y t)
      (-Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (t - y) - 1) (-Real.exp (t - x)) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    simpa using hsub.exp.sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (Real.exp t * Real.cosh y - 1))
      ((1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
    have hc : HasDerivAt (fun y ↦ Real.exp t * Real.cosh y - 1)
        (Real.exp t * Real.sinh x) x :=
      ((Real.hasDerivAt_cosh x).const_mul (Real.exp t)).sub_const 1
    simpa [mul_assoc] using hc.const_mul (1 / 2 : ℝ)
  exact h1.fun_sub h2

private lemma neumannPerturbed_arg_pos_var (t : ℝ) :
    0 < -Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3) := by
  have ha_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hlt : Real.exp (-t) ^ 2 < Real.exp (-2 * t) + 3 := by
    have hexp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hexp]
    linarith
  have hsqrt : Real.exp (-t) < Real.sqrt (Real.exp (-2 * t) + 3) := by
    rw [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

private lemma deriv_neumannPerturbedS₁_zero : deriv neumannPerturbedS₁ 0 = 1 / 2 := by
  let w : ℝ → ℝ := fun t ↦ -Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)
  have hw_deriv : HasDerivAt w (1 / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) 1 0 := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_neg
      simpa using hneg.exp.fun_neg
    have hrad : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t) + 3) (-2) 0 := by
      have hm : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      simpa using hm.exp.add_const (3 : ℝ)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.exp (-2 * t) + 3)) (-1 / 2) 0 := by
      have hpos : Real.exp (-2 * (0 : ℝ)) + 3 ≠ 0 := by positivity
      have hs := hrad.sqrt hpos
      have hval : Real.sqrt (Real.exp (-2 * (0 : ℝ)) + 3) = 2 := by
        have h4 : Real.exp (-2 * (0 : ℝ)) + 3 = 2 ^ 2 := by
          simp only [mul_zero, Real.exp_zero]
          norm_num
        rw [h4, Real.sqrt_sq (by norm_num)]
      rw [hval] at hs
      convert hs using 1
      norm_num
    convert h1.add hsqrt using 1
    norm_num
  have hw0 : w 0 = 1 := by
    dsimp only [w]
    have h4 : Real.exp (-2 * (0 : ℝ)) + 3 = 2 ^ 2 := by
      simp only [mul_zero, Real.exp_zero]
      norm_num
    rw [h4, Real.sqrt_sq (by norm_num), neg_zero, Real.exp_zero]
    norm_num
  have hlog : HasDerivAt neumannPerturbedS₁ ((1 / 2) / w 0) 0 := by
    change HasDerivAt (fun t ↦ Real.log (w t)) ((1 / 2) / w 0) 0
    exact hw_deriv.log (by rw [hw0]; exact one_ne_zero)
  rw [hw0, div_one] at hlog
  exact hlog.deriv

/-- Concrete intended-domain analytical witness instantiating `stefanDiscrepancy1`,
`stefanDiscrepancy2`, `stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish`, and
`stefanDiscrepancy1_eq_zero_of_ode` on the exact Stefan benchmark `(exactStefanS, exactStefanU)`
(`D₂ = D₁ = 0`), while verifying strict positivity `0 < D₁(s₁) = D₂(s₁)` on the non-Stefan
curved interface `(neumannPerturbedS₁, neumannPerturbedU₁)` over `[0, 1]`. -/
theorem variational_improvement_witness :
    stefanDiscrepancy1 1 exactStefanS exactStefanU = 0 ∧
      stefanDiscrepancy2 1 exactStefanS exactStefanU = 0 ∧
      0 < stefanDiscrepancy1 1 neumannPerturbedS₁ neumannPerturbedU₁ ∧
      stefanDiscrepancy2 1 neumannPerturbedS₁ neumannPerturbedU₁ =
        stefanDiscrepancy1 1 neumannPerturbedS₁ neumannPerturbedU₁ := by
  have hexact_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv exactStefanS t = -deriv (fun x ↦ exactStefanU x t) (exactStefanS t) := by
    intro t _
    have hds : deriv exactStefanS t = 1 := (hasDerivAt_id t).deriv
    have hdu : deriv (fun x ↦ exactStefanU x t) (exactStefanS t) = -1 := by
      rw [(hasDerivAt_exactStefanU_space_var (exactStefanS t) t).deriv]
      simp
    rw [hds, hdu]
    ring
  have hD₁_exact : stefanDiscrepancy1 1 exactStefanS exactStefanU = 0 :=
    stefanDiscrepancy1_eq_zero_of_ode zero_le_one hexact_ode
  have hD₂_exact : stefanDiscrepancy2 1 exactStefanS exactStefanU = 0 := by
    rw [stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish zero_le_one
      (fun t _ ↦ by simp), hD₁_exact]
  have hvanish_pert : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      neumannPerturbedU₁ (neumannPerturbedS₁ t) t = 0 :=
    fun t ht ↦ isFixedBoundaryNeumannSol_neumannPerturbedU₁.1.at_interface ht
  have hD₂_pert : stefanDiscrepancy2 1 neumannPerturbedS₁ neumannPerturbedU₁ =
      stefanDiscrepancy1 1 neumannPerturbedS₁ neumannPerturbedU₁ :=
    stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish zero_le_one hvanish_pert
  have hres_cont :
      ContinuousOn (stefanResidualOn neumannPerturbedS₁ neumannPerturbedU₁) (Set.Icc 0 1) := by
    have hs_cd : ContDiff ℝ 1 neumannPerturbedS₁ := by
      change ContDiff ℝ 1 (fun t : ℝ ↦
        Real.log (-Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)))
      refine ContDiff.log ?_ fun t ↦ (neumannPerturbed_arg_pos_var t).ne'
      refine ContDiff.add (by fun_prop) (ContDiff.sqrt (by fun_prop) fun t ↦ ?_)
      positivity
    have hs'_cont : Continuous (deriv neumannPerturbedS₁) := hs_cd.continuous_deriv le_rfl
    have hux_cont : Continuous
        (fun t ↦ deriv (fun y ↦ neumannPerturbedU₁ y t) (neumannPerturbedS₁ t)) := by
      have heq : (fun t ↦ deriv (fun y ↦ neumannPerturbedU₁ y t) (neumannPerturbedS₁ t)) =
          fun t ↦ -Real.exp (t - neumannPerturbedS₁ t) -
            (1 / 2 : ℝ) * Real.exp t * Real.sinh (neumannPerturbedS₁ t) :=
        funext fun t ↦ (hasDerivAt_neumannPerturbedU₁_space_var (neumannPerturbedS₁ t) t).deriv
      rw [heq]
      have hs_cont : Continuous neumannPerturbedS₁ := hs_cd.continuous
      fun_prop
    exact (hux_cont.add hs'_cont).continuousOn
  have hres_zero_ne : stefanResidualOn neumannPerturbedS₁ neumannPerturbedU₁ 0 ≠ 0 := by
    rw [stefanResidualOn_apply,
      (hasDerivAt_neumannPerturbedU₁_space_var (neumannPerturbedS₁ 0) 0).deriv,
      isStefanBoundary_neumannPerturbedS₁.at_zero, deriv_neumannPerturbedS₁_zero]
    simp only [sub_self, Real.exp_zero, Real.sinh_zero, mul_zero, sub_zero]
    norm_num
  have hD₁_pert_pos : 0 < stefanDiscrepancy1 1 neumannPerturbedS₁ neumannPerturbedU₁ := by
    refine lt_of_le_of_ne (stefanDiscrepancy1_nonneg zero_le_one _ _) ?_
    intro heq
    have hall := (stefanDiscrepancy1_eq_zero_iff zero_lt_one hres_cont).mp heq.symm
    exact hres_zero_ne (hall 0 ⟨le_rfl, zero_le_one⟩)
  exact ⟨hD₁_exact, hD₂_exact, hD₁_pert_pos, hD₂_pert⟩

end Witness

end Papers.arxiv_2202_06418
