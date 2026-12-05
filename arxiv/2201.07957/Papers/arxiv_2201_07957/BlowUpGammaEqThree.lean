module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.DensityLowerBounds
public import Papers.arxiv_2201_07957.RiccatiBlowUpCriteria

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Finite-Time Singularity Formation for `γ = 3`

Establishes finite-time breakdown of classical `C¹` solutions to the 1D isentropic compressible
Euler equations with time-dependent damping for the critical polytropic exponent `γ = 3` and
arbitrary damping exponent `λ ∈ ℝ`. Combines the uniform `L∞` velocity bound, the time-dependent
positive density lower bound, and the linearly perturbed Riccati blow-up criterion along
characteristics to prove both the sharper `φ⁻¹`-scaled singularity formation theorem under
one-sided initial data and the exact literal `γ = 3` blow-up theorem under `C¹`-bounded initial
data (yielding strict finite lifespan `T < t₀`), together with the gradient blow-up bridge and
explicit `C¹` non-vacuity witnesses. All proofs use standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.powBound3`, `phiBar3`, `a1Bound3`, `a0Bound3`, `paperMtilde3`,
  `literalMtilde3`: Explicit non-decreasing coefficient bounds and blow-up thresholds for `γ = 3`.
- `Papers.arxiv_2201_07957.thm9_1_core`: Core characteristic Riccati blow-up engine yielding
  `T < t₀` for arbitrary `λ ∈ ℝ`.
- `Papers.arxiv_2201_07957.thm9_1_oneSided`: Sharper `φ⁻¹(x₀, 0)`-scaled singularity formation
  theorem under `InitOneSided`.
- `Papers.arxiv_2201_07957.thm9_1_literal_forces_one_lt_phi`, `thm9_1_explicit`, `thm9_1`,
  `thm9_1_no_global_solution`: Exact literal `γ = 3` blow-up theorem under `InitBound110` and
  nonexistence of global `C¹` solutions.
- `Papers.arxiv_2201_07957.thm9_1_grad_blowup_of_riccati_atBot`: Gradient blow-up
  `|u_x| + |τ_x| → +∞` from divergence of `riccatiY1` or `riccatiQ1` to `-∞`.
- `Papers.arxiv_2201_07957.thm9_1_oneSided_hypotheses_inhabited`,
  `thm9_1_literal_hypotheses_inhabited`: Explicit `C¹` initial-data witnesses inhabiting the
  blow-up hypotheses.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorem 2.6
  (`\ref{thm9.1}`, eqs. `\eqref{1.200}`, `\eqref{9.14}`–`\eqref{9.15}`); Section 3.3 Step 4
  (`\eqref{9.9}`–`\eqref{9.12}`).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter
open scoped Topology

/-! ### Section 1: Monotone coefficient bounds and blow-up thresholds for `γ = 3` -/

/-- Monotone envelope `max ((1 + t₀)^(-λ)) 1` bounding `(1 + t)^(-λ)` on `[0, t₀]`. -/
noncomputable def powBound3 (lam t₀ : ℝ) : ℝ :=
  max ((1 + t₀) ^ (-lam)) 1

theorem powBound3_def (lam : ℝ) :
    powBound3 lam = fun t₀ ↦ max ((1 + t₀) ^ (-lam)) 1 := by rfl

@[simp]
theorem powBound3_apply (lam t₀ : ℝ) :
    powBound3 lam t₀ = max ((1 + t₀) ^ (-lam)) 1 := by rfl

theorem one_le_powBound3 (lam t₀ : ℝ) : 1 ≤ powBound3 lam t₀ :=
  le_max_right _ _

theorem powBound3_pos (lam t₀ : ℝ) : 0 < powBound3 lam t₀ :=
  lt_of_lt_of_le one_pos (one_le_powBound3 lam t₀)

/-- `t₀ ↦ powBound3 lam t₀` is non-decreasing on `[0, ∞)` for every `λ ∈ ℝ`. -/
theorem monotoneOn_powBound3 (lam : ℝ) : MonotoneOn (powBound3 lam) (Ici 0) := by
  intro s hs t ht hst
  rw [powBound3_apply, powBound3_apply]
  rcases le_or_gt 0 lam with hlam | hlam
  · have h1 : (1 + s) ^ (-lam) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mem_Ici.mp hs]) (by linarith)
    rw [max_eq_right h1]
    exact le_max_right _ _
  · have h1 : (1 + s) ^ (-lam) ≤ (1 + t) ^ (-lam) :=
      Real.rpow_le_rpow (by linarith [mem_Ici.mp hs]) (by linarith) (by linarith)
    exact max_le_max h1 le_rfl

/-- Pointwise bound `(1 + t)^(-λ) ≤ powBound3 lam t₀` on `[0, t₀]`. -/
theorem rpow_neg_le_powBound3 {lam t₀ t : ℝ} (ht : t ∈ Icc 0 t₀) :
    (1 + t) ^ (-lam) ≤ powBound3 lam t₀ :=
  (le_max_left _ _).trans (monotoneOn_powBound3 lam ht.1 (ht.1.trans ht.2) ht.2)

/-- Pointwise bound `(1 + t)^(-2λ) ≤ (powBound3 lam t₀)²` on `[0, t₀]`. -/
theorem rpow_neg_two_mul_le_powBound3_sq {lam t₀ t : ℝ} (ht : t ∈ Icc 0 t₀) :
    (1 + t) ^ (-2 * lam) ≤ (powBound3 lam t₀) ^ 2 := by
  have h1t : 0 ≤ 1 + t := by linarith [ht.1]
  rw [show -2 * lam = (-lam) * 2 by ring, Real.rpow_mul h1t, Real.rpow_two]
  exact pow_le_pow_left₀ (Real.rpow_nonneg h1t _) (rpow_neg_le_powBound3 ht) 2

/-- Pointwise bound `(1 + t)^(λ - 1) / (1 + t)^(2λ) ≤ powBound3 lam t₀` on `[0, t₀]`. -/
theorem rpow_sub_one_div_rpow_two_mul_le_powBound3 {lam t₀ t : ℝ} (ht : t ∈ Icc 0 t₀) :
    (1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam) ≤ powBound3 lam t₀ := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hge1 : 1 ≤ 1 + t := by linarith [ht.1]
  have hrew : (1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam) = (1 + t) ^ (-lam) / (1 + t) := by
    rw [← Real.rpow_sub h1t, show lam - 1 - 2 * lam = -lam - 1 by ring, Real.rpow_sub h1t,
      Real.rpow_one]
  rw [hrew]
  exact (div_le_self (Real.rpow_nonneg h1t.le _) hge1).trans (rpow_neg_le_powBound3 ht)

/-- For `C₀ > 0` and `Mhat ≥ 0`, `t ↦ densityBoundEq3 lam C₀ Mhat t` is antitone on `[0, ∞)`. -/
theorem antitoneOn_densityBoundEq3 {lam C₀ Mhat : ℝ} (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    AntitoneOn (densityBoundEq3 lam C₀ Mhat) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  rw [densityBoundEq3_apply, densityBoundEq3_apply]
  split_ifs with hlam
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_pos.mpr hC₀).le
    nlinarith
  · push Not at hlam
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_pos.mpr hC₀).le
    have hpow : (1 + s) ^ (1 - lam) ≤ (1 + t) ^ (1 - lam) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hexp_le :
        Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam)) ≤
          Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by linarith))
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
    have hmul :
        Mhat * s * Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam)) ≤
          Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hst hMhat) hexp_le
        (Real.exp_pos _).le (mul_nonneg hMhat ht0)
    linarith

/-- Monotone envelope `φ̄(t₀) ≥ 1` bounding `max (φ, φ⁻¹)` on `[0, t₀]` for `γ = 3`. -/
noncomputable def phiBar3 (K lam C₀ Mhat t₀ : ℝ) : ℝ :=
  max (max (repairedM0 K 3 C₀) 1) (Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t₀)⁻¹

theorem phiBar3_def (K lam C₀ Mhat : ℝ) :
    phiBar3 K lam C₀ Mhat = fun t₀ ↦
      max (max (repairedM0 K 3 C₀) 1) (Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t₀)⁻¹ := by
  rfl

@[simp]
theorem phiBar3_apply (K lam C₀ Mhat t₀ : ℝ) :
    phiBar3 K lam C₀ Mhat t₀ =
      max (max (repairedM0 K 3 C₀) 1) (Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t₀)⁻¹ := by
  rfl

theorem one_le_phiBar3 (K lam C₀ Mhat t₀ : ℝ) : 1 ≤ phiBar3 K lam C₀ Mhat t₀ :=
  (le_max_right (repairedM0 K 3 C₀) 1).trans (le_max_left _ _)

theorem log_phiBar3_nonneg (K lam C₀ Mhat t₀ : ℝ) :
    0 ≤ Real.log (phiBar3 K lam C₀ Mhat t₀) :=
  Real.log_nonneg (one_le_phiBar3 K lam C₀ Mhat t₀)

/-- `t₀ ↦ phiBar3 K lam C₀ Mhat t₀` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_phiBar3 {K lam C₀ Mhat : ℝ}
    (hK : 0 < K) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    MonotoneOn (phiBar3 K lam C₀ Mhat) (Ici 0) := by
  intro s hs t ht hst
  rw [phiBar3_apply, phiBar3_apply]
  have hsq : 0 < Real.sqrt (3 * K) := Real.sqrt_pos.mpr (by linarith)
  have hdt : 0 < Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t :=
    mul_pos hsq (densityBoundEq3_pos hC₀)
  have hle : Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t ≤
      Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat s :=
    mul_le_mul_of_nonneg_left (antitoneOn_densityBoundEq3 hC₀ hMhat hs ht hst) hsq.le
  exact max_le_max le_rfl (inv_anti₀ hdt hle)

/-- Uniform logarithmic bound `|ln φ(τ)| ≤ ln (phiBar3 ... t₀)` for `t ∈ [0, t₀]`. -/
theorem abs_log_phiFun_le_log_phiBar3 {K lam C₀ Mhat t₀ t τ_val : ℝ}
    (hK : 0 < K) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) (ht : t ∈ Icc 0 t₀) (hτ : 0 < τ_val)
    (hρ : densityBoundEq3 lam C₀ Mhat t ≤ τ_val⁻¹)
    (hφ : phiFun K 3 τ_val ≤ repairedM0 K 3 C₀) :
    |Real.log (phiFun K 3 τ_val)| ≤ Real.log (phiBar3 K lam C₀ Mhat t₀) := by
  have hφ_pos : 0 < phiFun K 3 τ_val := phiFun_pos hK (by norm_num) hτ
  have hP_pos : 0 < phiBar3 K lam C₀ Mhat t₀ :=
    lt_of_lt_of_le one_pos (one_le_phiBar3 K lam C₀ Mhat t₀)
  rw [abs_le]
  constructor
  · have hsq : 0 < Real.sqrt (3 * K) := Real.sqrt_pos.mpr (by linarith)
    have hdt : 0 < Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t₀ :=
      mul_pos hsq (densityBoundEq3_pos hC₀)
    have hdens_le : densityBoundEq3 lam C₀ Mhat t₀ ≤ τ_val⁻¹ :=
      (antitoneOn_densityBoundEq3 hC₀ hMhat ht.1 (ht.1.trans ht.2) ht.2).trans hρ
    have hφ_ge : Real.sqrt (3 * K) * densityBoundEq3 lam C₀ Mhat t₀ ≤ phiFun K 3 τ_val := by
      rw [phiFun_gamma_three]
      exact mul_le_mul_of_nonneg_left hdens_le hsq.le
    have hinv_le : (phiFun K 3 τ_val)⁻¹ ≤ phiBar3 K lam C₀ Mhat t₀ :=
      (inv_anti₀ hdt hφ_ge).trans (le_max_right _ _)
    have hP_inv_le : (phiBar3 K lam C₀ Mhat t₀)⁻¹ ≤ phiFun K 3 τ_val := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hφ_pos) hinv_le
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hP_pos) hP_inv_le
  · exact Real.log_le_log hφ_pos (hφ.trans ((le_max_left _ _).trans (le_max_left _ _)))

/-- Uniform upper bound on `|riccati3A1 α lam φ t|` for `t ∈ [0, t₀]`. -/
noncomputable def a1Bound3 (K α lam C₀ Mhat t₀ : ℝ) : ℝ :=
  (α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀)) / 2) * powBound3 lam t₀

theorem a1Bound3_def (K α lam C₀ Mhat : ℝ) :
    a1Bound3 K α lam C₀ Mhat = fun t₀ ↦
      (α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀)) / 2) * powBound3 lam t₀ := by rfl

@[simp]
theorem a1Bound3_apply (K α lam C₀ Mhat t₀ : ℝ) :
    a1Bound3 K α lam C₀ Mhat t₀ =
      (α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀)) / 2) * powBound3 lam t₀ := by rfl

theorem a1Bound3_nonneg {K α lam C₀ Mhat t₀ : ℝ} (hα : 0 ≤ α) :
    0 ≤ a1Bound3 K α lam C₀ Mhat t₀ := by
  rw [a1Bound3_apply]
  have hlog := log_phiBar3_nonneg K lam C₀ Mhat t₀
  exact mul_nonneg (div_nonneg (mul_nonneg hα (by linarith)) two_pos.le)
    (powBound3_pos lam t₀).le

theorem monotoneOn_a1Bound3 {K α lam C₀ Mhat : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    MonotoneOn (a1Bound3 K α lam C₀ Mhat) (Ici 0) := by
  intro s hs t ht hst
  rw [a1Bound3_apply, a1Bound3_apply]
  have hphi_le : phiBar3 K lam C₀ Mhat s ≤ phiBar3 K lam C₀ Mhat t :=
    monotoneOn_phiBar3 hK hC₀ hMhat hs ht hst
  have hlog_le : Real.log (phiBar3 K lam C₀ Mhat s) ≤ Real.log (phiBar3 K lam C₀ Mhat t) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (one_le_phiBar3 K lam C₀ Mhat s)) hphi_le
  have hcoeff_le :
      α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat s)) / 2 ≤
        α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t)) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα) two_pos.le
  exact mul_le_mul hcoeff_le (monotoneOn_powBound3 lam hs ht hst) (powBound3_pos lam s).le
    (div_nonneg (mul_nonneg hα (by linarith [log_phiBar3_nonneg K lam C₀ Mhat t])) two_pos.le)

/-- Pointwise bound `|riccati3A1 α lam φ t| ≤ a1Bound3 K α lam C₀ Mhat t₀` on `[0, t₀]`. -/
theorem abs_riccati3A1_le {K α lam C₀ Mhat t₀ φ t : ℝ}
    (hα : 0 ≤ α) (ht : t ∈ Icc 0 t₀)
    (hlog : |Real.log φ| ≤ Real.log (phiBar3 K lam C₀ Mhat t₀)) :
    |riccati3A1 α lam φ t| ≤ a1Bound3 K α lam C₀ Mhat t₀ := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hL : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t lam
  rw [riccati3A1_apply, a1Bound3_apply]
  have hrew : α * (1 + 2 * Real.log φ) / (2 * (1 + t) ^ lam) =
      (α * (1 + 2 * Real.log φ) / 2) * (1 + t) ^ (-lam) := by
    rw [Real.rpow_neg h1t.le]
    field_simp [hL.ne']
  rw [hrew, abs_mul, abs_div, abs_mul, abs_of_nonneg hα,
    abs_of_pos (a := (2 : ℝ)) two_pos, abs_of_pos (Real.rpow_pos_of_pos h1t (-lam))]
  have habs_lin : |1 + 2 * Real.log φ| ≤ 1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀) := by
    calc |1 + 2 * Real.log φ|
        ≤ |(1 : ℝ)| + |2 * Real.log φ| := abs_add_le _ _
      _ = 1 + 2 * |Real.log φ| := by rw [abs_one, abs_mul, abs_of_pos two_pos]
      _ ≤ 1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀) := by linarith
  have hcoeff : α * |1 + 2 * Real.log φ| / 2 ≤
      α * (1 + 2 * Real.log (phiBar3 K lam C₀ Mhat t₀)) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_lin hα) two_pos.le
  exact mul_le_mul hcoeff (rpow_neg_le_powBound3 ht) (Real.rpow_nonneg h1t.le _)
    (div_nonneg (mul_nonneg hα (by linarith [log_phiBar3_nonneg K lam C₀ Mhat t₀])) two_pos.le)

/-- Uniform upper bound on `|riccati3A0 K α lam φ t|` for `t ∈ [0, t₀]`. -/
noncomputable def a0Bound3 (K α lam C₀ Mhat t₀ : ℝ) : ℝ :=
  (α * Real.log (phiBar3 K lam C₀ Mhat t₀) *
      (2 * |lam| * powBound3 lam t₀ +
        α * (1 + Real.log (phiBar3 K lam C₀ Mhat t₀)) * (powBound3 lam t₀) ^ 2)) /
    (4 * kC K 3)

theorem a0Bound3_def (K α lam C₀ Mhat : ℝ) :
    a0Bound3 K α lam C₀ Mhat = fun t₀ ↦
      (α * Real.log (phiBar3 K lam C₀ Mhat t₀) *
          (2 * |lam| * powBound3 lam t₀ +
            α * (1 + Real.log (phiBar3 K lam C₀ Mhat t₀)) * (powBound3 lam t₀) ^ 2)) /
        (4 * kC K 3) := by rfl

@[simp]
theorem a0Bound3_apply (K α lam C₀ Mhat t₀ : ℝ) :
    a0Bound3 K α lam C₀ Mhat t₀ =
      (α * Real.log (phiBar3 K lam C₀ Mhat t₀) *
          (2 * |lam| * powBound3 lam t₀ +
            α * (1 + Real.log (phiBar3 K lam C₀ Mhat t₀)) * (powBound3 lam t₀) ^ 2)) /
        (4 * kC K 3) := by rfl

theorem a0Bound3_nonneg {K α lam C₀ Mhat t₀ : ℝ} (hK : 0 < K) (hα : 0 ≤ α) :
    0 ≤ a0Bound3 K α lam C₀ Mhat t₀ := by
  rw [a0Bound3_apply]
  have hlog := log_phiBar3_nonneg K lam C₀ Mhat t₀
  have hp := (powBound3_pos lam t₀).le
  have hkc := (kC_pos hK (by norm_num : (1 : ℝ) < 3)).le
  exact div_nonneg (mul_nonneg (mul_nonneg hα hlog)
    (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (abs_nonneg lam)) hp)
      (mul_nonneg (mul_nonneg hα (by linarith)) (sq_nonneg _)))) (by linarith)

theorem monotoneOn_a0Bound3 {K α lam C₀ Mhat : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    MonotoneOn (a0Bound3 K α lam C₀ Mhat) (Ici 0) := by
  intro s hs t ht hst
  rw [a0Bound3_apply, a0Bound3_apply]
  have hlogs := log_phiBar3_nonneg K lam C₀ Mhat s
  have hlogt := log_phiBar3_nonneg K lam C₀ Mhat t
  have hlog_le : Real.log (phiBar3 K lam C₀ Mhat s) ≤ Real.log (phiBar3 K lam C₀ Mhat t) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (one_le_phiBar3 K lam C₀ Mhat s))
      (monotoneOn_phiBar3 hK hC₀ hMhat hs ht hst)
  have hpow_le : powBound3 lam s ≤ powBound3 lam t := monotoneOn_powBound3 lam hs ht hst
  have hps := (powBound3_pos lam s).le
  have hpt := (powBound3_pos lam t).le
  have hterm1 : 2 * |lam| * powBound3 lam s ≤ 2 * |lam| * powBound3 lam t :=
    mul_le_mul_of_nonneg_left hpow_le (mul_nonneg two_pos.le (abs_nonneg lam))
  have hterm2 :
      α * (1 + Real.log (phiBar3 K lam C₀ Mhat s)) * (powBound3 lam s) ^ 2 ≤
        α * (1 + Real.log (phiBar3 K lam C₀ Mhat t)) * (powBound3 lam t) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hα)
      (pow_le_pow_left₀ hps hpow_le 2) (sq_nonneg _) (mul_nonneg hα (by linarith))
  have hsum_nn :
      0 ≤ 2 * |lam| * powBound3 lam s +
        α * (1 + Real.log (phiBar3 K lam C₀ Mhat s)) * (powBound3 lam s) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (abs_nonneg lam)) hps)
      (mul_nonneg (mul_nonneg hα (by linarith)) (sq_nonneg _))
  refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num) (kC_pos hK (by norm_num))).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hα) (add_le_add hterm1 hterm2)
    hsum_nn (mul_nonneg hα hlogt)

/-- Pointwise bound `|riccati3A0 K α lam φ t| ≤ a0Bound3 K α lam C₀ Mhat t₀` on `[0, t₀]`. -/
theorem abs_riccati3A0_le {K α lam C₀ Mhat t₀ φ t : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (ht : t ∈ Icc 0 t₀)
    (hlog : |Real.log φ| ≤ Real.log (phiBar3 K lam C₀ Mhat t₀)) :
    |riccati3A0 K α lam φ t| ≤ a0Bound3 K α lam C₀ Mhat t₀ := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  have h2L : 0 < (1 + t) ^ (2 * lam) := Real.rpow_pos_of_pos h1t _
  have hlogP := log_phiBar3_nonneg K lam C₀ Mhat t₀
  rw [riccati3A0_apply, a0Bound3_apply]
  have hrew :
      α * Real.log φ * (2 * lam * (1 + t) ^ (lam - 1) - α * (1 + Real.log φ)) /
          (4 * kC K 3 * (1 + t) ^ (2 * lam)) =
        (α * Real.log φ *
          (2 * lam * ((1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam)) -
            α * (1 + Real.log φ) * (1 + t) ^ (-2 * lam))) / (4 * kC K 3) := by
    rw [show -2 * lam = -(2 * lam) by ring, Real.rpow_neg h1t.le]
    field_simp [hkc.ne', h2L.ne']
  rw [hrew, abs_div, abs_of_pos (mul_pos (by norm_num) hkc), abs_mul, abs_mul, abs_of_nonneg hα]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num) hkc).le
  have hinner :
      |2 * lam * ((1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam)) -
          α * (1 + Real.log φ) * (1 + t) ^ (-2 * lam)| ≤
        2 * |lam| * powBound3 lam t₀ +
          α * (1 + Real.log (phiBar3 K lam C₀ Mhat t₀)) * (powBound3 lam t₀) ^ 2 := by
    have hq_pos : 0 < (1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam) :=
      div_pos (Real.rpow_pos_of_pos h1t _) h2L
    have hneg2_pos : 0 < (1 + t) ^ (-2 * lam) := Real.rpow_pos_of_pos h1t _
    have h1 : |2 * lam * ((1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam))| ≤
        2 * |lam| * powBound3 lam t₀ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hq_pos]
      exact mul_le_mul_of_nonneg_left (rpow_sub_one_div_rpow_two_mul_le_powBound3 ht)
        (mul_nonneg two_pos.le (abs_nonneg lam))
    have h1log : |1 + Real.log φ| ≤ 1 + Real.log (phiBar3 K lam C₀ Mhat t₀) := by
      calc |1 + Real.log φ| ≤ |(1 : ℝ)| + |Real.log φ| := abs_add_le _ _
        _ = 1 + |Real.log φ| := by rw [abs_one]
        _ ≤ 1 + Real.log (phiBar3 K lam C₀ Mhat t₀) := by linarith
    have h2 : |α * (1 + Real.log φ) * (1 + t) ^ (-2 * lam)| ≤
        α * (1 + Real.log (phiBar3 K lam C₀ Mhat t₀)) * (powBound3 lam t₀) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_pos hneg2_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1log hα)
        (rpow_neg_two_mul_le_powBound3_sq ht) hneg2_pos.le (mul_nonneg hα (by linarith))
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hα) hinner (abs_nonneg _)
    (mul_nonneg hα hlogP)

/-- Explicit Riccati blow-up threshold `M̃_paper(t₀)` for `γ = 3`. -/
noncomputable def paperMtilde3 (K α lam C₀ Mhat t₀ : ℝ) : ℝ :=
  4 * Real.sqrt
    (((a1Bound3 K α lam C₀ Mhat t₀) ^ 2 / kC K 3 + a0Bound3 K α lam C₀ Mhat t₀) /
      (3 * kC K 3 / 4))

theorem paperMtilde3_def (K α lam C₀ Mhat : ℝ) :
    paperMtilde3 K α lam C₀ Mhat = fun t₀ ↦
      4 * Real.sqrt
        (((a1Bound3 K α lam C₀ Mhat t₀) ^ 2 / kC K 3 + a0Bound3 K α lam C₀ Mhat t₀) /
          (3 * kC K 3 / 4)) := by rfl

@[simp]
theorem paperMtilde3_apply (K α lam C₀ Mhat t₀ : ℝ) :
    paperMtilde3 K α lam C₀ Mhat t₀ =
      4 * Real.sqrt
        (((a1Bound3 K α lam C₀ Mhat t₀) ^ 2 / kC K 3 + a0Bound3 K α lam C₀ Mhat t₀) /
          (3 * kC K 3 / 4)) := by rfl

theorem paperMtilde3_nonneg (K α lam C₀ Mhat t₀ : ℝ) :
    0 ≤ paperMtilde3 K α lam C₀ Mhat t₀ :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- In the undamped case `α = 0`, `paperMtilde3` vanishes identically. -/
theorem paperMtilde3_alpha_zero (K lam C₀ Mhat t₀ : ℝ) :
    paperMtilde3 K 0 lam C₀ Mhat t₀ = 0 := by
  simp [paperMtilde3_apply, a1Bound3_apply, a0Bound3_apply]

/-- `t₀ ↦ paperMtilde3 K α lam C₀ Mhat t₀` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_paperMtilde3 {K α lam C₀ Mhat : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    MonotoneOn (paperMtilde3 K α lam C₀ Mhat) (Ici 0) := by
  intro s hs t ht hst
  rw [paperMtilde3_apply, paperMtilde3_apply]
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  have ha1 : a1Bound3 K α lam C₀ Mhat s ≤ a1Bound3 K α lam C₀ Mhat t :=
    monotoneOn_a1Bound3 hK hα hC₀ hMhat hs ht hst
  have ha0 : a0Bound3 K α lam C₀ Mhat s ≤ a0Bound3 K α lam C₀ Mhat t :=
    monotoneOn_a0Bound3 hK hα hC₀ hMhat hs ht hst
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact add_le_add
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (a1Bound3_nonneg hα) ha1 2) hkc.le) ha0

/-- Threshold `M̃(t₀) = max (paperMtilde3 ... t₀) (C₀ (1 + K_c))` used in literal Theorem 2.6
(`\ref{thm9.1}`). -/
noncomputable def literalMtilde3 (K α lam C₀ Mhat t₀ : ℝ) : ℝ :=
  max (paperMtilde3 K α lam C₀ Mhat t₀) (C₀ * (1 + kC K 3))

theorem literalMtilde3_def (K α lam C₀ Mhat : ℝ) :
    literalMtilde3 K α lam C₀ Mhat = fun t₀ ↦
      max (paperMtilde3 K α lam C₀ Mhat t₀) (C₀ * (1 + kC K 3)) := by rfl

@[simp]
theorem literalMtilde3_apply (K α lam C₀ Mhat t₀ : ℝ) :
    literalMtilde3 K α lam C₀ Mhat t₀ =
      max (paperMtilde3 K α lam C₀ Mhat t₀) (C₀ * (1 + kC K 3)) := by rfl

/-- `t₀ ↦ literalMtilde3 K α lam C₀ Mhat t₀` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_literalMtilde3 {K α lam C₀ Mhat : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 ≤ Mhat) :
    MonotoneOn (literalMtilde3 K α lam C₀ Mhat) (Ici 0) := fun _ hs _ ht hst ↦
  max_le_max (monotoneOn_paperMtilde3 hK hα hC₀ hMhat hs ht hst) le_rfl

/-! ### Section 2: Core characteristic Riccati blow-up engine for `γ = 3` -/

/-- Shared characteristic Riccati blow-up contradiction for a scalar `Y` satisfying the `γ = 3`
Riccati equation `Y' = -a₂ Y² - a₁(φ, t) Y + a₀(φ, t)` along a curve `γ_c` on `[0, t₀]`. -/
private lemma riccati3_char_contradiction {K α lam T C₀ Mhat t₀ : ℝ}
    {τ₀ u₀ γ_c Y : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 < Mhat) (ht₀ : 0 < t₀) (hT : t₀ < T)
    (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hρ : ∀ x, ∀ t ∈ Ico 0 T, densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹)
    (hY_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt Y
      (-riccati3A2 K * (Y t) ^ 2 -
        riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t +
        riccati3A0 K α lam (phiFun K 3 (τ (γ_c t, t))) t) (Icc 0 t₀) t)
    (hY₀ : Y 0 < -max (2 / (kC K 3 * t₀)) (paperMtilde3 K α lam C₀ Mhat t₀)) : False := by
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  have hφ_le := (lem1_1_uniform_bound hK (by norm_num) hα h hinit le_rfl).2
  have hY_cont : ContinuousOn Y (Icc 0 t₀) := fun t ht ↦ (hY_deriv t ht).continuousWithinAt
  have hineq : ∀ t ∈ Ioo 0 t₀,
      -riccati3A2 K * (Y t) ^ 2 -
          riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t +
          riccati3A0 K α lam (phiFun K 3 (τ (γ_c t, t))) t ≤
        -kC K 3 * (Y t) ^ 2 + a1Bound3 K α lam C₀ Mhat t₀ * |Y t| +
          a0Bound3 K α lam C₀ Mhat t₀ := by
    intro t ht
    have ht_icc : t ∈ Icc 0 t₀ := Ioo_subset_Icc_self ht
    have ht_ico : t ∈ Ico 0 T := ⟨ht_icc.1, lt_of_le_of_lt ht_icc.2 hT⟩
    have hlog : |Real.log (phiFun K 3 (τ (γ_c t, t)))| ≤ Real.log (phiBar3 K lam C₀ Mhat t₀) :=
      abs_log_phiFun_le_log_phiBar3 hK hC₀ hMhat.le ht_icc (h.pos_τ _ _ ht_ico)
        (hρ _ _ ht_ico) (hφ_le _ _ ht_ico).2.2
    have ha1 := abs_riccati3A1_le hα ht_icc hlog
    have ha0 := abs_riccati3A0_le hK hα ht_icc hlog
    have hlin : -riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t ≤
        a1Bound3 K α lam C₀ Mhat t₀ * |Y t| := by
      calc -riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t
          = -(riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t) := by ring
        _ ≤ |riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t * Y t| := neg_le_abs _
        _ = |riccati3A1 α lam (phiFun K 3 (τ (γ_c t, t))) t| * |Y t| := abs_mul _ _
        _ ≤ a1Bound3 K α lam C₀ Mhat t₀ * |Y t| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have hsrc : riccati3A0 K α lam (phiFun K 3 (τ (γ_c t, t))) t ≤
        a0Bound3 K α lam C₀ Mhat t₀ := (le_abs_self _).trans ha0
    rw [riccati3A2_apply]
    linarith
  exact riccati_linear_blowup_contradiction ht₀ hkc (a1Bound3_nonneg hα) (a0Bound3_nonneg hK hα)
    hY_cont hY_deriv hineq (by simpa only [paperMtilde3_apply] using hY₀)

/-- Core blow-up engine for `γ = 3` and arbitrary `λ ∈ ℝ`: if the density lower bound
`densityBoundEq3` holds on `[0, T)` and either `riccatiY1` or `riccatiQ1` is strictly below
`-max (2 / (K_c t₀)) (paperMtilde3 ... t₀)` at some `(x₀, 0)`, then `T < t₀`. -/
theorem thm9_1_core {K α lam T C₀ Mhat t₀ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hMhat : 0 < Mhat) (ht₀ : 0 < t₀)
    (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hρ : ∀ x, ∀ t ∈ Ico 0 T, densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹)
    (hdata : ∃ x₀,
      riccatiY1 K α lam τ u x₀ 0 <
        -max (2 / (kC K 3 * t₀)) (paperMtilde3 K α lam C₀ Mhat t₀) ∨
      riccatiQ1 K α lam τ u x₀ 0 <
        -max (2 / (kC K 3 * t₀)) (paperMtilde3 K α lam C₀ Mhat t₀)) :
    T < t₀ := by
  by_contra hT; push Not at hT
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  have hshrink : ∀ y₀ : ℝ,
      y₀ < -max (2 / (kC K 3 * t₀)) (paperMtilde3 K α lam C₀ Mhat t₀) →
      ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < t₀ ∧
        y₀ < -max (2 / (kC K 3 * t₁)) (paperMtilde3 K α lam C₀ Mhat t₁) := by
    intro y₀ hy₀
    have hy_div : y₀ < -(2 / (kC K 3 * t₀)) := lt_of_lt_of_le hy₀ (neg_le_neg (le_max_left _ _))
    have hy_M : y₀ < -paperMtilde3 K α lam C₀ Mhat t₀ :=
      lt_of_lt_of_le hy₀ (neg_le_neg (le_max_right _ _))
    have hy_neg : y₀ < 0 := lt_trans hy_div (neg_lt_zero.mpr (div_pos two_pos (mul_pos hkc ht₀)))
    set t_star : ℝ := -2 / (kC K 3 * y₀)
    have ht_star_pos : 0 < t_star :=
      div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hkc hy_neg)
    have ht_star_lt : t_star < t₀ := by
      have h1 : 2 / (kC K 3 * t₀) < -y₀ := by linarith
      have h2 := (div_lt_iff₀ (mul_pos hkc ht₀)).mp h1
      dsimp only [t_star]
      rw [div_lt_iff_of_neg (mul_neg_of_pos_of_neg hkc hy_neg)]
      linarith
    set t₁ : ℝ := (t_star + t₀) / 2
    have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
    have ht₁_lt : t₁ < t₀ := by dsimp only [t₁]; linarith
    have ht_star_lt_t₁ : t_star < t₁ := by dsimp only [t₁]; linarith
    refine ⟨t₁, ht₁_pos, ht₁_lt, ?_⟩
    rw [lt_neg, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ (mul_pos hkc ht₁_pos)]
      have hmul := mul_lt_mul_of_pos_left ht_star_lt_t₁ (mul_pos hkc (neg_pos.mpr hy_neg))
      have heq : kC K 3 * (-y₀) * t_star = 2 := by
        dsimp only [t_star]; field_simp [hkc.ne', hy_neg.ne]
      linarith
    · have hmono := monotoneOn_paperMtilde3 (lam := lam) hK hα hC₀ hMhat.le
        ht₁_pos.le ht₀.le ht₁_lt.le
      linarith
  obtain ⟨x₀, hY₀ | hQ₀⟩ := hdata
  · obtain ⟨t₁, ht₁_pos, ht₁_lt, hY₀'⟩ := hshrink _ hY₀
    have ht₁_lt_T : t₁ < T := lt_of_lt_of_le ht₁_lt hT
    have ht₁_ico : t₁ ∈ Ico 0 T := ⟨ht₁_pos.le, ht₁_lt_T⟩
    obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ :=
      h.exists_fwd_char hK (by norm_num) ht₁_ico (left_mem_Icc.mpr ht₁_pos.le)
    exact riccati3_char_contradiction hK hα hC₀ hMhat ht₁_pos ht₁_lt_T h hinit hρ
      (lem6_2_fwd hK h ht₁_ico hγ_cont hγ_deriv) (by simpa only [hγ0] using hY₀')
  · obtain ⟨t₁, ht₁_pos, ht₁_lt, hQ₀'⟩ := hshrink _ hQ₀
    have ht₁_lt_T : t₁ < T := lt_of_lt_of_le ht₁_lt hT
    have ht₁_ico : t₁ ∈ Ico 0 T := ⟨ht₁_pos.le, ht₁_lt_T⟩
    obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ :=
      h.exists_bwd_char hK (by norm_num) ht₁_ico (left_mem_Icc.mpr ht₁_pos.le)
    exact riccati3_char_contradiction hK hα hC₀ hMhat ht₁_pos ht₁_lt_T h hinit hρ
      (lem6_2_bwd hK h ht₁_ico hγ_cont hγ_deriv) (by simpa only [hγ0] using hQ₀')

/-! ### Section 3: `φ⁻¹`-scaled singularity formation for `γ = 3` under `InitOneSided` -/

/-- Converts a `φ⁻¹`-scaled initial gradient inequality into the `t = 0` bound on `riccatiY1` or
`riccatiQ1`. -/
private lemma riccati3_zero_lt_of_inv_scaled {K α lam T x₀ R : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u)
    (hD : px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
          (phiFun K 3 (τ (x₀, 0)))⁻¹ * R ∨
      px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
          (phiFun K 3 (τ (x₀, 0)))⁻¹ * R) :
    riccatiY1 K α lam τ u x₀ 0 < -R ∨ riccatiQ1 K α lam τ u x₀ 0 < -R := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.pos_T⟩
  have hφ_pos : 0 < phiFun K 3 (τ (x₀, 0)) := phiFun_pos hK (by norm_num) (h.pos_τ x₀ 0 h0)
  have hscale : ∀ D : ℝ,
      D < (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
          (phiFun K 3 (τ (x₀, 0)))⁻¹ * R →
      phiFun K 3 (τ (x₀, 0)) * D - (α / (2 * kC K 3)) * Real.log (phiFun K 3 (τ (x₀, 0))) <
        -R := by
    intro D hlt
    have hmul := mul_lt_mul_of_pos_left hlt hφ_pos
    have hcancel :
        phiFun K 3 (τ (x₀, 0)) *
          ((α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
            (phiFun K 3 (τ (x₀, 0)))⁻¹ * R) =
          (α / (2 * kC K 3)) * Real.log (phiFun K 3 (τ (x₀, 0))) - R := by
      field_simp [hφ_pos.ne']
    linarith
  rcases hD with hW | hZ
  · left
    rw [riccatiY1_apply, h.px_riemannW h0, add_zero, Real.one_rpow, mul_one]
    exact hscale _ hW
  · right
    rw [riccatiQ1_apply, h.px_riemannZ h0, add_zero, Real.one_rpow, mul_one]
    exact hscale _ hZ

/-- Sharper `φ⁻¹(x₀, 0)`-scaled singularity formation theorem for `γ = 3` and arbitrary `λ ∈ ℝ`
under one-sided initial data `InitOneSided`, yielding strict finite lifespan `T < t₀`. -/
theorem thm9_1_oneSided {K α C₀ : ℝ} (lam C₁ : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ U_bd > 0, ∃ Mhat > 0, ∃ Mtilde : ℝ → ℝ,
      MonotoneOn Mtilde (Ioi 0) ∧
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitOneSided K 3 C₀ C₁ τ₀ u₀ →
        ∀ x, ∀ t ∈ Ico 0 T,
          |u (x, t)| ≤ U_bd ∧ densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹) ∧
      (∀ {t₀ T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        0 < t₀ →
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitOneSided K 3 C₀ C₁ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              (phiFun K 3 (τ (x₀, 0)))⁻¹ * max (2 / (kC K 3 * t₀)) (Mtilde t₀) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              (phiFun K 3 (τ (x₀, 0)))⁻¹ * max (2 / (kC K 3 * t₀)) (Mtilde t₀)) →
        T < t₀) := by
  obtain ⟨Mhat, hMhat, hdens⟩ :=
    density_lower_bound_eq_three_oneSided (K := K) (α := α) (C₀ := C₀) lam C₁ hK hα hC₀
  refine ⟨repairedC0Tilde K 3 C₀, repairedC0Tilde_pos hK (by norm_num) hC₀,
    Mhat, hMhat, paperMtilde3 K α lam C₀ Mhat,
    (monotoneOn_paperMtilde3 hK hα hC₀ hMhat.le).mono Ioi_subset_Ici_self,
    fun {T τ₀ u₀ τ u} h hinit x t ht ↦ ?_,
    fun {t₀ T τ₀ u₀ τ u} ht₀ h hinit ⟨x₀, hD⟩ ↦ ?_⟩
  · exact ⟨((lem1_1_uniform_bound hK (by norm_num) hα h hinit.toInitBound17 le_rfl).2 x t ht).1,
      hdens h hinit x t ht⟩
  · exact thm9_1_core hK hα hC₀ hMhat ht₀ h hinit.toInitBound17 (hdens h hinit)
      ⟨x₀, riccati3_zero_lt_of_inv_scaled hK h hD⟩

/-! ### Section 4: Exact literal `γ = 3` blow-up theorem under `InitBound110` -/

/-- Under `InitBound110 C₀ τ₀ u₀`, any point `x₀` satisfying the unscaled `γ = 3` blow-up
inequality with threshold `M ≥ C₀ (1 + K_c)` automatically satisfies `1 < φ(τ(x₀, 0))`. -/
theorem thm9_1_literal_forces_one_lt_phi {K α lam T C₀ t₀ M x₀ : ℝ}
    {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hα : 0 ≤ α)
    (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (hinit : InitBound110 C₀ τ₀ u₀)
    (hM : C₀ * (1 + kC K 3) ≤ M)
    (hD : px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
          max (2 / (kC K 3 * t₀)) M ∨
      px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
          max (2 / (kC K 3 * t₀)) M) :
    1 < phiFun K 3 (τ (x₀, 0)) := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.pos_T⟩
  have hτ_pos : 0 < τ (x₀, 0) := h.pos_τ x₀ 0 h0
  have hφ_pos : 0 < phiFun K 3 (τ (x₀, 0)) := phiFun_pos hK (by norm_num) hτ_pos
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  by_contra hφ_le; push Not at hφ_le
  have hlog_nonpos : Real.log (phiFun K 3 (τ (x₀, 0))) ≤ 0 := Real.log_nonpos hφ_pos.le hφ_le
  have hterm_nonpos :
      (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (div_nonneg hα (by positivity)) (inv_pos.mpr hφ_pos).le) hlog_nonpos
  have hux : |px u x₀ 0| ≤ C₀ := by
    rw [px_def, show (fun ξ ↦ u (ξ, 0)) = u₀ from funext h.init_u]
    exact hinit.abs_deriv_u₀_le x₀
  have hτx : |px τ x₀ 0| ≤ C₀ := by
    rw [px_def, show (fun ξ ↦ τ (ξ, 0)) = τ₀ from funext h.init_τ]
    exact hinit.abs_deriv_τ₀_le x₀
  have hφsq_le : (phiFun K 3 (τ (x₀, 0))) ^ 2 ≤ 1 := by nlinarith
  have hφx : |px (fun q ↦ phiFun K 3 (τ q)) x₀ 0| ≤ kC K 3 * C₀ := by
    rw [h.px_phi (by norm_num) h0, soundSpeed_gamma_three hK hτ_pos, abs_mul, abs_neg,
      abs_of_pos (mul_pos hkc (sq_pos_of_pos hφ_pos))]
    calc kC K 3 * (phiFun K 3 (τ (x₀, 0))) ^ 2 * |px τ x₀ 0|
        ≤ (kC K 3 * 1) * C₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφsq_le hkc.le) hτx (abs_nonneg _)
            (mul_nonneg hkc.le zero_le_one)
      _ = kC K 3 * C₀ := by ring
  have hmax_ge : C₀ * (1 + kC K 3) ≤ max (2 / (kC K 3 * t₀)) M := hM.trans (le_max_right _ _)
  have hux_ge := (abs_le.mp hux).1
  have hφx_ge := (abs_le.mp hφx).1
  have hφx_le := (abs_le.mp hφx).2
  rcases hD with hW | hZ <;> linarith

/-- Explicit-threshold `γ = 3` singularity formation theorem exposing
`literalMtilde3 K α lam C₀ Mhat` directly and yielding strict finite lifespan `T < t₀`. -/
theorem thm9_1_explicit {K α C₀ : ℝ} (lam : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ U_bd > 0, ∃ Mhat > 0,
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        ∀ x, ∀ t ∈ Ico 0 T,
          |u (x, t)| ≤ U_bd ∧ densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹) ∧
      (∀ {t₀ T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        0 < t₀ →
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              max (2 / (kC K 3 * t₀)) (literalMtilde3 K α lam C₀ Mhat t₀) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              max (2 / (kC K 3 * t₀)) (literalMtilde3 K α lam C₀ Mhat t₀)) →
        T < t₀) := by
  obtain ⟨Mhat, hMhat, hdens⟩ :=
    density_lower_bound_eq_three (K := K) (α := α) (C₀ := C₀) lam hK hα hC₀
  refine ⟨repairedC0Tilde K 3 C₀, repairedC0Tilde_pos hK (by norm_num) hC₀, Mhat, hMhat,
    fun {T τ₀ u₀ τ u} h hinit x t ht ↦ ?_,
    fun {t₀ T τ₀ u₀ τ u} ht₀ h hinit ⟨x₀, hD⟩ ↦ ?_⟩
  · exact ⟨((lem1_1_uniform_bound hK (by norm_num) hα h hinit.toInitBound17 le_rfl).2 x t ht).1,
      hdens h hinit x t ht⟩
  · have hφ_gt : 1 < phiFun K 3 (τ (x₀, 0)) :=
      thm9_1_literal_forces_one_lt_phi hK hα h hinit (le_max_right _ _) hD
    have hinv_lt : (phiFun K 3 (τ (x₀, 0)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt
    have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
    set R_lit : ℝ := max (2 / (kC K 3 * t₀)) (literalMtilde3 K α lam C₀ Mhat t₀)
    set R_pap : ℝ := max (2 / (kC K 3 * t₀)) (paperMtilde3 K α lam C₀ Mhat t₀)
    have hR_le : R_pap ≤ R_lit := max_le_max le_rfl (le_max_left _ _)
    have hR_pos : 0 < R_lit :=
      lt_of_lt_of_le (div_pos two_pos (mul_pos hkc ht₀)) (le_max_left _ _)
    have hinvR_le : (phiFun K 3 (τ (x₀, 0)))⁻¹ * R_pap ≤ R_lit := by
      calc (phiFun K 3 (τ (x₀, 0)))⁻¹ * R_pap
          ≤ (phiFun K 3 (τ (x₀, 0)))⁻¹ * R_lit :=
            mul_le_mul_of_nonneg_left hR_le (inv_pos.mpr (zero_lt_one.trans hφ_gt)).le
        _ ≤ 1 * R_lit := mul_le_mul_of_nonneg_right hinv_lt.le hR_pos.le
        _ = R_lit := one_mul _
    have hD_scaled :
        px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
          (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
            (phiFun K 3 (τ (x₀, 0)))⁻¹ * R_pap ∨
        px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
          (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ * Real.log (phiFun K 3 (τ (x₀, 0))) -
            (phiFun K 3 (τ (x₀, 0)))⁻¹ * R_pap :=
      hD.imp (fun hW ↦ by linarith) (fun hZ ↦ by linarith)
    exact thm9_1_core hK hα hC₀ hMhat ht₀ h hinit.toInitBound17 (hdens h hinit)
      ⟨x₀, riccati3_zero_lt_of_inv_scaled hK h hD_scaled⟩

/-- Singularity formation and absence of finite-time vacuum for `γ = 3` and arbitrary `λ ∈ ℝ`
under `InitBound110`, yielding strict finite lifespan `T < t₀`. -/
theorem thm9_1 {K α C₀ : ℝ} (lam : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ U_bd > 0, ∃ Mhat > 0, ∃ Mtilde : ℝ → ℝ,
      MonotoneOn Mtilde (Ioi 0) ∧
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        ∀ x, ∀ t ∈ Ico 0 T,
          |u (x, t)| ≤ U_bd ∧ densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹) ∧
      (∀ {t₀ T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        0 < t₀ →
        IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
        InitBound110 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              max (2 / (kC K 3 * t₀)) (Mtilde t₀) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
            (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                Real.log (phiFun K 3 (τ (x₀, 0))) -
              max (2 / (kC K 3 * t₀)) (Mtilde t₀)) →
        T < t₀) := by
  obtain ⟨U_bd, hU, Mhat, hMhat, hbounds, hblow⟩ := thm9_1_explicit lam hK hα hC₀
  exact ⟨U_bd, hU, Mhat, hMhat, literalMtilde3 K α lam C₀ Mhat,
    (monotoneOn_literalMtilde3 hK hα hC₀ hMhat.le).mono Ioi_subset_Ici_self, hbounds, hblow⟩

/-- Nonexistence of global `C¹` Euler solutions for `γ = 3` when the initial data satisfies
`InitBound110` and the compression inequality at some `x₀`. -/
theorem thm9_1_no_global_solution {K α C₀ : ℝ} (lam : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ Mtilde : ℝ → ℝ, MonotoneOn Mtilde (Ioi 0) ∧
      ∀ {t₀ : ℝ}, 0 < t₀ → ∀ {τ₀ u₀ : ℝ → ℝ}, InitBound110 C₀ τ₀ u₀ →
        ¬ ∃ τ u : ℝ × ℝ → ℝ,
          (∀ T > 0, IsEulerSolution K 3 α lam T τ₀ u₀ τ u) ∧
          (∃ x₀,
            px u x₀ 0 + px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
              (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                  Real.log (phiFun K 3 (τ (x₀, 0))) -
                max (2 / (kC K 3 * t₀)) (Mtilde t₀) ∨
            px u x₀ 0 - px (fun q ↦ phiFun K 3 (τ q)) x₀ 0 <
              (α / (2 * kC K 3)) * (phiFun K 3 (τ (x₀, 0)))⁻¹ *
                  Real.log (phiFun K 3 (τ (x₀, 0))) -
                max (2 / (kC K 3 * t₀)) (Mtilde t₀)) := by
  obtain ⟨_, _, _, _, Mtilde, hmono, _, hblow⟩ := thm9_1 lam hK hα hC₀
  refine ⟨Mtilde, hmono, fun {t₀} ht₀ {τ₀ u₀} hinit ⟨τ, u, hglob, hdata⟩ ↦ ?_⟩
  linarith [hblow ht₀ (hglob t₀ ht₀) hinit hdata]

/-! ### Section 5: Gradient blow-up bridge and joint non-vacuity witnesses -/

/-- Extracts `|D(t)| → +∞` as `t → T⁻` from negative divergence of the `γ = 3` Riccati combination
`φ(t) D(t) - (α / (2 K_c (1 + t)^λ)) ln φ(t)` when `0 < φ ≤ M₀` and `|ln φ|` is uniformly bounded
on `[0, T)`. -/
private lemma tendsto_abs_atTop_of_riccati3_atBot {K α lam T M₀ L_bd : ℝ} {φ D : ℝ → ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hT : 0 < T) (hM₀ : 0 < M₀)
    (hφ : ∀ t ∈ Ico 0 T, 0 < φ t ∧ φ t ≤ M₀ ∧ |Real.log (φ t)| ≤ L_bd)
    (hY : Tendsto
      (fun t ↦ φ t * D t - (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (φ t))
      (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |D t|) (nhdsWithin T (Iio T)) atTop := by
  have hkc : 0 < kC K 3 := kC_pos hK (by norm_num)
  set B : ℝ := (α / (2 * kC K 3)) * powBound3 lam T * L_bd
  let Y : ℝ → ℝ := fun t ↦ φ t * D t - (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (φ t)
  have htend : Tendsto (fun t ↦ M₀⁻¹ * (-Y t + (-B))) (nhdsWithin T (Iio T)) atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hM₀)
      (tendsto_atTop_add_const_right _ (-B) (tendsto_neg_atBot_atTop.comp hY))
  refine tendsto_atTop_mono' (nhdsWithin T (Iio T)) ?_ htend
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hL : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t lam
  obtain ⟨hφ_pos, hφ_le, hlog_le⟩ := hφ t ht_ico
  have hterm1 : -(M₀ * |D t|) ≤ φ t * D t := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (D t)) hφ_pos.le
    have h2 := mul_le_mul_of_nonneg_right hφ_le (abs_nonneg (D t))
    linarith
  have hterm2 : (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (φ t) ≤ B := by
    have hrew : α / (2 * kC K 3 * (1 + t) ^ lam) = (α / (2 * kC K 3)) * (1 + t) ^ (-lam) := by
      rw [Real.rpow_neg h1t.le]; field_simp [hkc.ne', hL.ne']
    have hcoeff_nn : 0 ≤ α / (2 * kC K 3) := div_nonneg hα (by positivity)
    calc (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (φ t)
        ≤ |(α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (φ t)| := le_abs_self _
      _ = (α / (2 * kC K 3)) * (1 + t) ^ (-lam) * |Real.log (φ t)| := by
          rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hcoeff_nn (Real.rpow_nonneg h1t.le _))]
      _ ≤ (α / (2 * kC K 3)) * powBound3 lam T * L_bd :=
          mul_le_mul (mul_le_mul_of_nonneg_left (rpow_neg_le_powBound3 ht_icc) hcoeff_nn) hlog_le
            (abs_nonneg _) (mul_nonneg hcoeff_nn (powBound3_pos lam T).le)
  have hmul : M₀⁻¹ * (-Y t + (-B)) ≤ M₀⁻¹ * (M₀ * |D t|) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hM₀).le
    dsimp only [Y]; linarith
  rwa [← mul_assoc, inv_mul_cancel₀ hM₀.ne', one_mul] at hmul

/-- Gradient blow-up link for `γ = 3`: under `InitBound110`, if either `riccatiY1` or `riccatiQ1`
diverges to `-∞` along a curve `γ_c` as `t → T⁻`, then `|u_x(γ_c(t), t)| + |τ_x(γ_c(t), t)| → +∞`
as `t → T⁻`. -/
theorem thm9_1_grad_blowup_of_riccati_atBot {K α lam T C₀ : ℝ} {τ₀ u₀ γ_c : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hα : 0 ≤ α)
    (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (hinit : InitBound110 C₀ τ₀ u₀)
    (hYQ : Tendsto (fun t ↦ riccatiY1 K α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot ∨
      Tendsto (fun t ↦ riccatiQ1 K α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (γ_c t) t| + |px τ (γ_c t) t|) (nhdsWithin T (Iio T)) atTop := by
  have hγ3 : (1 : ℝ) < 3 := by norm_num
  set M₀ : ℝ := repairedM0 K 3 C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ3 hinit.pos_C₀
  have hbdd := (lem1_1_uniform_bound hK hγ3 hα h hinit.toInitBound17 le_rfl).2
  obtain ⟨Mhat, hMhat, hdens⟩ :=
    density_lower_bound_eq_three (K := K) (α := α) (C₀ := C₀) lam hK hα hinit.pos_C₀
  have hφ : ∀ t ∈ Ico 0 T,
      0 < phiFun K 3 (τ (γ_c t, t)) ∧ phiFun K 3 (τ (γ_c t, t)) ≤ M₀ ∧
      |Real.log (phiFun K 3 (τ (γ_c t, t)))| ≤ Real.log (phiBar3 K lam C₀ Mhat T) := by
    intro t ht
    refine ⟨phiFun_pos hK hγ3 (h.pos_τ (γ_c t) t ht), (hbdd (γ_c t) t ht).2.2, ?_⟩
    exact abs_log_phiFun_le_log_phiBar3 hK hinit.pos_C₀ hMhat.le ⟨ht.1, ht.2.le⟩
      (h.pos_τ (γ_c t) t ht) (hdens h hinit (γ_c t) t ht) (hbdd (γ_c t) t ht).2.2
  have hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K 3 (τ (γ_c t, t)) ≤ kC K 3 * M₀ ^ 2 := by
    intro t ht
    rw [soundSpeed_gamma_three hK (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hφ t ht).1.le (hφ t ht).2.1 2) (kC_pos hK hγ3).le
  rcases hYQ with hY | hQ
  · exact tendsto_grad_atTop_of_abs_riemannW_atTop hγ3 h hc_bdd <|
      tendsto_abs_atTop_of_riccati3_atBot hK hα h.pos_T hM₀ hφ
        (by simpa only [riccatiY1_apply] using hY)
  · exact tendsto_grad_atTop_of_abs_riemannZ_atTop hγ3 h hc_bdd <|
      tendsto_abs_atTop_of_riccati3_atBot hK hα h.pos_T hM₀ hφ
        (by simpa only [riccatiQ1_apply] using hQ)

/-- Bound `|Real.tanh y| ≤ 1` for all `y ∈ ℝ`. -/
private lemma abs_tanh_le_one (y : ℝ) : |Real.tanh y| ≤ 1 := by
  have h1 : 0 ≤ 1 + Real.tanh y := by
    rw [Real.one_add_tanh]
    exact div_nonneg (Real.exp_pos y).le (Real.cosh_pos y).le
  have h2 : 0 ≤ 1 - Real.tanh y := by
    rw [Real.one_sub_tanh]
    exact div_nonneg (Real.exp_pos (-y)).le (Real.cosh_pos y).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `C¹` initial-data witness `(τ₀, u₀)` with `τ₀(x) = 1` and
`u₀(x) = -C₀ tanh (B x / C₀)` satisfying `InitOneSided K 3 C₀ C₁ τ₀ u₀` and both `φ⁻¹`-scaled
blow-up inequalities (9.14) and (9.15) at `x₀ = 0` for any `K, α, t₀, M : ℝ`, `1 < C₀`, and
`0 ≤ C₁`. -/
theorem thm9_1_oneSided_hypotheses_inhabited {C₀ C₁ : ℝ} (K α t₀ M : ℝ)
    (hC₀ : 1 < C₀) (hC₁ : 0 ≤ C₁) :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitOneSided K 3 C₀ C₁ τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun K 3 (τ₀ ξ)) 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ₀ 0))⁻¹ * Real.log (phiFun K 3 (τ₀ 0)) -
          (phiFun K 3 (τ₀ 0))⁻¹ * max (2 / (kC K 3 * t₀)) M ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun K 3 (τ₀ ξ)) 0 <
        (α / (2 * kC K 3)) * (phiFun K 3 (τ₀ 0))⁻¹ * Real.log (phiFun K 3 (τ₀ 0)) -
          (phiFun K 3 (τ₀ 0))⁻¹ * max (2 / (kC K 3 * t₀)) M := by
  have hC₀_pos : 0 < C₀ := by linarith
  set R : ℝ :=
    (α / (2 * kC K 3)) * (phiFun K 3 1)⁻¹ * Real.log (phiFun K 3 1) -
      (phiFun K 3 1)⁻¹ * max (2 / (kC K 3 * t₀)) M
  set B : ℝ := |R| + 1
  have hB_pos : 0 < B := by positivity
  let u₀ : ℝ → ℝ := fun x ↦ -C₀ * Real.tanh (B * x / C₀)
  have hdu : ∀ x, deriv u₀ x = -B / Real.cosh (B * x / C₀) ^ 2 := by
    intro x
    have hlin : HasDerivAt (fun ξ : ℝ ↦ B * ξ / C₀) (B / C₀) x := by
      simpa using ((hasDerivAt_id x).const_mul B).div_const C₀
    have hcomp : HasDerivAt u₀ (-C₀ * (1 / Real.cosh (B * x / C₀) ^ 2 * (B / C₀))) x :=
      ((Real.hasDerivAt_tanh (B * x / C₀)).comp x hlin).const_mul (-C₀)
    rw [hcomp.deriv]
    field_simp [hC₀_pos.ne', (Real.cosh_pos (B * x / C₀)).ne']
  have hdφ : ∀ x, deriv (fun _ : ℝ ↦ phiFun K 3 1) x = 0 := fun x ↦ deriv_const x _
  refine ⟨fun _ ↦ 1, u₀, contDiff_const,
    contDiff_const.mul (Real.contDiff_tanh.comp ((contDiff_const.mul contDiff_id).div_const C₀)),
    { pos_C₀ := hC₀_pos
      abs_u₀_le := fun x ↦ by
        simp only [u₀, abs_mul, abs_neg, abs_of_pos hC₀_pos]
        calc C₀ * |Real.tanh (B * x / C₀)| ≤ C₀ * 1 :=
              mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hC₀_pos.le
          _ = C₀ := mul_one _
      inv_lt_τ₀ := fun _ ↦ inv_lt_one_of_one_lt₀ hC₀
      τ₀_le := fun _ ↦ hC₀.le
      w_deriv_le := fun x ↦ by
        rw [hdu x, hdφ x, add_zero]
        have hnonpos : -B / Real.cosh (B * x / C₀) ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith
      z_deriv_le := fun x ↦ by
        rw [hdu x, hdφ x, sub_zero]
        have hnonpos : -B / Real.cosh (B * x / C₀) ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith },
    ?_, ?_⟩
  · rw [hdu 0, hdφ 0, mul_zero, zero_div, Real.cosh_zero, one_pow, div_one, add_zero]
    linarith [neg_abs_le R]
  · rw [hdu 0, hdφ 0, mul_zero, zero_div, Real.cosh_zero, one_pow, div_one, sub_zero]
    linarith [neg_abs_le R]

/-- Explicit `C¹` non-vacuity witness for literal Theorem 2.6 (`\ref{thm9.1}`, `thm9_1_explicit`
with `literalMtilde3`) at `K = 1 / 3`, `α = 0`, `λ = 0`, `C₀ = 10`, `t₀ = 1` and any `Mhat : ℝ`:
`τ₀(x) = 1 / 5 + (1 / 20) sin (200 x)` and `u₀(x) = 0` satisfy `InitBound110 10 τ₀ u₀` and the
literal inequality (9.14) at `x₀ = 0`. -/
theorem thm9_1_literal_hypotheses_inhabited (Mhat : ℝ) :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound110 10 τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun (1 / 3) 3 (τ₀ ξ)) 0 <
        (0 / (2 * kC (1 / 3) 3)) * (phiFun (1 / 3) 3 (τ₀ 0))⁻¹ *
            Real.log (phiFun (1 / 3) 3 (τ₀ 0)) -
          max (2 / (kC (1 / 3) 3 * 1)) (literalMtilde3 (1 / 3) 0 0 10 Mhat 1) := by
  let τ₀ : ℝ → ℝ := fun x ↦ (1 : ℝ) / 5 + (1 / 20) * Real.sin (200 * x)
  let u₀ : ℝ → ℝ := fun _ ↦ 0
  have hτ₀_d : ∀ x, HasDerivAt τ₀ (10 * Real.cos (200 * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ 200 * ξ) 200 x := by
      simpa using (hasDerivAt_id x).const_mul (200 : ℝ)
    have hsin : HasDerivAt (fun ξ : ℝ ↦ (1 / 20 : ℝ) * Real.sin (200 * ξ))
        ((1 / 20 : ℝ) * (Real.cos (200 * x) * 200)) x :=
      ((Real.hasDerivAt_sin (200 * x)).comp x hlin).const_mul (1 / 20 : ℝ)
    exact (hsin.const_add (1 / 5 : ℝ)).congr_deriv (by ring)
  have hτ₀_val0 : τ₀ 0 = 1 / 5 := by simp [τ₀]
  have hkc_val : kC (1 / 3) 3 = 1 := by
    rw [kC_gamma_three (by norm_num)]
    norm_num
  have hphi_val0 : phiFun (1 / 3) 3 (τ₀ 0) = 5 := by
    rw [phiFun_gamma_three, hτ₀_val0]
    norm_num
  have hcs_val0 : soundSpeed (1 / 3) 3 (τ₀ 0) = 25 := by
    rw [soundSpeed_gamma_three (by norm_num) (by rw [hτ₀_val0]; norm_num), hkc_val, hphi_val0]
    norm_num
  have hdφ0 : deriv (fun ξ ↦ phiFun (1 / 3) 3 (τ₀ ξ)) 0 = -250 := by
    have hcomp : HasDerivAt (fun ξ ↦ phiFun (1 / 3) 3 (τ₀ ξ))
        (-soundSpeed (1 / 3) 3 (τ₀ 0) * (10 * Real.cos (200 * 0))) 0 :=
      (hasDerivAt_phiFun (by norm_num) (by rw [hτ₀_val0]; norm_num)).comp 0 (hτ₀_d 0)
    rw [hcomp.deriv, hcs_val0, mul_zero, Real.cos_zero, mul_one]
    norm_num
  have hdu0 : deriv u₀ 0 = 0 := deriv_const 0 _
  have hMlit : literalMtilde3 (1 / 3) 0 0 10 Mhat 1 = 20 := by
    rw [literalMtilde3_apply, paperMtilde3_alpha_zero, hkc_val]
    norm_num
  have hsin_cd : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sin (200 * x)) :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)
  refine ⟨τ₀, u₀, contDiff_const.add (contDiff_const.mul hsin_cd), contDiff_const,
    { pos_C₀ := by norm_num
      abs_u₀_le := fun _ ↦ by simp [u₀]
      abs_deriv_u₀_le := fun x ↦ by
        rw [show deriv u₀ x = 0 from deriv_const x _]; norm_num
      abs_τ₀_le := fun x ↦ by
        have hs := abs_le.mp (Real.abs_sin_le_one (200 * x))
        rw [abs_le]
        dsimp only [τ₀]
        constructor <;> linarith
      abs_deriv_τ₀_le := fun x ↦ by
        rw [(hτ₀_d x).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        calc (10 : ℝ) * |Real.cos (200 * x)| ≤ 10 * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
          _ = 10 := mul_one _
      inv_lt_τ₀ := fun x ↦ by
        have hs := (abs_le.mp (Real.abs_sin_le_one (200 * x))).1
        dsimp only [τ₀]
        linarith },
    ?_⟩
  rw [hdu0, hdφ0, hkc_val, hMlit]
  norm_num

end Papers.arxiv_2201_07957

end
