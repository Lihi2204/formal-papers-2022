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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati Coefficient Estimates and Theorem 2.1 for `1 < γ < 3`

Provides the shared `1 < γ < 3` characteristic Riccati coefficient bounds (linking the positive
time-dependent density lower bounds from `DensityLowerBounds.lean` to pointwise lower bounds on
`riccatiA2`/`riccatiA2One` and upper bounds on `riccatiA0`/`riccatiA0One`), together with the
finite-time singularity formation theorem for `λ ≥ α(γ - 1)/(γ - 3)` (including the critical
damping exponent `λ = 1`), the `λ = 1` gradient blow-up link, and an explicit `C¹` non-vacuity
witness under `InitBound110`. All results are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.phiA2Const`, `phi_a2_factor_ge_of_inv_tau_ge`,
  `densityBoundLt3_le_of_le`, `integral_const_div_one_add_Icc`: Shared `1 < γ < 3` algebraic and
  integral comparison estimates.
- `Papers.arxiv_2201_07957.riccatiA0_nonpos_lt_three`, `riccatiA0_nonpos_of_lam_ge`,
  `riccatiA0One_nonpos_lt_three`, `riccatiA2_ge_div_one_add_of_mu_nonneg`,
  `riccatiA2_ge_div_one_add`, `riccatiA2One_ge_div_one_add`, `riccatiA0_le_on_Icc_lt_three`,
  `riccatiA2_ge_on_Icc_lt_three_neg`: Riccati coefficient estimates for `1 < γ < 3`.
- `Papers.arxiv_2201_07957.thm1_2_oneSided`, `thm1_2`, `thm1_2_no_global_solution`: Finite-time
  singularity formation and uniform lifespan upper bound for `1 < γ < 3` and
  `λ ≥ α(γ - 1)/(γ - 3)` (including `λ = 1`).
- `Papers.arxiv_2201_07957.tendsto_abs_atTop_of_riccati_atBot_lt_three`,
  `thm1_2_grad_blowup_lam_one_of_riccati_atBot`: Gradient blow-up bridge for `1 < γ < 3` and
  critical damping `λ = 1`.
- `Papers.arxiv_2201_07957.thm1_2_init110_hypotheses_inhabited`: Explicit `C¹` initial-data
  witness inhabiting `InitBound110` and the compression inequality of Theorem 2.1 (`\ref{thm1.2}`).

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorem 2.1
  (`\ref{thm1.2}`, eqs. `\eqref{1.5-2}`–`\eqref{1.5-3}`); Section 3.1 Step 5 coefficient estimates
  (`\eqref{4.26}`–`\eqref{31}`).

## Formalization Notes
- None (uses the repaired `riccatiExp` from `UniformBoundsAndRiccati.lean`).
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter
open scoped Topology

/-! ### Shared algebraic, integral, and Riccati coefficient bounds for `1 < γ < 3` -/

/-- Constant prefactor converting `(τ⁻¹)^((3 - γ)/4)` into the `φ`-dependent factor of `a₂`. -/
noncomputable def phiA2Const (K γ : ℝ) : ℝ :=
  (kC K γ * (γ + 1)) / (2 * (γ - 1)) *
    (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((3 - γ) / (2 * (γ - 1)))

theorem phiA2Const_def (K : ℝ) :
    phiA2Const K = fun γ ↦
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) *
        (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((3 - γ) / (2 * (γ - 1))) := by rfl

@[simp]
theorem phiA2Const_apply (K γ : ℝ) :
    phiA2Const K γ =
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) *
        (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((3 - γ) / (2 * (γ - 1))) := by rfl

theorem phiA2Const_pos {K γ : ℝ} (hK : 0 < K) (hγ1 : 1 < γ) : 0 < phiA2Const K γ := by
  rw [phiA2Const_apply]
  have ha : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  exact mul_pos (div_pos (mul_pos (kC_pos hK hγ1) (by linarith)) (by linarith))
    (Real.rpow_pos_of_pos ha _)

/-- Expresses `φ(τ)` in terms of the fluid density `ρ = τ⁻¹`. -/
theorem phiFun_eq_inv_rpow {K γ τ : ℝ} (hτ : 0 < τ) :
    phiFun K γ τ = (2 * Real.sqrt (K * γ) / (γ - 1)) * (τ⁻¹) ^ ((γ - 1) / 2) := by
  rw [phiFun_apply, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
  congr 2
  ring

/-- Lower bound on `(kC(γ+1)/(2(γ-1))) φ(τ)^(-(γ-3)/(2(γ-1)))` from a density lower bound
`d ≤ τ⁻¹` when `1 < γ < 3`. -/
theorem phi_a2_factor_ge_of_inv_tau_ge {K γ τ d : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hτ : 0 < τ) (hd_pos : 0 < d) (hd : d ≤ τ⁻¹) :
    phiA2Const K γ * d ^ ((3 - γ) / 4) ≤
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) *
        (phiFun K γ τ) ^ (-((γ - 3) / (2 * (γ - 1)))) := by
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  have ha : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  have hexp1 : -((γ - 3) / (2 * (γ - 1))) = (3 - γ) / (2 * (γ - 1)) := by ring
  have hexp2 : (γ - 1) / 2 * ((3 - γ) / (2 * (γ - 1))) = (3 - γ) / 4 := by
    field_simp [hγ1_ne]; ring
  rw [phiFun_eq_inv_rpow hτ, hexp1,
    Real.mul_rpow ha.le (Real.rpow_nonneg (inv_nonneg.mpr hτ.le) _),
    ← Real.rpow_mul (inv_nonneg.mpr hτ.le), hexp2, ← mul_assoc, ← phiA2Const_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd_pos.le hd (div_nonneg (by linarith) (by norm_num)))
    (phiA2Const_pos hK hγ1).le

/-- Antitonicity of `densityBoundLt3 γ lam C` on `[0, ∞)` when `1 < γ < 3` and `C > 0`. -/
theorem densityBoundLt3_le_of_le {γ lam C s t : ℝ}
    (hγ3 : γ < 3) (hC : 0 < C) (hs : 0 ≤ s) (hst : s ≤ t) :
    densityBoundLt3 γ lam C t ≤ densityBoundLt3 γ lam C s := by
  have hexp_neg : 4 / (γ - 3) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
  rw [densityBoundLt3_apply, densityBoundLt3_apply]
  split_ifs with hlam
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hexp_neg) hC.le
  · push Not at hlam
    have hexp_le : Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam)) ≤
        Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by linarith))
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by linarith)
    have hbase_le : 1 + Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam)) * s ≤
        1 + Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t := by
      have hmul := mul_le_mul hexp_le hst hs (Real.exp_pos _).le
      linarith
    have hbase_pos : 0 < 1 + Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam)) * s :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.exp_pos _).le hs)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hexp_neg) hC.le

/-- Exact integral `∫ s in t₀..t₁, c / (1 + s) = c * log ((1 + t₁) / (1 + t₀))` for
`0 ≤ t₀ ≤ t₁`. -/
theorem integral_const_div_one_add_Icc {c t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) :
    ∫ s in t₀..t₁, c / (1 + s) = c * Real.log ((1 + t₁) / (1 + t₀)) := by
  have huIcc : ∀ s ∈ uIcc t₀ t₁, 0 < 1 + s := fun s hs ↦ by
    rw [uIcc_of_le ht₀₁] at hs; linarith [hs.1]
  have hcont : ContinuousOn (fun s : ℝ ↦ c / (1 + s)) (uIcc t₀ t₁) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun s hs ↦ (huIcc s hs).ne'
  have hderiv : ∀ s ∈ uIcc t₀ t₁,
      HasDerivAt (fun r : ℝ ↦ c * Real.log (1 + r)) (c / (1 + s)) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using (hlin.log (huIcc s hs).ne').const_mul c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc, ← mul_sub, Real.log_div (by linarith) (by linarith)]

/-- Exact integral `∫ s in 0..t₁, c / (1 + s) = c * log (1 + t₁)` for `t₁ ≥ 0`. -/
private lemma integral_const_div_one_add {c t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∫ s in (0 : ℝ)..t₁, c / (1 + s) = c * Real.log (1 + t₁) := by
  simpa only [add_zero, div_one] using integral_const_div_one_add_Icc (c := c) le_rfl ht₁

/-- Nonpositivity of `riccatiA0` for `1 < γ < 3` whenever its numerator is nonpositive. -/
theorem riccatiA0_nonpos_lt_three {K γ α lam φ t : ℝ} (hK : 0 < K) (hγ1 : 1 < γ)
    (hγ3 : γ < 3) (ht : 0 ≤ t) (hφ_pos : 0 < φ)
    (hnum : lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) ≤ α ^ 2 * (γ - 1) ^ 2) :
    riccatiA0 K γ α lam φ t ≤ 0 := by
  rw [riccatiA0_apply]
  have hden : 0 < kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam) :=
    mul_pos (mul_pos (kC_pos hK hγ1) (sq_pos_of_ne_zero (by linarith)))
      (Real.rpow_pos_of_pos (by linarith) _)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnum) hden.le)
      (Real.rpow_pos_of_pos hφ_pos _).le)
    (riccatiExp_pos γ α lam t).le

/-- Nonpositivity of `riccatiA0` on `[0, ∞)` when `1 < γ < 3`, `α ≥ 0`, and
`α(γ - 1)/(γ - 3) ≤ λ`. -/
theorem riccatiA0_nonpos_of_lam_ge {K γ α lam φ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (ht : 0 ≤ t) (hφ_pos : 0 < φ) :
    riccatiA0 K γ α lam φ t ≤ 0 := by
  refine riccatiA0_nonpos_lt_three hK hγ1 hγ3 ht hφ_pos ?_
  rcases le_or_gt 0 lam with hlam0 | hlam_neg
  · have hterm : lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hlam0 hα) (by linarith)) (by linarith))
        (Real.rpow_pos_of_pos (by linarith) _).le
    exact hterm.trans (by positivity)
  · have hrpow : (1 + t) ^ (lam - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hmul_lam : lam * (γ - 3) ≤ α * (γ - 1) := by
      have h := mul_le_mul_of_nonpos_right hlam (by linarith : γ - 3 ≤ 0)
      rwa [div_mul_cancel₀ _ (by linarith : γ - 3 ≠ 0)] at h
    have hprod_nn : 0 ≤ lam * α * (γ - 1) * (γ - 3) := by
      have h1 : 0 ≤ lam * (γ - 3) := mul_nonneg_of_nonpos_of_nonpos hlam_neg.le (by linarith)
      have h2 : 0 ≤ α * (γ - 1) := mul_nonneg hα (by linarith)
      linarith [mul_nonneg h1 h2]
    have hprod_le : lam * α * (γ - 1) * (γ - 3) ≤ α ^ 2 * (γ - 1) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hmul_lam (mul_nonneg hα (by linarith : 0 ≤ γ - 1))
      linarith
    calc lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1)
        ≤ lam * α * (γ - 1) * (γ - 3) * 1 := mul_le_mul_of_nonneg_left hrpow hprod_nn
      _ ≤ α ^ 2 * (γ - 1) ^ 2 := by linarith

/-- Nonpositivity of `riccatiA0One` on `[0, ∞)` when `1 < γ < 3` and `α ≥ 0`. -/
theorem riccatiA0One_nonpos_lt_three {K γ α φ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (ht : 0 ≤ t) (hφ_pos : 0 < φ) :
    riccatiA0One K γ α φ t ≤ 0 := by
  rw [riccatiA0One_apply]
  have hnum : α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2 ≤ 0 := by
    have h1 : α * (γ - 1) * (γ - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) (by linarith)
    linarith [mul_nonneg (sq_nonneg α) (sq_nonneg (γ - 1))]
  have hden : 0 < kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2 :=
    mul_pos (mul_pos (kC_pos hK hγ1) (sq_pos_of_ne_zero (by linarith)))
      (sq_pos_of_pos (by linarith))
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
      (Real.rpow_pos_of_pos hφ_pos _).le)
    (riccatiExpOne_pos ht).le

/-- Upper bound `riccatiExp γ α lam t ≤ 1` when `1 < γ < 3`, `α ≥ 0`, `λ < 1`, and `t ≥ 0`. -/
theorem riccatiExp_le_one_lt_three {γ α lam t : ℝ}
    (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hlam : lam < 1) (ht : 0 ≤ t) :
    riccatiExp γ α lam t ≤ 1 := by
  rw [riccatiExp_apply]
  have hden : 2 * (γ - 3) * (1 - lam) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hcoeff : (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) hden.le
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hcoeff (Real.rpow_nonneg (by linarith) _))

/-- Pointwise lower bound `(phiA2Const K γ * C^((3 - γ)/4)) / (1 + t) ≤ riccatiA2` for `1 < γ < 3`
and `λ < 0` whenever `α(3γ - 1)/(2(3 - γ)) + λ ≥ 0` (yielding a divergent integral
`∫_{t₀}^∞ a₂ = +∞`). -/
theorem riccatiA2_ge_div_one_add_of_mu_nonneg {K γ α lam C τ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hlam0 : lam < 0)
    (hmu : 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam) (hC : 0 < C)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hdens : densityBoundLt3 γ lam C t ≤ τ⁻¹) :
    (phiA2Const K γ * C ^ ((3 - γ) / 4)) / (1 + t) ≤
      riccatiA2 K γ α lam (phiFun K γ τ) t := by
  have h1t : 0 < 1 + t := by linarith
  have h3γ_ne : γ - 3 ≠ 0 := by linarith
  have hφ_ge := phi_a2_factor_ge_of_inv_tau_ge hK hγ1 hγ3 hτ (densityBoundLt3_pos hC ht) hdens
  have hnot0 : ¬ (0 ≤ lam) := not_le.mpr hlam0
  set X : ℝ := lam * (1 + t) ^ (1 - lam) / (1 - lam)
  have hX_eq : -lam * (1 + t) ^ (1 - lam) / (1 - lam) = -X := by dsimp only [X]; ring
  have hf_pos : 0 < 1 + Real.exp (-X) * t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.exp_pos _).le ht)
  have hd_eq : (densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4) =
      C ^ ((3 - γ) / 4) * (Real.exp X * (Real.exp X + t)⁻¹) := by
    rw [densityBoundLt3_apply, ite_eq_right hnot0, hX_eq,
      Real.mul_rpow hC.le (Real.rpow_nonneg hf_pos.le _), ← Real.rpow_mul hf_pos.le,
      show 4 / (γ - 3) * ((3 - γ) / 4) = -1 by field_simp [h3γ_ne]; ring, Real.rpow_neg_one]
    have h1 : 1 + Real.exp (-X) * t = Real.exp (-X) * (Real.exp X + t) := by
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h1, mul_inv, Real.exp_neg, inv_inv]
  have hexpX_le : Real.exp X ≤ 1 := Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hlam0.le (Real.rpow_nonneg h1t.le _)) (by linarith)
  have hinv_ge : (1 + t)⁻¹ ≤ (Real.exp X + t)⁻¹ :=
    inv_anti₀ (add_pos_of_pos_of_nonneg (Real.exp_pos X) ht) (by linarith)
  have hcomb_ge : 1 ≤ Real.exp X * (riccatiExp γ α lam t)⁻¹ := by
    rw [riccatiExp_apply, ← Real.exp_neg, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have hexp_eq : X + -((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)) =
        (α * (3 * γ - 1) / (2 * (3 - γ)) + lam) * (1 + t) ^ (1 - lam) / (1 - lam) := by
      dsimp only [X]
      field_simp [h3γ_ne, show 3 - γ ≠ 0 by linarith, show 1 - lam ≠ 0 by linarith]
      ring
    rw [hexp_eq]
    exact div_nonneg (mul_nonneg hmu (Real.rpow_nonneg h1t.le _)) (by linarith)
  have hbase : C ^ ((3 - γ) / 4) * (1 + t)⁻¹ ≤
      (densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4) * (riccatiExp γ α lam t)⁻¹ := by
    rw [hd_eq]
    calc C ^ ((3 - γ) / 4) * (1 + t)⁻¹
        = C ^ ((3 - γ) / 4) * ((1 + t)⁻¹ * 1) := by ring
      _ ≤ C ^ ((3 - γ) / 4) * ((Real.exp X + t)⁻¹ * (Real.exp X * (riccatiExp γ α lam t)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv_ge hcomb_ge zero_le_one
          (inv_nonneg.mpr (add_pos_of_pos_of_nonneg (Real.exp_pos X) ht).le))
          (Real.rpow_nonneg hC.le _)
      _ = C ^ ((3 - γ) / 4) * (Real.exp X * (Real.exp X + t)⁻¹) * (riccatiExp γ α lam t)⁻¹ := by
        ring
  rw [riccatiA2_apply, div_eq_mul_inv]
  calc phiA2Const K γ * C ^ ((3 - γ) / 4) * (1 + t)⁻¹
      = phiA2Const K γ * (C ^ ((3 - γ) / 4) * (1 + t)⁻¹) := by ring
    _ ≤ phiA2Const K γ *
          ((densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4) * (riccatiExp γ α lam t)⁻¹) :=
      mul_le_mul_of_nonneg_left hbase (phiA2Const_pos hK hγ1).le
    _ = (phiA2Const K γ * (densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4)) *
          (riccatiExp γ α lam t)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hφ_ge (inv_pos.mpr (riccatiExp_pos γ α lam t)).le

/-- Pointwise lower bound `c / (1 + t) ≤ riccatiA2` for `λ ≠ 1` when `α(γ - 1)/(γ - 3) ≤ λ` and
`densityBoundLt3 γ lam C t ≤ τ⁻¹`. -/
theorem riccatiA2_ge_div_one_add {K γ α lam C τ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (hlam1 : lam ≠ 1) (hC : 0 < C)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hdens : densityBoundLt3 γ lam C t ≤ τ⁻¹) :
    let E_min := if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1
    (phiA2Const K γ * C ^ ((3 - γ) / 4) * E_min) / (1 + t) ≤
      riccatiA2 K γ α lam (phiFun K γ τ) t := by
  intro E_min
  have h1t : 0 < 1 + t := by linarith
  have h3γ_ne : γ - 3 ≠ 0 := by linarith
  by_cases hlam0 : 0 ≤ lam
  · have hφ_ge := phi_a2_factor_ge_of_inv_tau_ge hK hγ1 hγ3 hτ (densityBoundLt3_pos hC ht) hdens
    have hbase : C ^ ((3 - γ) / 4) * E_min * (1 + t)⁻¹ ≤
        (densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4) * (riccatiExp γ α lam t)⁻¹ := by
      rw [densityBoundLt3_apply, ite_eq_left hlam0,
        Real.mul_rpow hC.le (Real.rpow_nonneg h1t.le _), ← Real.rpow_mul h1t.le,
        show 4 / (γ - 3) * ((3 - γ) / 4) = -1 by field_simp [h3γ_ne]; ring, Real.rpow_neg_one]
      have hE_ge : E_min ≤ (riccatiExp γ α lam t)⁻¹ := by
        dsimp only [E_min]
        split_ifs with hgt1
        · refine inv_anti₀ (riccatiExp_pos γ α lam t) ?_
          rw [riccatiExp_apply, riccatiExp_apply, add_zero, Real.one_rpow, mul_one]
          have hden : 0 < 2 * (γ - 3) * (1 - lam) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          have hcoeff : 0 ≤ (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) :=
            div_nonneg (mul_nonneg hα (by linarith)) hden.le
          have hrpow : (1 + t) ^ (1 - lam) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have hmul : (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam) ≤
              (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow hcoeff
          exact Real.exp_le_exp.mpr hmul
        · have hlt1 : lam < 1 := lt_of_le_of_ne (not_lt.mp hgt1) hlam1
          exact (one_le_inv₀ (riccatiExp_pos γ α lam t)).mpr
            (riccatiExp_le_one_lt_three hγ1 hγ3 hα hlt1 ht)
      calc C ^ ((3 - γ) / 4) * E_min * (1 + t)⁻¹
          = C ^ ((3 - γ) / 4) * (1 + t)⁻¹ * E_min := by ring
        _ ≤ C ^ ((3 - γ) / 4) * (1 + t)⁻¹ * (riccatiExp γ α lam t)⁻¹ :=
          mul_le_mul_of_nonneg_left hE_ge (by positivity)
    rw [riccatiA2_apply, div_eq_mul_inv]
    calc phiA2Const K γ * C ^ ((3 - γ) / 4) * E_min * (1 + t)⁻¹
        = phiA2Const K γ * (C ^ ((3 - γ) / 4) * E_min * (1 + t)⁻¹) := by ring
      _ ≤ phiA2Const K γ *
            ((densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4) * (riccatiExp γ α lam t)⁻¹) :=
        mul_le_mul_of_nonneg_left hbase (phiA2Const_pos hK hγ1).le
      _ = (phiA2Const K γ * (densityBoundLt3 γ lam C t) ^ ((3 - γ) / 4)) *
            (riccatiExp γ α lam t)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hφ_ge (inv_pos.mpr (riccatiExp_pos γ α lam t)).le
  · push Not at hlam0
    have hE_min_eq : E_min = 1 := ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (by linarith)
    rw [hE_min_eq, mul_one]
    have hmu : 0 ≤ α * (3 * γ - 1) / (2 * (3 - γ)) + lam := by
      have h1 : -(α * (γ - 1) / (3 - γ)) ≤ lam := by
        have heq : -(α * (γ - 1) / (3 - γ)) = α * (γ - 1) / (γ - 3) := by
          field_simp [h3γ_ne, show 3 - γ ≠ 0 by linarith]; ring
        rwa [heq]
      have h2 : α * (3 * γ - 1) / (2 * (3 - γ)) - α * (γ - 1) / (3 - γ) =
          α * (γ + 1) / (2 * (3 - γ)) := by
        field_simp [show 3 - γ ≠ 0 by linarith]; ring
      have h3 : 0 ≤ α * (γ + 1) / (2 * (3 - γ)) :=
        div_nonneg (mul_nonneg hα (by linarith)) (by linarith)
      linarith
    exact riccatiA2_ge_div_one_add_of_mu_nonneg hK hγ1 hγ3 hlam0 hmu hC hτ ht hdens

/-- Pointwise lower bound `c / (1 + t) ≤ riccatiA2One` for `λ = 1` when
`densityBoundLt3 γ 1 C t ≤ τ⁻¹`. -/
theorem riccatiA2One_ge_div_one_add {K γ α C τ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC : 0 < C)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hdens : densityBoundLt3 γ 1 C t ≤ τ⁻¹) :
    (phiA2Const K γ * C ^ ((3 - γ) / 4)) / (1 + t) ≤
      riccatiA2One K γ α (phiFun K γ τ) t := by
  have h1t : 0 < 1 + t := by linarith
  have h3γ_ne : γ - 3 ≠ 0 := by linarith
  have hφ_ge := phi_a2_factor_ge_of_inv_tau_ge hK hγ1 hγ3 hτ (densityBoundLt3_pos hC ht) hdens
  have hd_eq : (densityBoundLt3 γ 1 C t) ^ ((3 - γ) / 4) = C ^ ((3 - γ) / 4) * (1 + t)⁻¹ := by
    rw [densityBoundLt3_apply, ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h,
      Real.mul_rpow hC.le (Real.rpow_nonneg h1t.le _), ← Real.rpow_mul h1t.le,
      show 4 / (γ - 3) * ((3 - γ) / 4) = -1 by field_simp [h3γ_ne]; ring, Real.rpow_neg_one]
  have hE_ge : 1 ≤ (riccatiExpOne γ α t)⁻¹ := by
    refine (one_le_inv₀ (riccatiExpOne_pos ht)).mpr ?_
    rw [riccatiExpOne_apply]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) (by linarith))
  rw [riccatiA2One_apply, div_eq_mul_inv]
  calc phiA2Const K γ * C ^ ((3 - γ) / 4) * (1 + t)⁻¹
      = (phiA2Const K γ * (densityBoundLt3 γ 1 C t) ^ ((3 - γ) / 4)) * 1 := by
        rw [hd_eq]; ring
    _ ≤ (kC K γ * (γ + 1)) / (2 * (γ - 1)) *
          (phiFun K γ τ) ^ (-((γ - 3) / (2 * (γ - 1)))) * (riccatiExpOne γ α t)⁻¹ :=
      mul_le_mul hφ_ge hE_ge zero_le_one
        (mul_nonneg (div_nonneg (mul_nonneg (kC_pos hK hγ1).le (by linarith)) (by linarith))
          (Real.rpow_nonneg (phiFun_pos hK hγ1 hτ).le _))

/-- Upper bound on `riccatiA0` on `[0, t₀]` for `1 < γ < 3` and `λ < 0`. -/
theorem riccatiA0_le_on_Icc_lt_three {K γ α lam C t₀ τ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam0 : lam < 0) (hC : 0 < C) (ht₀ : 0 ≤ t₀) (ht : t ∈ Icc 0 t₀)
    (hτ : 0 < τ) (hdens : densityBoundLt3 γ lam C t ≤ τ⁻¹) :
    riccatiA0 K γ α lam (phiFun K γ τ) t ≤
      (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
        (1 + t₀) ^ (-2 * lam) *
        (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
        (densityBoundLt3 γ lam C t₀) ^ ((γ - 3) / 4) := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  have ha : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  have hkc_pos : 0 < kC K γ := kC_pos hK hγ1
  have hden0 : 0 < kC K γ * (γ - 3) ^ 2 := mul_pos hkc_pos (sq_pos_of_ne_zero (by linarith))
  have hprod_nn : 0 ≤ lam * α * (γ - 1) * (γ - 3) := by
    have h1 : 0 ≤ lam * (γ - 3) := mul_nonneg_of_nonpos_of_nonpos hlam0.le (by linarith)
    have h2 : 0 ≤ α * (γ - 1) := mul_nonneg hα (by linarith)
    linarith [mul_nonneg h1 h2]
  have hnum_le : lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2 ≤
      lam * α * (γ - 1) * (γ - 3) := by
    have hrpow : (1 + t) ^ (lam - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hrpow hprod_nn
    have hsq : 0 ≤ α ^ 2 * (γ - 1) ^ 2 := by positivity
    linarith
  have hinv_rpow : ((1 + t) ^ (2 * lam))⁻¹ ≤ (1 + t₀) ^ (-2 * lam) := by
    rw [← Real.rpow_neg h1t.le, show -(2 * lam) = -2 * lam by ring]
    exact Real.rpow_le_rpow h1t.le (by linarith [ht.2]) (by linarith)
  have hfrac_le : (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
      (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) ≤
      (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) * (1 + t₀) ^ (-2 * lam) := by
    have hdiv1 : (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
        (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) ≤
        (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) :=
      div_le_div_of_nonneg_right hnum_le
        (mul_pos hden0 (Real.rpow_pos_of_pos h1t _)).le
    have heq : (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) =
        (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) * ((1 + t) ^ (2 * lam))⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    exact hdiv1.trans (heq ▸ mul_le_mul_of_nonneg_left hinv_rpow (div_nonneg hprod_nn hden0.le))
  have hφ_le : (phiFun K γ τ) ^ ((γ - 3) / (2 * (γ - 1))) ≤
      (2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
        (densityBoundLt3 γ lam C t₀) ^ ((γ - 3) / 4) := by
    have hexp : (γ - 1) / 2 * ((γ - 3) / (2 * (γ - 1))) = (γ - 3) / 4 := by
      field_simp [hγ1_ne]; ring
    rw [phiFun_eq_inv_rpow hτ, Real.mul_rpow ha.le (Real.rpow_nonneg (inv_nonneg.mpr hτ.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr hτ.le), hexp]
    have hd_le : densityBoundLt3 γ lam C t₀ ≤ τ⁻¹ :=
      (densityBoundLt3_le_of_le hγ3 hC ht.1 ht.2).trans hdens
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (densityBoundLt3_pos hC ht₀) hd_le (by linarith))
      (Real.rpow_pos_of_pos ha _).le
  have hE_le : riccatiExp γ α lam t ≤ 1 :=
    riccatiExp_le_one_lt_three hγ1 hγ3 hα (by linarith) ht.1
  have hrhs_nn : 0 ≤ (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
      (1 + t₀) ^ (-2 * lam) :=
    mul_nonneg (div_nonneg hprod_nn hden0.le) (Real.rpow_nonneg (by linarith) _)
  rw [riccatiA0_apply]
  have hstep1 :
      (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) *
          (phiFun K γ τ) ^ ((γ - 3) / (2 * (γ - 1))) ≤
        (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
          (1 + t₀) ^ (-2 * lam) *
          ((2 * Real.sqrt (K * γ) / (γ - 1)) ^ ((γ - 3) / (2 * (γ - 1))) *
            (densityBoundLt3 γ lam C t₀) ^ ((γ - 3) / 4)) :=
    (mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_pos_of_pos (phiFun_pos hK hγ1 hτ) _).le).trans
      (mul_le_mul_of_nonneg_left hφ_le hrhs_nn)
  have hstep2 :=
    (mul_le_mul_of_nonneg_right hstep1 (riccatiExp_pos γ α lam t).le).trans
      (mul_le_mul_of_nonneg_left hE_le
        (mul_nonneg hrhs_nn (mul_nonneg (Real.rpow_pos_of_pos ha _).le
          (Real.rpow_pos_of_pos (densityBoundLt3_pos hC ht₀) _).le)))
  simpa only [mul_one, mul_assoc] using hstep2

/-- Uniform lower bound on `riccatiA2` on `[0, t₁]` for `1 < γ < 3` and `λ < 0`. -/
theorem riccatiA2_ge_on_Icc_lt_three_neg {K γ α lam C t₁ τ t : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam0 : lam < 0) (hC : 0 < C) (ht₁ : 0 ≤ t₁) (ht : t ∈ Icc 0 t₁)
    (hτ : 0 < τ) (hdens : densityBoundLt3 γ lam C t ≤ τ⁻¹) :
    phiA2Const K γ * (densityBoundLt3 γ lam C t₁) ^ ((3 - γ) / 4) ≤
      riccatiA2 K γ α lam (phiFun K γ τ) t := by
  have hd_le : densityBoundLt3 γ lam C t₁ ≤ τ⁻¹ :=
    (densityBoundLt3_le_of_le hγ3 hC ht.1 ht.2).trans hdens
  have hφ_ge := phi_a2_factor_ge_of_inv_tau_ge hK hγ1 hγ3 hτ (densityBoundLt3_pos hC ht₁) hd_le
  have hE_ge : 1 ≤ (riccatiExp γ α lam t)⁻¹ :=
    (one_le_inv₀ (riccatiExp_pos γ α lam t)).mpr
      (riccatiExp_le_one_lt_three hγ1 hγ3 hα (by linarith) ht.1)
  rw [riccatiA2_apply]
  calc phiA2Const K γ * (densityBoundLt3 γ lam C t₁) ^ ((3 - γ) / 4)
      = (phiA2Const K γ * (densityBoundLt3 γ lam C t₁) ^ ((3 - γ) / 4)) * 1 := by ring
    _ ≤ _ := mul_le_mul hφ_ge hE_ge zero_le_one
        (mul_nonneg (div_nonneg (mul_nonneg (kC_pos hK hγ1).le (by linarith)) (by linarith))
          (Real.rpow_nonneg (phiFun_pos hK hγ1 hτ).le _))

/-! ### Theorem 2.1 (`\ref{thm1.2}`, `1 < γ < 3` and `λ ≥ α(γ - 1)/(γ - 3)`, including `λ = 1`) -/

/-- Converts strict initial inequality (1.5-2) or (1.5-3) into negativity of the initial Riccati
parenthesis. -/
private lemma riccati_init_neg_of_lt_threshold {K γ α φ₀ D : ℝ}
    (hγ1 : 1 < γ) (hγ3 : γ < 3) (hφ₀ : 0 < φ₀)
    (hD : D < -(α * (γ - 1) / (kC K γ * (3 - γ))) * φ₀ ^ (-(2 / (γ - 1)))) :
    φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D -
      (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) < 0 := by
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  have hexp : (γ + 1) / (2 * (γ - 1)) + -(2 / (γ - 1)) = (γ - 3) / (2 * (γ - 1)) := by
    field_simp [hγ1_ne]; ring
  have hmul := mul_lt_mul_of_pos_left hD (Real.rpow_pos_of_pos hφ₀ ((γ + 1) / (2 * (γ - 1))))
  have hrhs : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) *
      (-(α * (γ - 1) / (kC K γ * (3 - γ))) * φ₀ ^ (-(2 / (γ - 1)))) =
      (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) := by
    rw [mul_left_comm, ← Real.rpow_add hφ₀, hexp]
    congr 1
    have h1 : 3 - γ ≠ 0 := by linarith
    have h2 : γ - 3 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  linarith

/-- Contradiction from a pure logarithmic-decay Riccati inequality `Y' ≤ -(c_min / (1 + t)) Y²`
past `T_max = exp(-1 / (c_min * y₀) + 1) - 1`. -/
private lemma blowup_of_div_one_add_riccati {c_min y₀ : ℝ} {Y Y' : ℝ → ℝ}
    (hc_min : 0 < c_min) (hy₀ : y₀ < 0)
    (hY0 : Y 0 = y₀)
    (hY_cont : ContinuousOn Y (Icc 0 (Real.exp (-1 / (c_min * y₀) + 1) - 1)))
    (hY_deriv : ∀ t ∈ Icc 0 (Real.exp (-1 / (c_min * y₀) + 1) - 1),
      HasDerivWithinAt Y (Y' t) (Icc 0 (Real.exp (-1 / (c_min * y₀) + 1) - 1)) t)
    (hY_ineq : ∀ t ∈ Ioo 0 (Real.exp (-1 / (c_min * y₀) + 1) - 1),
      Y' t ≤ -(c_min / (1 + t)) * (Y t) ^ 2) : False := by
  set T_max : ℝ := Real.exp (-1 / (c_min * y₀) + 1) - 1
  have hcy : c_min * y₀ < 0 := mul_neg_of_pos_of_neg hc_min hy₀
  have hpos_arg : 0 < -1 / (c_min * y₀) := div_pos_of_neg_of_neg (by norm_num) hcy
  have hT_pos : 0 < T_max := by
    have hgt1 : 1 < Real.exp (-1 / (c_min * y₀) + 1) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    dsimp only [T_max]; linarith
  have ha_cont : ContinuousOn (fun s : ℝ ↦ c_min / (1 + s)) (Icc 0 T_max) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun s hs ↦ by linarith [hs.1]
  have ha_nn : ∀ s ∈ Icc 0 T_max, 0 ≤ c_min / (1 + s) := fun s hs ↦
    div_nonneg hc_min.le (by linarith [hs.1])
  have hint : -1 / Y 0 < ∫ s in (0 : ℝ)..T_max, c_min / (1 + s) := by
    rw [integral_const_div_one_add hT_pos.le,
      show 1 + T_max = Real.exp (-1 / (c_min * y₀) + 1) by dsimp only [T_max]; ring,
      Real.log_exp, hY0]
    have h1 : c_min * (-1 / (c_min * y₀) + 1) = -1 / y₀ + c_min := by
      field_simp [hc_min.ne', hy₀.ne']
    linarith
  exact riccati_var_coeff_pure_blowup hT_pos hY_cont hY_deriv ha_cont ha_nn hY_ineq
    (hY0.symm ▸ hy₀) hint

/-- Core uniform lifespan bound for `1 < γ < 3` and `λ ≥ α(γ - 1)/(γ - 3)` (including `λ = 1`)
parameterized by the one-sided initial slope constant `C₁`. -/
private lemma thm1_2_core {K γ α lam C₀ : ℝ} (C₁ : ℝ)
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (hC₀ : 0 < C₀)
    {τ₀ u₀ : ℝ → ℝ} (hinv_τ₀ : ∀ x, C₀⁻¹ < τ₀ x)
    (hdata : ∃ x₀,
      deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1))) ∨
      deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))) :
    ∃ T_max > 0, ∀ {T : ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitOneSided K γ C₀ C₁ τ₀ u₀ →
      T ≤ T_max := by
  have hγ3_ne : γ ≠ 3 := by linarith
  obtain ⟨C, hC, hdens_all⟩ :=
    density_lower_bound_lt_three_oneSided lam C₁ hK hγ1 hγ3 hα hC₀
  obtain ⟨x₀, hx₀⟩ := hdata
  have hτ₀_pos : 0 < τ₀ x₀ := lt_trans (inv_pos.mpr hC₀) (hinv_τ₀ x₀)
  have hφ₀_pos : 0 < phiFun K γ (τ₀ x₀) := phiFun_pos hK hγ1 hτ₀_pos
  set D₀ : ℝ :=
    if deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))
    then deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀
    else deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀
  have hD₀_lt : D₀ <
      -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1))) := by
    dsimp only [D₀]; split_ifs with hif
    · exact hif
    · exact hx₀.resolve_left hif
  by_cases hlam1 : lam = 1
  · subst hlam1
    set c_min : ℝ := phiA2Const K γ * C ^ ((3 - γ) / 4)
    have hc_min : 0 < c_min := mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)
    set y₀ : ℝ := (phiFun K γ (τ₀ x₀)) ^ ((γ + 1) / (2 * (γ - 1))) * D₀ -
      (α * (γ - 1)) / (kC K γ * (γ - 3)) *
        (phiFun K γ (τ₀ x₀)) ^ ((γ - 3) / (2 * (γ - 1)))
    have hy₀ : y₀ < 0 := riccati_init_neg_of_lt_threshold hγ1 hγ3 hφ₀_pos hD₀_lt
    set T_max : ℝ := Real.exp (-1 / (c_min * y₀) + 1) - 1
    have hT_pos : 0 < T_max := by
      have hcy : c_min * y₀ < 0 := mul_neg_of_pos_of_neg hc_min hy₀
      have hpos : 0 < -1 / (c_min * y₀) := div_pos_of_neg_of_neg (by norm_num) hcy
      have hgt1 : 1 < Real.exp (-1 / (c_min * y₀) + 1) := Real.one_lt_exp_iff.mpr (by linarith)
      dsimp only [T_max]; linarith
    refine ⟨T_max, hT_pos, fun {T τ u} h hinit ↦ ?_⟩
    by_contra hT; push Not at hT
    have ht₁ : T_max ∈ Ico 0 T := ⟨hT_pos.le, hT⟩
    have h0_icc : (0 : ℝ) ∈ Icc 0 T_max := ⟨le_rfl, hT_pos.le⟩
    have hdens := hdens_all h hinit
    by_cases hif : deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))
    · obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_fwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
      have hY_d := lem1_2_lam_one_fwd hK hγ1 hγ3_ne h ht₁ hγ_cont hγ_deriv
      have hY0 : (fun s ↦ riccatiYOne K γ α τ u (γ_f s) s) 0 = y₀ := by
        have hD_eq : D₀ = deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hif hnot
        dsimp only
        rw [hγ0, riccatiYOne_apply, h.init_τ x₀, h.px_riemannW_zero x₀, riccatiExpOne_apply,
          add_zero, Real.one_rpow, mul_one, mul_one, ← hD_eq]
      exact blowup_of_div_one_add_riccati (Y := fun s ↦ riccatiYOne K γ α τ u (γ_f s) s)
        hc_min hy₀ hY0 (fun t ht ↦ (hY_d t ht).continuousWithinAt) hY_d fun t ht ↦ by
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
          have ha0 := riccatiA0One_nonpos_lt_three (K := K) (α := α) hK hγ1 hγ3 hα ht.1.le
            (phiFun_pos hK hγ1 (h.pos_τ (γ_f t) t ht_ico))
          have ha2 : c_min / (1 + t) ≤ riccatiA2One K γ α (phiFun K γ (τ (γ_f t, t))) t :=
            riccatiA2One_ge_div_one_add (K := K) (α := α) hK hγ1 hγ3 hα hC
              (h.pos_τ (γ_f t) t ht_ico) ht.1.le (hdens (γ_f t) t ht_ico)
          have hmul := mul_le_mul_of_nonneg_right ha2
            (sq_nonneg (riccatiYOne K γ α τ u (γ_f t) t))
          linarith
    · obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_bwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
      have hQ_d := lem1_2_lam_one_bwd hK hγ1 hγ3_ne h ht₁ hγ_cont hγ_deriv
      have hQ0 : (fun s ↦ riccatiQOne K γ α τ u (γ_b s) s) 0 = y₀ := by
        have hD_eq : D₀ = deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ :=
          ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hif
        dsimp only
        rw [hγ0, riccatiQOne_apply, h.init_τ x₀, h.px_riemannZ_zero x₀, riccatiExpOne_apply,
          add_zero, Real.one_rpow, mul_one, mul_one, ← hD_eq]
      exact blowup_of_div_one_add_riccati (Y := fun s ↦ riccatiQOne K γ α τ u (γ_b s) s)
        hc_min hy₀ hQ0 (fun t ht ↦ (hQ_d t ht).continuousWithinAt) hQ_d fun t ht ↦ by
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
          have ha0 := riccatiA0One_nonpos_lt_three (K := K) (α := α) hK hγ1 hγ3 hα ht.1.le
            (phiFun_pos hK hγ1 (h.pos_τ (γ_b t) t ht_ico))
          have ha2 : c_min / (1 + t) ≤ riccatiA2One K γ α (phiFun K γ (τ (γ_b t, t))) t :=
            riccatiA2One_ge_div_one_add (K := K) (α := α) hK hγ1 hγ3 hα hC
              (h.pos_τ (γ_b t) t ht_ico) ht.1.le (hdens (γ_b t) t ht_ico)
          have hmul := mul_le_mul_of_nonneg_right ha2
            (sq_nonneg (riccatiQOne K γ α τ u (γ_b t) t))
          linarith
  · set E_min : ℝ := if 1 < lam then (riccatiExp γ α lam 0)⁻¹ else 1
    have hE_min_pos : 0 < E_min := by
      dsimp only [E_min]; split_ifs
      · exact inv_pos.mpr (riccatiExp_pos γ α lam 0)
      · exact one_pos
    set c_min : ℝ := phiA2Const K γ * C ^ ((3 - γ) / 4) * E_min
    have hc_min : 0 < c_min :=
      mul_pos (mul_pos (phiA2Const_pos hK hγ1) (Real.rpow_pos_of_pos hC _)) hE_min_pos
    set y₀ : ℝ :=
      ((phiFun K γ (τ₀ x₀)) ^ ((γ + 1) / (2 * (γ - 1))) * D₀ -
        (α * (γ - 1)) / (kC K γ * (γ - 3)) *
          (phiFun K γ (τ₀ x₀)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExp γ α lam 0
    have hy₀ : y₀ < 0 := mul_neg_of_neg_of_pos
      (riccati_init_neg_of_lt_threshold hγ1 hγ3 hφ₀_pos hD₀_lt) (riccatiExp_pos γ α lam 0)
    set T_max : ℝ := Real.exp (-1 / (c_min * y₀) + 1) - 1
    have hT_pos : 0 < T_max := by
      have hcy : c_min * y₀ < 0 := mul_neg_of_pos_of_neg hc_min hy₀
      have hpos : 0 < -1 / (c_min * y₀) := div_pos_of_neg_of_neg (by norm_num) hcy
      have hgt1 : 1 < Real.exp (-1 / (c_min * y₀) + 1) := Real.one_lt_exp_iff.mpr (by linarith)
      dsimp only [T_max]; linarith
    refine ⟨T_max, hT_pos, fun {T τ u} h hinit ↦ ?_⟩
    by_contra hT; push Not at hT
    have ht₁ : T_max ∈ Ico 0 T := ⟨hT_pos.le, hT⟩
    have h0_icc : (0 : ℝ) ∈ Icc 0 T_max := ⟨le_rfl, hT_pos.le⟩
    have hdens := hdens_all h hinit
    by_cases hif : deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))
    · obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_fwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
      have hY_d := lem1_2_fwd hK hγ1 hγ3_ne hlam1 h ht₁ hγ_cont hγ_deriv
      have hY0 : (fun s ↦ riccatiY K γ α lam τ u (γ_f s) s) 0 = y₀ := by
        have hD_eq : D₀ = deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hif hnot
        dsimp only
        rw [hγ0, riccatiY_apply, h.init_τ x₀, h.px_riemannW_zero x₀, add_zero, Real.one_rpow,
          mul_one, ← hD_eq]
      exact blowup_of_div_one_add_riccati (Y := fun s ↦ riccatiY K γ α lam τ u (γ_f s) s)
        hc_min hy₀ hY0 (fun t ht ↦ (hY_d t ht).continuousWithinAt) hY_d fun t ht ↦ by
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
          have ha0 := riccatiA0_nonpos_of_lam_ge (K := K) hK hγ1 hγ3 hα hlam ht.1.le
            (phiFun_pos hK hγ1 (h.pos_τ (γ_f t) t ht_ico))
          have ha2 : c_min / (1 + t) ≤ riccatiA2 K γ α lam (phiFun K γ (τ (γ_f t, t))) t :=
            riccatiA2_ge_div_one_add (K := K) hK hγ1 hγ3 hα hlam hlam1 hC
              (h.pos_τ (γ_f t) t ht_ico) ht.1.le (hdens (γ_f t) t ht_ico)
          have hmul := mul_le_mul_of_nonneg_right ha2
            (sq_nonneg (riccatiY K γ α lam τ u (γ_f t) t))
          linarith
    · obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_bwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
      have hQ_d := lem1_2_bwd hK hγ1 hγ3_ne hlam1 h ht₁ hγ_cont hγ_deriv
      have hQ0 : (fun s ↦ riccatiQ K γ α lam τ u (γ_b s) s) 0 = y₀ := by
        have hD_eq : D₀ = deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ :=
          ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hif
        dsimp only
        rw [hγ0, riccatiQ_apply, h.init_τ x₀, h.px_riemannZ_zero x₀, add_zero, Real.one_rpow,
          mul_one, ← hD_eq]
      exact blowup_of_div_one_add_riccati (Y := fun s ↦ riccatiQ K γ α lam τ u (γ_b s) s)
        hc_min hy₀ hQ0 (fun t ht ↦ (hQ_d t ht).continuousWithinAt) hQ_d fun t ht ↦ by
          have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hT⟩
          have ha0 := riccatiA0_nonpos_of_lam_ge (K := K) hK hγ1 hγ3 hα hlam ht.1.le
            (phiFun_pos hK hγ1 (h.pos_τ (γ_b t) t ht_ico))
          have ha2 : c_min / (1 + t) ≤ riccatiA2 K γ α lam (phiFun K γ (τ (γ_b t, t))) t :=
            riccatiA2_ge_div_one_add (K := K) hK hγ1 hγ3 hα hlam hlam1 hC
              (h.pos_τ (γ_b t) t ht_ico) ht.1.le (hdens (γ_b t) t ht_ico)
          have hmul := mul_le_mul_of_nonneg_right ha2
            (sq_nonneg (riccatiQ K γ α lam τ u (γ_b t) t))
          linarith

/-- Theorem 2.1 (`\ref{thm1.2}`) under one-sided rarefaction bounds (`InitOneSided`): for
`1 < γ < 3` and `λ ≥ α(γ - 1)/(γ - 3)` (including `λ = 1`), any initial data `(τ₀, u₀)` satisfying
`InitOneSided` and either (1.5-2) or (1.5-3) admits an explicit finite lifespan upper bound
`T_max > 0` independent of `(T, τ, u)`. -/
theorem thm1_2_oneSided {K γ α lam C₀ C₁ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (hC₀ : 0 < C₀)
    {τ₀ u₀ : ℝ → ℝ} (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀)
    (hdata : ∃ x₀,
      deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1))) ∨
      deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))) :
    ∃ T_max > 0, ∀ {T : ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u → T ≤ T_max := by
  obtain ⟨T_max, hT_pos, hbd⟩ :=
    thm1_2_core C₁ hK hγ1 hγ3 hα hlam hC₀ hinit.inv_lt_τ₀ hdata
  exact ⟨T_max, hT_pos, fun h ↦ hbd h hinit⟩

/-- Theorem 2.1 (`\ref{thm1.2}`, Sui–Yu finite-time singularity formation for `1 < γ < 3` and
`λ ≥ α(γ - 1)/(γ - 3)`, including `λ = 1`): under initial-data bound (1.10) and either (1.5-2) or
(1.5-3), there exists `T_max > 0` depending only on `(K, γ, α, λ, C₀, τ₀, u₀)` such that every
classical `C¹` Euler solution on `ℝ × [0, T)` satisfies `T ≤ T_max`. -/
theorem thm1_2 {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (hC₀ : 0 < C₀)
    {τ₀ u₀ : ℝ → ℝ} (hinit : InitBound110 C₀ τ₀ u₀)
    (hdata : ∃ x₀,
      deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1))) ∨
      deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))) :
    ∃ T_max > 0, ∀ {T : ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u → T ≤ T_max := by
  obtain ⟨T_max, hT_pos, hbd⟩ := thm1_2_core
    (C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀)
    hK hγ1 hγ3 hα hlam hC₀ hinit.inv_lt_τ₀ hdata
  exact ⟨T_max, hT_pos, fun h ↦ hbd h (hinit.toInitOneSided hK hγ1 h.contDiff_τ₀)⟩

/-- Corollary of Theorem 2.1 (`\ref{thm1.2}`): no global `C¹` Euler solution exists when
`1 < γ < 3`, `λ ≥ α(γ - 1)/(γ - 3)` (including `λ = 1`), and `(τ₀, u₀)` satisfies (1.10) together
with (1.5-2) or (1.5-3). -/
theorem thm1_2_no_global_solution {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (hlam : α * (γ - 1) / (γ - 3) ≤ lam) (hC₀ : 0 < C₀)
    {τ₀ u₀ : ℝ → ℝ} (hinit : InitBound110 C₀ τ₀ u₀)
    (hdata : ∃ x₀,
      deriv u₀ x₀ + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1))) ∨
      deriv u₀ x₀ - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x₀ <
        -(α * (γ - 1) / (kC K γ * (3 - γ))) * (phiFun K γ (τ₀ x₀)) ^ (-(2 / (γ - 1)))) :
    ¬ ∃ τ u : ℝ × ℝ → ℝ, ∀ T > 0, IsEulerSolution K γ α lam T τ₀ u₀ τ u := by
  obtain ⟨T_max, hT_pos, hbd⟩ := thm1_2 hK hγ1 hγ3 hα hlam hC₀ hinit hdata
  rintro ⟨τ, u, hglob⟩
  linarith [hbd (hglob (T_max + 1) (by linarith))]

/-! ### Gradient blow-up bridge (`1 < γ < 3`, `λ = 1`) and `thm1_2` non-vacuity -/

/-- Shared divergence lemma for `1 < γ < 3`: when `0 < φ_min ≤ φ(t) ≤ M₀` on `[0, T)` and `E` is
continuous and positive on `[0, T]`, divergence of the Riccati combination to `-∞` as `t → T⁻`
forces `|D(t)| → +∞`. -/
theorem tendsto_abs_atTop_of_riccati_atBot_lt_three
    {K γ α lam T φ_min M₀ : ℝ} {φ D E : ℝ → ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hT : 0 < T)
    (hφ_min : 0 < φ_min) (hM₀ : 0 < M₀)
    (hE_cont : ContinuousOn E (Icc 0 T)) (hE_pos : ∀ t ∈ Icc 0 T, 0 < E t)
    (hφ : ∀ t ∈ Ico 0 T, φ_min ≤ φ t ∧ φ t ≤ M₀)
    (hY : Tendsto
      (fun t ↦ (φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
          φ t ^ ((γ - 3) / (2 * (γ - 1)))) * E t)
      (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |D t|) (nhdsWithin T (Iio T)) atTop := by
  obtain ⟨tE, htE_mem, htE_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hE_cont
  set E_max : ℝ := E tE
  have hE_max_pos : 0 < E_max := hE_pos tE htE_mem
  have hE_le : ∀ t ∈ Icc 0 T, E t ≤ E_max := fun t ht ↦ htE_max ht
  set A : ℝ := M₀ ^ ((γ + 1) / (2 * (γ - 1))) * E_max
  have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos hM₀ _) hE_max_pos
  let Y : ℝ → ℝ := fun t ↦ (φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
    (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
      φ t ^ ((γ - 3) / (2 * (γ - 1)))) * E t
  have htend : Tendsto (fun t ↦ A⁻¹ * (-Y t)) (nhdsWithin T (Iio T)) atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hA_pos) (tendsto_neg_atBot_atTop.comp hY)
  refine tendsto_atTop_mono' (nhdsWithin T (Iio T)) ?_ htend
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨hφ_ge, hφ_le⟩ := hφ t ht_ico
  have hφ_pos : 0 < φ t := lt_of_lt_of_le hφ_min hφ_ge
  have hφp_le : φ t ^ ((γ + 1) / (2 * (γ - 1))) ≤ M₀ ^ ((γ + 1) / (2 * (γ - 1))) :=
    Real.rpow_le_rpow hφ_pos.le hφ_le (div_nonneg (by linarith) (by linarith))
  have hterm1 : -(M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t|) ≤
      φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (D t))
      (Real.rpow_pos_of_pos hφ_pos ((γ + 1) / (2 * (γ - 1)))).le
    have h2 := mul_le_mul_of_nonneg_right hφp_le (abs_nonneg (D t))
    linarith
  have hterm2_nonneg : 0 ≤ -((α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
      φ t ^ ((γ - 3) / (2 * (γ - 1)))) := by
    have hden_neg : kC K γ * (γ - 3) * (1 + t) ^ lam < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (kC_pos hK hγ1) (by linarith))
        (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
    have hfrac_nonpos : (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) hden_neg.le
    exact neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg hfrac_nonpos (Real.rpow_pos_of_pos hφ_pos _).le)
  have hinner : -(M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t|) ≤
      φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
          φ t ^ ((γ - 3) / (2 * (γ - 1))) := by linarith
  have hY_ge : -(A * |D t|) ≤ Y t := by
    have h1 := mul_le_mul_of_nonneg_right hinner (hE_pos t ht_icc).le
    have h2 := mul_le_mul_of_nonneg_left (hE_le t ht_icc)
      (mul_nonneg (Real.rpow_pos_of_pos hM₀ ((γ + 1) / (2 * (γ - 1)))).le (abs_nonneg (D t)))
    have h3 : (M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t|) * E_max = A * |D t| := by
      dsimp only [A]; ring
    dsimp only [Y]; linarith
  have hmul : A⁻¹ * (-Y t) ≤ A⁻¹ * (A * |D t|) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hA_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hmul

/-- Gradient blow-up link for `1 < γ < 3` and critical damping `λ = 1`: under `InitBound110`, if
either `riccatiYOne` or `riccatiQOne` diverges to `-∞` along a curve `γ_c` as `t → T⁻`, then
`|u_x(γ_c(t), t)| + |τ_x(γ_c(t), t)| → +∞`. -/
theorem thm1_2_grad_blowup_lam_one_of_riccati_atBot {K γ α T C₀ : ℝ} {τ₀ u₀ γ_c : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α 1 T τ₀ u₀ τ u) (hinit : InitBound110 C₀ τ₀ u₀)
    (hYQ : Tendsto (fun t ↦ riccatiYOne K γ α τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot ∨
      Tendsto (fun t ↦ riccatiQOne K γ α τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (γ_c t) t| + |px τ (γ_c t) t|) (nhdsWithin T (Iio T)) atTop := by
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hinit.pos_C₀
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit.toInitBound17 le_rfl).2
  obtain ⟨C, hC, hdens⟩ := density_lower_bound_lt_three (K := K) (γ := γ) (α := α) (C₀ := C₀)
    1 hK hγ1 hγ3 hα hinit.pos_C₀
  set d_min : ℝ := densityBoundLt3 γ 1 C T
  have hd_min : 0 < d_min := densityBoundLt3_pos hC h.pos_T.le
  set φ_min : ℝ := (2 * Real.sqrt (K * γ) / (γ - 1)) * d_min ^ ((γ - 1) / 2)
  have hφ_min : 0 < φ_min := mul_pos
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith))
    (Real.rpow_pos_of_pos hd_min _)
  have hφ : ∀ t ∈ Ico 0 T,
      φ_min ≤ phiFun K γ (τ (γ_c t, t)) ∧ phiFun K γ (τ (γ_c t, t)) ≤ M₀ := by
    intro t ht
    refine ⟨?_, (hbdd (γ_c t) t ht).2.2⟩
    have hd_le : d_min ≤ (τ (γ_c t, t))⁻¹ :=
      (densityBoundLt3_le_of_le hγ3 hC ht.1 ht.2.le).trans (hdens h hinit (γ_c t) t ht)
    rw [phiFun_eq_inv_rpow (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd_min.le hd_le (div_nonneg (by linarith) two_pos.le))
      (div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (by linarith))
  have hE_cont : ContinuousOn (riccatiExpOne γ α) (Icc 0 T) := by
    rw [riccatiExpOne_def]
    exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1])
  have hc_bdd : ∀ t ∈ Ico 0 T,
      soundSpeed K γ (τ (γ_c t, t)) ≤ kC K γ * M₀ ^ ((γ + 1) / (γ - 1)) := by
    intro t ht
    rw [soundSpeed_eq_kC_mul_phi_rpow hK hγ1 (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht)).le (hφ t ht).2
        (div_nonneg (by linarith) (by linarith)))
      (kC_pos hK hγ1).le
  rcases hYQ with hY | hQ
  · exact tendsto_grad_atTop_of_abs_riemannW_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot_lt_three (lam := 1) hK hγ1 hγ3 hα h.pos_T hφ_min hM₀
        hE_cont (fun t ht ↦ riccatiExpOne_pos ht.1) hφ
        (by simpa only [riccatiYOne_apply, Real.rpow_one] using hY)
  · exact tendsto_grad_atTop_of_abs_riemannZ_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot_lt_three (lam := 1) hK hγ1 hγ3 hα h.pos_T hφ_min hM₀
        hE_cont (fun t ht ↦ riccatiExpOne_pos ht.1) hφ
        (by simpa only [riccatiQOne_apply, Real.rpow_one] using hQ)

/-- Explicit `C¹` initial-data witness satisfying the full `C¹` bound `InitBound110 10 τ₀ u₀`
together with the literal Theorem 2.1 (`\ref{thm1.2}`) compression condition (1.5-2) at `x₀ = 0`
when `K = 1 / 2`, `γ = 2`, `α = 0`, `λ = 0`: `τ₀(x) = 1 / 5 + (1 / 20) sin (200 x)` and
`u₀(x) = 0` give `φ_x(0) < 0`. -/
theorem thm1_2_init110_hypotheses_inhabited :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound110 10 τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun (1 / 2) 2 (τ₀ ξ)) 0 < 0 := by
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
  have hdφ0 : deriv (fun ξ ↦ phiFun (1 / 2) 2 (τ₀ ξ)) 0 < 0 := by
    have hcomp : HasDerivAt (fun ξ ↦ phiFun (1 / 2) 2 (τ₀ ξ))
        (-soundSpeed (1 / 2) 2 (τ₀ 0) * (10 * Real.cos (200 * 0))) 0 :=
      (hasDerivAt_phiFun (by norm_num) (by rw [hτ₀_val0]; norm_num)).comp 0 (hτ₀_d 0)
    rw [hcomp.deriv, mul_zero, Real.cos_zero, mul_one]
    have hcs : 0 < soundSpeed (1 / 2) 2 (τ₀ 0) :=
      soundSpeed_pos (by norm_num) (by norm_num) (by rw [hτ₀_val0]; norm_num)
    linarith
  have hdu0 : deriv u₀ 0 = 0 := deriv_const 0 _
  have hsin_cd : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sin (200 * x)) :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)
  refine ⟨τ₀, u₀, contDiff_const.add (contDiff_const.mul hsin_cd), contDiff_const,
    { pos_C₀ := by norm_num
      abs_u₀_le := fun _ ↦ by simp [u₀]
      abs_deriv_u₀_le := fun x ↦ by
        rw [show deriv u₀ x = 0 from deriv_const x _]; norm_num
      abs_τ₀_le := fun x ↦ by
        have hs := abs_le.mp (Real.abs_sin_le_one (200 * x))
        rw [abs_le]; dsimp only [τ₀]; constructor <;> linarith
      abs_deriv_τ₀_le := fun x ↦ by
        rw [(hτ₀_d x).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        calc (10 : ℝ) * |Real.cos (200 * x)| ≤ 10 * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
          _ = 10 := mul_one _
      inv_lt_τ₀ := fun x ↦ by
        have hs := (abs_le.mp (Real.abs_sin_le_one (200 * x))).1
        dsimp only [τ₀]; linarith },
    by linarith⟩

end Papers.arxiv_2201_07957

end
