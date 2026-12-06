module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.HalfPlaneInversion
public import Papers.arxiv_2202_06339.Model

import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Shared Analytical Objects: Duhamel Field, Delay and Renewal Kernels, and Laplace Transforms

This module defines and establishes basic analytical properties of the time-domain and
Laplace-domain quantities used across the scalar delay differential equation, renewal equation,
resolvent pole analysis, and moving-frame radiation asymptotics of J. Douglas Wright's model of
radiating solitary waves (`arXiv:2202.06339v1`).

For a real solitary-wave profile `q : ℝ → ℝ`, oscillator frequency `ω : ℝ`, initial field
`ψ₀ : ℝ → ℂ`, and amplitude trajectory `a : ℝ → ℝ`, this file introduces:
- the Duhamel oscillator formula `duhamelField` and canonical spacetime field `spacetimeField`,
- the autocorrelation `autoCorr` (`q ⋆ q`), oscillatory forcing `forcingJ` (`j_ω`), delay kernel
  `delayKernel` (`k_ω`), integrated forcing `integratedForcing` (`f_ω`), renewal kernel
  `renewalKernel` (`φ_ω`), and fundamental amplitude `fundAmp` (`v_ω`),
- the unilateral complex Laplace transforms `laplaceKernel` (`K_ω`), `laplaceResolv` (`V_ω`),
  `laplaceForcing` (`J_ω`), `shiftedLaplace` (`Q_l`), and moving-frame profile
  `asymptoticProfile` (`σ_ω`),
- the `L¹` Fourier convolution identity for `q ⋆ q`, evaluation of `K_ω(0)`, and long-time limit
  of `φ_ω(t)` in Lean with standard axioms.

## Main declarations

- **Duhamel and spacetime fields**: `Papers.arxiv_2202_06339.duhamelField`,
  `Papers.arxiv_2202_06339.duhamelField_def`, `Papers.arxiv_2202_06339.duhamelField_zero_time`,
  `Papers.arxiv_2202_06339.duhamelField_zero_data`, `Papers.arxiv_2202_06339.spacetimeField`,
  `Papers.arxiv_2202_06339.spacetimeField_def`,
  `Papers.arxiv_2202_06339.spacetimeField_zero_time`.
- **Autocorrelation, kernels, forcing, and fundamental amplitude**:
  `Papers.arxiv_2202_06339.autoCorr`, `Papers.arxiv_2202_06339.autoCorr_def`,
  `Papers.arxiv_2202_06339.autoCorr_zero_profile`, `Papers.arxiv_2202_06339.autoCorr_neg`,
  `Papers.arxiv_2202_06339.autoCorr_eq_inner`,
  `Papers.arxiv_2202_06339.autoCorr_zero_eq_norm_sq`,
  `Papers.arxiv_2202_06339.continuous_autoCorr`, `Papers.arxiv_2202_06339.abs_autoCorr_le`,
  `Papers.arxiv_2202_06339.forcingJ`, `Papers.arxiv_2202_06339.forcingJ_def`,
  `Papers.arxiv_2202_06339.forcingJ_zero_init`, `Papers.arxiv_2202_06339.continuous_forcingJ`,
  `Papers.arxiv_2202_06339.abs_forcingJ_le`, `Papers.arxiv_2202_06339.delayKernel`,
  `Papers.arxiv_2202_06339.delayKernel_def`, `Papers.arxiv_2202_06339.delayKernel_neg`,
  `Papers.arxiv_2202_06339.delayKernel_zero_time`,
  `Papers.arxiv_2202_06339.continuous_delayKernel`,
  `Papers.arxiv_2202_06339.abs_delayKernel_le`, `Papers.arxiv_2202_06339.integratedForcing`,
  `Papers.arxiv_2202_06339.integratedForcing_def`,
  `Papers.arxiv_2202_06339.integratedForcing_zero_time`,
  `Papers.arxiv_2202_06339.integratedForcing_zero_init`,
  `Papers.arxiv_2202_06339.renewalKernel`, `Papers.arxiv_2202_06339.renewalKernel_def`,
  `Papers.arxiv_2202_06339.renewalKernel_zero_time`, `Papers.arxiv_2202_06339.fundAmp`,
  `Papers.arxiv_2202_06339.fundAmp_def`, `Papers.arxiv_2202_06339.fundAmp_zero_time`,
  `Papers.arxiv_2202_06339.abs_fundAmp_le_one`.
- **Laplace transforms and moving-frame profile**: `Papers.arxiv_2202_06339.laplaceKernel`,
  `Papers.arxiv_2202_06339.laplaceKernel_def`, `Papers.arxiv_2202_06339.laplaceResolv`,
  `Papers.arxiv_2202_06339.laplaceResolv_def`, `Papers.arxiv_2202_06339.laplaceForcing`,
  `Papers.arxiv_2202_06339.laplaceForcing_def`,
  `Papers.arxiv_2202_06339.laplaceForcing_zero_init`,
  `Papers.arxiv_2202_06339.shiftedLaplace`, `Papers.arxiv_2202_06339.shiftedLaplace_def`,
  `Papers.arxiv_2202_06339.asymptoticProfile`, `Papers.arxiv_2202_06339.asymptoticProfile_def`.
- **Fourier convolution and zero-frequency Laplace identities**:
  `Papers.arxiv_2202_06339.integrable_autoCorr`,
  `Papers.arxiv_2202_06339.paperFourierReal_autoCorr`,
  `Papers.arxiv_2202_06339.integrable_delayKernel`,
  `Papers.arxiv_2202_06339.integral_Ioi_delayKernel`,
  `Papers.arxiv_2202_06339.laplaceKernel_zero`,
  `Papers.arxiv_2202_06339.tendsto_renewalKernel_atTop`.

## Source correspondence

- Specification file: `simplestmodel.tex` (`arXiv:2202.06339v1`):
  - Section 2.2 (`lines 292–330`) and `\eqref{duham1}` (`line 296`): `duhamelField`,
    `spacetimeField`, `forcingJ`, `autoCorr`.
  - Section 2.3 (`lines 332–372`) and `\eqref{renewal}` (`line 356`): `integratedForcing`,
    `renewalKernel`, `tendsto_renewalKernel_atTop`.
  - Section 3 (`lines 374–402, 490–496`), `\eqref{this is V}` (`line 401`), and `\eqref{K0}`
    (`line 492`): `delayKernel`, `fundAmp`, `laplaceKernel`, `laplaceResolv`, `laplaceForcing`,
    `paperFourierReal_autoCorr`, `integral_Ioi_delayKernel`, `laplaceKernel_zero`.
  - Section 4 (`lines 665–682`) and `\eqref{sigma}` (`line 681`): `shiftedLaplace`,
    `asymptoticProfile`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2202_06339

/-! ### 1. Duhamel and Spacetime Fields -/

/-- Pointwise Duhamel representation of the oscillator field:
`exp (i ω t) ψ₀(x) + ω ∫ s in 0..t, exp (i ω (t - s)) a(s) q(x - s) ds`. -/
def duhamelField (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (a : ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x +
    (ω : ℂ) * ∫ s in (0 : ℝ)..t,
      Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ)

/-- Defining formula for `Papers.arxiv_2202_06339.duhamelField`. -/
theorem duhamelField_def (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (a : ℝ → ℝ) (x t : ℝ) :
    duhamelField q ω ψ₀ a x t =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x +
        (ω : ℂ) * ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ) :=
  rfl

@[simp, grind =]
theorem duhamelField_zero_time (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (a : ℝ → ℝ) (x : ℝ) :
    duhamelField q ω ψ₀ a x 0 = ψ₀ x := by
  simp [duhamelField_def]

@[simp]
theorem duhamelField_zero_data (q : ℝ → ℝ) (ω x t : ℝ) :
    duhamelField q ω 0 0 x t = 0 := by
  simp [duhamelField_def]

/-- Pointwise spacetime oscillator field `ψ(x, t)` obtained by inserting the canonical amplitude
trajectory `modelAmp q hq ω ψ₀ hψ₀ a₀` into `duhamelField`. -/
def spacetimeField (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ x t : ℝ) : ℂ :=
  duhamelField q ω ψ₀ (modelAmp q hq ω ψ₀ hψ₀ a₀) x t

/-- Defining formula for `Papers.arxiv_2202_06339.spacetimeField`. -/
theorem spacetimeField_def (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ x t : ℝ) :
    spacetimeField q hq ω ψ₀ hψ₀ a₀ x t =
      duhamelField q ω ψ₀ (modelAmp q hq ω ψ₀ hψ₀ a₀) x t :=
  rfl

@[simp, grind =]
theorem spacetimeField_zero_time (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ x : ℝ) :
    spacetimeField q hq ω ψ₀ hψ₀ a₀ x 0 = ψ₀ x := by
  rw [spacetimeField_def, duhamelField_zero_time]

/-! ### 2. Autocorrelation, Kernels, Forcing, and Fundamental Amplitude -/

/-- Spatial autocorrelation `(q ⋆ q)(t) = ∫ x : ℝ, q(x + t) q(x) dx` of the profile `q`. -/
def autoCorr (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, q (x + t) * q x

/-- Defining formula for `Papers.arxiv_2202_06339.autoCorr`. -/
theorem autoCorr_def (q : ℝ → ℝ) (t : ℝ) :
    autoCorr q t = ∫ x : ℝ, q (x + t) * q x :=
  rfl

@[simp]
theorem autoCorr_zero_profile (t : ℝ) : autoCorr 0 t = 0 := by
  simp [autoCorr_def]

/-- Evenness of the autocorrelation `(q ⋆ q)(-t) = (q ⋆ q)(t)`. -/
@[simp]
theorem autoCorr_neg (q : ℝ → ℝ) (t : ℝ) : autoCorr q (-t) = autoCorr q t := by
  rw [autoCorr_def, autoCorr_def, ← integral_add_right_eq_self (fun x : ℝ ↦ q (x + -t) * q x) t]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [add_neg_cancel_right, mul_comm]

/-- Inner-product representation of `autoCorr q t` in `L²(ℝ; ℝ)`. -/
theorem autoCorr_eq_inner {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (t : ℝ) :
    autoCorr q t = ⟪shiftRealLp (hq.toLp q) (-t), hq.toLp q⟫_ℝ := by
  rw [autoCorr_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [shiftRealLp_toLp_ae hq (-t), hq.coeFn_toLp] with x hx₁ hx₂
  rw [Real.inner_apply, hx₁, hx₂, sub_neg_eq_add]

/-- At `t = 0`, `autoCorr q 0` equals the squared `L²` norm `‖hq.toLp q‖ ^ 2`. -/
theorem autoCorr_zero_eq_norm_sq {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) :
    autoCorr q 0 = ‖hq.toLp q‖ ^ 2 := by
  rw [autoCorr_eq_inner hq 0, neg_zero, shiftRealLp_zero, real_inner_self_eq_norm_sq]

/-- Continuity of `autoCorr q` on `ℝ` for `q ∈ L²(ℝ; ℝ)`. -/
theorem continuous_autoCorr {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) :
    Continuous (autoCorr q) := by
  have heq : autoCorr q = fun t : ℝ ↦ ⟪shiftRealLp (hq.toLp q) (-t), hq.toLp q⟫_ℝ := by
    ext1 t; exact autoCorr_eq_inner hq t
  rw [heq]
  exact ((continuous_shiftRealLp (hq.toLp q)).comp continuous_neg).inner continuous_const

/-- Uniform Cauchy–Schwarz bound `|autoCorr q t| ≤ ‖hq.toLp q‖ ^ 2` for `q ∈ L²(ℝ; ℝ)`. -/
theorem abs_autoCorr_le {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (t : ℝ) :
    |autoCorr q t| ≤ ‖hq.toLp q‖ ^ 2 := by
  rw [autoCorr_eq_inner hq t]
  calc |⟪shiftRealLp (hq.toLp q) (-t), hq.toLp q⟫_ℝ|
      ≤ ‖shiftRealLp (hq.toLp q) (-t)‖ * ‖hq.toLp q‖ := abs_real_inner_le_norm _ _
    _ = ‖hq.toLp q‖ ^ 2 := by rw [norm_shiftRealLp, sq]

/-- Free-oscillator forcing term
`j_ω(t) = -(1 / ω) ∫ x : ℝ, Re (exp (i ω t) ψ₀(x)) q(x - t) dx`. -/
def forcingJ (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (t : ℝ) : ℝ :=
  -(1 / ω) * ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q (x - t)

/-- Defining formula for `Papers.arxiv_2202_06339.forcingJ`. -/
theorem forcingJ_def (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (t : ℝ) :
    forcingJ q ω ψ₀ t =
      -(1 / ω) * ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q (x - t) :=
  rfl

@[simp]
theorem forcingJ_zero_init (q : ℝ → ℝ) (ω t : ℝ) : forcingJ q ω 0 t = 0 := by
  simp [forcingJ_def]

private lemma forcingJ_eq_inner {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (t : ℝ) :
    forcingJ q ω ψ₀ t =
      -(1 / ω) *
        ⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ)
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀),
          shiftRealLp (hq.toLp q) t⟫_ℝ := by
  rw [forcingJ_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  let u : Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u,
    Lp.coeFn_smul (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (hψ₀.toLp ψ₀),
    hψ₀.coeFn_toLp, shiftRealLp_toLp_ae hq t] with x hx_re hx_smul hx_ψ hx_q
  rw [Real.inner_apply, hx_re, Complex.reCLM_apply, hx_q, hx_smul, Pi.smul_apply, smul_eq_mul,
    hx_ψ]

/-- Continuity of `forcingJ q ω ψ₀` on `ℝ` when `q ∈ L²(ℝ; ℝ)` and `ψ₀ ∈ L²(ℝ; ℂ)`. -/
theorem continuous_forcingJ {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) :
    Continuous (forcingJ q ω ψ₀) := by
  have heq : forcingJ q ω ψ₀ = fun t : ℝ ↦
      -(1 / ω) *
        ⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ)
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀),
          shiftRealLp (hq.toLp q) t⟫_ℝ := by
    ext1 t; exact forcingJ_eq_inner hq ω hψ₀ t
  rw [heq]
  have hrot : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀ :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const
  have hre : Continuous fun t : ℝ ↦
      Complex.reCLM.compLpL 2 (volume : Measure ℝ)
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀) :=
    (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).continuous.comp hrot
  exact continuous_const.mul (hre.inner (continuous_shiftRealLp (hq.toLp q)))

/-- Uniform Cauchy–Schwarz bound on `forcingJ q ω ψ₀ t` for `q ∈ L²(ℝ; ℝ)` and `ψ₀ ∈ L²(ℝ; ℂ)`. -/
theorem abs_forcingJ_le {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (t : ℝ) :
    |forcingJ q ω ψ₀ t| ≤ |1 / ω| * ‖hψ₀.toLp ψ₀‖ * ‖hq.toLp q‖ := by
  rw [forcingJ_eq_inner hq ω hψ₀ t, abs_mul, abs_neg]
  set u : Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀
  have hre : ‖Complex.reCLM.compLpL 2 (volume : Measure ℝ) u‖ ≤ ‖u‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hn : ‖Complex.reCLM.compLpL 2 (volume : Measure ℝ)‖ ≤ 1 :=
      (ContinuousLinearMap.norm_compLpL_le _).trans_eq Complex.reCLM_norm
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have hu : ‖u‖ = ‖hψ₀.toLp ψ₀‖ := by
    rw [norm_smul]
    have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc |1 / ω| * |⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ) u, shiftRealLp (hq.toLp q) t⟫_ℝ|
      ≤ |1 / ω| * (‖Complex.reCLM.compLpL 2 (volume : Measure ℝ) u‖ *
          ‖shiftRealLp (hq.toLp q) t‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ |1 / ω| * (‖u‖ * ‖hq.toLp q‖) := by
        rw [norm_shiftRealLp]; gcongr
    _ = |1 / ω| * ‖hψ₀.toLp ψ₀‖ * ‖hq.toLp q‖ := by
        rw [hu]; ring

/-- Scalar delay differential equation kernel `k_ω(t) = cos (ω t) (q ⋆ q)(t)`. -/
def delayKernel (q : ℝ → ℝ) (ω t : ℝ) : ℝ :=
  Real.cos (ω * t) * autoCorr q t

/-- Defining formula for `Papers.arxiv_2202_06339.delayKernel`. -/
theorem delayKernel_def (q : ℝ → ℝ) (ω t : ℝ) :
    delayKernel q ω t = Real.cos (ω * t) * autoCorr q t :=
  rfl

@[simp]
theorem delayKernel_neg (q : ℝ → ℝ) (ω t : ℝ) :
    delayKernel q ω (-t) = delayKernel q ω t := by
  rw [delayKernel_def, delayKernel_def, mul_neg, Real.cos_neg, autoCorr_neg]

@[simp]
theorem delayKernel_zero_time (q : ℝ → ℝ) (ω : ℝ) :
    delayKernel q ω 0 = autoCorr q 0 := by
  rw [delayKernel_def, mul_zero, Real.cos_zero, one_mul]

/-- Continuity of `delayKernel q ω` on `ℝ` for `q ∈ L²(ℝ; ℝ)`. -/
theorem continuous_delayKernel {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ) :
    Continuous (delayKernel q ω) := by
  have heq : delayKernel q ω = fun t : ℝ ↦ Real.cos (ω * t) * autoCorr q t := by
    ext1 t; exact delayKernel_def q ω t
  rw [heq]
  exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_autoCorr hq)

/-- Uniform bound `|delayKernel q ω t| ≤ ‖hq.toLp q‖ ^ 2` for `q ∈ L²(ℝ; ℝ)`. -/
theorem abs_delayKernel_le {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω t : ℝ) :
    |delayKernel q ω t| ≤ ‖hq.toLp q‖ ^ 2 := by
  rw [delayKernel_def, abs_mul]
  calc |Real.cos (ω * t)| * |autoCorr q t|
      ≤ 1 * ‖hq.toLp q‖ ^ 2 := by
        gcongr
        · exact Real.abs_cos_le_one (ω * t)
        · exact abs_autoCorr_le hq t
    _ = ‖hq.toLp q‖ ^ 2 := one_mul _

/-- Integrated forcing `f_ω(t) = ∫ τ in 0..t, j_ω(τ) dτ` in the scalar renewal equation. -/
def integratedForcing (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, forcingJ q ω ψ₀ τ

/-- Defining formula for `Papers.arxiv_2202_06339.integratedForcing`. -/
theorem integratedForcing_def (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (t : ℝ) :
    integratedForcing q ω ψ₀ t = ∫ τ in (0 : ℝ)..t, forcingJ q ω ψ₀ τ :=
  rfl

@[simp]
theorem integratedForcing_zero_time (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) :
    integratedForcing q ω ψ₀ 0 = 0 := by
  simp [integratedForcing_def]

@[simp]
theorem integratedForcing_zero_init (q : ℝ → ℝ) (ω t : ℝ) :
    integratedForcing q ω 0 t = 0 := by
  simp [integratedForcing_def]

/-- Renewal kernel `φ_ω(t) = -∫ s in 0..t, k_ω(s) ds` of the integrated scalar renewal equation. -/
def renewalKernel (q : ℝ → ℝ) (ω t : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..t, delayKernel q ω s

/-- Defining formula for `Papers.arxiv_2202_06339.renewalKernel`. -/
theorem renewalKernel_def (q : ℝ → ℝ) (ω t : ℝ) :
    renewalKernel q ω t = -∫ s in (0 : ℝ)..t, delayKernel q ω s :=
  rfl

@[simp]
theorem renewalKernel_zero_time (q : ℝ → ℝ) (ω : ℝ) :
    renewalKernel q ω 0 = 0 := by
  simp [renewalKernel_def]

/-- Fundamental amplitude trajectory `v_ω(t)` solving the coupled system from `ψ₀ = 0`, `a₀ = 1`. -/
def fundAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω t : ℝ) : ℝ :=
  modelAmp q hq ω 0 MemLp.zero 1 t

/-- Defining formula for `Papers.arxiv_2202_06339.fundAmp`. -/
theorem fundAmp_def (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω t : ℝ) :
    fundAmp q hq ω t = modelAmp q hq ω 0 MemLp.zero 1 t :=
  rfl

@[simp, grind =]
theorem fundAmp_zero_time (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ) :
    fundAmp q hq ω 0 = 1 := by
  rw [fundAmp_def, modelAmp_zero]

/-- Uniform amplitude bound `|v_ω(t)| ≤ 1` deduced from energy conservation. -/
theorem abs_fundAmp_le_one (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω t : ℝ) :
    |fundAmp q hq ω t| ≤ 1 := by
  rw [fundAmp_def]
  have h := abs_modelAmp_le_sqrt_two_energy q hq ω 0 MemLp.zero 1 t
  rw [MemLp.toLp_zero, modelEnergy_eq_norm_sq] at h
  norm_num at h
  exact h

/-! ### 3. Laplace Transforms and Moving-Frame Profile -/

/-- Unilateral complex Laplace transform `K_ω(z) = ℒ[k_ω](z)` of the delay kernel. -/
def laplaceKernel (q : ℝ → ℝ) (ω : ℝ) (z : ℂ) : ℂ :=
  LaplaceTransform.complexLaplace (fun t ↦ (delayKernel q ω t : ℂ)) z

/-- Defining formula for `Papers.arxiv_2202_06339.laplaceKernel`. -/
theorem laplaceKernel_def (q : ℝ → ℝ) (ω : ℝ) (z : ℂ) :
    laplaceKernel q ω z =
      LaplaceTransform.complexLaplace (fun t ↦ (delayKernel q ω t : ℂ)) z :=
  rfl

/-- Scalar Laplace resolvent `V_ω(z) = (z + K_ω(z))⁻¹` governing the evolution of `a(t)`. -/
def laplaceResolv (q : ℝ → ℝ) (ω : ℝ) (z : ℂ) : ℂ :=
  (z + laplaceKernel q ω z)⁻¹

/-- Defining formula for `Papers.arxiv_2202_06339.laplaceResolv`. -/
theorem laplaceResolv_def (q : ℝ → ℝ) (ω : ℝ) (z : ℂ) :
    laplaceResolv q ω z = (z + laplaceKernel q ω z)⁻¹ :=
  rfl

/-- Unilateral complex Laplace transform `J_ω(z) = ℒ[j_ω](z)` of the free-oscillator forcing. -/
def laplaceForcing (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (z : ℂ) : ℂ :=
  LaplaceTransform.complexLaplace (fun t ↦ (forcingJ q ω ψ₀ t : ℂ)) z

/-- Defining formula for `Papers.arxiv_2202_06339.laplaceForcing`. -/
theorem laplaceForcing_def (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (z : ℂ) :
    laplaceForcing q ω ψ₀ z =
      LaplaceTransform.complexLaplace (fun t ↦ (forcingJ q ω ψ₀ t : ℂ)) z :=
  rfl

@[simp]
theorem laplaceForcing_zero_init (q : ℝ → ℝ) (ω : ℝ) (z : ℂ) :
    laplaceForcing q ω 0 z = 0 := by
  rw [laplaceForcing_def]
  have hzero : (fun t : ℝ ↦ (forcingJ q ω 0 t : ℂ)) = 0 := by
    ext t; simp
  rw [hzero, LaplaceTransform.complexLaplace_zero]

/-- Unilateral complex Laplace transform `Q_l(z) = ℒ[q(· + l)](z)` of the shifted profile. -/
def shiftedLaplace (q : ℝ → ℝ) (l : ℝ) (z : ℂ) : ℂ :=
  LaplaceTransform.complexLaplace (fun t ↦ (q (t + l) : ℂ)) z

/-- Defining formula for `Papers.arxiv_2202_06339.shiftedLaplace`. -/
theorem shiftedLaplace_def (q : ℝ → ℝ) (l : ℝ) (z : ℂ) :
    shiftedLaplace q l z = LaplaceTransform.complexLaplace (fun t ↦ (q (t + l) : ℂ)) z :=
  rfl

/-- Moving-frame asymptotic spatial profile `σ_ω(l) = Q_l(-θ - i ω)` evaluated at decay rate `θ`
and oscillator frequency `ω`. -/
def asymptoticProfile (q : ℝ → ℝ) (θ ω l : ℝ) : ℂ :=
  shiftedLaplace q l (-(θ : ℂ) - Complex.I * (ω : ℂ))

/-- Defining formula for `Papers.arxiv_2202_06339.asymptoticProfile`. -/
theorem asymptoticProfile_def (q : ℝ → ℝ) (θ ω l : ℝ) :
    asymptoticProfile q θ ω l = shiftedLaplace q l (-(θ : ℂ) - Complex.I * (ω : ℂ)) :=
  rfl

/-! ### 4. Fourier Convolution and Zero-Frequency Laplace Identities -/

/-- If `q ∈ L¹(ℝ; ℝ)`, then its autocorrelation `autoCorr q` belongs to `L¹(ℝ; ℝ)`. -/
theorem integrable_autoCorr {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ)) :
    Integrable (autoCorr q) (volume : Measure ℝ) := by
  have hprod : Integrable (fun z : ℝ × ℝ ↦ q z.1 * q z.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hq_int.mul_prod hq_int
  have hshear : Integrable (fun z : ℝ × ℝ ↦ q (z.2 + z.1) * q z.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hcomp := (measurePreserving_add_prod (volume : Measure ℝ)
      (volume : Measure ℝ)).integrable_comp_of_integrable hprod
    have heq : ((fun z : ℝ × ℝ ↦ q z.1 * q z.2) ∘ fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) =
        fun z : ℝ × ℝ ↦ q (z.2 + z.1) * q z.2 := by
      ext ⟨t, x⟩; dsimp only [Function.comp_apply]; rw [add_comm]
    rwa [heq] at hcomp
  have hint := hshear.integral_prod_left
  have hac : (fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x) = autoCorr q := by
    ext1 t; exact (autoCorr_def q t).symm
  rwa [hac] at hint

private lemma integrable_cexp_mul_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f (volume : Measure ℝ)) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) * (f x : ℂ))
      (volume : Measure ℝ) := by
  have hf_c : Integrable (fun x : ℝ ↦ (f x : ℂ)) (volume : Measure ℝ) :=
    Complex.ofRealCLM.integrable_comp hf
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) * (f x : ℂ))
      (volume : Measure ℝ) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_c.aestronglyMeasurable
  refine hf.mono hmeas (Eventually.of_forall fun x ↦ ?_)
  have hexp : Complex.I * (c : ℂ) * (x : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Fourier autocorrelation identity `ℱ[q ⋆ q](ω) = 2π ‖ℱ[q](ω)‖²` for `q ∈ L¹(ℝ; ℝ)` in the
paper's `(2π)⁻¹` Fourier transform normalization. -/
theorem paperFourierReal_autoCorr {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ))
    (ω : ℝ) :
    paperFourierReal (autoCorr q) ω = ((2 * Real.pi * ‖paperFourierReal q ω‖ ^ 2 : ℝ) : ℂ) := by
  let f₁ : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ)) * (q y : ℂ)
  let f₂ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ)
  have hf₁ : Integrable f₁ (volume : Measure ℝ) := by
    simpa [f₁, neg_mul] using integrable_cexp_mul_of_integrable hq_int (-ω)
  have hf₂ : Integrable f₂ (volume : Measure ℝ) :=
    integrable_cexp_mul_of_integrable hq_int ω
  let F : ℝ → ℝ → ℂ := fun t x ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * ((q (x + t) : ℂ) * (q x : ℂ))
  have hF_shear : ((fun z : ℝ × ℝ ↦ f₁ z.1 * f₂ z.2) ∘ fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) =
      Function.uncurry F := by
    ext ⟨t, x⟩
    dsimp only [Function.comp_apply, Function.uncurry, f₁, f₂, F]
    have hexp : Complex.exp (-Complex.I * (ω : ℂ) * ((t + x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [add_comm x t]
    calc (Complex.exp (-Complex.I * (ω : ℂ) * ((t + x : ℝ) : ℂ)) * (q (t + x) : ℂ)) *
          (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ))
        = (Complex.exp (-Complex.I * (ω : ℂ) * ((t + x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) *
            ((q (t + x) : ℂ) * (q x : ℂ)) := by ring
      _ = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * ((q (t + x) : ℂ) * (q x : ℂ)) := by
            rw [hexp]
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← hF_shear]
    exact (measurePreserving_add_prod (volume : Measure ℝ)
      (volume : Measure ℝ)).integrable_comp_of_integrable (hf₁.mul_prod hf₂)
  have hconv : ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (autoCorr q t : ℂ) =
      (∫ y : ℝ, f₁ y) * (∫ x : ℝ, f₂ x) := by
    have hstep1 : (∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (autoCorr q t : ℂ)) =
        ∫ t : ℝ, ∫ x : ℝ, F t x := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [F]
      have hcast : ((autoCorr q t : ℝ) : ℂ) = ∫ x : ℝ, ((q (x + t) * q x : ℝ) : ℂ) := by
        rw [autoCorr_def]
        exact (integral_ofReal (𝕜 := ℂ)).symm
      rw [hcast, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      push_cast
      rfl
    rw [hstep1, integral_integral_swap hF_int]
    have hstep2 : (fun x : ℝ ↦ ∫ t : ℝ, F t x) = fun x : ℝ ↦ (∫ y : ℝ, f₁ y) * f₂ x := by
      ext1 x
      have hfx : (fun t : ℝ ↦ F t x) = fun t : ℝ ↦ f₁ (t + x) * f₂ x := by
        ext1 t
        have hpt := congrFun hF_shear (t, x)
        dsimp only [Function.comp_apply, Function.uncurry] at hpt
        exact hpt.symm
      rw [hfx, integral_mul_const, integral_add_right_eq_self f₁ x]
    rw [hstep2, integral_const_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hint1 : ∫ y : ℝ, f₁ y = 2 * (Real.pi : ℂ) * paperFourierReal q ω := by
    rw [paperFourierReal_def, paperFourier_def, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  have hint2 : ∫ x : ℝ, f₂ x = 2 * (Real.pi : ℂ) * star (paperFourierReal q ω) := by
    rw [← paperFourierReal_neg q ω, paperFourierReal_def, paperFourier_def, ← mul_assoc,
      mul_inv_cancel₀ hpi, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f₂]
    push_cast
    ring_nf
  rw [paperFourierReal_def, paperFourier_def, hconv, hint1, hint2]
  have hnorm : paperFourierReal q ω * star (paperFourierReal q ω) =
      ((‖paperFourierReal q ω‖ ^ 2 : ℝ) : ℂ) := by
    change paperFourierReal q ω * (starRingEnd ℂ) (paperFourierReal q ω) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have halg : (2 * (Real.pi : ℂ))⁻¹ *
      ((2 * (Real.pi : ℂ) * paperFourierReal q ω) *
        (2 * (Real.pi : ℂ) * star (paperFourierReal q ω))) =
      2 * (Real.pi : ℂ) * (paperFourierReal q ω * star (paperFourierReal q ω)) := by
    field_simp
  rw [halg, hnorm]
  push_cast
  ring

/-- If `q ∈ L¹(ℝ; ℝ)`, then `delayKernel q ω` belongs to `L¹(ℝ; ℝ)` for every `ω : ℝ`. -/
theorem integrable_delayKernel {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ)) (ω : ℝ) :
    Integrable (delayKernel q ω) (volume : Measure ℝ) := by
  have hac := integrable_autoCorr hq_int
  have hmeas : AEStronglyMeasurable (delayKernel q ω) (volume : Measure ℝ) := by
    have heq : delayKernel q ω = fun t : ℝ ↦ Real.cos (ω * t) * autoCorr q t := by
      ext1 t; exact delayKernel_def q ω t
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hac.aestronglyMeasurable
  refine hac.mono hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [delayKernel_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one (ω * t))

/-- Half-line integral identity `∫_{(0, ∞)} k_ω(t) dt = 2π² ‖ℱ[q](ω)‖²` for `q ∈ L¹(ℝ; ℝ)`. -/
theorem integral_Ioi_delayKernel {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ))
    (ω : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), delayKernel q ω t = 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (autoCorr q t : ℂ)
  have hg_int : Integrable g (volume : Measure ℝ) := by
    simpa [g, neg_mul] using integrable_cexp_mul_of_integrable (integrable_autoCorr hq_int) (-ω)
  have hg_re : (fun t : ℝ ↦ (g t).re) = delayKernel q ω := by
    ext1 t
    dsimp only [g]
    rw [delayKernel_def]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hexp : -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hg_val : ∫ t : ℝ, g t = ((4 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 : ℝ) : ℂ) := by
    have hf := paperFourierReal_autoCorr hq_int ω
    rw [paperFourierReal_def, paperFourier_def] at hf
    have hmul := congrArg ((2 * (Real.pi : ℂ)) * ·) hf
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hmul
    refine hmul.trans ?_
    push_cast
    ring
  have hfull : ∫ t : ℝ, delayKernel q ω t = 4 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 := by
    rw [← hg_re]
    have hre := integral_re hg_int
    simp only [RCLike.re_to_complex] at hre
    rw [hre, hg_val, Complex.ofReal_re]
  have heven : (fun t : ℝ ↦ delayKernel q ω |t|) = delayKernel q ω := by
    ext1 t
    rcases abs_choice t with ht | ht <;> simp [ht]
  have habs := integral_comp_abs (f := delayKernel q ω)
  rw [heven, hfull] at habs
  linarith

/-- Zero-frequency evaluation `K_ω(0) = 2π² ‖ℱ[q](ω)‖²` of the Laplace-transformed delay kernel
for `q ∈ L¹(ℝ; ℝ)`. -/
theorem laplaceKernel_zero {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ)) (ω : ℝ) :
    laplaceKernel q ω 0 = ((2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [laplaceKernel_def, LaplaceTransform.complexLaplace_def]
  have hfun : (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * (delayKernel q ω t : ℂ)) =
      fun t : ℝ ↦ (delayKernel q ω t : ℂ) := by
    ext1 t; simp
  have hcast : (∫ t in Set.Ioi (0 : ℝ), (delayKernel q ω t : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), delayKernel q ω t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hfun, hcast, integral_Ioi_delayKernel hq_int ω]

/-- Long-time asymptotic limit `φ_ω(t) → -2π² ‖ℱ[q](ω)‖²` as `t → +∞` of the renewal kernel for
`q ∈ L¹(ℝ; ℝ)`. -/
theorem tendsto_renewalKernel_atTop {q : ℝ → ℝ} (hq_int : Integrable q (volume : Measure ℝ))
    (ω : ℝ) :
    Tendsto (renewalKernel q ω) atTop (𝓝 (-2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2)) := by
  have hint : IntegrableOn (delayKernel q ω) (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    (integrable_delayKernel hq_int ω).integrableOn
  have htend := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id).neg
  dsimp only [id_eq] at htend
  have heq : (fun x : ℝ ↦ -∫ s in (0 : ℝ)..x, delayKernel q ω s) = renewalKernel q ω := by
    ext1 t; exact (renewalKernel_def q ω t).symm
  have hval : -(∫ t in Set.Ioi (0 : ℝ), delayKernel q ω t) =
      -2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 := by
    rw [integral_Ioi_delayKernel hq_int ω]
    ring
  rwa [heq, hval] at htend

end Papers.arxiv_2202_06339
