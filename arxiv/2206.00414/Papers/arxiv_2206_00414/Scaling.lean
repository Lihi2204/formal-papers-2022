module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicSolenoidal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_00414.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parabolic Scaling, Time Averages, Length Scales, and Moment Hierarchies

This module formalizes Section 3 of `arXiv:2206.00414v2`:

1. Dimensionless Navier–Stokes scaling exponents `\alpha_{n,m,d}`, strict monotonicity in `m`,
   the critical cancellation `(4 - d) \alpha_{1,1,d} = 2`, and the asymptotic limits
   `(n + 1) \alpha_{n,m,d} \to 1` as `n \to \infty` or `m \to \infty`.
2. Navier–Stokes parabolic rescaling `(t', x') \mapsto (\ell^{-2} t, \ell^{-1} x)` and the spatial
   `L^{2m}` derivative scaling law.
3. Finite-horizon time averages `\langle f \rangle_T` with linearity, monotonicity, fundamental
   theorem of calculus, weighted Hölder inequality, and concave Jensen inequality.
4. Dimensionless Sobolev norms `F_{n,m,d}`, Kolmogorov dissipation rate `\varepsilon` and inverse
   Kolmogorov length `\ell_d^{-1}`, dynamic inverse length scales `\ell_{n,m,d}^{-1}`,
   dimensionless hierarchy functionals `P_{n,m}`, `P_{n,\infty}`, and `Q_{n,m}`, and probability
   measure `L^p` monotonicity on `unitPeriodicBox d`.

## Main declarations

* `Papers.arxiv_2206_00414.scalingExponent`,
  `Papers.arxiv_2206_00414.four_sub_mul_scalingExponent_one_one`,
  `Papers.arxiv_2206_00414.tendsto_succ_mul_scalingExponent_atTop_nat`,
  `Papers.arxiv_2206_00414.tendsto_succ_mul_scalingExponent_atTop_real`.
* `Papers.arxiv_2206_00414.parabolicScale`,
  `Papers.arxiv_2206_00414.periodicLpNorm_iteratedGradHSNorm_parabolicScale`,
  `Papers.arxiv_2206_00414.navierStokes_parabolicScale_invariance`.
* `Papers.arxiv_2206_00414.timeAvg`,
  `Papers.arxiv_2206_00414.timeAvg_mul_rpow_le`,
  `Papers.arxiv_2206_00414.timeAvg_rpow_le`.
* `Papers.arxiv_2206_00414.dimlessNormF`,
  `Papers.arxiv_2206_00414.kolmogorovDissipationRate`,
  `Papers.arxiv_2206_00414.invKolmogorovLength`,
  `Papers.arxiv_2206_00414.invLengthScale`,
  `Papers.arxiv_2206_00414.planarNormP`,
  `Papers.arxiv_2206_00414.planarNormPInfty`,
  `Papers.arxiv_2206_00414.threeDimNormQ`,
  `Papers.arxiv_2206_00414.unitLpNorm_le`,
  `Papers.arxiv_2206_00414.unitLpNorm_le_of_continuous`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{sec:scaling}`, `\label{ls5}`.

## Formalization Notes

* In `\label{norm2}`, the exponent subscript is printed as `\alpha_{m,n,d}` whereas `\label{dim2a}`
  and `\label{Fnmdef}` define `\alpha_{n,m,d}`; `periodicLpNorm_parabolicScale` and
  `periodicLpNorm_iteratedGradHSNorm_parabolicScale` use `scalingExponent n m d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Navier–Stokes Scaling Exponents and Asymptotic Limits -/

/-- Dimensionless Navier–Stokes scaling exponent `\alpha_{n,m,d} = \frac{2m}{2m(n+1) - d}`. -/
def scalingExponent (n : ℕ) (m : ℝ) (d : ℕ) : ℝ :=
  2 * m / (2 * m * ((n : ℝ) + 1) - (d : ℝ))

theorem scalingExponent_def (n : ℕ) (m : ℝ) (d : ℕ) :
    scalingExponent n m d = 2 * m / (2 * m * ((n : ℝ) + 1) - (d : ℝ)) := by rfl

@[simp, grind =]
theorem scalingExponent_apply (n : ℕ) (m : ℝ) (d : ℕ) :
    scalingExponent n m d = 2 * m / (2 * m * ((n : ℝ) + 1) - (d : ℝ)) := by rfl

/-- Positivity of `\alpha_{n,m,d}` in the subcritical/supercritical scaling regime
`d < 2m(n + 1)` with `m > 0`. -/
theorem scalingExponent_pos {n d : ℕ} {m : ℝ} (hm : 0 < m)
    (hden : (d : ℝ) < 2 * m * ((n : ℝ) + 1)) : 0 < scalingExponent n m d := by
  rw [scalingExponent_apply]
  exact div_pos (mul_pos zero_lt_two hm) (sub_pos.mpr hden)

/-- Planar (`d = 2`) specialization `\alpha_{n,m,2} = \frac{m}{m(n+1) - 1}`. -/
theorem scalingExponent_two (n : ℕ) (m : ℝ) :
    scalingExponent n m 2 = m / (m * ((n : ℝ) + 1) - 1) := by
  rw [scalingExponent_apply]
  push_cast
  have h : 2 * m * ((n : ℝ) + 1) - 2 = 2 * (m * ((n : ℝ) + 1) - 1) := by ring
  rw [h, mul_div_mul_left _ _ two_ne_zero]

/-- Three-dimensional (`d = 3`) specialization `\alpha_{n,m,3} = \frac{2m}{2m(n+1) - 3}`. -/
theorem scalingExponent_three (n : ℕ) (m : ℝ) :
    scalingExponent n m 3 = 2 * m / (2 * m * ((n : ℝ) + 1) - 3) := by
  rw [scalingExponent_apply]
  push_cast
  rfl

theorem scalingExponent_one_one_two : scalingExponent 1 1 2 = 1 := by
  rw [scalingExponent_two]
  norm_num

theorem scalingExponent_one_one_three : scalingExponent 1 1 3 = 2 := by
  rw [scalingExponent_three]
  norm_num

/-- Enstrophy-level cancellation `(4 - d) \alpha_{1,1,d} = 2` for every dimension `d \ne 4`. -/
theorem four_sub_mul_scalingExponent_one_one {d : ℕ} (hd : (d : ℝ) ≠ 4) :
    (4 - (d : ℝ)) * scalingExponent 1 1 d = 2 := by
  rw [scalingExponent_apply]
  push_cast
  norm_num
  have hden : (4 : ℝ) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  field_simp

/-- Strict decrease of `\alpha_{n,m,d}` in `m` for fixed `n` and `d > 0` once `d < 2 m_1 (n+1)`. -/
theorem scalingExponent_strictAnti_m {n d : ℕ} {m₁ m₂ : ℝ} (hd : 0 < d)
    (hm : m₁ < m₂) (hden : (d : ℝ) < 2 * m₁ * ((n : ℝ) + 1)) :
    scalingExponent n m₂ d < scalingExponent n m₁ d := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden₁ : 0 < 2 * m₁ * ((n : ℝ) + 1) - (d : ℝ) := sub_pos.mpr hden
  have hden₂ : 0 < 2 * m₂ * ((n : ℝ) + 1) - (d : ℝ) := by
    have : 2 * m₁ * ((n : ℝ) + 1) < 2 * m₂ * ((n : ℝ) + 1) := by nlinarith
    linarith
  rw [scalingExponent_apply, scalingExponent_apply, div_lt_div_iff₀ hden₂ hden₁]
  nlinarith

/-- High-derivative limit `(n + 1) \alpha_{n,m,d} \to 1` as `n \to \infty` (`m \ne 0`). -/
theorem tendsto_succ_mul_scalingExponent_atTop_nat {m : ℝ} (hm : m ≠ 0) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * scalingExponent n m d) Filter.atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hden : Tendsto (fun n : ℕ ↦ 1 - ((d : ℝ) / (2 * m)) * ((n : ℝ) + 1)⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul ((d : ℝ) / (2 * m)))
  have hquot : Tendsto (fun n : ℕ ↦ (1 - ((d : ℝ) / (2 * m)) * ((n : ℝ) + 1)⁻¹)⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  refine hquot.congr fun n ↦ ?_
  rw [scalingExponent_apply]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  by_cases h0 : 2 * m * ((n : ℝ) + 1) - (d : ℝ) = 0
  · have hd_eq : (d : ℝ) = 2 * m * ((n : ℝ) + 1) := (sub_eq_zero.mp h0).symm
    rw [h0, div_zero, mul_zero, hd_eq]
    have hsub0 : 1 - 2 * m * ((n : ℝ) + 1) / (2 * m) * ((n : ℝ) + 1)⁻¹ = 0 := by
      field_simp
      ring
    rw [hsub0, inv_zero]
  · field_simp

/-- High-moment asymptotic limit `(n + 1) \alpha_{n,m,d} \to 1` as `m \to \infty`. -/
theorem tendsto_succ_mul_scalingExponent_atTop_real (n d : ℕ) :
    Tendsto (fun m : ℝ ↦ ((n : ℝ) + 1) * scalingExponent n m d) Filter.atTop (𝓝 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hden : Tendsto (fun m : ℝ ↦ 1 - ((d : ℝ) / (2 * ((n : ℝ) + 1))) * m⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul ((d : ℝ) / (2 * ((n : ℝ) + 1))))
  have hquot : Tendsto (fun m : ℝ ↦ (1 - ((d : ℝ) / (2 * ((n : ℝ) + 1))) * m⁻¹)⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hm0 : m ≠ 0 := hm.ne'
  rw [scalingExponent_apply]
  by_cases h0 : 2 * m * ((n : ℝ) + 1) - (d : ℝ) = 0
  · have hd_eq : (d : ℝ) = 2 * m * ((n : ℝ) + 1) := (sub_eq_zero.mp h0).symm
    rw [h0, div_zero, mul_zero, hd_eq]
    have hsub0 : 1 - 2 * m * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) * m⁻¹ = 0 := by
      field_simp
      ring
    rw [hsub0, inv_zero]
  · field_simp

/-! ### 2. Navier–Stokes Parabolic Scaling -/

/-- Parabolic Navier–Stokes velocity rescaling
`u'(t', x') = \ell^{-1} u(\ell^{-2} t', \ell^{-1} x')`. -/
def parabolicScale {d : ℕ} (ℓ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ℓ⁻¹ • u (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x')

theorem parabolicScale_def {d : ℕ} (ℓ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    parabolicScale ℓ u = fun t' x' ↦ ℓ⁻¹ • u (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x') := by rfl

@[simp, grind =]
theorem parabolicScale_apply {d : ℕ} (ℓ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    parabolicScale ℓ u t' x' = ℓ⁻¹ • u (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x') := by rfl

/-- Parabolic Navier–Stokes pressure rescaling
`p'(t', x') = \ell^{-2} p(\ell^{-2} t', \ell^{-1} x')`. -/
def parabolicScalePressure {d : ℕ} (ℓ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ℓ⁻¹ ^ 2 * p (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x')

theorem parabolicScalePressure_def {d : ℕ} (ℓ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicScalePressure ℓ p = fun t' x' ↦ ℓ⁻¹ ^ 2 * p (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x') := by rfl

@[simp, grind =]
theorem parabolicScalePressure_apply {d : ℕ} (ℓ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    parabolicScalePressure ℓ p t' x' = ℓ⁻¹ ^ 2 * p (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x') := by rfl

private lemma periodicLpNorm_parabolic_homog {d n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ℓ L m : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) (hm : 0 < m)
    {F G : EuclideanSpace ℝ (Fin d) → E}
    (hpt_norm : ∀ y, ‖F (ℓ • y)‖ = ℓ⁻¹ ^ (n + 1) * ‖G y‖) :
    periodicLpNorm (ℓ * L) (2 * m) F =
      ℓ ^ (-(1 / scalingExponent n m d)) * periodicLpNorm L (2 * m) G := by
  have hm2 : 0 < 2 * m := mul_pos zero_lt_two hm
  have hℓ0 := hℓ.ne'
  have hm0 := hm.ne'
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖F z‖ ^ (2 * m)
  have hint_scale : ∫ z in periodicBox d (ℓ * L), g z =
      (ℓ ^ d) * ∫ y in periodicBox d L, g (ℓ • y) := by
    rw [setIntegral_periodicBox_eq_smul_unitPeriodicBox (mul_pos hℓ hL) g,
      setIntegral_periodicBox_eq_smul_unitPeriodicBox hL (fun y ↦ g (ℓ • y))]
    simp only [smul_eq_mul, mul_smul, mul_pow]
    ring
  have hpt : ∀ y, g (ℓ • y) = (ℓ⁻¹ ^ (n + 1)) ^ (2 * m) * ‖G y‖ ^ (2 * m) := fun y ↦ by
    dsimp only [g]
    rw [hpt_norm y, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hℓ.le) _) (norm_nonneg _)]
  rw [periodicLpNorm_def, periodicLpNorm_def]
  change (∫ z in periodicBox d (ℓ * L), g z) ^ (1 / (2 * m)) = _
  rw [hint_scale]
  simp_rw [hpt, integral_const_mul]
  rw [← mul_assoc, Real.mul_rpow (mul_nonneg (pow_nonneg hℓ.le d)
    (Real.rpow_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _) _))
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  rw [Real.mul_rpow (pow_nonneg hℓ.le d)
      (Real.rpow_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _) _),
    ← Real.rpow_natCast ℓ d, ← Real.rpow_mul hℓ.le,
    ← Real.rpow_mul (pow_nonneg (inv_nonneg.mpr hℓ.le) _),
    mul_one_div_cancel hm2.ne', Real.rpow_one,
    ← Real.rpow_natCast ℓ⁻¹ (n + 1), Real.inv_rpow hℓ.le, ← Real.rpow_neg hℓ.le,
    ← Real.rpow_add hℓ, scalingExponent_apply]
  congr 1
  push_cast
  field_simp
  ring

/-- Spatial `L^{2m}` scaling law for multi-index derivatives under parabolic rescaling. -/
theorem periodicLpNorm_parabolicScale {d n : ℕ} {ℓ L m : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hm : 0 < m) (α : Fin n → Fin d)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    periodicLpNorm (ℓ * L) (2 * m) (multiPartialDeriv α (parabolicScale ℓ u t)) =
      ℓ ^ (-(1 / scalingExponent n m d)) *
        periodicLpNorm L (2 * m) (multiPartialDeriv α (u (ℓ⁻¹ ^ 2 * t))) := by
  refine periodicLpNorm_parabolic_homog hℓ hL hm fun y ↦ ?_
  have hmp : multiPartialDeriv α (parabolicScale ℓ u t) (ℓ • y) =
      (ℓ⁻¹ ^ (n + 1)) • multiPartialDeriv α (u (ℓ⁻¹ ^ 2 * t)) y := by
    rw [parabolicScale_def, multiPartialDeriv_const_smul, multiPartialDeriv_comp_smul,
      smul_smul, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
    congr 1
    ring
  rw [hmp, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _)]

/-- Spatial `L^{2m}` scaling law for the full Hilbert–Schmidt `n`-th derivative norm
`\|\nabla^n u\|_{2m}` under parabolic rescaling. -/
theorem periodicLpNorm_iteratedGradHSNorm_parabolicScale {d n : ℕ} {ℓ L m : ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (hm : 0 < m)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    periodicLpNorm (ℓ * L) (2 * m) (iteratedGradHSNorm n (parabolicScale ℓ u t)) =
      ℓ ^ (-(1 / scalingExponent n m d)) *
        periodicLpNorm L (2 * m) (iteratedGradHSNorm n (u (ℓ⁻¹ ^ 2 * t))) := by
  refine periodicLpNorm_parabolic_homog hℓ hL hm fun y ↦ ?_
  have hsq : iteratedGradHSNormSq n (parabolicScale ℓ u t) (ℓ • y) =
      ((ℓ⁻¹ ^ (n + 1)) ^ 2) * iteratedGradHSNormSq n (u (ℓ⁻¹ ^ 2 * t)) y := by
    rw [iteratedGradHSNormSq_def, iteratedGradHSNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmp : multiPartialDeriv α (parabolicScale ℓ u t) (ℓ • y) =
        (ℓ⁻¹ ^ (n + 1)) • multiPartialDeriv α (u (ℓ⁻¹ ^ 2 * t)) y := by
      rw [parabolicScale_def, multiPartialDeriv_const_smul, multiPartialDeriv_comp_smul,
        smul_smul, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
      congr 1
      ring
    rw [hmp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [iteratedGradHSNorm_def, iteratedGradHSNorm_def, hsq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hℓ.le) _), norm_mul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _)]

/-- Exact parabolic rescaling invariance of the unforced incompressible Navier–Stokes equations
(`\alpha_0 = 0`, `\mathrm{Re}_\beta = 0`). -/
theorem navierStokes_parabolicScale_invariance {d : ℕ} {ν ℓ : ℝ} (hℓ : 0 < ℓ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiv : ∀ t x, TauCeti.PDE.pointwiseDiv (u t) x = 0)
    (hpde : ∀ t x,
      timeDerivVec u t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x =
        ν • Δ (u t) x) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv (parabolicScale ℓ u t') x' = 0 ∧
      timeDerivVec (parabolicScale ℓ u) t' x' +
          TauCeti.PDE.directionalConvection (parabolicScale ℓ u t') (parabolicScale ℓ u t') x' +
          ∇ (parabolicScalePressure ℓ p t') x' =
        ν • Δ (parabolicScale ℓ u t') x' := by
  have hℓ2 : ℓ⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hℓ.ne')
  constructor
  · rw [TauCeti.PDE.pointwiseDiv_apply, parabolicScale_def, fderiv_smul_comp_smul]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((ℓ⁻¹ * ℓ⁻¹) • (fderiv ℝ (u (ℓ⁻¹ ^ 2 * t')) (ℓ⁻¹ • x') :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = 0
    rw [map_smul, smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, hdiv, mul_zero]
  · have hdt : timeDerivVec (parabolicScale ℓ u) t' x' =
        (ℓ⁻¹ ^ 3) • timeDerivVec u (ℓ⁻¹ ^ 2 * t') (ℓ⁻¹ • x') := by
      let g : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ u τ (ℓ⁻¹ • x')
      rw [timeDerivVec_apply]
      have hfun : (fun τ' ↦ parabolicScale ℓ u τ' x') = fun τ' ↦ ℓ⁻¹ • g (ℓ⁻¹ ^ 2 * τ') :=
        funext fun τ' ↦ parabolicScale_apply ℓ u τ' x'
      rw [hfun, deriv_const_smul_uncond ℓ⁻¹ (fun τ' ↦ g (ℓ⁻¹ ^ 2 * τ')) t',
        deriv_comp_const_mul (ℓ⁻¹ ^ 2) hℓ2 g t', smul_smul, timeDerivVec_apply]
      congr 1
      ring
    have hconv : TauCeti.PDE.directionalConvection (parabolicScale ℓ u t')
        (parabolicScale ℓ u t') x' =
        (ℓ⁻¹ ^ 3) • TauCeti.PDE.directionalConvection (u (ℓ⁻¹ ^ 2 * t'))
          (u (ℓ⁻¹ ^ 2 * t')) (ℓ⁻¹ • x') := by
      rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
        parabolicScale_def, fderiv_smul_comp_smul]
      dsimp only
      rw [smul_apply, map_smul, smul_smul]
      congr 1
      ring
    have hgrad : ∇ (parabolicScalePressure ℓ p t') x' =
        (ℓ⁻¹ ^ 3) • ∇ (p (ℓ⁻¹ ^ 2 * t')) (ℓ⁻¹ • x') := by
      rw [parabolicScalePressure_def, gradient_smul_comp_smul]
      congr 1
    have hvisc : ν • Δ (parabolicScale ℓ u t') x' =
        (ℓ⁻¹ ^ 3) • (ν • Δ (u (ℓ⁻¹ ^ 2 * t')) (ℓ⁻¹ • x')) := by
      rw [parabolicScale_def, laplacian_smul_comp_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [hdt, hconv, hgrad, hvisc, ← smul_add, ← smul_add, hpde]

/-! ### 3. Finite-Horizon Time Averages and Integral Inequalities -/

/-- Finite-horizon time average `\langle f \rangle_T = \frac{1}{T} \int_0^T f(\tau) \, d\tau`. -/
def timeAvg (T : ℝ) (f : ℝ → ℝ) : ℝ := T⁻¹ * ∫ τ in (0 : ℝ)..T, f τ

theorem timeAvg_def (T : ℝ) (f : ℝ → ℝ) : timeAvg T f = T⁻¹ * ∫ τ in (0 : ℝ)..T, f τ := by rfl

@[simp, grind =]
theorem timeAvg_apply (T : ℝ) (f : ℝ → ℝ) : timeAvg T f = T⁻¹ * ∫ τ in (0 : ℝ)..T, f τ := by rfl

/-- Nonnegativity of `\langle f \rangle_T` for `T > 0` and `f \ge 0` on `[0, T]`. -/
theorem timeAvg_nonneg {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) :
    0 ≤ timeAvg T f := by
  rw [timeAvg_apply]
  exact mul_nonneg (inv_nonneg.mpr hT.le) (intervalIntegral.integral_nonneg hT.le hf)

/-- Time average of a constant function equals that constant whenever `T \ne 0`. -/
theorem timeAvg_const {T : ℝ} (hT : T ≠ 0) (c : ℝ) : timeAvg T (fun _ ↦ c) = c := by
  rw [timeAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hT]

/-- Linearity of `timeAvg` over addition of interval-integrable functions. -/
theorem timeAvg_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    timeAvg T (fun t ↦ f t + g t) = timeAvg T f + timeAvg T g := by
  rw [timeAvg_apply, timeAvg_apply, timeAvg_apply, intervalIntegral.integral_add hf hg, mul_add]

/-- Linearity of `timeAvg` over subtraction of interval-integrable functions. -/
theorem timeAvg_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    timeAvg T (fun t ↦ f t - g t) = timeAvg T f - timeAvg T g := by
  rw [timeAvg_apply, timeAvg_apply, timeAvg_apply, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Homogeneity of `timeAvg` under constant scalar multiplication. -/
theorem timeAvg_const_mul (T c : ℝ) (f : ℝ → ℝ) :
    timeAvg T (fun t ↦ c * f t) = c * timeAvg T f := by
  rw [timeAvg_apply, timeAvg_apply, intervalIntegral.integral_const_mul]
  ring

/-- Pointwise monotonicity of `timeAvg` on `[0, T]` for `T > 0`. -/
theorem timeAvg_mono {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) : timeAvg T f ≤ timeAvg T g := by
  rw [timeAvg_apply, timeAvg_apply]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hT.le hf hg hfg) (inv_nonneg.mpr hT.le)

/-- Fundamental theorem of calculus for time averages: `\langle F' \rangle_T = (F(T) - F(0))/T`. -/
theorem timeAvg_deriv {T : ℝ} (hT : 0 < T) {F F' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (F' t) t)
    (hint : IntervalIntegrable F' volume 0 T) : timeAvg T F' = (F T - F 0) / T := by
  rw [timeAvg_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (Set.uIcc_of_le hT.le ▸ ht)) hint, div_eq_inv_mul]

/-- Weighted Hölder inequality
`\langle f^p g^q \rangle_T \le \langle f \rangle_T^p \langle g \rangle_T^q` for continuous
nonnegative functions on `[0, T]` with `p, q > 0` and `p + q = 1`. -/
theorem timeAvg_mul_rpow_le {T p q : ℝ} (hT : 0 < T) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    timeAvg T (fun t ↦ f t ^ p * g t ^ q) ≤ timeAvg T f ^ p * timeAvg T g ^ q := by
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT.le
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
  have hp_int : IntervalIntegrable (fun t ↦ f t ^ p * g t ^ q) volume 0 T :=
    ((hf_cont.rpow_const fun _ _ ↦ Or.inr hp.le).mul
      (hg_cont.rpow_const fun _ _ ↦ Or.inr hq.le)).intervalIntegrable_of_Icc hT.le
  have hzero : ∀ {u v : ℝ → ℝ} {r s : ℝ}, 0 < r → ContinuousOn u (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ u t) → timeAvg T u = 0 →
      timeAvg T (fun t ↦ u t ^ r * v t ^ s) = 0 := by
    intro u v r s hr hu_cont hu_nn hu0
    rw [timeAvg_apply] at hu0
    have hint0 : ∫ t in Set.Ioc 0 T, u t = 0 := by
      have h1 : ∫ t in (0 : ℝ)..T, u t = 0 :=
        (mul_eq_zero.mp hu0).resolve_left (inv_ne_zero hT.ne')
      rwa [intervalIntegral.integral_of_le hT.le] at h1
    have hae : u =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun t ht ↦ hu_nn t (Set.Ioc_subset_Icc_self ht))
        (hu_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hint0
    have hprod_ae : (fun t ↦ u t ^ r * v t ^ s) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
      filter_upwards [hae] with t ht using by simp [ht, Real.zero_rpow hr.ne']
    rw [timeAvg_apply, intervalIntegral.integral_of_le hT.le, integral_congr_ae hprod_ae]
    simp
  rcases (timeAvg_nonneg hT hf_nn).eq_or_lt with hA0 | hA_pos
  · rw [hzero hp hf_cont hf_nn hA0.symm, ← hA0, Real.zero_rpow hp.ne', zero_mul]
  · rcases (timeAvg_nonneg hT hg_nn).eq_or_lt with hB0 | hB_pos
    · have hcomm : (fun t ↦ f t ^ p * g t ^ q) = fun t ↦ g t ^ q * f t ^ p :=
        funext fun _ ↦ mul_comm _ _
      rw [hcomm, hzero hq hg_cont hg_nn hB0.symm, ← hB0, Real.zero_rpow hq.ne', mul_zero]
    · let A : ℝ := timeAvg T f
      let B : ℝ := timeAvg T g
      have hAB_pos : 0 < A ^ p * B ^ q :=
        mul_pos (Real.rpow_pos_of_pos hA_pos p) (Real.rpow_pos_of_pos hB_pos q)
      have hrhs_int : IntervalIntegrable
          (fun t ↦ (A ^ p * B ^ q) * (p * (f t / A) + q * (g t / B))) volume 0 T :=
        ((hf_int.div_const A).const_mul p |>.add ((hg_int.div_const B).const_mul q)).const_mul _
      have hmono := timeAvg_mono hT hp_int hrhs_int fun t ht ↦ by
        have hy := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
          (div_nonneg (hf_nn t ht) hA_pos.le) (div_nonneg (hg_nn t ht) hB_pos.le) hpq
        rw [Real.div_rpow (hf_nn t ht) hA_pos.le, Real.div_rpow (hg_nn t ht) hB_pos.le,
          div_mul_div_comm, div_le_iff₀ hAB_pos] at hy
        linarith
      refine hmono.trans_eq ?_
      have hlin : (fun t ↦ (A ^ p * B ^ q) * (p * (f t / A) + q * (g t / B))) =
          fun t ↦ (A ^ p * B ^ q) * ((p * A⁻¹) * f t + (q * B⁻¹) * g t) := funext fun _ ↦ by ring
      rw [hlin, timeAvg_const_mul, timeAvg_add (hf_int.const_mul _) (hg_int.const_mul _),
        timeAvg_const_mul, timeAvg_const_mul]
      change (A ^ p * B ^ q) * (p * A⁻¹ * A + q * B⁻¹ * B) = A ^ p * B ^ q
      rw [mul_assoc p A⁻¹ A, inv_mul_cancel₀ hA_pos.ne', mul_one,
        mul_assoc q B⁻¹ B, inv_mul_cancel₀ hB_pos.ne', mul_one, hpq, mul_one]

/-- Concave Jensen inequality `\langle f^r \rangle_T \le \langle f \rangle_T^r` for `0 < r \le 1`
and continuous nonnegative `f` on `[0, T]`. -/
theorem timeAvg_rpow_le {T r : ℝ} (hT : 0 < T) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) :
    timeAvg T (fun t ↦ f t ^ r) ≤ timeAvg T f ^ r := by
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simp only [Real.rpow_one]
    exact le_rfl
  · have h := timeAvg_mul_rpow_le hT hr0 (sub_pos.mpr hr_lt) (add_sub_cancel r 1)
      hf_cont continuousOn_const hf_nn (fun _ _ ↦ zero_le_one)
    rw [timeAvg_const hT.ne' 1, Real.one_rpow, mul_one] at h
    simpa only [Real.rpow_one, mul_one] using h

/-! ### 4. Dimensionless Norms, Dissipation, Inverse Length Scales, and Hierarchies -/

/-- Dimensionless Sobolev norm
`F_{n,m,d}(u) = \nu^{-1} L^{1/\alpha_{n,m,d}} \|\nabla^n u\|_{2m,L}`. -/
def dimlessNormF {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν⁻¹ * L ^ (1 / scalingExponent n m d) * periodicLpNorm L (2 * m) (iteratedGradHSNorm n u)

theorem dimlessNormF_def {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    dimlessNormF L ν n m u =
      ν⁻¹ * L ^ (1 / scalingExponent n m d) *
        periodicLpNorm L (2 * m) (iteratedGradHSNorm n u) := by rfl

@[simp, grind =]
theorem dimlessNormF_apply {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    dimlessNormF L ν n m u =
      ν⁻¹ * L ^ (1 / scalingExponent n m d) *
        periodicLpNorm L (2 * m) (iteratedGradHSNorm n u) := by rfl

/-- Nonnegativity of `dimlessNormF L ν n m u` for `L \ge 0` and `\nu \ge 0`. -/
theorem dimlessNormF_nonneg {d : ℕ} {L ν : ℝ} (hL : 0 ≤ L) (hν : 0 ≤ ν) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ dimlessNormF L ν n m u := by
  rw [dimlessNormF_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hν) (Real.rpow_nonneg hL _))
    (periodicLpNorm_nonneg _ _ _)

/-- Time-averaged viscous energy dissipation rate
`\varepsilon = \nu L^{-d} \langle H_{1,L} \rangle_T`. -/
def kolmogorovDissipationRate {d : ℕ} (L ν T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν * L ^ (-(d : ℝ)) * timeAvg T (fun t ↦ periodicSobolevEnergy L 1 (u t))

theorem kolmogorovDissipationRate_def {d : ℕ} (L ν T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    kolmogorovDissipationRate L ν T u =
      ν * L ^ (-(d : ℝ)) * timeAvg T (fun t ↦ periodicSobolevEnergy L 1 (u t)) := by rfl

@[simp, grind =]
theorem kolmogorovDissipationRate_apply {d : ℕ} (L ν T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    kolmogorovDissipationRate L ν T u =
      ν * L ^ (-(d : ℝ)) * timeAvg T (fun t ↦ periodicSobolevEnergy L 1 (u t)) := by rfl

/-- Nonnegativity of `kolmogorovDissipationRate L ν T u` for `L, \nu \ge 0` and `T > 0`. -/
theorem kolmogorovDissipationRate_nonneg {d : ℕ} {L ν T : ℝ} (hL : 0 ≤ L) (hν : 0 ≤ ν)
    (hT : 0 < T) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ kolmogorovDissipationRate L ν T u := by
  rw [kolmogorovDissipationRate_apply]
  exact mul_nonneg (mul_nonneg hν (Real.rpow_nonneg hL _))
    (timeAvg_nonneg hT fun t _ ↦ periodicSobolevEnergy_nonneg L 1 (u t))

/-- Three-dimensional vorticity representation
`\varepsilon = \nu L^{-3} \langle \int_{V_{3,L}} |\omega|^2 \rangle_T` for `C^2` `L`-periodic
solenoidal velocity fields. -/
theorem kolmogorovDissipationRate_three_eq_vorticity {L ν T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsSpatiallyPeriodic L (u t))
    (hu_cd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t))
    (hdiv : ∀ t ∈ Set.Icc 0 T, ∀ x, TauCeti.PDE.pointwiseDiv (u t) x = 0) :
    kolmogorovDissipationRate L ν T u =
      ν * L ^ (-(3 : ℝ)) *
        timeAvg T (fun t ↦ ∫ x in periodicBox 3 L, ‖vorticity3D (u t) x‖ ^ 2) := by
  rw [kolmogorovDissipationRate_apply, timeAvg_apply, timeAvg_apply]
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT.le] at ht
  exact periodicSobolevEnergy_one_three_eq hL (hu_per t ht) (hu_cd t ht) (hdiv t ht)

/-- Inverse Kolmogorov length scale `\lambda_k^{-1} = (\varepsilon / \nu^3)^{1/4}`. -/
def invKolmogorovLength (ε ν : ℝ) : ℝ := (ε / ν ^ 3) ^ ((1 : ℝ) / 4)

theorem invKolmogorovLength_def (ε ν : ℝ) :
    invKolmogorovLength ε ν = (ε / ν ^ 3) ^ ((1 : ℝ) / 4) := by rfl

@[simp, grind =]
theorem invKolmogorovLength_apply (ε ν : ℝ) :
    invKolmogorovLength ε ν = (ε / ν ^ 3) ^ ((1 : ℝ) / 4) := by rfl

/-- Conventional Kolmogorov scale bound: if `0 \le \varepsilon \le \nu^3 L^{-4} \mathrm{Re}^3`,
then `L \lambda_k^{-1} \le \mathrm{Re}^{3/4}`. -/
theorem L_mul_invKolmogorovLength_le_of_dissipation_le {L ν ε Re : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hε0 : 0 ≤ ε) (hRe : 0 ≤ Re)
    (hε : ε ≤ ν ^ 3 * L ^ (-(4 : ℝ)) * Re ^ 3) :
    L * invKolmogorovLength ε ν ≤ Re ^ ((3 : ℝ) / 4) := by
  rw [invKolmogorovLength_apply]
  have hdiv : ε / ν ^ 3 ≤ L ^ (-(4 : ℝ)) * Re ^ 3 := by
    rw [div_le_iff₀ (pow_pos hν 3)]
    calc ε ≤ ν ^ 3 * L ^ (-(4 : ℝ)) * Re ^ 3 := hε
      _ = L ^ (-(4 : ℝ)) * Re ^ 3 * ν ^ 3 := by ring
  calc L * (ε / ν ^ 3) ^ ((1 : ℝ) / 4)
      ≤ L * (L ^ (-(4 : ℝ)) * Re ^ 3) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hε0 (pow_pos hν 3).le) hdiv (by norm_num)) hL.le
    _ = Re ^ ((3 : ℝ) / 4) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) (pow_nonneg hRe 3),
          ← Real.rpow_mul hL.le, ← Real.rpow_natCast Re 3, ← Real.rpow_mul hRe]
        have hLexp : L ^ (-(4 : ℝ) * ((1 : ℝ) / 4)) = L⁻¹ := by
          rw [show -(4 : ℝ) * ((1 : ℝ) / 4) = -1 by norm_num, Real.rpow_neg_one]
        have hRexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (3 : ℝ) / 4 := by norm_num
        rw [hLexp, hRexp, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- Dynamic inverse length scale `\ell_{n,m,d}^{-1}(u) = L^{-1} F_{n,m,d}(u)^{1/(n+1)}`. -/
def invLengthScale {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  L⁻¹ * (dimlessNormF L ν n m u) ^ (1 / ((n : ℝ) + 1))

theorem invLengthScale_def {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    invLengthScale L ν n m u = L⁻¹ * (dimlessNormF L ν n m u) ^ (1 / ((n : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem invLengthScale_apply {d : ℕ} (L ν : ℝ) (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    invLengthScale L ν n m u = L⁻¹ * (dimlessNormF L ν n m u) ^ (1 / ((n : ℝ) + 1)) := by rfl

/-- Defining identity `(L \ell_{n,m,d}^{-1}(u))^{n+1} = F_{n,m,d}(u)`. -/
theorem L_mul_invLengthScale_pow_succ {d : ℕ} {L ν : ℝ} (hL : 0 < L) (hν : 0 ≤ ν)
    (n : ℕ) (m : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (L * invLengthScale L ν n m u) ^ (n + 1) = dimlessNormF L ν n m u := by
  rw [invLengthScale_apply, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul,
    ← Real.rpow_natCast ((dimlessNormF L ν n m u) ^ _) (n + 1),
    ← Real.rpow_mul (dimlessNormF_nonneg hL.le hν n m u), Nat.cast_add, Nat.cast_one,
    one_div_mul_cancel (by positivity), Real.rpow_one]

/-- Time-averaged dynamic inverse length-scale bound
`\langle L \ell_{n,m,d}^{-1} \rangle_T \le B^{1/((4-d)(n+1)\alpha_{n,m,d})}`. -/
theorem timeAvg_L_mul_invLengthScale_le {d n : ℕ} {L ν m T B : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hT : 0 < T) (hd : (d : ℝ) < 4)
    (hm : 0 < m) (hden : (d : ℝ) < 2 * m * ((n : ℝ) + 1))
    (hexp : 1 ≤ (4 - (d : ℝ)) * ((n : ℝ) + 1) * scalingExponent n m d)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn (fun t ↦ dimlessNormF L ν n m (u t)) (Set.Icc 0 T))
    (hbound : timeAvg T (fun t ↦
      (dimlessNormF L ν n m (u t)) ^ ((4 - (d : ℝ)) * scalingExponent n m d)) ≤ B) :
    timeAvg T (fun t ↦ L * invLengthScale L ν n m (u t)) ≤
      B ^ (1 / ((4 - (d : ℝ)) * ((n : ℝ) + 1) * scalingExponent n m d)) := by
  have hα_pos : 0 < scalingExponent n m d := scalingExponent_pos hm hden
  have hα0 : scalingExponent n m d ≠ 0 := hα_pos.ne'
  have hd4_ne : (4 : ℝ) - (d : ℝ) ≠ 0 := (sub_pos.mpr hd).ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp : 0 < (4 - (d : ℝ)) * scalingExponent n m d :=
    mul_pos (sub_pos.mpr hd) hα_pos
  have hq : 0 < (4 - (d : ℝ)) * ((n : ℝ) + 1) * scalingExponent n m d := by
    have : (4 - (d : ℝ)) * ((n : ℝ) + 1) * scalingExponent n m d =
        ((4 - (d : ℝ)) * scalingExponent n m d) * ((n : ℝ) + 1) := by ring
    rw [this]
    exact mul_pos hp (by positivity)
  let r : ℝ := 1 / ((4 - (d : ℝ)) * ((n : ℝ) + 1) * scalingExponent n m d)
  let g : ℝ → ℝ :=
    fun t ↦ (dimlessNormF L ν n m (u t)) ^ ((4 - (d : ℝ)) * scalingExponent n m d)
  have hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t := fun t _ ↦
    Real.rpow_nonneg (dimlessNormF_nonneg hL.le hν.le n m (u t)) _
  have heq : (fun t ↦ L * invLengthScale L ν n m (u t)) = fun t ↦ g t ^ r := funext fun t ↦ by
    dsimp only [g, r]
    rw [invLengthScale_apply, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul,
      ← Real.rpow_mul (dimlessNormF_nonneg hL.le hν.le n m (u t))]
    congr 1
    field_simp
  rw [heq]
  exact (timeAvg_rpow_le hT (one_div_pos.mpr hq) (div_le_one_of_le₀ hexp hq.le)
    (hcont.rpow_const fun _ _ ↦ Or.inr hp.le) hg_nn).trans
    (Real.rpow_le_rpow (timeAvg_nonneg hT hg_nn) hbound (one_div_pos.mpr hq).le)

/-- Planar (`d = 2`) hierarchy functional `P_{n,m}(u) = \|\nabla^n u\|_{2m}^{2\alpha_{n,m,2}}` on
`unitPeriodicBox 2`. -/
def planarNormP (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (2 * scalingExponent n m 2)

theorem planarNormP_def (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP n m u =
      (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (2 * scalingExponent n m 2) := by rfl

@[simp, grind =]
theorem planarNormP_apply (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP n m u =
      (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (2 * scalingExponent n m 2) := by rfl

/-- Nonnegativity of `planarNormP n m u`. -/
theorem planarNormP_nonneg (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarNormP n m u := by
  rw [planarNormP_apply]
  exact Real.rpow_nonneg (unitLpNorm_nonneg _ _) _

theorem planarNormP_one_one (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP 1 1 u = unitSobolevEnergy 1 u := by
  rw [planarNormP_apply, scalingExponent_one_one_two,
    show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, unitLpNorm_two_iteratedGradHSNorm_sq]

theorem planarNormP_zero_two (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP 0 2 u = ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ) := by
  rw [planarNormP_apply, scalingExponent_two, show (2 : ℝ) * 2 = 4 by norm_num,
    show 2 * (2 / (2 * ((0 : ℕ) + 1) - 1 : ℝ)) = 4 by norm_num]
  exact (unitLpNorm_rpow (d := 2) (p := 4) (by norm_num) (iteratedGradHSNorm 0 u)).trans
    (setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      simp [iteratedGradHSNorm_zero])

/-- Planar (`d = 2`) `L^\infty` limit functional
`P_{n,\infty}(u) = \|\nabla^n u\|_\infty^{2/(n+1)}`. -/
def planarNormPInfty (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (unitSupNorm (iteratedGradHSNorm n u)) ^ (2 / ((n : ℝ) + 1))

theorem planarNormPInfty_def (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormPInfty n u = (unitSupNorm (iteratedGradHSNorm n u)) ^ (2 / ((n : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem planarNormPInfty_apply (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormPInfty n u = (unitSupNorm (iteratedGradHSNorm n u)) ^ (2 / ((n : ℝ) + 1)) := by rfl

theorem planarNormPInfty_zero (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormPInfty 0 u = unitSupNorm (iteratedGradHSNorm 0 u) ^ 2 := by
  rw [planarNormPInfty_apply]
  norm_num

theorem planarNormPInfty_one (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormPInfty 1 u = unitSupNorm (iteratedGradHSNorm 1 u) := by
  rw [planarNormPInfty_apply]
  norm_num

/-- Planar (`d = 2`) inverse length-scale bound in terms of `\langle P_{n,m} \rangle_T` on the
unit periodic box (`L = 1`). -/
theorem timeAvg_invLengthScale_two_le {n : ℕ} {ν m T : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hm : 0 < m) (hden : 1 < m * ((n : ℝ) + 1))
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn (fun t ↦ unitLpNorm (2 * m) (iteratedGradHSNorm n (u t)))
      (Set.Icc 0 T)) :
    timeAvg T (fun t ↦ invLengthScale 1 ν n m (u t)) ≤
      ν⁻¹ ^ (1 / ((n : ℝ) + 1)) *
        (timeAvg T (fun t ↦ planarNormP n m (u t))) ^
          (1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)) := by
  have hden2 : ((2 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; linarith
  have hα_pos : 0 < scalingExponent n m 2 := scalingExponent_pos hm hden2
  have hexp : 1 ≤ 2 * ((n : ℝ) + 1) * scalingExponent n m 2 := by
    rw [scalingExponent_two]
    have hsub : 0 < m * ((n : ℝ) + 1) - 1 := sub_pos.mpr hden
    have hge1 : 1 ≤ ((n : ℝ) + 1) * (m / (m * ((n : ℝ) + 1) - 1)) := by
      rw [mul_div_assoc', one_le_div hsub]
      linarith
    linarith
  have hq : 0 < 2 * ((n : ℝ) + 1) * scalingExponent n m 2 := lt_of_lt_of_le zero_lt_one hexp
  have hP_cont : ContinuousOn (fun t ↦ planarNormP n m (u t)) (Set.Icc 0 T) := by
    simp only [planarNormP_def]
    exact hcont.rpow_const fun _ _ ↦ Or.inr (mul_pos zero_lt_two hα_pos).le
  have heq : (fun t ↦ invLengthScale 1 ν n m (u t)) =
      fun t ↦ ν⁻¹ ^ (1 / ((n : ℝ) + 1)) *
        (planarNormP n m (u t)) ^ (1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)) :=
      funext fun t ↦ by
    rw [invLengthScale_apply, dimlessNormF_apply, planarNormP_apply, inv_one, one_mul,
      Real.one_rpow, mul_one, periodicLpNorm_one,
      Real.mul_rpow (inv_nonneg.mpr hν.le) (unitLpNorm_nonneg _ _),
      ← Real.rpow_mul (unitLpNorm_nonneg _ _)]
    congr 2
    have hα0 := hα_pos.ne'
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [heq, timeAvg_const_mul]
  exact mul_le_mul_of_nonneg_left
    (timeAvg_rpow_le hT (one_div_pos.mpr hq) (div_le_one_of_le₀ hexp hq.le) hP_cont
      fun t _ ↦ planarNormP_nonneg n m (u t))
    (Real.rpow_nonneg (inv_nonneg.mpr hν.le) _)

/-- Three-dimensional (`d = 3`) hierarchy functional
`Q_{n,m}(u) = \|\nabla^n u\|_{2m}^{\alpha_{n,m,3}}` on `unitPeriodicBox 3`. -/
def threeDimNormQ (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (scalingExponent n m 3)

theorem threeDimNormQ_def (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ n m u =
      (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (scalingExponent n m 3) := by rfl

@[simp, grind =]
theorem threeDimNormQ_apply (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ n m u =
      (unitLpNorm (2 * m) (iteratedGradHSNorm n u)) ^ (scalingExponent n m 3) := by rfl

/-- Nonnegativity of `threeDimNormQ n m u`. -/
theorem threeDimNormQ_nonneg (n : ℕ) (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ threeDimNormQ n m u := by
  rw [threeDimNormQ_apply]
  exact Real.rpow_nonneg (unitLpNorm_nonneg _ _) _

theorem threeDimNormQ_one_one (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ 1 1 u = unitSobolevEnergy 1 u := by
  rw [threeDimNormQ_apply, scalingExponent_one_one_three,
    show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, unitLpNorm_two_iteratedGradHSNorm_sq]

theorem threeDimNormQ_zero_two (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    threeDimNormQ 0 2 u = ∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ) := by
  rw [threeDimNormQ_apply, scalingExponent_three, show (2 : ℝ) * 2 = 4 by norm_num,
    show 4 / (4 * ((0 : ℕ) + 1) - 3 : ℝ) = 4 by norm_num]
  exact (unitLpNorm_rpow (d := 3) (p := 4) (by norm_num) (iteratedGradHSNorm 0 u)).trans
    (setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ by
      simp [iteratedGradHSNorm_zero])

/-- Three-dimensional (`d = 3`) inverse length-scale bound in terms of `\langle Q_{n,m} \rangle_T`
on the unit periodic box (`L = 1`). -/
theorem timeAvg_invLengthScale_three_le {n : ℕ} {ν m T : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hm : 0 < m) (hden : (3 : ℝ) < 2 * m * ((n : ℝ) + 1))
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hcont : ContinuousOn (fun t ↦ unitLpNorm (2 * m) (iteratedGradHSNorm n (u t)))
      (Set.Icc 0 T)) :
    timeAvg T (fun t ↦ invLengthScale 1 ν n m (u t)) ≤
      ν⁻¹ ^ (1 / ((n : ℝ) + 1)) *
        (timeAvg T (fun t ↦ threeDimNormQ n m (u t))) ^
          (1 / (((n : ℝ) + 1) * scalingExponent n m 3)) := by
  have hden3 : ((3 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; exact hden
  have hα_pos : 0 < scalingExponent n m 3 := scalingExponent_pos hm hden3
  have hexp : 1 ≤ ((n : ℝ) + 1) * scalingExponent n m 3 := by
    rw [scalingExponent_three, mul_div_assoc', one_le_div (sub_pos.mpr hden)]
    linarith
  have hq : 0 < ((n : ℝ) + 1) * scalingExponent n m 3 := lt_of_lt_of_le zero_lt_one hexp
  have hQ_cont : ContinuousOn (fun t ↦ threeDimNormQ n m (u t)) (Set.Icc 0 T) := by
    simp only [threeDimNormQ_def]
    exact hcont.rpow_const fun _ _ ↦ Or.inr hα_pos.le
  have heq : (fun t ↦ invLengthScale 1 ν n m (u t)) =
      fun t ↦ ν⁻¹ ^ (1 / ((n : ℝ) + 1)) *
        (threeDimNormQ n m (u t)) ^ (1 / (((n : ℝ) + 1) * scalingExponent n m 3)) :=
      funext fun t ↦ by
    rw [invLengthScale_apply, dimlessNormF_apply, threeDimNormQ_apply, inv_one, one_mul,
      Real.one_rpow, mul_one, periodicLpNorm_one,
      Real.mul_rpow (inv_nonneg.mpr hν.le) (unitLpNorm_nonneg _ _),
      ← Real.rpow_mul (unitLpNorm_nonneg _ _)]
    congr 2
    have hα0 := hα_pos.ne'
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [heq, timeAvg_const_mul]
  exact mul_le_mul_of_nonneg_left
    (timeAvg_rpow_le hT (one_div_pos.mpr hq) (div_le_one_of_le₀ hexp hq.le) hQ_cont
      fun t _ ↦ threeDimNormQ_nonneg n m (u t))
    (Real.rpow_nonneg (inv_nonneg.mpr hν.le) _)

/-! ### 5. Unit-Box `L^p` Monotonicity and Bidirectional `m`-Ordering Witnesses -/

/-- Monotonicity of unit-box `L^p` norms: `\|u\|_p \le \|u\|_q` for `0 < p \le q` on
`unitPeriodicBox d`. -/
theorem unitLpNorm_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] {p q : ℝ}
    (hp : 0 < p) (hq : p ≤ q) {u : EuclideanSpace ℝ (Fin d) → E}
    (hint_p : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (unitPeriodicBox d) volume)
    (hint_q : IntegrableOn (fun x ↦ ‖u x‖ ^ q) (unitPeriodicBox d) volume) :
    unitLpNorm p u ≤ unitLpNorm q u := by
  rcases eq_or_lt_of_le hq with rfl | hpq_lt
  · exact le_rfl
  have hq : 0 < q := hp.trans hpq_lt
  set Ip : ℝ := ∫ x in unitPeriodicBox d, ‖u x‖ ^ p
  set Iq : ℝ := ∫ x in unitPeriodicBox d, ‖u x‖ ^ q
  have hIp_nn : 0 ≤ Ip := setIntegral_nonneg (measurableSet_unitPeriodicBox d) fun x _ ↦
    Real.rpow_nonneg (norm_nonneg (u x)) p
  have hIq_nn : 0 ≤ Iq := setIntegral_nonneg (measurableSet_unitPeriodicBox d) fun x _ ↦
    Real.rpow_nonneg (norm_nonneg (u x)) q
  have hIp_le : Ip ≤ Iq ^ (p / q) := by
    rcases eq_or_lt_of_le hIq_nn with hIq0 | hIq_pos
    · have hae : ∀ᵐ x ∂volume.restrict (unitPeriodicBox d), ‖u x‖ ^ q = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg (u x)) q) hint_q).mp hIq0.symm
      have hae_p : ∀ᵐ x ∂volume.restrict (unitPeriodicBox d), ‖u x‖ ^ p = 0 := by
        filter_upwards [hae] with x hx
        simp [(Real.rpow_eq_zero (norm_nonneg (u x)) hq.ne').mp hx, hp.ne']
      rw [show Ip = 0 from integral_eq_zero_of_ae hae_p, ← hIq0,
        Real.zero_rpow (div_pos hp hq).ne']
    · set α : ℝ := p / q
      set β : ℝ := 1 - α
      have hα : 0 < α := div_pos hp hq
      have hβ : 0 < β := sub_pos.mpr ((div_lt_one hq).mpr hpq_lt)
      have hαβ : α + β = 1 := add_sub_cancel _ _
      have hIq_pow_pos : 0 < Iq ^ α := Real.rpow_pos_of_pos hIq_pos α
      have hrhs_int : IntegrableOn (fun x ↦ (Iq ^ α) * (α * (‖u x‖ ^ q / Iq) + β))
          (unitPeriodicBox d) volume :=
        (((hint_q.div_const Iq).const_mul α).add (integrableOn_const
          (hs := by rw [volume_unitPeriodicBox_eq d]; exact ENNReal.one_ne_top))).const_mul _
      have hmono := setIntegral_mono_on hint_p hrhs_int (measurableSet_unitPeriodicBox d)
        fun x _ ↦ by
          have hy := Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
            (div_nonneg (Real.rpow_nonneg (norm_nonneg (u x)) q) hIq_pos.le) zero_le_one hαβ
          rw [Real.one_rpow, mul_one,
            Real.div_rpow (Real.rpow_nonneg (norm_nonneg (u x)) q) hIq_pos.le,
            ← Real.rpow_mul (norm_nonneg (u x)),
            show q * α = p by dsimp only [α]; exact mul_div_cancel₀ p hq.ne',
            div_le_iff₀ hIq_pow_pos] at hy
          linarith
      refine hmono.trans_eq ?_
      rw [integral_const_mul, integral_add ((hint_q.div_const Iq).const_mul α)
        (integrableOn_const (hs := by rw [volume_unitPeriodicBox_eq d]; exact ENNReal.one_ne_top)),
        integral_const_mul, integral_div]
      simp only [setIntegral_const, Measure.real_def, volume_unitPeriodicBox_eq d,
        ENNReal.toReal_one, one_smul]
      change (Iq ^ α) * (α * (Iq / Iq) + β) = Iq ^ α
      rw [div_self hIq_pos.ne', mul_one, hαβ, mul_one]
  have hpow : Ip ^ (q / p) ≤ Iq :=
    (Real.rpow_le_rpow hIp_nn hIp_le (div_pos hq hp).le).trans_eq (by
      rw [← Real.rpow_mul hIq_nn, div_mul_div_cancel₀ hq.ne', div_self hp.ne', Real.rpow_one])
  rw [unitLpNorm_def, periodicLpNorm_def, unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  exact (Real.rpow_le_rpow_iff (unitLpNorm_nonneg p u) (unitLpNorm_nonneg q u) hq).mp (by
    change (Ip ^ (1 / p)) ^ q ≤ (Iq ^ (1 / q)) ^ q
    rw [← Real.rpow_mul hIp_nn, one_div_mul_eq_div, ← Real.rpow_mul hIq_nn,
      one_div_mul_cancel hq.ne', Real.rpow_one]
    exact hpow)

/-- Monotonicity `\|u\|_p \le \|u\|_q` for continuous maps on `unitPeriodicBox d`. -/
theorem unitLpNorm_le_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {u : EuclideanSpace ℝ (Fin d) → E} (hu : Continuous u) :
    unitLpNorm p u ≤ unitLpNorm q u :=
  unitLpNorm_le hp hpq
    ((hu.norm.rpow_const fun _ ↦ Or.inr hp.le).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d))
    ((hu.norm.rpow_const fun _ ↦ Or.inr (hp.trans_le hpq).le).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d))

end Papers.arxiv_2206_00414

end
