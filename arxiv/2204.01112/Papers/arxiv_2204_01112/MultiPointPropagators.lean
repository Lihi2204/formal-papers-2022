module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2204_01112.ActionAndSchilder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Density

/-!
# Two-Point and Three-Point Propagators and Short-Time First Passage of fBM

This module formalizes Section 3.1 and Section 3.2 of B. Meerson and G. Oshanin,
*Geometrical optics of large deviations of fractional Brownian motion* (`arXiv:2204.01112v1`,
`MO_resubmission1.tex`, lines 139--251):

1. **Two-point propagator and optimal path (Section 3.1)**:
   - Exact centered Gaussian density `twoPointGaussianPDF` and Radon--Nikodym density theorems
   `twoPointGaussianPDF_eq_gaussianPDFReal`,
   `IsScaledTwoSidedFBM.hasLaw_eval_twoPointGaussianPDF`,
     `IsScaledTwoSidedFBM.hasPDF_eval`, and `IsScaledTwoSidedFBM.pdf_eval_ae_eq`.
   - Lagrange multiplier `twoPointMultiplier` and Cameron--Martin optimal trajectory
     `twoPointOptimalPath`, boundary evaluations, Brownian (`H = 1 / 2`) piecewise-ballistic
     profile, ballistic (`H = 1`) linear profile, smoothness (`ContDiffOn ℝ ⊤` on `Ioo 0 T` and
     global `ContDiff ℝ 1` on `ℝ` for `1 / 2 < H`), and cusp secant-slope blowup at `t = 0` and
     `t = T` for `0 < H < 1 / 2`.
   - Minimum action `twoPointAction`, variational lower bounds `twoPointAction_le_fbmAction` and
     `twoPointAction_le_fbmAction_of_eq`, uniqueness `eq_twoPointOptimalPath_of_fbmAction_eq`, and
     Schilder logarithmic tail asymptotics in the large-displacement (`X → ∞`) and short-time
     (`T → 0⁺`) regimes for both the two-point tail and the first-passage distribution.
2. **Three-point propagator (Section 3.2)**:
   - Dimensionless correlation ratio `threePointCorr` (`g`), strict bound `-1 < g < 1`, and strict
     positivity of the `2 × 2` covariance Gram determinant.
   - Lagrange multipliers `threePointLambda` and `threePointMu`, optimal trajectory
     `threePointOptimalPath`, repaired minimum action `threePointAction`, linear-combination
     action identity `threePointAction_eq_quarter_linComb`, global variational optimality and
     uniqueness in `ScaledFbmRKHS D H`, and small-noise Schilder ball large-deviation asymptotics
     `tendsto_threePoint_ball_ldp` together with the shrinking-radius limit `δ → 0⁺`.

## Main declarations

- `Papers.«arxiv-2204.01112».twoPointGaussianPDF`, `twoPointGaussianPDF_eq_gaussianPDFReal`,
  `Papers.«arxiv-2204.01112».IsScaledTwoSidedFBM.hasPDF_eval`.
- `Papers.«arxiv-2204.01112».twoPointMultiplier`, `twoPointOptimalPath`,
  `twoPointOptimalPath_half`, `twoPointOptimalPath_one`, `contDiff_one_twoPointOptimalPath`,
  `tendsto_twoPointOptimalPath_slope_zero`, `tendsto_twoPointOptimalPath_slope_self`.
- `Papers.«arxiv-2204.01112».twoPointAction`, `fbmAction_twoPointOptimalPath`,
  `twoPointAction_le_fbmAction`, `eq_twoPointOptimalPath_of_fbmAction_eq`,
  `tendsto_twoPoint_tail_large_X`, `tendsto_twoPoint_tail_small_T`,
  `tendsto_firstPassage_tail_small_T`.
- `Papers.«arxiv-2204.01112».threePointCorr`, `threePointCorr_abs_lt_one`, `threePointLambda`,
  `threePointMu`, `threePointOptimalPath`, `threePointAction`, `fbmAction_threePointOptimalPath`,
  `threePointAction_eq_quarter_linComb`, `threePointAction_le_fbmAction`,
  `tendsto_threePoint_ball_ldp`.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Section 3.1 (`\label{propagator}`), Eq. (`\ref{GreenfBM}`): `twoPointGaussianPDF`,
  `twoPointGaussianPDF_eq_gaussianPDFReal`, `IsScaledTwoSidedFBM.hasPDF_eval`.
- Section 3.1, Eqs. (`\ref{xlambda}`)--(`\ref{xXT}`) and Fig. `\ref{xfBM}`: `twoPointMultiplier`,
  `twoPointOptimalPath`, `twoPointOptimalPath_half`, `twoPointOptimalPath_one`,
  `contDiffOn_twoPointOptimalPath_Ioo`, `contDiff_one_twoPointOptimalPath`,
  `tendsto_twoPointOptimalPath_slope_zero`, `tendsto_twoPointOptimalPath_slope_self`.
- Section 3.1, Eqs. (`\ref{actionresult}`)--(`\ref{fp05}`): `twoPointAction`,
  `fbmAction_twoPointOptimalPath`, `twoPointAction_le_fbmAction`,
  `eq_twoPointOptimalPath_of_fbmAction_eq`, `tendsto_twoPoint_tail_large_X`,
  `tendsto_twoPoint_tail_small_T`, `tendsto_firstPassage_tail_small_T`.
- Section 3.2 (`\label{three}`), Eqs. (`\ref{3opt}`)--(`\ref{3point}`): `threePointCorr`,
  `threePointCorr_abs_lt_one`, `threePointLambda`, `threePointMu`, `threePointOptimalPath`,
  `threePointAction`, `threePointAction_eq_quarter_linComb`, `fbmAction_threePointOptimalPath`,
  `threePointAction_le_fbmAction`, `tendsto_threePoint_ball_ldp`.

## Formalization notes

In Section 3.2, Eq. (`\ref{3point}`) (`MO_resubmission1.tex`, line 244), the cross-term inside the
parentheses is printed with an extraneous factor of `D` in its denominator
(`2 g X₁ X₂ / (D T₁^H T₂^H)`), whereas `D⁻¹` is already factored out in the prefactor
`1 / (4 D (1 - g²))`. Expanding `S = (λ / 4) X₁ + (μ / 4) X₂` from Eqs. (`\ref{lambda3}`),
(`\ref{mu3}`), and (21) yields the dimensionally consistent cross-term
`2 g X₁ X₂ / (T₁^H T₂^H)`, formalized in `threePointAction`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory.Schilder

/-! ### Section 3.1: Two-point propagator, optimal trajectory, and short-time first passage -/

section TwoPointPropagator

/-- Exact two-point Gaussian probability density (propagator) of two-sided fractional Brownian
motion at position `X` and time `T`:
`(√(4 * π * D * T ^ (2 * H)))⁻¹ * exp (-X ^ 2 / (4 * D * T ^ (2 * H)))`. -/
@[expose] noncomputable def twoPointGaussianPDF (D H X T : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * D * T ^ (2 * H)))⁻¹ * Real.exp (-X ^ 2 / (4 * D * T ^ (2 * H)))

/-- Definitional expansion of `twoPointGaussianPDF`. -/
theorem twoPointGaussianPDF_def (D H X T : ℝ) :
    twoPointGaussianPDF D H X T =
      (Real.sqrt (4 * Real.pi * D * T ^ (2 * H)))⁻¹ *
        Real.exp (-X ^ 2 / (4 * D * T ^ (2 * H))) := rfl

@[simp, grind =]
theorem twoPointGaussianPDF_apply (D H X T : ℝ) :
    twoPointGaussianPDF D H X T =
      (Real.sqrt (4 * Real.pi * D * T ^ (2 * H)))⁻¹ *
        Real.exp (-X ^ 2 / (4 * D * T ^ (2 * H))) := rfl

/-- For `0 < D` and `0 < T`, `twoPointGaussianPDF D H X T` agrees with the centered Gaussian
probability density `ProbabilityTheory.gaussianPDFReal 0 ((2 * D * T ^ (2 * H)).toNNReal) X`. -/
theorem twoPointGaussianPDF_eq_gaussianPDFReal {D : ℝ} (hD : 0 < D) (H X : ℝ) {T : ℝ}
    (hT : 0 < T) :
    twoPointGaussianPDF D H X T =
      ProbabilityTheory.gaussianPDFReal 0 ((2 * D * T ^ (2 * H)).toNNReal) X := by
  have hvar : 0 ≤ 2 * D * T ^ (2 * H) :=
    mul_nonneg (mul_nonneg zero_le_two hD.le) (Real.rpow_nonneg hT.le _)
  rw [twoPointGaussianPDF_apply, ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ hvar,
    sub_zero]
  congr 2
  · congr 1; ring
  · ring

namespace IsScaledTwoSidedFBM

/-- Marginal law of `X T` (`0 < D`, `0 < H`, `0 < T`) presented as a Lebesgue density measure
with density `x ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T)`. -/
theorem hasLaw_eval_twoPointGaussianPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hD : 0 < D) (hH : 0 < H) {T : ℝ} (hT : 0 < T) :
    HasLaw (X T)
      (volume.withDensity fun x ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T)) P := by
  have hlaw := hX.hasLaw_eval hH.ne' T
  rw [abs_of_pos hT] at hlaw
  set v : ℝ≥0 := (2 * D * T ^ (2 * H)).toNNReal
  have hv_pos : 0 < (v : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact mul_pos (mul_pos two_pos hD) (Real.rpow_pos_of_pos hT _)
  rw [gaussianReal_of_var_ne_zero 0 (NNReal.coe_ne_zero.mp hv_pos.ne')] at hlaw
  have hdens : gaussianPDF 0 v = fun x ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T) := by
    ext x; rw [gaussianPDF_def, twoPointGaussianPDF_eq_gaussianPDFReal hD H x hT]
  rwa [hdens] at hlaw

/-- For `0 < D`, `0 < H`, and `0 < T`, the marginal evaluation `X T` of a two-sided fractional
Brownian motion admits a probability density function with respect to Lebesgue measure. -/
theorem hasPDF_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hD : 0 < D) (hH : 0 < H) {T : ℝ} (hT : 0 < T) :
    HasPDF (X T) P volume := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T) := by
    simp only [twoPointGaussianPDF_apply]; fun_prop
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity hmeas.aemeasurable
    (hasLaw_eval_twoPointGaussianPDF hX hD hH hT)

/-- Almost-everywhere identification of the Radon--Nikodym density `pdf (X T) P volume` with
`x ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T)` for `0 < D`, `0 < H`, and `0 < T`. -/
theorem pdf_eval_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hD : 0 < D) (hH : 0 < H) {T : ℝ} (hT : 0 < T) :
    pdf (X T) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T) := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (twoPointGaussianPDF D H x T) := by
    simp only [twoPointGaussianPDF_apply]; fun_prop
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hmeas.aemeasurable
    (hasLaw_eval_twoPointGaussianPDF hX hD hH hT)

end IsScaledTwoSidedFBM

/-- Lagrange multiplier `λ = X / (D * T ^ (2 * H))` enforcing the two-point endpoint constraint
`x(T) = X`. -/
@[expose] noncomputable def twoPointMultiplier (D H X T : ℝ) : ℝ :=
  X / (D * T ^ (2 * H))

/-- Definitional expansion of `twoPointMultiplier`. -/
theorem twoPointMultiplier_def (D H X T : ℝ) :
    twoPointMultiplier D H X T = X / (D * T ^ (2 * H)) := rfl

@[simp, grind =]
theorem twoPointMultiplier_apply (D H X T : ℝ) :
    twoPointMultiplier D H X T = X / (D * T ^ (2 * H)) := rfl

/-- Optimal Cameron--Martin trajectory `x_*(t) = (λ / 2) • scaledFbmKer D H T` in `ScaledFbmRKHS D
H`
minimizing `fbmAction D H` subject to `x(T) = X`. -/
@[expose] noncomputable def twoPointOptimalPath (D H X T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (twoPointMultiplier D H X T / 2) • scaledFbmKer D H T

/-- Definitional expansion of `twoPointOptimalPath`. -/
theorem twoPointOptimalPath_def (D H X T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    twoPointOptimalPath D H X T = (twoPointMultiplier D H X T / 2) • scaledFbmKer D H T := rfl

/-- Pointwise evaluation formula `x_*(t) = (X / (2 * D * T ^ (2 * H))) * κ(t, T)`. -/
@[simp, grind =]
theorem twoPointOptimalPath_apply (D H X T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) :
    twoPointOptimalPath D H X T t =
      (X / (2 * D * T ^ (2 * H))) * scaledTwoSidedFbmCov D H t T := by
  rw [← scaledFbmKer_inner D H t, twoPointOptimalPath_def, inner_smul_right,
    inner_scaledFbmKer_scaledFbmKer,
    twoPointMultiplier_apply]
  ring

/-- The two-point optimal path vanishes at `t = 0` whenever `H ≠ 0`. -/
theorem twoPointOptimalPath_zero (D : ℝ) {H : ℝ} (hH : H ≠ 0) (X T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    twoPointOptimalPath D H X T 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- Endpoint evaluation `x_*(T) = X` for `0 < D`, `0 < H`, and `0 < T`. -/
theorem twoPointOptimalPath_self {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ) {T : ℝ}
    (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    twoPointOptimalPath D H X T T = X := by
  have hT2H : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_self D hH.ne', abs_of_pos hT]
  field_simp [hD.ne', hT2H]

/-- Standard Brownian (`H = 1 / 2`) piecewise-ballistic profile of `twoPointOptimalPath`:
`0` for `t ≤ 0`, `(X / T) * t` for `0 ≤ t ≤ T`, and `X` for `T ≤ t`. -/
theorem twoPointOptimalPath_half {D : ℝ} (hD : 0 < D) (X : ℝ) {T : ℝ} (hT : 0 < T)
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef] (t : ℝ) :
    twoPointOptimalPath D (1 / 2) X T t =
      if t ≤ 0 then 0 else if t ≤ T then (X / T) * t else X := by
  rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_half,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    max_eq_left hT.le, max_eq_right (neg_nonpos.mpr hT.le),
    min_eq_right (le_max_right (-t) 0), mul_zero, add_zero]
  split_ifs with ht0 htT
  · rw [max_eq_right ht0, min_eq_left hT.le]; ring
  · push Not at ht0
    rw [max_eq_left ht0.le, min_eq_left htT]; field_simp [hD.ne', hT.ne']
  · push Not at ht0 htT
    rw [max_eq_left ht0.le, min_eq_right htT.le]; field_simp [hD.ne', hT.ne']

/-- Ballistic (`H = 1`) linear profile `twoPointOptimalPath D 1 X T t = (X / T) * t` for all
`t : ℝ`. -/
theorem twoPointOptimalPath_one {D : ℝ} (hD : 0 < D) (X : ℝ) {T : ℝ} (hT : 0 < T)
    [Fact (scaledTwoSidedFbmOpKernel D 1).PosSemidef] (t : ℝ) :
    twoPointOptimalPath D 1 X T t = (X / T) * t := by
  rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_one, mul_one, Real.rpow_two]
  field_simp [hD.ne', hT.ne']

/-- Explicit time derivative of `twoPointOptimalPath D H X T` at every interior point
`t ∈ Ioo 0 T` (`0 < D`, `0 < T`). -/
theorem hasDerivAt_twoPointOptimalPath_Ioo {D H X T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (twoPointOptimalPath D H X T)
      ((H * X / T ^ (2 * H)) * (t ^ (2 * H - 1) + (T - t) ^ (2 * H - 1))) t := by
  have hT2H : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have h_eq : twoPointOptimalPath D H X T =ᶠ[𝓝 t]
      fun s : ℝ ↦ (X / (2 * T ^ (2 * H))) * (s ^ (2 * H) + T ^ (2 * H) - (T - s) ^ (2 * H)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_apply, abs_of_pos hs.1, abs_of_pos hT,
      abs_sub_comm, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    field_simp [hD.ne', hT2H]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (2 * H)) (2 * H * t ^ (2 * H - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ (T - s) ^ (2 * H))
      (-(2 * H * (T - t) ^ (2 * H - 1))) t := by
    convert ((hasDerivAt_id' t).const_sub T).rpow_const (p := 2 * H)
      (Or.inl (sub_pos.mpr ht.2).ne') using 1
    ring
  have hd : HasDerivAt
      (fun s : ℝ ↦ (X / (2 * T ^ (2 * H))) * (s ^ (2 * H) + T ^ (2 * H) - (T - s) ^ (2 * H)))
      ((H * X / T ^ (2 * H)) * (t ^ (2 * H - 1) + (T - t) ^ (2 * H - 1))) t := by
    convert ((hd1.add (hasDerivAt_const t (T ^ (2 * H)))).sub hd2).const_mul
      (X / (2 * T ^ (2 * H))) using 1
    field_simp [hT2H]; ring
  exact hd.congr_of_eventuallyEq h_eq

/-- Smoothness (`C^∞`) of `twoPointOptimalPath D H X T` on the open interval `Ioo 0 T` for every
`0 < T`. -/
theorem contDiffOn_twoPointOptimalPath_Ioo (D H X : ℝ) {T : ℝ} (hT : 0 < T)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    ContDiffOn ℝ ⊤ (twoPointOptimalPath D H X T) (Ioo 0 T) := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt ?_
  have h_eq : twoPointOptimalPath D H X T =ᶠ[𝓝 t]
      fun s : ℝ ↦ (X / (2 * D * T ^ (2 * H))) *
        (D * (s ^ (2 * H) + T ^ (2 * H) - (T - s) ^ (2 * H))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_apply, abs_of_pos hs.1, abs_of_pos hT,
      abs_sub_comm, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
  have hc1 : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s ^ (2 * H)) t :=
    Real.contDiffAt_rpow_const_of_ne ht.1.ne'
  have hc2 : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ (T - s) ^ (2 * H)) t :=
    (Real.contDiffAt_rpow_const_of_ne (sub_pos.mpr ht.2).ne').comp t
      (contDiffAt_const.sub contDiffAt_id)
  exact (contDiffAt_const.mul (contDiffAt_const.mul
    ((hc1.add contDiffAt_const).sub hc2))).congr_of_eventuallyEq h_eq

private lemma contDiff_one_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun u : ℝ ↦ |u| ^ p) := by
  let g : ℝ → ℝ := fun u ↦ if 0 ≤ u then p * u ^ (p - 1) else -p * (-u) ^ (p - 1)
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ |x| ^ p) (g u) u := fun u ↦ by
    rcases lt_trichotomy 0 u with hu | rfl | hu
    · have heq : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ p := by
        filter_upwards [Ioi_mem_nhds hu] with x hx
        exact congrArg (· ^ p) (abs_of_pos hx)
      have hgu : g u = p * u ^ (p - 1) := by simp [g, hu.le]
      exact hgu ▸ (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).congr_of_eventuallyEq heq
    · simp only [g, le_rfl, ↓reduceIte, Real.zero_rpow hpm1.ne', mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        (Real.continuous_rpow_const hpm1.le).comp continuous_abs
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hpm1.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos ht_pos p),
        ← Real.rpow_neg_one |t|, ← Real.rpow_add ht_pos]
      congr 1; ring
    · have heq : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ p := by
        filter_upwards [Iio_mem_nhds hu] with x hx
        exact congrArg (· ^ p) (abs_of_neg hx)
      have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (-p * (-u) ^ (p - 1)) u := by
        convert ((hasDerivAt_const u (0 : ℝ)).sub (hasDerivAt_id' u)).rpow_const (p := p)
          (Or.inl (by simpa using (neg_pos.mpr hu).ne')) using 1
        · ext x; simp
        · simp
      have hgu : g u = -p * (-u) ^ (p - 1) := by simp [g, not_le.mpr hu]
      exact hgu ▸ hd.congr_of_eventuallyEq heq
  have hg_cont : Continuous g := by
    refine Continuous.if_le (by fun_prop (disch := exact hpm1.le))
      (by fun_prop (disch := exact hpm1.le)) continuous_const continuous_id fun u hu ↦ ?_
    subst hu; simp [Real.zero_rpow hpm1.ne']
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hderiv u).differentiableAt, ?_⟩
  rwa [show deriv (fun x : ℝ ↦ |x| ^ p) = g from funext fun u ↦ (hderiv u).deriv]

/-- Global `C^1` smoothness of `twoPointOptimalPath D H X T` on all of `ℝ` in the persistent
regime `1 / 2 < H` (no cusps at `t = 0` or `t = T`). -/
theorem contDiff_one_twoPointOptimalPath (D : ℝ) {H : ℝ} (hH : 1 / 2 < H) (X T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    ContDiff ℝ 1 (twoPointOptimalPath D H X T) := by
  have h2H : 1 < 2 * H := by linarith
  have heq : (twoPointOptimalPath D H X T : ℝ → ℝ) =
      fun t : ℝ ↦ (X / (2 * D * T ^ (2 * H))) *
        (D * (|t| ^ (2 * H) + |T| ^ (2 * H) - |T - t| ^ (2 * H))) := by
    ext t; rw [twoPointOptimalPath_apply, scaledTwoSidedFbmCov_apply]
  rw [heq]
  exact contDiff_const.mul (contDiff_const.mul
    (((contDiff_one_abs_rpow h2H).add contDiff_const).sub
      ((contDiff_one_abs_rpow h2H).comp (contDiff_const.sub contDiff_id))))

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ u ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ Real.rpow_pos_of_pos hu p)

private lemma tendsto_inv_abs_sub_rpow_nhdsNE {c q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ |t - c| ^ (-q)) (𝓝[≠] c) atTop := by
  have habs_cont : Continuous (fun t : ℝ ↦ |t - c|) :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  have habs : Tendsto (fun t : ℝ ↦ |t - c|) (𝓝[≠] c) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (habs_cont.tendsto c).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ abs_sub_pos.mpr ht)
  refine (tendsto_inv_nhdsGT_zero.comp ((tendsto_rpow_pos_nhdsGT_zero hq).comp habs)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [Real.rpow_neg (abs_nonneg _)]

private lemma tendsto_cusp_secant_atTop {c C : ℝ} (hC : 0 < C) {q : ℝ} (hq : 0 < q)
    {r : ℝ → ℝ} {L : ℝ} (hr : Tendsto (fun t : ℝ ↦ |r t| / |t - c|) (𝓝[≠] c) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ C * (|(|t - c| ^ (1 - q) + r t)| / |t - c|)) (𝓝[≠] c) atTop := by
  have hdom : Tendsto (fun t : ℝ ↦ |t - c| ^ (-q) - (|L| + 1)) (𝓝[≠] c) atTop :=
    Filter.Tendsto.atTop_add (tendsto_inv_abs_sub_rpow_nhdsNE (c := c) hq) tendsto_const_nhds
  refine Tendsto.const_mul_atTop hC (tendsto_atTop_mono' _ ?_ hdom)
  filter_upwards [self_mem_nhdsWithin,
    hr.eventually (Iio_mem_nhds (show L < |L| + 1 by linarith [le_abs_self L]))] with t ht hlt
  have hd_pos : 0 < |t - c| := abs_sub_pos.mpr ht
  have htri : |t - c| ^ (1 - q) - |r t| ≤ |(|t - c| ^ (1 - q) + r t)| := by
    simpa [sub_neg_eq_add, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)] using
      abs_sub_abs_le_abs_sub (|t - c| ^ (1 - q)) (-r t)
  have hpow : |t - c| ^ (1 - q) / |t - c| = |t - c| ^ (-q) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one |t - c|, ← Real.rpow_add hd_pos]; ring_nf
  calc |t - c| ^ (-q) - (|L| + 1)
      ≤ |t - c| ^ (-q) - |r t| / |t - c| := sub_le_sub_left hlt.le _
    _ = (|t - c| ^ (1 - q) - |r t|) / |t - c| := by rw [sub_div, hpow]
    _ ≤ |(|t - c| ^ (1 - q) + r t)| / |t - c| := div_le_div_of_nonneg_right htri hd_pos.le

/-- Cusp secant-slope blowup at the origin (`t → 0`, `t ≠ 0`) for `0 < H < 1 / 2`, `X ≠ 0`,
`0 < D`, and `0 < T`: `|x_*(t) - x_*(0)| / |t| → +∞`. -/
theorem tendsto_twoPointOptimalPath_slope_zero {D H X T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hHhalf : H < 1 / 2) (hX : X ≠ 0) (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦
      |twoPointOptimalPath D H X T t - twoPointOptimalPath D H X T 0| / |t|)
      (𝓝[≠] 0) atTop := by
  have hT2H_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hC : 0 < |X| / (2 * T ^ (2 * H)) := div_pos (abs_pos.mpr hX) (mul_pos two_pos hT2H_pos)
  let r : ℝ → ℝ := fun t ↦ T ^ (2 * H) - |T - t| ^ (2 * H)
  have hr_deriv : HasDerivAt (fun t : ℝ ↦ (T - t) ^ (2 * H)) (-(2 * H * T ^ (2 * H - 1))) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_sub T).rpow_const (p := 2 * H)
      (Or.inl (by simpa using hT.ne')) using 1
    simp
  have hr_lim : Tendsto (fun t : ℝ ↦ |r t| / |t - 0|) (𝓝[≠] 0)
      (𝓝 |-(2 * H * T ^ (2 * H - 1))|) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hr_deriv).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t _ ht_lt
    simp only [r, slope_def_field, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos (sub_pos.mpr ht_lt), abs_sub_comm]
  refine (tendsto_cusp_secant_atTop (c := 0) hC (by linarith : 0 < 1 - 2 * H) hr_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [twoPointOptimalPath_zero D hH0.ne', sub_zero, twoPointOptimalPath_apply,
    scaledTwoSidedFbmCov_apply, abs_of_pos hT, show 1 - (1 - 2 * H) = 2 * H by ring, sub_zero]
  have hrewrite :
      (X / (2 * D * T ^ (2 * H))) * (D * (|t| ^ (2 * H) + T ^ (2 * H) - |T - t| ^ (2 * H))) =
        (X / (2 * T ^ (2 * H))) * (|t| ^ (2 * H) + r t) := by
    dsimp only [r]; field_simp [hD.ne', hT2H_pos.ne']; ring
  rw [hrewrite, abs_mul, abs_div, abs_of_pos (mul_pos two_pos hT2H_pos), mul_div_assoc]

/-- Cusp secant-slope blowup at the endpoint (`t → T`, `t ≠ T`) for `0 < H < 1 / 2`, `X ≠ 0`,
`0 < D`, and `0 < T`: `|x_*(t) - x_*(T)| / |t - T| → +∞`. -/
theorem tendsto_twoPointOptimalPath_slope_self {D H X T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hHhalf : H < 1 / 2) (hX : X ≠ 0) (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦
      |twoPointOptimalPath D H X T t - twoPointOptimalPath D H X T T| / |t - T|)
      (𝓝[≠] T) atTop := by
  have hT2H_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hC : 0 < |X| / (2 * T ^ (2 * H)) := div_pos (abs_pos.mpr hX) (mul_pos two_pos hT2H_pos)
  let r : ℝ → ℝ := fun t ↦ T ^ (2 * H) - |t| ^ (2 * H)
  have hr_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (2 * H)) (2 * H * T ^ (2 * H - 1)) T :=
    Real.hasDerivAt_rpow_const (Or.inl hT.ne')
  have hr_lim : Tendsto (fun t : ℝ ↦ |r t| / |t - T|) (𝓝[≠] T)
      (𝓝 |2 * H * T ^ (2 * H - 1)|) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hr_deriv).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with t _ ht_pos
    simp only [r, slope_def_field, Real.norm_eq_abs, abs_div, abs_of_pos ht_pos, abs_sub_comm]
  refine (tendsto_cusp_secant_atTop (c := T) hC (by linarith : 0 < 1 - 2 * H) hr_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [twoPointOptimalPath_self hD hH0 X hT, twoPointOptimalPath_apply, scaledTwoSidedFbmCov_apply,
    abs_of_pos hT, abs_sub_comm T t, show 1 - (1 - 2 * H) = 2 * H by ring]
  have hrewrite :
      (X / (2 * D * T ^ (2 * H))) * (D * (|t| ^ (2 * H) + T ^ (2 * H) - |t - T| ^ (2 * H))) - X =
        -(X / (2 * T ^ (2 * H))) * (|t - T| ^ (2 * H) + r t) := by
    dsimp only [r]; field_simp [hD.ne', hT2H_pos.ne']; ring
  rw [hrewrite, abs_mul, abs_neg, abs_div, abs_of_pos (mul_pos two_pos hT2H_pos), mul_div_assoc]

/-- Minimum geometrical-optics action `S = X ^ 2 / (4 * D * T ^ (2 * H))` of the two-point
propagator. -/
@[expose] noncomputable def twoPointAction (D H X T : ℝ) : ℝ := X ^ 2 / (4 * D * T ^ (2 * H))

/-- Definitional expansion of `twoPointAction`. -/
theorem twoPointAction_def (D H X T : ℝ) :
    twoPointAction D H X T = X ^ 2 / (4 * D * T ^ (2 * H)) := rfl

@[simp, grind =]
theorem twoPointAction_apply (D H X T : ℝ) :
    twoPointAction D H X T = X ^ 2 / (4 * D * T ^ (2 * H)) := rfl

/-- Nonnegativity of `twoPointAction` for `0 ≤ D` and `0 ≤ T`. -/
theorem twoPointAction_nonneg {D : ℝ} (hD : 0 ≤ D) (H X : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ twoPointAction D H X T :=
  div_nonneg (sq_nonneg X) (mul_nonneg (mul_nonneg (by norm_num) hD) (Real.rpow_nonneg hT _))

/-- Action of `twoPointOptimalPath D H X T` equals `twoPointAction D H X T` (`0 < D`, `0 < H`,
`0 < T`). -/
theorem fbmAction_twoPointOptimalPath {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ) {T : ℝ}
    (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    fbmAction D H (twoPointOptimalPath D H X T) = twoPointAction D H X T := by
  have hT2H : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [twoPointOptimalPath_def, fbmAction_smul, fbmAction_apply, norm_scaledFbmKer_sq D hH.ne',
    abs_of_pos hT, twoPointMultiplier_apply, twoPointAction_apply]
  field_simp [hD.ne', hT2H]; ring

/-- Orthogonal action decomposition around `twoPointOptimalPath D H X T` for any `f :
ScaledFbmRKHS D H`
satisfying `f T = X`. -/
theorem fbmAction_eq_twoPointAction_add {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ) {T : ℝ}
    (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
      (hf : f T = X) :
    fbmAction D H f =
      twoPointAction D H X T + fbmAction D H (f - twoPointOptimalPath D H X T) := by
  rw [fbmAction_sub_eq D H f (twoPointOptimalPath D H X T),
    fbmAction_twoPointOptimalPath hD hH X hT]
  have hinner : ∀ g : ScaledFbmRKHS D H,
      ⟪twoPointOptimalPath D H X T, g⟫ = (twoPointMultiplier D H X T / 2) * g T := fun g ↦ by
    rw [twoPointOptimalPath_def, inner_smul_left, conj_trivial, scaledFbmKer_inner]
  have hsubT : (f - twoPointOptimalPath D H X T) T = 0 := by
    rw [← scaledFbmKer_inner D H T, inner_sub_right, scaledFbmKer_inner, scaledFbmKer_inner, hf,
      twoPointOptimalPath_self hD hH X hT, sub_self]
  rw [hinner, hsubT, mul_zero, add_zero]

/-- Equality-constrained variational optimality: for every `f : ScaledFbmRKHS D H` with `f T = X`
(`0 < D`, `0 < H`, `0 < T`), `twoPointAction D H X T ≤ fbmAction D H f`. -/
theorem twoPointAction_le_fbmAction_of_eq {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ) {T : ℝ}
    (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
      (hf : f T = X) :
    twoPointAction D H X T ≤ fbmAction D H f := by
  rw [fbmAction_eq_twoPointAction_add hD hH X hT hf]
  linarith [fbmAction_nonneg D H (f - twoPointOptimalPath D H X T)]

/-- Obstacle variational optimality: for `0 ≤ X` and every `f : ScaledFbmRKHS D H` with `X ≤ f T`
(`0 < D`, `0 < H`, `0 < T`), `twoPointAction D H X T ≤ fbmAction D H f`. -/
theorem twoPointAction_le_fbmAction {D H : ℝ} (hD : 0 < D) (hH : 0 < H) {X : ℝ} (hX : 0 ≤ X)
    {T : ℝ} (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf : X ≤ f T) :
    twoPointAction D H X T ≤ fbmAction D H f := by
  refine (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hf)
    (mul_nonneg (mul_nonneg (by norm_num) hD.le) (Real.rpow_nonneg hT.le _))).trans
    (twoPointAction_le_fbmAction_of_eq hD hH (f T) hT rfl)

/-- Characterization of equality in `twoPointAction_le_fbmAction_of_eq`: among paths with
`f T = X`, `fbmAction D H f = twoPointAction D H X T` holds if and only if
`f = twoPointOptimalPath D H X T`. -/
theorem fbmAction_eq_twoPointAction_iff {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ) {T : ℝ}
    (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
      (hf : f T = X) :
    fbmAction D H f = twoPointAction D H X T ↔ f = twoPointOptimalPath D H X T := by
  rw [fbmAction_eq_twoPointAction_add hD hH X hT hf, add_eq_left, fbmAction_eq_zero_iff,
    sub_eq_zero]

/-- Uniqueness of the two-point optimal path: if `f T = X` and
`fbmAction D H f = twoPointAction D H X T`, then `f = twoPointOptimalPath D H X T`. -/
theorem eq_twoPointOptimalPath_of_fbmAction_eq {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ)
    {T : ℝ} (hT : 0 < T) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf : f T = X) (hact : fbmAction D H f = twoPointAction D H X T) :
    f = twoPointOptimalPath D H X T :=
  (fbmAction_eq_twoPointAction_iff hD hH X hT hf).mp hact

/-! ### Schilder large-deviation asymptotics for two-point tail and short-time first passage -/

private lemma exists_measurable_everywhere_continuous_isTwoSidedFBM {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D H : ℝ} {X_proc : ℝ → Ω → ℝ}
    (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P) :
    ∃ X' : ℝ → Ω → ℝ, ProbabilityTheory.IsScaledTwoSidedFBM D H X' P ∧
      (∀ t, Measurable (X' t)) ∧ (∀ ω, Continuous (X' · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, X' t ω = X_proc t ω) := by
  classical
  let X₀ : ℝ → Ω → ℝ := fun t ω ↦ if Continuous (X_proc · ω) then X_proc t ω else 0
  have hX₀_cont : ∀ ω, Continuous (X₀ · ω) := fun ω ↦ by
    by_cases h : Continuous (X_proc · ω)
    · simp [X₀, h]
    · simpa [X₀, h] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have hae₀ : ∀ᵐ ω ∂P, ∀ t : ℝ, X₀ t ω = X_proc t ω :=
    hX.ae_continuous.mono fun ω hω t ↦ by simp [X₀, hω]
  have hX₀_meas : ∀ t, AEMeasurable (X₀ t) P := fun t ↦
    (hX.aemeasurable t).congr (hae₀.mono fun ω hω ↦ (hω t).symm)
  let Y : ℚ → Ω → ℝ := fun q ↦ (hX₀_meas (q : ℝ)).mk (X₀ (q : ℝ))
  have hN_ex : ∀ q : ℚ, ∃ Nq : Set Ω,
      {ω | X₀ (q : ℝ) ω = Y q ω}ᶜ ⊆ Nq ∧ MeasurableSet Nq ∧ P Nq = 0 := fun q ↦
    exists_measurable_superset_of_null (ae_iff.mp (hX₀_meas (q : ℝ)).ae_eq_mk)
  choose Nq hNq_sub hNq_meas hNq_zero using hN_ex
  let N : Set Ω := ⋃ q : ℚ, Nq q
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion hNq_meas
  have hN_zero : P N = 0 := measure_iUnion_null hNq_zero
  let X' : ℝ → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X₀ t ω
  have hX'_cont : ∀ ω, Continuous (X' · ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simpa [X', hω] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    · simpa [X', hω] using hX₀_cont ω
  have hX'_meas : ∀ t : ℝ, Measurable (X' t) := fun t ↦ by
    choose q hq using fun n : ℕ ↦
      Rat.denseRange_cast.exists_dist_lt t (one_div_pos.mpr (Nat.cast_add_one_pos n))
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [dist_comm]; exact (hq n).le) ?_
      have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp h_atTop
    let Z : ℕ → Ω → ℝ := fun n ω ↦ if ω ∈ N then 0 else Y (q n) ω
    have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦
      Measurable.ite hN_meas measurable_const (hX₀_meas (q n)).measurable_mk
    refine measurable_of_tendsto_metrizable hZ_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ N
    · simp [Z, X', hω]
    · have h_eq : ∀ n : ℕ, Z n ω = X₀ (q n : ℝ) ω := fun n ↦ by
        have hmem : X₀ (q n : ℝ) ω = Y (q n) ω := by
          by_contra hne; exact hω (Set.mem_iUnion.mpr ⟨q n, hNq_sub (q n) hne⟩)
        simp [Z, hω, hmem]
      simp_rw [h_eq, X', ite_eq_right hω]
      exact (hX₀_cont ω).continuousAt.tendsto.comp hq_lim
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ, X' t ω = X_proc t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hN_zero, hae₀] with ω hωN hω0 t
    simp [X', ite_eq_right hωN, hω0 t]
  have hmod : IsModification P X_proc X' :=
    isModification_iff.mpr fun t ↦ hae.mono fun ω hω ↦ (hω t).symm
  exact ⟨X', hX.congr hmod (.of_forall hX'_cont), hX'_meas, hX'_cont, hae⟩

/-- Small-noise Schilder large-deviation asymptotic for the two-point upper tail
`{ω | X₀ ≤ √ε * X_proc T ω}` (`0 < D`, `0 < H ≤ 1`, `0 < X₀`, `0 < T`). -/
theorem tendsto_twoPoint_tail_small_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    {X₀ T : ℝ} (hX₀ : 0 < X₀) (hT : 0 < T) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real {ω | X₀ ≤ √ε * X_proc T ω}))
      (𝓝[>] 0) (𝓝 (-twoPointAction D H X₀ T)) := by
  obtain ⟨X', hX', _, hX'_cont, hae⟩ := exists_measurable_everywhere_continuous_isTwoSidedFBM hX
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1⟩
  let tT : Icc (0 : ℝ) T := ⟨T, le_of_lt hT, le_rfl⟩
  let S_star : ℝ := twoPointAction D H X₀ T
  have hS_pos : 0 < S_star :=
    div_pos (sq_pos_of_pos hX₀) (mul_pos (mul_pos (by norm_num) hD) (Real.rpow_pos_of_pos hT _))
  let F : Set C(Icc (0 : ℝ) T, ℝ) := {y | X₀ ≤ y tT}
  have hF_closed : IsClosed F := isClosed_le continuous_const (continuous_eval_const tT)
  have hlim' : Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real {ω | X₀ ≤ √ε * X' T ω}))
      (𝓝[>] 0) (𝓝 (-S_star)) := by
    refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1 hX' hX'_cont hT
      (fun ε ↦ {ω | X₀ ≤ √ε * X' T ω}) S_star hS_pos.le F hF_closed
      (Eventually.of_forall fun ε ω hω ↦ hω) (fun y hy ↦ ?_) (fun δ hδ ↦ ?_)
    · refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1 0 T y S_star
        fun f hf ↦ twoPointAction_le_fbmAction hD hH0 hX₀.le hT ?_
      rw [hf tT]; exact hy
    · let c : ℝ := Real.sqrt (1 + δ / S_star)
      have hdiv_pos : 0 < δ / S_star := div_pos hδ hS_pos
      have hc_gt : 1 < c := Real.lt_sqrt_of_sq_lt (by linarith)
      let f₀ : ScaledFbmRKHS D H := twoPointOptimalPath D H (c * X₀) T
      have hf₀_mem : f₀ ∈
          LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 T).toLinearMap :=
        Submodule.smul_mem _ _ (scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1
          0 T
          ⟨hT.le, le_rfl⟩)
      let y₀ : C(Icc (0 : ℝ) T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
      refine ⟨{y | X₀ < y tT}, isOpen_lt continuous_const (continuous_eval_const tT),
        Eventually.of_forall fun ε ω (hω : X₀ < _) ↦ hω.le, y₀, ?_, ?_⟩
      · change X₀ < f₀ T
        rw [twoPointOptimalPath_self hD hH0 (c * X₀) hT]; nlinarith
      · rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1 0 T hf₀_mem,
          fbmAction_twoPointOptimalPath hD hH0 (c * X₀) hT]
        apply ENNReal.ofReal_le_ofReal
        have hc_sq : c ^ 2 = 1 + δ / S_star := Real.sq_sqrt (by positivity)
        have hact : twoPointAction D H (c * X₀) T = c ^ 2 * S_star := by
          dsimp only [S_star, twoPointAction_apply]; ring
        rw [hact, hc_sq]; field_simp [hS_pos.ne']; exact le_rfl
  refine hlim'.congr' (Eventually.of_forall fun ε ↦ ?_)
  have hprob : P {ω | X₀ ≤ √ε * X' T ω} = P {ω | X₀ ≤ √ε * X_proc T ω} :=
    measure_congr (hae.mono fun ω hω ↦ by simp [hω T])
  simp only [Measure.real, hprob]

/-- Large-displacement logarithmic asymptotic (`X → +∞`) for the two-point upper tail of two-sided
fractional Brownian motion:
`X ^ (-2) * log P(X ≤ X_proc T) → -(1 / (4 * D * T ^ (2 * H)))`. -/
theorem tendsto_twoPoint_tail_large_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun X : ℝ ↦ X ^ (-2 : ℝ) * Real.log (P.real {ω | X ≤ X_proc T ω}))
      atTop (𝓝 (-(1 / (4 * D * T ^ (2 * H))))) := by
  have heps_nhds : Tendsto (fun X : ℝ ↦ X ^ (-2 : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hXnn
    simp [Real.rpow_neg hXnn]
  have heps : Tendsto (fun X : ℝ ↦ X ^ (-2 : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_nhds
      ((eventually_gt_atTop 0).mono fun X hXpos ↦ Real.rpow_pos_of_pos hXpos (-2))
  have hbase := (tendsto_twoPoint_tail_small_eps hD hH0 hH1 hX zero_lt_one hT).comp heps
  rw [twoPointAction_apply, one_pow] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hXpos
  dsimp only [Function.comp_apply]; congr 2
  have hsqrt : √(X ^ (-2 : ℝ)) = X⁻¹ := by
    rw [Real.rpow_neg hXpos.le, Real.rpow_two, Real.sqrt_inv, Real.sqrt_sq hXpos.le]
  have hset : {ω | (1 : ℝ) ≤ √(X ^ (-2 : ℝ)) * X_proc T ω} = {ω | X ≤ X_proc T ω} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsqrt, inv_mul_eq_div, le_div_iff₀ hXpos,
      one_mul]
  rw [hset]

/-- Short-time logarithmic asymptotic (`T → 0⁺`) for the two-point upper tail of two-sided
fractional Brownian motion (`0 < X`):
`T ^ (2 * H) * log P(X ≤ X_proc T) → -(X ^ 2 / (4 * D))`. -/
theorem tendsto_twoPoint_tail_small_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    {X : ℝ} (hXpos : 0 < X) :
    Tendsto (fun T : ℝ ↦ T ^ (2 * H) * Real.log (P.real {ω | X ≤ X_proc T ω}))
      (𝓝[>] 0) (𝓝 (-(X ^ 2 / (4 * D)))) := by
  have hbase := (tendsto_twoPoint_tail_small_eps hD hH0 hH1 hX hXpos zero_lt_one).comp
    (tendsto_rpow_pos_nhdsGT_zero (by positivity : 0 < 2 * H))
  rw [twoPointAction_apply, Real.one_rpow, mul_one] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]; congr 2
  have hlaw_T := hX.hasLaw_eval hH0.ne' T
  rw [abs_of_pos hT] at hlaw_T
  have hlaw_1 := gaussianReal_const_mul (hX.hasLaw_eval hH0.ne' 1) (√(T ^ (2 * H)))
  rw [abs_one, Real.one_rpow, mul_one, mul_zero] at hlaw_1
  have hvar_eq : NNReal.mk (√(T ^ (2 * H)) ^ 2) (sq_nonneg _) * (2 * D).toNNReal =
      (2 * D * T ^ (2 * H)).toNNReal := by
    ext; rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (Real.rpow_nonneg hT.le _),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), mul_comm]
  rw [hvar_eq] at hlaw_1
  have hmT : P {ω | X ≤ X_proc T ω} = (P.map (X_proc T)) (Ici X) :=
    (Measure.map_apply_of_aemeasurable hlaw_T.aemeasurable measurableSet_Ici).symm
  have hm1 : P {ω | X ≤ √(T ^ (2 * H)) * X_proc 1 ω} =
      (P.map (fun ω ↦ √(T ^ (2 * H)) * X_proc 1 ω)) (Ici X) :=
    (Measure.map_apply_of_aemeasurable hlaw_1.aemeasurable measurableSet_Ici).symm
  simp only [Measure.real, hmT, hm1, hlaw_T.map_eq, hlaw_1.map_eq]

private lemma isClosed_exists_mem_Icc_le (X : ℝ) :
    IsClosed {z : C(Icc (0 : ℝ) 1, ℝ) | ∃ s : Icc (0 : ℝ) 1, X ≤ z s} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z₀ hz₀
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le] at hz₀
  have hne : (Set.univ : Set (Icc (0 : ℝ) 1)).Nonempty := ⟨⟨0, le_rfl, zero_le_one⟩, trivial⟩
  obtain ⟨s₀, _, hs₀_max⟩ := isCompact_univ.exists_isMaxOn hne z₀.continuous.continuousOn
  refine ⟨(X - z₀ s₀) / 2, half_pos (sub_pos.mpr (hz₀ s₀)), fun z hz ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le]
  intro s
  have hdist : |z s - z₀ s| < (X - z₀ s₀) / 2 :=
    (ContinuousMap.norm_coe_le_norm (z - z₀) s).trans_lt (by simpa [dist_eq_norm] using hz)
  have hle : z₀ s ≤ z₀ s₀ := hs₀_max (Set.mem_univ s)
  linarith [(abs_lt.mp hdist).2, hz₀ s₀]

/-- Short-time logarithmic asymptotic (`T → 0⁺`) for the first-passage probability
`P(∃ t ∈ [0, T], X ≤ X_proc t)` (`0 < D`, `0 < H ≤ 1`, `0 < X`):
`T ^ (2 * H) * log P(∃ t ∈ [0, T], X ≤ X_proc t) → -(X ^ 2 / (4 * D))`. -/
theorem tendsto_firstPassage_tail_small_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    {X : ℝ} (hXpos : 0 < X) :
    Tendsto (fun T : ℝ ↦ T ^ (2 * H) * Real.log (P.real {ω | ∃ t ∈ Set.Icc 0 T, X ≤ X_proc t ω}))
      (𝓝[>] 0) (𝓝 (-(X ^ 2 / (4 * D)))) := by
  obtain ⟨X', hX', hX'_meas, hX'_cont, hae⟩ :=
    exists_measurable_everywhere_continuous_isTwoSidedFBM hX
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1⟩
  let S_star : ℝ := X ^ 2 / (4 * D)
  have hS_pos : 0 < S_star := div_pos (sq_pos_of_pos hXpos) (mul_pos (by norm_num) hD)
  let F_fp : Set C(Icc (0 : ℝ) 1, ℝ) := {z | ∃ s : Icc (0 : ℝ) 1, X ≤ z s}
  have hF_closed : IsClosed F_fp := isClosed_exists_mem_Icc_le X
  have hsmall_eps : Tendsto
      (fun ε : ℝ ↦ ε * Real.log (P.real {ω | ∃ s : Icc (0 : ℝ) 1, X ≤ √ε * X' s.1 ω}))
      (𝓝[>] 0) (𝓝 (-S_star)) := by
    refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1 hX' hX'_cont zero_lt_one
      (fun ε ↦ {ω | ∃ s : Icc (0 : ℝ) 1, X ≤ √ε * X' s.1 ω}) S_star hS_pos.le F_fp hF_closed
      (Eventually.of_forall fun ε ω ⟨s, hs⟩ ↦ ⟨s, hs⟩) (fun y ⟨s, hs⟩ ↦ ?_) (fun δ hδ ↦ ?_)
    · refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1 0 1 y S_star fun f hf ↦ ?_
      have hfs : X ≤ f s.1 := hs.trans_eq (hf s).symm
      have hs_pos : 0 < s.1 := by
        rcases s.2.1.eq_or_lt with hs0 | hs_pos
        · exfalso; rw [← hs0, scaledFbmRKHS_apply_zero hH0.ne' f] at hfs; linarith
        · exact hs_pos
      have hs_rpow : s.1 ^ (2 * H) ≤ 1 := by
        simpa using Real.rpow_le_rpow hs_pos.le s.2.2 (by positivity)
      have hS_le : S_star ≤ twoPointAction D H X s.1 := by
        dsimp only [S_star]; rw [twoPointAction_apply]
        exact div_le_div_of_nonneg_left (sq_nonneg X)
          (mul_pos (mul_pos (by norm_num) hD) (Real.rpow_pos_of_pos hs_pos _)) (by nlinarith)
      exact hS_le.trans (twoPointAction_le_fbmAction hD hH0 hXpos.le hs_pos hfs)
    · let t1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
      let c : ℝ := Real.sqrt (1 + δ / S_star)
      have hdiv_pos : 0 < δ / S_star := div_pos hδ hS_pos
      have hc_gt : 1 < c := Real.lt_sqrt_of_sq_lt (by linarith)
      let f₀ : ScaledFbmRKHS D H := twoPointOptimalPath D H (c * X) 1
      have hf₀_mem : f₀ ∈
          LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 1).toLinearMap :=
        Submodule.smul_mem _ _ (scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1
          0 1
          ⟨zero_le_one, le_rfl⟩)
      let y₀ : C(Icc (0 : ℝ) 1, ℝ) := restrictToIcc 0 1 f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
      refine ⟨{z | X < z t1}, isOpen_lt continuous_const (continuous_eval_const t1),
        Eventually.of_forall fun ε ω (hω : X < _) ↦ ⟨t1, hω.le⟩, y₀, ?_, ?_⟩
      · change X < f₀ 1
        rw [twoPointOptimalPath_self hD hH0 (c * X) zero_lt_one]; nlinarith
      · rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1 0 1 hf₀_mem,
          fbmAction_twoPointOptimalPath hD hH0 (c * X) zero_lt_one]
        apply ENNReal.ofReal_le_ofReal
        have hc_sq : c ^ 2 = 1 + δ / S_star := Real.sq_sqrt (by positivity)
        rw [twoPointAction_apply, Real.one_rpow, mul_one,
          show (c * X) ^ 2 / (4 * D) = c ^ 2 * S_star by dsimp only [S_star]; ring, hc_sq]
        field_simp [hS_pos.ne']; exact le_rfl
  refine (hsmall_eps.comp (tendsto_rpow_pos_nhdsGT_zero (by positivity : 0 < 2 * H))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]
  congr 2
  let U : ℝ → Ω → ℝ := fun s ω ↦ T ^ (-H) * X' (T * s) ω
  have hU_meas : ∀ s, Measurable (U s) := fun s ↦ measurable_const.mul (hX'_meas (T * s))
  have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦
    continuous_const.mul ((hX'_cont ω).comp (continuous_const.mul continuous_id))
  have hU_fbm : ProbabilityTheory.IsScaledTwoSidedFBM D H U P := by
    have h1 := isTwoSidedFBM_scale_space (isTwoSidedFBM_scale_time hX' hT) (T ^ (-H))
    have hscale : (T ^ (-H)) ^ 2 * (T ^ (2 * H) * D) = D := by
      rw [← Real.rpow_natCast (T ^ (-H)) 2, ← Real.rpow_mul hT.le, ← mul_assoc,
        ← Real.rpow_add hT, show -H * (2 : ℕ) + 2 * H = 0 by push_cast; ring, Real.rpow_zero,
        one_mul]
    rwa [hscale] at h1
  let ΦU : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦ restrictToIcc 0 1 (U · ω) (hU_cont ω)
  let ΦX : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦ restrictToIcc 0 1 (X' · ω) (hX'_cont ω)
  have hmap_eq : P.map ΦU = P.map ΦX :=
    map_restrictToIcc_eq_of_isGaussianProcess zero_lt_one
      hU_fbm.isGaussianProcess hU_fbm.integral_eval hU_fbm.covariance_eval hU_cont
      hX'.isGaussianProcess hX'.integral_eval hX'.covariance_eval hX'_cont
  let B : Set C(Icc (0 : ℝ) 1, ℝ) := (fun z : C(Icc (0 : ℝ) 1, ℝ) ↦ √(T ^ (2 * H)) • z) ⁻¹' F_fp
  have hB_meas : MeasurableSet B := (hF_closed.preimage (continuous_const_smul _)).measurableSet
  have hPB : P (ΦX ⁻¹' B) = P (ΦU ⁻¹' B) := by
    rw [← Measure.map_apply (measurable_restrictToIcc_process hX'_meas hX'_cont 0 1) hB_meas,
      ← Measure.map_apply (measurable_restrictToIcc_process hU_meas hU_cont 0 1) hB_meas, hmap_eq]
  have hsqrt_TH : √(T ^ (2 * H)) * T ^ (-H) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, ← Real.rpow_add hT,
      show 2 * H * (1 / 2 : ℝ) + -H = 0 by ring, Real.rpow_zero]
  have hpreU : ΦU ⁻¹' B = {ω | ∃ t ∈ Set.Icc 0 T, X ≤ X' t ω} := by
    ext ω
    simp only [ΦU, B, F_fp, Set.mem_preimage, Set.mem_ofPred_eq, ContinuousMap.smul_apply,
      restrictToIcc_apply, smul_eq_mul, U, ← mul_assoc, hsqrt_TH, one_mul]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨T * s.1, ⟨mul_nonneg hT.le s.2.1,
        mul_le_of_le_one_right hT.le s.2.2⟩, hs⟩,
      fun ⟨t, ht, hxt⟩ ↦ ⟨⟨t / T, div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩,
        by simpa [mul_div_cancel₀ t hT.ne'] using hxt⟩⟩
  have hae_T : P {ω | ∃ t ∈ Set.Icc 0 T, X ≤ X' t ω} =
      P {ω | ∃ t ∈ Set.Icc 0 T, X ≤ X_proc t ω} :=
    measure_congr (hae.mono fun ω hω ↦
      exists_congr fun t ↦ and_congr_right fun _ ↦ by rw [hω t])
  have hpreX : ΦX ⁻¹' B = {ω | ∃ s : Icc (0 : ℝ) 1, X ≤ √(T ^ (2 * H)) * X' s.1 ω} := rfl
  rw [Measure.real, Measure.real, ← hpreX, hPB, hpreU, hae_T]

end TwoPointPropagator

/-! ### Section 3.2: Three-point distribution and optimal trajectory -/

section ThreePointPropagator

/-- Dimensionless three-point correlation ratio
`g = (T₁ ^ (2 * H) + T₂ ^ (2 * H) - |T₁ - T₂| ^ (2 * H)) / (2 * T₁ ^ H * T₂ ^ H)`. -/
@[expose] noncomputable def threePointCorr (H T₁ T₂ : ℝ) : ℝ :=
  (T₁ ^ (2 * H) + T₂ ^ (2 * H) - |T₁ - T₂| ^ (2 * H)) / (2 * T₁ ^ H * T₂ ^ H)

/-- Definitional expansion of `threePointCorr`. -/
theorem threePointCorr_def (H T₁ T₂ : ℝ) :
    threePointCorr H T₁ T₂ =
      (T₁ ^ (2 * H) + T₂ ^ (2 * H) - |T₁ - T₂| ^ (2 * H)) / (2 * T₁ ^ H * T₂ ^ H) := rfl

@[simp, grind =]
theorem threePointCorr_apply (H T₁ T₂ : ℝ) :
    threePointCorr H T₁ T₂ =
      (T₁ ^ (2 * H) + T₂ ^ (2 * H) - |T₁ - T₂| ^ (2 * H)) / (2 * T₁ ^ H * T₂ ^ H) := rfl

/-- Symmetry of `threePointCorr` in `T₁` and `T₂`. -/
theorem threePointCorr_symm (H T₁ T₂ : ℝ) :
    threePointCorr H T₁ T₂ = threePointCorr H T₂ T₁ := by
  simp only [threePointCorr_apply, abs_sub_comm]; ring

private lemma sq_rpow_eq_two_mul {t : ℝ} (ht : 0 ≤ t) (H : ℝ) :
    (t ^ H) ^ 2 = t ^ (2 * H) := by
  rw [← Real.rpow_natCast (t ^ H) 2, ← Real.rpow_mul ht]; congr 1; push_cast; ring

/-- Representation of `scaledTwoSidedFbmCov D H T₁ T₂` (`0 < T₁`, `0 < T₂`) in terms of
`threePointCorr H T₁ T₂`. -/
theorem scaledTwoSidedFbmCov_eq_mul_threePointCorr (D H : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    scaledTwoSidedFbmCov D H T₁ T₂ = 2 * D * T₁ ^ H * T₂ ^ H * threePointCorr H T₁ T₂ := by
  rw [scaledTwoSidedFbmCov_apply, abs_of_pos hT₁, abs_of_pos hT₂, abs_sub_comm T₂ T₁,
    threePointCorr_apply]
  field_simp [(Real.rpow_pos_of_pos hT₁ H).ne', (Real.rpow_pos_of_pos hT₂ H).ne']

/-- Exact factorization of the `2 × 2` covariance Gram determinant in terms of
`1 - threePointCorr H T₁ T₂ ^ 2` (`H ≠ 0`, `0 < T₁`, `0 < T₂`). -/
theorem threePointGramDet_eq (D : ℝ) {H : ℝ} (hH : H ≠ 0) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂ -
      scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 =
      4 * D ^ 2 * T₁ ^ (2 * H) * T₂ ^ (2 * H) * (1 - threePointCorr H T₁ T₂ ^ 2) := by
  rw [scaledTwoSidedFbmCov_self D hH T₁, scaledTwoSidedFbmCov_self D hH T₂, abs_of_pos hT₁,
    abs_of_pos hT₂,
    scaledTwoSidedFbmCov_eq_mul_threePointCorr D H hT₁ hT₂,
    ← sq_rpow_eq_two_mul hT₁.le H, ← sq_rpow_eq_two_mul hT₂.le H]
  ring

private lemma add_rpow_lt_rpow_add {a b H : ℝ} (ha : 0 < a) (hb : 0 < b) (hH1 : H < 1) :
    (a + b) ^ H < a ^ H + b ^ H := by
  have hab : 0 < a + b := add_pos ha hb
  let u : ℝ := a / (a + b)
  let v : ℝ := b / (a + b)
  have hu0 : 0 < u := div_pos ha hab
  have hv0 : 0 < v := div_pos hb hab
  have hu_pow : u < u ^ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hu0 ((div_lt_one hab).mpr (lt_add_of_pos_right a hb)) hH1
  have hv_pow : v < v ^ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hv0 ((div_lt_one hab).mpr (lt_add_of_pos_left b ha)) hH1
  have huv : u + v = 1 := by dsimp only [u, v]; field_simp [hab.ne']
  have hmul := mul_lt_mul_of_pos_right (by linarith : 1 < u ^ H + v ^ H)
    (Real.rpow_pos_of_pos hab H)
  rw [one_mul, add_mul, ← Real.mul_rpow hu0.le hab.le, ← Real.mul_rpow hv0.le hab.le] at hmul
  simpa only [u, v, div_mul_cancel₀ _ hab.ne'] using hmul

private lemma threePointCorr_bounds_of_lt {H T₁ T₂ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ < T₂) :
    0 < threePointCorr H T₁ T₂ ∧ threePointCorr H T₁ T₂ < 1 := by
  have hT₂ : 0 < T₂ := hT₁.trans hT₁₂
  have hsub_pos : 0 < T₂ - T₁ := sub_pos.mpr hT₁₂
  have hden_pos : 0 < 2 * T₁ ^ H * T₂ ^ H :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hT₁ H)) (Real.rpow_pos_of_pos hT₂ H)
  rw [threePointCorr_apply, abs_sub_comm, abs_of_pos hsub_pos]
  refine ⟨div_pos ?_ hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  · linarith [Real.rpow_lt_rpow hsub_pos.le (sub_lt_self T₂ hT₁) (by positivity : 0 < 2 * H),
      Real.rpow_pos_of_pos hT₁ (2 * H)]
  · have hsubadd : T₂ ^ H - T₁ ^ H < (T₂ - T₁) ^ H := by
      have h := add_rpow_lt_rpow_add hT₁ hsub_pos hH1; rw [add_sub_cancel] at h; linarith
    have hsq : (T₂ ^ H - T₁ ^ H) ^ 2 < ((T₂ - T₁) ^ H) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hT₁.le hT₁₂.le hH0.le)),
          abs_of_pos (Real.rpow_pos_of_pos hsub_pos H)]
        exact hsubadd)
    rw [sq_rpow_eq_two_mul hsub_pos.le H] at hsq
    linarith [sq_rpow_eq_two_mul hT₁.le H, sq_rpow_eq_two_mul hT₂.le H,
      show (T₂ ^ H - T₁ ^ H) ^ 2 = (T₁ ^ H) ^ 2 + (T₂ ^ H) ^ 2 - 2 * T₁ ^ H * T₂ ^ H by ring]

/-- Strict positivity `0 < threePointCorr H T₁ T₂` for `0 < H < 1`, `0 < T₁`, `0 < T₂`, and
`T₁ ≠ T₂`. -/
theorem threePointCorr_pos {H T₁ T₂ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    0 < threePointCorr H T₁ T₂ := by
  rcases lt_or_gt_of_ne hT₁₂ with hlt | hgt
  · exact (threePointCorr_bounds_of_lt hH0 hH1 hT₁ hlt).1
  · rw [threePointCorr_symm]; exact (threePointCorr_bounds_of_lt hH0 hH1 hT₂ hgt).1

/-- Strict Cauchy--Schwarz bound `-1 < threePointCorr H T₁ T₂ ∧ threePointCorr H T₁ T₂ < 1`
for `0 < H < 1`, `0 < T₁`, `0 < T₂`, and `T₁ ≠ T₂`. -/
theorem threePointCorr_abs_lt_one {H T₁ T₂ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    -1 < threePointCorr H T₁ T₂ ∧ threePointCorr H T₁ T₂ < 1 := by
  rcases lt_or_gt_of_ne hT₁₂ with hlt | hgt
  · obtain ⟨h0, h1⟩ := threePointCorr_bounds_of_lt hH0 hH1 hT₁ hlt; exact ⟨by linarith, h1⟩
  · rw [threePointCorr_symm]
    obtain ⟨h0, h1⟩ := threePointCorr_bounds_of_lt hH0 hH1 hT₂ hgt; exact ⟨by linarith, h1⟩

/-- Strict positivity `0 < 1 - threePointCorr H T₁ T₂ ^ 2` for `0 < H < 1`, `0 < T₁`, `0 < T₂`,
and `T₁ ≠ T₂`. -/
theorem one_sub_threePointCorr_sq_pos {H T₁ T₂ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    0 < 1 - threePointCorr H T₁ T₂ ^ 2 := by
  obtain ⟨hlow, hhigh⟩ := threePointCorr_abs_lt_one hH0 hH1 hT₁ hT₂ hT₁₂
  nlinarith

/-- Strict positivity of the `2 × 2` covariance Gram determinant
`κ(T₁, T₁) * κ(T₂, T₂) - κ(T₁, T₂) ^ 2 > 0` for `0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, and
`T₁ ≠ T₂`. -/
theorem threePointGramDet_pos {D H T₁ T₂ : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    0 < scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂ -
      scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 := by
  rw [threePointGramDet_eq D hH0.ne' hT₁ hT₂]
  exact mul_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hD)) (Real.rpow_pos_of_pos hT₁ _))
      (Real.rpow_pos_of_pos hT₂ _))
    (one_sub_threePointCorr_sq_pos hH0 hH1 hT₁ hT₂ hT₁₂)

/-- First Lagrange multiplier `λ` of the three-point optimal trajectory (`x(T₁) = X₁`,
`x(T₂) = X₂`). -/
@[expose] noncomputable def threePointLambda (D H X₁ X₂ T₁ T₂ : ℝ) : ℝ :=
  2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₂ - scaledTwoSidedFbmCov D H T₂ T₂ * X₁) /
    (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
      scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂)

/-- Definitional expansion of `threePointLambda`. -/
theorem threePointLambda_def (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointLambda D H X₁ X₂ T₁ T₂ =
      2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₂ - scaledTwoSidedFbmCov D H T₂ T₂ * X₁) /
        (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
          scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂) := rfl

@[simp, grind =]
theorem threePointLambda_apply (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointLambda D H X₁ X₂ T₁ T₂ =
      2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₂ - scaledTwoSidedFbmCov D H T₂ T₂ * X₁) /
        (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
          scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂) := rfl

/-- Second Lagrange multiplier `μ` of the three-point optimal trajectory (`x(T₁) = X₁`,
`x(T₂) = X₂`). -/
@[expose] noncomputable def threePointMu (D H X₁ X₂ T₁ T₂ : ℝ) : ℝ :=
  2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₁ - scaledTwoSidedFbmCov D H T₁ T₁ * X₂) /
    (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
      scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂)

/-- Definitional expansion of `threePointMu`. -/
theorem threePointMu_def (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointMu D H X₁ X₂ T₁ T₂ =
      2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₁ - scaledTwoSidedFbmCov D H T₁ T₁ * X₂) /
        (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
          scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂) := rfl

@[simp, grind =]
theorem threePointMu_apply (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointMu D H X₁ X₂ T₁ T₂ =
      2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₁ - scaledTwoSidedFbmCov D H T₁ T₁ * X₂) /
        (scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
          scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂) := rfl

/-- Three-point optimal Cameron--Martin trajectory
`x_*(t) = (λ / 2) • scaledFbmKer D H T₁ + (μ / 2) • scaledFbmKer D H T₂` in `ScaledFbmRKHS D H`. -/
@[expose] noncomputable def threePointOptimalPath (D H X₁ X₂ T₁ T₂ : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (threePointLambda D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₁ +
    (threePointMu D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₂

/-- Definitional expansion of `threePointOptimalPath`. -/
theorem threePointOptimalPath_def (D H X₁ X₂ T₁ T₂ : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    threePointOptimalPath D H X₁ X₂ T₁ T₂ =
      (threePointLambda D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₁ +
        (threePointMu D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₂ := rfl

/-- Pointwise evaluation formula `x_*(t) = (λ / 2) * κ(T₁, t) + (μ / 2) * κ(T₂, t)`. -/
@[simp, grind =]
theorem threePointOptimalPath_apply (D H X₁ X₂ T₁ T₂ : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ) :
    threePointOptimalPath D H X₁ X₂ T₁ T₂ t =
      (threePointLambda D H X₁ X₂ T₁ T₂ / 2) * scaledTwoSidedFbmCov D H T₁ t +
        (threePointMu D H X₁ X₂ T₁ T₂ / 2) * scaledTwoSidedFbmCov D H T₂ t := by
  rw [← scaledFbmKer_inner D H t, threePointOptimalPath_def, inner_add_right, inner_smul_right,
    inner_smul_right, inner_scaledFbmKer_scaledFbmKer, inner_scaledFbmKer_scaledFbmKer,
    scaledTwoSidedFbmCov_symm D H t T₁, scaledTwoSidedFbmCov_symm D H t T₂]

/-- The three-point optimal path vanishes at `t = 0` whenever `H ≠ 0`. -/
theorem threePointOptimalPath_zero (D : ℝ) {H : ℝ} (hH : H ≠ 0) (X₁ X₂ T₁ T₂ : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    threePointOptimalPath D H X₁ X₂ T₁ T₂ 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- First interior/endpoint evaluation `threePointOptimalPath D H X₁ X₂ T₁ T₂ T₁ = X₁`
(`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`). -/
theorem threePointOptimalPath_T₁ {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    threePointOptimalPath D H X₁ X₂ T₁ T₂ T₁ = X₁ := by
  set den := scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
    scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂
  have hden : den ≠ 0 := by linarith [threePointGramDet_pos hD hH0 hH1 hT₁ hT₂ hT₁₂]
  rw [threePointOptimalPath_apply, scaledTwoSidedFbmCov_symm D H T₂ T₁, threePointLambda_apply,
    threePointMu_apply]
  change (2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₂ -
    scaledTwoSidedFbmCov D H T₂ T₂ * X₁) / den / 2) *
      scaledTwoSidedFbmCov D H T₁ T₁ +
    (2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₁ - scaledTwoSidedFbmCov D H T₁ T₁ * X₂) / den / 2) *
      scaledTwoSidedFbmCov D H T₁ T₂ = X₁
  have hden_def : den = scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
      scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂ := rfl
  field_simp [hden]; rw [hden_def]; ring

/-- Second interior/endpoint evaluation `threePointOptimalPath D H X₁ X₂ T₁ T₂ T₂ = X₂`
(`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`). -/
theorem threePointOptimalPath_T₂ {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    threePointOptimalPath D H X₁ X₂ T₁ T₂ T₂ = X₂ := by
  set den := scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
    scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂
  have hden : den ≠ 0 := by linarith [threePointGramDet_pos hD hH0 hH1 hT₁ hT₂ hT₁₂]
  rw [threePointOptimalPath_apply, threePointLambda_apply, threePointMu_apply]
  change (2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₂ -
    scaledTwoSidedFbmCov D H T₂ T₂ * X₁) / den / 2) *
      scaledTwoSidedFbmCov D H T₁ T₂ +
    (2 * (scaledTwoSidedFbmCov D H T₁ T₂ * X₁ - scaledTwoSidedFbmCov D H T₁ T₁ * X₂) / den / 2) *
      scaledTwoSidedFbmCov D H T₂ T₂ = X₂
  have hden_def : den = scaledTwoSidedFbmCov D H T₁ T₂ ^ 2 -
      scaledTwoSidedFbmCov D H T₁ T₁ * scaledTwoSidedFbmCov D H T₂ T₂ := rfl
  field_simp [hden]; rw [hden_def]; ring

/-- Minimum geometrical-optics action of the three-point propagator (with the dimensionally
consistent cross-term `2 * g * X₁ * X₂ / (T₁ ^ H * T₂ ^ H)`). -/
@[expose] noncomputable def threePointAction (D H X₁ X₂ T₁ T₂ : ℝ) : ℝ :=
  (1 / (4 * D * (1 - threePointCorr H T₁ T₂ ^ 2))) *
    (X₁ ^ 2 / T₁ ^ (2 * H) + X₂ ^ 2 / T₂ ^ (2 * H) -
      2 * threePointCorr H T₁ T₂ * X₁ * X₂ / (T₁ ^ H * T₂ ^ H))

/-- Definitional expansion of `threePointAction`. -/
theorem threePointAction_def (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointAction D H X₁ X₂ T₁ T₂ =
      (1 / (4 * D * (1 - threePointCorr H T₁ T₂ ^ 2))) *
        (X₁ ^ 2 / T₁ ^ (2 * H) + X₂ ^ 2 / T₂ ^ (2 * H) -
          2 * threePointCorr H T₁ T₂ * X₁ * X₂ / (T₁ ^ H * T₂ ^ H)) := rfl

@[simp, grind =]
theorem threePointAction_apply (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointAction D H X₁ X₂ T₁ T₂ =
      (1 / (4 * D * (1 - threePointCorr H T₁ T₂ ^ 2))) *
        (X₁ ^ 2 / T₁ ^ (2 * H) + X₂ ^ 2 / T₂ ^ (2 * H) -
          2 * threePointCorr H T₁ T₂ * X₁ * X₂ / (T₁ ^ H * T₂ ^ H)) := rfl

/-- Linear-combination identity `threePointAction = (λ / 4) * X₁ + (μ / 4) * X₂`
(`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`). -/
theorem threePointAction_eq_quarter_linComb {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    threePointAction D H X₁ X₂ T₁ T₂ =
      (threePointLambda D H X₁ X₂ T₁ T₂ / 4) * X₁ +
        (threePointMu D H X₁ X₂ T₁ T₂ / 4) * X₂ := by
  have hg1 : 1 - threePointCorr H T₁ T₂ ^ 2 ≠ 0 :=
    (one_sub_threePointCorr_sq_pos hH0 hH1 hT₁ hT₂ hT₁₂).ne'
  set a : ℝ := T₁ ^ H; set b : ℝ := T₂ ^ H; set g : ℝ := threePointCorr H T₁ T₂
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos hT₁ H).ne'
  have hb : b ≠ 0 := (Real.rpow_pos_of_pos hT₂ H).ne'
  have ha2 : T₁ ^ (2 * H) = a ^ 2 := (sq_rpow_eq_two_mul hT₁.le H).symm
  have hb2 : T₂ ^ (2 * H) = b ^ 2 := (sq_rpow_eq_two_mul hT₂.le H).symm
  have hc11 : scaledTwoSidedFbmCov D H T₁ T₁ = 2 * D * a ^ 2 := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT₁, ha2]
  have hc22 : scaledTwoSidedFbmCov D H T₂ T₂ = 2 * D * b ^ 2 := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT₂, hb2]
  have hc12 : scaledTwoSidedFbmCov D H T₁ T₂ = 2 * D * a * b * g :=
    scaledTwoSidedFbmCov_eq_mul_threePointCorr D H hT₁ hT₂
  have hden_eq : (2 * D * a * b * g) ^ 2 - 2 * D * a ^ 2 * (2 * D * b ^ 2) =
      -(4 * D ^ 2 * a ^ 2 * b ^ 2 * (1 - g ^ 2)) := by ring
  have hden_ne : -(4 * D ^ 2 * a ^ 2 * b ^ 2 * (1 - g ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD.ne')) (pow_ne_zero 2 ha))
      (pow_ne_zero 2 hb)) hg1)
  rw [threePointAction_apply, threePointLambda_apply, threePointMu_apply, hc11, hc22, hc12, ha2,
    hb2]
  change (1 / (4 * D * (1 - g ^ 2))) *
      (X₁ ^ 2 / a ^ 2 + X₂ ^ 2 / b ^ 2 - 2 * g * X₁ * X₂ / (a * b)) =
    2 * (2 * D * a * b * g * X₂ - 2 * D * b ^ 2 * X₁) /
        ((2 * D * a * b * g) ^ 2 - 2 * D * a ^ 2 * (2 * D * b ^ 2)) / 4 * X₁ +
      2 * (2 * D * a * b * g * X₁ - 2 * D * a ^ 2 * X₂) /
        ((2 * D * a * b * g) ^ 2 - 2 * D * a ^ 2 * (2 * D * b ^ 2)) / 4 * X₂
  rw [hden_eq]; field_simp [hD.ne', ha, hb, hg1, hden_ne]; ring

/-- Action of `threePointOptimalPath D H X₁ X₂ T₁ T₂` equals `threePointAction D H X₁ X₂ T₁ T₂`
(`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`). -/
theorem fbmAction_threePointOptimalPath {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    fbmAction D H (threePointOptimalPath D H X₁ X₂ T₁ T₂) =
      threePointAction D H X₁ X₂ T₁ T₂ := by
  set xStar := threePointOptimalPath D H X₁ X₂ T₁ T₂
  rw [fbmAction_apply, ← real_inner_self_eq_norm_sq]
  conv_lhs => rw [show ⟪xStar, xStar⟫ =
    ⟪(threePointLambda D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₁ +
      (threePointMu D H X₁ X₂ T₁ T₂ / 2) • scaledFbmKer D H T₂, xStar⟫ from rfl]
  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    scaledFbmKer_inner, scaledFbmKer_inner,
    threePointOptimalPath_T₁ hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂,
    threePointOptimalPath_T₂ hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂,
    threePointAction_eq_quarter_linComb hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂]
  ring

/-- Nonnegativity of `threePointAction D H X₁ X₂ T₁ T₂` for `0 < D`, `0 < H < 1`, `0 < T₁`,
`0 < T₂`, and `T₁ ≠ T₂`. -/
theorem threePointAction_nonneg {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    0 ≤ threePointAction D H X₁ X₂ T₁ T₂ := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  rw [← fbmAction_threePointOptimalPath hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂]
  exact fbmAction_nonneg D H _

/-- Orthogonal action decomposition around `threePointOptimalPath` for any `f : ScaledFbmRKHS D H`
satisfying `f T₁ = X₁` and `f T₂ = X₂`. -/
theorem fbmAction_eq_threePointAction_add {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf₁ : f T₁ = X₁) (hf₂ : f T₂ = X₂) :
    fbmAction D H f =
      threePointAction D H X₁ X₂ T₁ T₂ +
        fbmAction D H (f - threePointOptimalPath D H X₁ X₂ T₁ T₂) := by
  set xStar := threePointOptimalPath D H X₁ X₂ T₁ T₂
  rw [fbmAction_sub_eq D H f xStar, fbmAction_threePointOptimalPath hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂]
  have hinner : ∀ g : ScaledFbmRKHS D H, ⟪xStar, g⟫ =
      (threePointLambda D H X₁ X₂ T₁ T₂ / 2) * g T₁ +
        (threePointMu D H X₁ X₂ T₁ T₂ / 2) * g T₂ := fun g ↦ by
    dsimp only [xStar]
    rw [threePointOptimalPath_def, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, scaledFbmKer_inner, scaledFbmKer_inner]
  have hsub₁ : (f - xStar) T₁ = 0 := by
    rw [← scaledFbmKer_inner D H T₁, inner_sub_right, scaledFbmKer_inner, scaledFbmKer_inner, hf₁,
      threePointOptimalPath_T₁ hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂, sub_self]
  have hsub₂ : (f - xStar) T₂ = 0 := by
    rw [← scaledFbmKer_inner D H T₂, inner_sub_right, scaledFbmKer_inner, scaledFbmKer_inner, hf₂,
      threePointOptimalPath_T₂ hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂, sub_self]
  rw [hinner, hsub₁, hsub₂, mul_zero, mul_zero, add_zero, add_zero]

/-- Global variational optimality of `threePointAction`: for every `f : ScaledFbmRKHS D H`
satisfying
`f T₁ = X₁` and `f T₂ = X₂` (`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`),
`threePointAction D H X₁ X₂ T₁ T₂ ≤ fbmAction D H f`. -/
theorem threePointAction_le_fbmAction {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf₁ : f T₁ = X₁) (hf₂ : f T₂ = X₂) :
    threePointAction D H X₁ X₂ T₁ T₂ ≤ fbmAction D H f := by
  rw [fbmAction_eq_threePointAction_add hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂ hf₁ hf₂]
  linarith [fbmAction_nonneg D H (f - threePointOptimalPath D H X₁ X₂ T₁ T₂)]

/-- Equality characterization for `threePointAction_le_fbmAction`: among paths with `f T₁ = X₁`
and `f T₂ = X₂`, `fbmAction D H f = threePointAction D H X₁ X₂ T₁ T₂` holds if and only if
`f = threePointOptimalPath D H X₁ X₂ T₁ T₂`. -/
theorem fbmAction_eq_threePointAction_iff {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf₁ : f T₁ = X₁) (hf₂ : f T₂ = X₂) :
    fbmAction D H f = threePointAction D H X₁ X₂ T₁ T₂ ↔
      f = threePointOptimalPath D H X₁ X₂ T₁ T₂ := by
  rw [fbmAction_eq_threePointAction_add hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂ hf₁ hf₂,
    add_eq_left, fbmAction_eq_zero_iff, sub_eq_zero]

/-- Uniqueness of the three-point optimal trajectory. -/
theorem eq_threePointOptimalPath_of_fbmAction_eq {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] {f : ScaledFbmRKHS D H}
    (hf₁ : f T₁ = X₁) (hf₂ : f T₂ = X₂)
    (hact : fbmAction D H f = threePointAction D H X₁ X₂ T₁ T₂) :
    f = threePointOptimalPath D H X₁ X₂ T₁ T₂ :=
  (fbmAction_eq_threePointAction_iff hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂ hf₁ hf₂).mp hact

/-! ### Small-noise Schilder LDP for the three-point propagator ball -/

/-- Minimum three-point action over the closed `ℓ^∞` box
`[X₁ - δ, X₁ + δ] × [X₂ - δ, X₂ + δ]`. -/
@[expose] noncomputable def threePointBallAction (D H X₁ X₂ T₁ T₂ δ : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ threePointAction D H p.1 p.2 T₁ T₂) ''
    (Icc (X₁ - δ) (X₁ + δ) ×ˢ Icc (X₂ - δ) (X₂ + δ)))

/-- Definitional expansion of `threePointBallAction`. -/
theorem threePointBallAction_def (D H X₁ X₂ T₁ T₂ δ : ℝ) :
    threePointBallAction D H X₁ X₂ T₁ T₂ δ =
      sInf ((fun p : ℝ × ℝ ↦ threePointAction D H p.1 p.2 T₁ T₂) ''
        (Icc (X₁ - δ) (X₁ + δ) ×ˢ Icc (X₂ - δ) (X₂ + δ))) := rfl

@[simp, grind =]
theorem threePointBallAction_apply (D H X₁ X₂ T₁ T₂ δ : ℝ) :
    threePointBallAction D H X₁ X₂ T₁ T₂ δ =
      sInf ((fun p : ℝ × ℝ ↦ threePointAction D H p.1 p.2 T₁ T₂) ''
        (Icc (X₁ - δ) (X₁ + δ) ×ˢ Icc (X₂ - δ) (X₂ + δ))) := rfl

private lemma continuous_threePointAction_pair (D H T₁ T₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ threePointAction D H p.1 p.2 T₁ T₂) := by
  simp only [threePointAction_apply]; fun_prop

/-- Nonnegativity of `threePointBallAction` for `0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`,
`T₁ ≠ T₂`, and `0 ≤ δ`. -/
theorem threePointBallAction_nonneg {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ threePointBallAction D H X₁ X₂ T₁ T₂ δ := by
  rw [threePointBallAction_apply]
  refine le_csInf
    ⟨_, ⟨(X₁, X₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨p, _, rfl⟩
  exact threePointAction_nonneg hD hH0 hH1 p.1 p.2 hT₁ hT₂ hT₁₂

/-- Upper bound `threePointBallAction D H X₁ X₂ T₁ T₂ δ ≤ threePointAction D H X₁ X₂ T₁ T₂` for
`0 < D`, `0 < H < 1`, `0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`, and `0 ≤ δ`. -/
theorem threePointBallAction_le_self {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    threePointBallAction D H X₁ X₂ T₁ T₂ δ ≤ threePointAction D H X₁ X₂ T₁ T₂ := by
  rw [threePointBallAction_apply]
  exact csInf_le
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact threePointAction_nonneg hD hH0 hH1 p.1 p.2 hT₁ hT₂ hT₁₂⟩
    ⟨(X₁, X₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩

/-- As the ball radius `δ → 0⁺`, `threePointBallAction D H X₁ X₂ T₁ T₂ δ` converges to the exact
three-point propagator action `threePointAction D H X₁ X₂ T₁ T₂`. -/
theorem tendsto_threePointBallAction_nhdsGT_zero {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂) :
    Tendsto (threePointBallAction D H X₁ X₂ T₁ T₂) (𝓝[>] 0)
      (𝓝 (threePointAction D H X₁ X₂ T₁ T₂)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let φ : ℝ × ℝ → ℝ := fun p ↦ threePointAction D H p.1 p.2 T₁ T₂
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_threePointAction_pair D H T₁ T₂).continuousAt (x := (X₁, X₂)))
    (η / 2) (half_pos hη)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr_pos), self_mem_nhdsWithin] with δ hδ_lt
    (hδ_pos : 0 < δ)
  have hle := threePointBallAction_le_self hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂ hδ_pos.le
  have hge : φ (X₁, X₂) - η / 2 ≤ threePointBallAction D H X₁ X₂ T₁ T₂ δ := by
    rw [threePointBallAction_apply]
    refine le_csInf
      ⟨φ (X₁, X₂), ⟨(X₁, X₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp1 : |p.1 - X₁| < r :=
      (abs_sub_le_iff.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩).trans_lt hδ_lt
    have hp2 : |p.2 - X₂| < r :=
      (abs_sub_le_iff.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩).trans_lt hδ_lt
    have hφ_lt : dist (φ p) (φ (X₁, X₂)) < η / 2 :=
      hr_ball (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hp1 hp2)
    rw [Real.dist_eq] at hφ_lt; linarith [(abs_lt.mp hφ_lt).1]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Small-noise Schilder large-deviation asymptotic (`ε → 0⁺`) for the two-time `δ`-box event
`{ω | |√ε * X_proc T₁ ω - X₁| < δ ∧ |√ε * X_proc T₂ ω - X₂| < δ}` (`0 < D`, `0 < H < 1`,
`0 < T₁`, `0 < T₂`, `T₁ ≠ T₂`, `0 < δ`). -/
theorem tendsto_threePoint_ball_ldp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ ↦ ε * Real.log (P.real
        {ω | |√ε * X_proc T₁ ω - X₁| < δ ∧ |√ε * X_proc T₂ ω - X₂| < δ}))
      (𝓝[>] 0) (𝓝 (-threePointBallAction D H X₁ X₂ T₁ T₂ δ)) := by
  obtain ⟨X', hX', _, hX'_cont, hae⟩ := exists_measurable_everywhere_continuous_isTwoSidedFBM hX
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  let B : ℝ := max T₁ T₂
  have hB : 0 < B := hT₁.trans_le (le_max_left T₁ T₂)
  let t₁ : Icc (0 : ℝ) B := ⟨T₁, hT₁.le, le_max_left T₁ T₂⟩
  let t₂ : Icc (0 : ℝ) B := ⟨T₂, hT₂.le, le_max_right T₁ T₂⟩
  let K_box : Set (ℝ × ℝ) := Icc (X₁ - δ) (X₁ + δ) ×ˢ Icc (X₂ - δ) (X₂ + δ)
  let φ : ℝ × ℝ → ℝ := fun p ↦ threePointAction D H p.1 p.2 T₁ T₂
  have hK_ne : K_box.Nonempty :=
    ⟨(X₁, X₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hφ_cont : Continuous φ := continuous_threePointAction_pair D H T₁ T₂
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hφ_cont.continuousOn
  let S_star : ℝ := threePointBallAction D H X₁ X₂ T₁ T₂ δ
  have hS_nn : 0 ≤ S_star := threePointBallAction_nonneg hD hH0 hH1 X₁ X₂ hT₁ hT₂ hT₁₂ hδ.le
  have hpStar_eq : φ pStar = S_star := by
    refine le_antisymm (le_csInf ⟨φ pStar, ⟨pStar, hpStar_mem, rfl⟩⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hpStar_min hq))
      (csInf_le ⟨0, by
        rintro _ ⟨q, _, rfl⟩; exact threePointAction_nonneg hD hH0 hH1 q.1 q.2 hT₁ hT₂ hT₁₂⟩
        ⟨pStar, hpStar_mem, rfl⟩)
  let F : Set C(Icc (0 : ℝ) B, ℝ) := {z | |z t₁ - X₁| ≤ δ ∧ |z t₂ - X₂| ≤ δ}
  have hF_closed : IsClosed F :=
    (isClosed_le (f := fun z : C(Icc (0 : ℝ) B, ℝ) ↦ |z t₁ - X₁|) (by fun_prop)
      continuous_const).inter
      (isClosed_le (f := fun z : C(Icc (0 : ℝ) B, ℝ) ↦ |z t₂ - X₂|) (by fun_prop)
        continuous_const)
  have hlim' : Tendsto
      (fun ε : ℝ ↦ ε * Real.log (P.real
        {ω | |√ε * X' T₁ ω - X₁| < δ ∧ |√ε * X' T₂ ω - X₂| < δ}))
      (𝓝[>] 0) (𝓝 (-S_star)) := by
    refine tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1.le hX' hX'_cont hB
      (fun ε ↦ {ω | |√ε * X' T₁ ω - X₁| < δ ∧ |√ε * X' T₂ ω - X₂| < δ}) S_star hS_nn F hF_closed
      (Eventually.of_forall fun ε ω ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩) (fun z ⟨hz1, hz2⟩ ↦ ?_)
      (fun η hη ↦ ?_)
    · refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1.le 0 B z S_star fun f hf ↦ ?_
      have hmem : (z t₁, z t₂) ∈ K_box :=
        ⟨⟨by linarith [(abs_le.mp hz1).1], by linarith [(abs_le.mp hz1).2]⟩,
         ⟨by linarith [(abs_le.mp hz2).1], by linarith [(abs_le.mp hz2).2]⟩⟩
      exact (hpStar_eq ▸ hpStar_min hmem).trans
        (threePointAction_le_fbmAction hD hH0 hH1 (z t₁) (z t₂) hT₁ hT₂ hT₁₂ (hf t₁) (hf t₂))
    · let G : Set C(Icc (0 : ℝ) B, ℝ) := {z | |z t₁ - X₁| < δ ∧ |z t₂ - X₂| < δ}
      have hG_open : IsOpen G :=
        (isOpen_lt (f := fun z : C(Icc (0 : ℝ) B, ℝ) ↦ |z t₁ - X₁|) (by fun_prop)
          continuous_const).inter
          (isOpen_lt (f := fun z : C(Icc (0 : ℝ) B, ℝ) ↦ |z t₂ - X₂|) (by fun_prop)
            continuous_const)
      let seg : ℝ → ℝ × ℝ := fun θ ↦ ((1 - θ) * pStar.1 + θ * X₁, (1 - θ) * pStar.2 + θ * X₂)
      have hseg_cont : Continuous (φ ∘ seg) := hφ_cont.comp (by fun_prop)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hseg_cont.continuousAt η hη
      let θ : ℝ := min (1 / 2) (r / 2)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hr_pos)
      have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hθ_dist : dist θ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
      have hφ_lt : φ (seg θ) < S_star + η := by
        have h := hr_ball hθ_dist
        have hseg0 : (φ ∘ seg) 0 = S_star := by simp [seg, hpStar_eq]
        rw [hseg0, Real.dist_eq] at h; dsimp only [Function.comp_apply] at h
        linarith [(abs_lt.mp h).2]
      let f₀ : ScaledFbmRKHS D H := threePointOptimalPath D H (seg θ).1 (seg θ).2 T₁ T₂
      have hf₀_mem : f₀ ∈
          LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 B).toLinearMap :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0
            hH1.le
            0 B t₁.2))
          (Submodule.smul_mem _ _ (scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0
            hH1.le
            0 B t₂.2))
      let z₀ : C(Icc (0 : ℝ) B, ℝ) := restrictToIcc 0 B f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
      refine ⟨G, hG_open, Eventually.of_forall fun ε ω hω ↦ hω, z₀, ?_, ?_⟩
      · have hz1 : z₀ t₁ = (seg θ).1 :=
          threePointOptimalPath_T₁ hD hH0 hH1 (seg θ).1 (seg θ).2 hT₁ hT₂ hT₁₂
        have hz2 : z₀ t₂ = (seg θ).2 :=
          threePointOptimalPath_T₂ hD hH0 hH1 (seg θ).1 (seg θ).2 hT₁ hT₂ hT₁₂
        have hp1 : |pStar.1 - X₁| ≤ δ :=
          abs_sub_le_iff.mpr ⟨by linarith [hpStar_mem.1.2], by linarith [hpStar_mem.1.1]⟩
        have hp2 : |pStar.2 - X₂| ≤ δ :=
          abs_sub_le_iff.mpr ⟨by linarith [hpStar_mem.2.2], by linarith [hpStar_mem.2.1]⟩
        refine ⟨?_, ?_⟩
        · rw [hz1, show (seg θ).1 - X₁ = (1 - θ) * (pStar.1 - X₁) by dsimp only [seg]; ring,
            abs_mul, abs_of_pos (sub_pos.mpr hθ_lt1)]; nlinarith
        · rw [hz2, show (seg θ).2 - X₂ = (1 - θ) * (pStar.2 - X₂) by dsimp only [seg]; ring,
            abs_mul, abs_of_pos (sub_pos.mpr hθ_lt1)]; nlinarith
      · rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1.le 0 B hf₀_mem,
          fbmAction_threePointOptimalPath hD hH0 hH1 (seg θ).1 (seg θ).2 hT₁ hT₂ hT₁₂]
        exact ENNReal.ofReal_le_ofReal hφ_lt.le
  refine hlim'.congr' (Eventually.of_forall fun ε ↦ ?_)
  have hprob : P {ω | |√ε * X' T₁ ω - X₁| < δ ∧ |√ε * X' T₂ ω - X₂| < δ} =
      P {ω | |√ε * X_proc T₁ ω - X₁| < δ ∧ |√ε * X_proc T₂ ω - X₂| < δ} :=
    measure_congr (hae.mono fun ω hω ↦ by simp [hω T₁, hω T₂])
  simp only [Measure.real, hprob]

/-- Product-norm formulation of `tendsto_threePoint_ball_ldp` for
`‖(√ε * X_proc T₁ ω - X₁, √ε * X_proc T₂ ω - X₂)‖ < δ`. -/
theorem tendsto_threePoint_norm_ball_ldp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    {X_proc : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X_proc P)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ ↦ ε * Real.log (P.real
        {ω | ‖(√ε * X_proc T₁ ω - X₁, √ε * X_proc T₂ ω - X₂)‖ < δ}))
      (𝓝[>] 0) (𝓝 (-threePointBallAction D H X₁ X₂ T₁ T₂ δ)) := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using
    tendsto_threePoint_ball_ldp hD hH0 hH1 hX X₁ X₂ hT₁ hT₂ hT₁₂ hδ

end ThreePointPropagator

end Papers.arxiv_2204_01112
